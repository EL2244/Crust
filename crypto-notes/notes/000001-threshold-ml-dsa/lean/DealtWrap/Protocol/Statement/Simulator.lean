import DealtWrap.Protocol.Statement.Game
/-! # The simulator: the protocol from the game with a stored value

The simulator runs the adversary once and answers each call with no key, no nonce and no MAC key. All attempts have kind V. It keeps
`G` in a table of its own, in which it sets five kinds of values. In each set it fixes one honest member, the *star*.

It draws the corrections, the points of the corrupt parties, all messages of loading, and the other members' shares for step 2. An
attempt is *spoiled* once the star takes step 1 on a false digest, or once all honest members have taken step 1 on requests that
differ. It is *true* once all have taken it on one request with the true digest. The simulator then calls Spoil, or Sign on the
common message. When the last honest share of `k_w` leaves, it sets the two pads and the digest. The star's step 2 is `ψ` less the other
shares. All locks are uniform, and if the last one completes an attempt on true values, it sets the stream of the release key. -/
noncomputable section
namespace DealtWrap.Protocol
open Common Finset Classical Function
set_option synthInstance.maxSize 512
variable (S : Setting)

abbrev Table := (z : Oracle S) → Option z.Answer
/-- A set: the star, the sum of the corrupt members' shares and the corrections, `dg_S`, the true vector `D`, the messages of loading, and
the shares for step 2. -/
structure Group where
  (members : Finset (Party S)) (holds : Bool) (star : Party S) (outside : SetShare) (dg : Bits) (D : Vec 5 Fq)
  (point : Party S → Vec 5 Fq) (check : Party S → Nine) (key : Party S → Vec 5 (ZMod M))
/-- How an attempt was settled: what Sign showed, or the place among the spoiled attempts with what Spoil showed. -/
inductive Settled | signed (x : Shown) | spoiled (i : ℕ) (e : form.Early)
/-- `w₁` and `V`. -/
def Settled.early : Settled → form.Early | signed x => DealtWrap.early .V x.1 | spoiled _ e => e
/-- A stored attempt: the same sum, what the store shows with `dg_V`, the messages of steps 1 and 3, the shares for step 2, how it was
settled, and `ψ` at the star's challenge. -/
structure Stored where
  (outside : TryShare) (ctW : Text 1536 4) (ctV : Text 1536 19) (dgV dg : Dig) (key : Party S → Bits) (sent : Party S → K)
  (xi : Party S → Vec 5 (ZMod M)) (settled : Option Settled) (psi : Vec 5 (ZMod M))
structure Sim where
  (table : Table S) (sets : SetNo S → Option (Group S)) (stores : Slot S → Option (Stored S)) (spoils : ℕ) (log : Log S)
variable {S}
/-- The vector that the coordinator uses: `D` after a load. -/
def Group.vector (g : Group S) : Option (Vec 5 Fq) := if g.holds then none else some g.D
/-- A member's part of `ψ`, from the shares that the simulator drew. -/
def part (g : Group S) (x : Stored S) (c : Fin 256 → ℤ) (i : Party S) : Vec 5 (ZMod M) :=
  x.xi i + scale c (g.vector.elim (g.key i) fun _ => -g.key i)
/-- All parts of `ψ` but the star's, with what the coordinator adds. -/
def rest (g : Group S) (x : Stored S) (c : Fin 256 → ℤ) : Vec 5 (ZMod M) :=
  response g.vector c g.outside x.outside + scale c (g.vector.elim 0 lowered) + ∑ i ∈ (honest g.members).erase g.star, part g x c i

variable {Q : Type} {R : Q → Type}
/-- `G` as the adversary and the parties see it. -/
def look {Q' : Type} {R' : Q' → Type} (z : Oracle S) (T : Table S) : Prog Q' R' (z.Answer × Table S) := match T z with
  | some v => pure (v, T)
  | none => (fun v => (v, update T z (some v))) <$> sample z.law
/-- The simulator's code makes queries of the game. -/
abbrev Code (Q : Type) (R : Q → Type) := Prog (Q ⊕ form.Ask) (Two R Form.Ask.Reply)
def query (x : form.Ask) : Code Q R x.Reply := call (R := Two R Form.Ask.Reply) (Sum.inr x)
variable (H : Bytes → Out) (a₀ : Rho × Mat) (t : Vec 6 Fq) (points : Party S → Vec 5 Fq)
/-- Settles an attempt, if the step that was just taken spoils it or makes it true. The second part counts the spoiled attempts. -/
def settle (g : Group S) (x : Stored S) (i : Party S) (r : Request S) (log : Log S) (n : ℕ) : Code Q R (Option Settled × ℕ) :=
  if x.settled.isSome then pure (x.settled, n)
  else if log.All (honest g.members) r.slot (· = ⟨r.msg, r.slot, x.dg⟩) then (fun y => (some (.signed y), n)) <$> query (.sign .V r.msg)
  else if (i = g.star ∧ r.dg ≠ x.dg) ∨ log.All (honest g.members) r.slot fun _ => True then
    (fun e => (some (.spoiled n e), n + 1)) <$> query (.spoil .V)
  else pure (none, n)

def simulate : (x : Call S) → Sim S → Code Q R (x.Reply × Sim S)
  | .oracle z, σ => (fun y => (y.1, { σ with table := y.2 })) <$> look z σ.table
  | .set n members holds known, σ => if h : (σ.sets n = none ∧ #members = S.T ∧ (holds ∨ S.loads)) ∧ (honest members).Nonempty then do
      let cor ← sample (unif SetStored); let dg ← if holds then pure 0 else sample (unif Bits)
      let point ← sample (unif (Party S → Vec 5 Fq)); let key ← sample (unif (Party S → Vec 5 (ZMod M)))
      let D := 4 + ∑ i ∈ honest members, point i + ∑ i ∈ members ∩ S.corrupt, weight members i • points i + known.1.2.2.1
      pure (some (cor, dg), { σ with
        sets := update σ.sets n (some ⟨members, holds, (honest members).min' h.2, known + (0, cor), dg, D, point, 0, key⟩) })
    else pure (none, σ)
  | .store a known, σ => match σ.sets a.1, σ.stores a with
    | some _, none => do
      let (ctW, ctV, dg, cor) ← sample (unif (Text 1536 4 × Text 1536 19 × Dig × K))
      let xi ← sample (unif (Party S → Vec 5 (ZMod M))); let (dgV, T) ← look (.digV a ctV) σ.table
      pure (some (ctW, ctV, dg, cor), { σ with
        table := T, stores := update σ.stores a (some ⟨known + (0, cor), ctW, ctV, dgV, dg, 0, 0, xi, none, 0⟩) })
    | _, _ => pure (none, σ)
  | .point i n, σ => pure (((σ.sets n).filter fun g => i ∈ honest g.members ∧ ¬ g.holds).map (·.point i), σ)
  | .check i n D, σ => match σ.sets n with
    | some g => if i ∈ honest g.members ∧ ¬ g.holds ∧ σ.log.Takes n i D then
        if σ.log.vector n i = none then do
          let m ← sample (unif Nine); let sent := update g.check i m; let log := σ.log.hold n i D
          let κ := ∑ l ∈ honest g.members, sent l + check a₀.2 t D g.outside
          pure (some m, { σ with
            table := if ∀ l ∈ honest g.members, log.vector n l = some g.D then update σ.table (.tag n κ) (some g.dg) else σ.table
            sets := update σ.sets n (some { g with check := sent }), log := log })
        else pure (some (g.check i), { σ with log := σ.log.hold n i D })
      else pure (none, σ)
    | none => pure (none, σ)
  | .ready i n κ, σ => match σ.sets n with
    | some g => if σ.log.vector n i ≠ none then do
        let (d, T) ← look (.tag n κ) σ.table
        pure (if d = g.dg then (true, { σ with table := T, log := σ.log.finish n i }) else (false, { σ with table := T }))
      else pure (false, σ)
    | none => pure (false, σ)
  | .first i r, σ => let a := r.slot; match σ.sets a.1, σ.stores a with
    | some g, some x => if i ∈ honest g.members ∧ σ.log.Starts g.holds a i then do
        let (rq, T) ← look (.request r) σ.table; let k ← sample (unif Bits)
        let log := σ.log.put a i ⟨r, rq, .opened⟩; let key := update x.key i k
        let (settled, n) ← settle g x i r log σ.spoils
        let kw := x.outside.1.1 + ∑ l ∈ honest g.members, key l
        let e := (settled.map Settled.early).getD (0, none)
        pure (some k, { σ with
          table := if log.All (honest g.members) a fun _ => True then
            update (update (update T (.padW a kw) (some (x.ctW - .of 4 fun j => (e.1 j).val)))
              (.padV a kw) (some (x.ctV - .of 19 fun j => (e.2.getD 0 j).val / 16))) (.dig a kw x.ctW x.dgV) (some x.dg) else T
          stores := update σ.stores a (some { x with key := key, settled := settled }), spoils := n, log := log })
      else pure (none, σ)
    | _, _ => pure (none, σ)
  | .second i a k ctW dgV, σ => match σ.sets a.1, σ.stores a, σ.log.records a i with
    | some g, some x, some ⟨r, rq, .opened⟩ => do
      let (d, T) ← look (.dig a k ctW dgV) σ.table
      if d = r.dg then
        let (p, T) ← look (.padW a k) T; let w1 : Vec 6 (ZMod 16) := fun j => (ctW - p).vals j
        let c := cOf H (muOf H a₀ t r.msg) w1; let log := σ.log.put a i ⟨r, rq, .picked k dgV w1 c⟩
        if i = g.star then
          let psi ← match x.settled with
            | some (.signed y) => pure y.1.2.1
            | some (.spoiled n _) => (fun l => (l.map Prod.fst).getD 0) <$> query (.name n c)
            | none => pure 0
          pure (some (psi - rest g x c), { σ with table := T, stores := update σ.stores a (some { x with psi := psi }), log := log })
        else pure (some (part g x c i), { σ with table := T, log := log })
      else pure (none, { σ with table := T })
    | _, _, _ => pure (none, σ)
  | .third i a psi ctV, σ => match σ.sets a.1, σ.stores a, σ.log.records a i with
    | some g, some x, some ⟨r, rq, .picked k dgV w1 c⟩ => do
      let (d, T) ← look (.digV a ctV) σ.table; let (p, T) ← look (.padV a k) T
      if d = dgV ∧ Test a₀.2 t c w1 psi (ctV - p).vals then
        let m ← sample (unif K); let sent := update x.sent i m; let log := σ.log.put a i ⟨r, rq, .locked c psi⟩
        let κ := ∑ l ∈ honest g.members, sent l + lock g.vector rq r.dg c psi g.outside x.outside
        pure (some m, { σ with
          table := match x.settled with
            | some (.signed (_, some mask)) =>
              if (∀ l ∈ honest g.members, log.records a l = some ⟨r, rq, .locked c psi⟩) ∧ psi = x.psi then
                update T (.stream a κ) (some mask) else T
            | _ => T
          stores := update σ.stores a (some { x with sent := sent }), log := log })
      else pure (none, { σ with table := T })
    | _, _, _ => pure (none, σ)

/-- **The reduction.** It draws the points of the corrupt parties, runs the adversary once, and hands on its output. -/
def reduce (expandA : Rho → Mat) (B : Adversary S) : form.Forger (.plain H expandA) := fun pk => do
  let points ← sample (unif (Party S → Vec 5 Fq))
  Prod.fst <$> (B (pk, leaked points)).serve (simulate H pk.1 pk.2 points) ⟨fun _ => none, fun _ => none, fun _ => none, 0, .empty⟩
end DealtWrap.Protocol

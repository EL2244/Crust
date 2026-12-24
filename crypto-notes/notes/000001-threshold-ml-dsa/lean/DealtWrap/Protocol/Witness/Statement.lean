import DealtWrap.Protocol.Statement
/-! # The dealt wrap with whole responses: the game can be played and won, and what fails without a rule

The coordinator here serves one set of three among five parties, with `T = 3` and two corrupt parties. One of these is in the set, so two
honest members, 2 and 3, answer. The claims on runs hold for every function in place of `G` (with answers in range where they say so), and
at every end of the run. So they hold with certainty for a random oracle. A claim that some end exists gives one point and no rate.

Five controls drop one rule in a variant of `answer` and name a lie that then gets through: `NeedsMac`, `NeedsDigest`, `NeedsRequest`, `NeedsCheck`
and `NeedsMark`. `NeedsTest` drops a rule and needs no lie, and the other controls run no variant. `Twins` shows that the first clauses on the
lock fail for the protocol as it stands. `Sums` gives the value that the coordinator computes, which misses the release key by a linear form
in the MAC keys. `Forms` bounds the chance that a single such form vanishes for uniform keys. No claim here joins the two into a chance
for a run, which is the part of `Reduces`. -/
noncomputable section
namespace DealtWrap.Protocol.Witness
open Common Finset Classical Function
open scoped ENNReal
set_option synthInstance.maxSize 4096

/-! ## The setting and the variants -/
/-- Five parties with the numbers 1 to 5, `T = 3`, the corrupt parties 0 and 1, one set and two attempts. -/
abbrev five : Setting := ⟨5, 1, 2, 3, 2, fun i => (i.val + 1 : ℕ), {0, 1}, true⟩
abbrev members : Finset (Party five) := {1, 2, 3}
abbrev slot : Slot five := (0, 0)
/-- Each setting with the numbers 1 to `N < q` and fewer than `T` corrupt parties is valid, this one among them. -/
def Valid : Prop := five.Valid ∧ ∀ N < q, ∀ sets names T attempts (C : Finset (Fin N)) loads, #C < T →
  Setting.Valid ⟨N, sets, names, T, attempts, fun i => (i.val + 1 : ℕ), C, loads⟩
/-- No change; zero in place of the honest shares of `Δ`, `Δ'` or `O`; no test of `κ'` at loading; a record that a new request replaces;
and no public test in step 3. -/
inductive Change | none | mac | digest | request | check | mark | test deriving DecidableEq
def Change.set : Change → SetShare → SetShare
  | mac, ((_, f), x) => ((0, f), x)
  | digest, ((Δ, _, f), x) => ((Δ, 0, f), x)
  | request, (f, _, x) => (f, 0, x)
  | _, x => x
variable (ch : Change) (H : Bytes → Out) (a₀ : Rho × Mat) (s : Pair) (points : Party five → Vec 5 Fq)
/-- The answers of `answer`, with the change in the call for a set, in step 3 of loading and in steps 1 and 3. -/
def changed : (x : Call five) → State five → Prog (Oracle five) Oracle.Answer (x.Reply × State five)
  | .set n members holds known, σ => if σ.sets n = none ∧ #members = 3 then do
      let share := ch.set ∘ (← sample (unif (Party five → SetShare))); let sum := known + ∑ i ∈ honest members, share i
      let dg ← if holds then pure 0 else call (Oracle.tag n sum.1.2.2.2.1)
      pure (some (setValues holds a₀.2 s sum.1 - sum.2, dg),
        { σ with sets := update σ.sets n (some ⟨members, holds, sum.1, dg, share⟩) })
    else pure (none, σ)
  | .ready i n κ, σ => if ch = .check ∧ σ.log.vector n i ≠ none then pure (true, { σ with log := σ.log.finish n i })
      else answer H a₀ s points (.ready i n κ) σ
  | .first i r, σ => answer H a₀ s points (.first i r) <| if ch = .mark then
      { σ with log.records := update σ.log.records r.slot (update (σ.log.records r.slot) i none) } else σ
  | .third i a psi ctV, σ => if ch = .test then match σ.sets a.1, σ.entries a, σ.log.records a i with
      | some g, some e, some ⟨r, rq, .picked _ dgV _ c⟩ => do
        pure <| if (← call (Oracle.digV a ctV)) = dgV then (some (lock (σ.log.vector a.1 i) rq r.dg c psi (g.share i) (e.share i)),
          { σ with log := σ.log.put a i ⟨r, rq, .locked c psi⟩ }) else (none, σ)
      | _, _, _ => pure (none, σ)
    else answer H a₀ s points (.third i a psi ctV) σ
  | x, σ => answer H a₀ s points x σ
/-- With no change this is the protocol. -/
def Unchanged : Prop := ∀ H a₀ s points, changed .none H a₀ s points = answer H a₀ s points

/-! ## The coordinator -/
abbrev Caller := Prog (Call five) Call.Reply
def ask (z : Oracle five) : Caller z.Answer := call (Call.oracle z)
/-- What the coordinator plays itself: the bit, the corrupt member's shares for the set and for the attempt, and the message. -/
structure Side where (holds : Bool) (forSet : SetShare) (forTry : TryShare) (msg : Bytes)
/-- How it runs. The default values are those of an honest run. -/
structure Plan where
  /-- A vector that it adds to `D`. -/
  shift : Vec 5 Fq := 0
  /-- Another message for member 3. -/
  other : Option Bytes := none
  /-- Texts for `w₁` and `⌊V/16⌋` that it seals itself under the key 0, and names in place of the dealer's. -/
  own : Option (Text 1536 4 × Text 1536 19) := none
  /-- The value that it reports for the sum of step 2. -/
  report : Vec 5 (ZMod M) → Vec 5 (ZMod M) := id
variable (t : Vec 6 Fq) (point : Vec 5 Fq) (o : Side) (p : Plan)
/-- The set: the corrupt member's shares with the corrections, the vector, and the sum of the checks. -/
def setup : Caller (SetShare × Option (Vec 5 Fq) × Nine) := do
  let outside := o.forSet + (0, ((← call (Call.set 0 members o.holds o.forSet)).getD 0).1)
  if o.holds then pure (outside, none, 0) else
  let x ← call (Call.point 2 0); let y ← call (Call.point 3 0)
  let D := 4 + x.getD 0 + y.getD 0 + weight members 1 • point + o.forSet.1.2.2.1 + p.shift
  let x ← call (Call.check 2 0 D); let y ← call (Call.check 3 0 D)
  let κ := x.getD 0 + y.getD 0 + check a₀.2 t D outside
  let _ ← call (Call.ready 2 0 κ); let _ ← call (Call.ready 3 0 κ)
  pure (outside, some D, κ)
/-- What it holds at the end: the vector and the sum of the checks, its part of the attempt, the digest and the request hash that it used,
`c`, the sum of step 2, whether both members sent a lock, the sum of the locks, its stream and the assembled signature. -/
structure View where
  (vector : Option (Vec 5 Fq)) (check : Nine) (outside : TryShare) (dg rq : Dig) (c : Fin 256 → ℤ) (psi : Vec 5 (ZMod M))
  (locked : Bool) (key : K) (mask : Vec 5 ℤ) (sig : Sig)
/-- Steps 1 and 2 on the messages `msg` and `msg'`. The result holds `w₁`, `c` and the sum of step 2, if both members answer it. -/
def opening (y : SetShare × Option (Vec 5 Fq) × Nine) (outside : TryShare) (ctW : Text 1536 4) (dgV dg : Dig) (msg msg' : Bytes) :
    Caller (Vec 6 (ZMod 16) × (Fin 256 → ℤ) × Option (Vec 5 (ZMod M))) := do
  let x ← call (Call.first 2 ⟨msg, slot, dg⟩); let x' ← call (Call.first 3 ⟨msg', slot, dg⟩)
  let k := if p.own.isSome then 0 else outside.1.1 + x.getD 0 + x'.getD 0
  let z ← call (Call.second 2 slot k ctW dgV); let z' ← call (Call.second 3 slot k ctW dgV)
  let w := ctW - (← ask (.padW slot k)); let w1 : Vec 6 (ZMod 16) := fun j => w.vals j; let c := cOf H (muOf H a₀ t msg) w1
  pure (w1, c, z.bind fun z => z'.map fun z' => z + z' + response y.2.1 c y.1 outside + scale c (y.2.1.elim 0 lowered))
/-- The entry in the store, or texts of its own with their digest. -/
def entry : Caller (TryShare × Text 1536 4 × Text 1536 19 × Dig) := do
  let (ctW, ctV, dg, cor) := (← call (Call.store slot o.forTry)).getD 0
  match p.own with
  | none => pure (o.forTry + (0, cor), ctW, ctV, dg)
  | some (w, v) =>
    let ctW := w + (← ask (.padW slot 0)); let ctV := v + (← ask (.padV slot 0))
    pure (o.forTry + (0, cor), ctW, ctV, ← ask (.dig slot 0 ctW (← ask (.digV slot ctV))))
/-- One whole run. -/
def run : Caller View := do
  let y ← setup a₀ t point o p
  let (outside, ctW, ctV, dg) ← entry o p
  let (w1, c, psi) ← opening H a₀ t p y outside ctW (← ask (.digV slot ctV)) dg o.msg (p.other.getD o.msg)
  let psi := psi.getD 0; let told := p.report psi
  let l ← call (Call.third 2 slot told ctV); let l' ← call (Call.third 3 slot told ctV)
  let rq ← ask (.request ⟨o.msg, slot, dg⟩)
  let κ := l.getD 0 + l'.getD 0 + lock y.2.1 rq dg c told y.1 outside
  let mask ← ask (.stream slot κ)
  pure ⟨y.2.1, y.2.2, outside, dg, rq, c, psi, l.isSome && l'.isSome, κ, mask,
    signature a₀.2 t (ctOf H (muOf H a₀ t o.msg) w1) c (w1, told, 0) mask⟩
/-- Steps 1 and 2 on one message, and again on another. The result holds both challenges with their sums. -/
def twice (msg' : Bytes) : Caller (((Fin 256 → ℤ) × Option (Vec 5 (ZMod M))) × (Fin 256 → ℤ) × Option (Vec 5 (ZMod M))) := do
  let y ← setup a₀ t point o {}
  let (outside, ctW, ctV, dg) ← entry o {}
  let dgV ← ask (.digV slot ctV)
  pure ((← opening H a₀ t {} y outside ctW dgV dg o.msg o.msg).2, (← opening H a₀ t {} y outside ctW dgV dg msg' msg').2)

/-! ## Ends of runs -/
/-- The values that stay fixed in a run: `G`, `H`, the seed with its matrix, a short key and points of its sharing. -/
structure World where
  (G : (z : Oracle five) → z.Answer) (H : Bytes → Out) (a₀ : Rho × Mat) (s : Pair)
  (short : size s.1 ≤ 4 ∧ size s.2 ≤ 4) (points : Party five → Vec 5 Fq) (shared : points ∈ (sharing five s).support)
/-- The answers of `G` lie in range, as those of the random oracle do. -/
def World.Ranged (W : World) : Prop := ∀ z, W.G z ∈ z.law.support
/-- The ends of a caller against a variant. -/
def World.ends (W : World) (ch : Change) {α : Type} (B : Caller α) : Set (α × State five) :=
  (fixed W.G (B.serve (changed ch W.H W.a₀ W.s W.points) ⟨fun _ => none, fun _ => none, .empty⟩)).support
/-- An end of a whole run, with the set and the entry of its state. -/
structure End (W : World) (ch : Change) (o : Side) (p : Plan) where
  (v : View) (σ : State five) (g : Signers five) (e : Entry five)
  (reached : (v, σ) ∈ W.ends ch (run W.H W.a₀ (image W.a₀.2 W.s) (W.points 1) o p)) (set : σ.sets 0 = some g) (entry : σ.entries slot = some e)
namespace End
variable {ch o p} {W : World} (x : End W ch o p)
/-- The true vector `D = s₁ + 4 + r`. -/
def D : Vec 5 Fq := modq W.s.1 + 4 + x.g.keys.2.2.1
/-- The set can sign: the dealer holds the key, or all values of `D` are at least 8. -/
def Fit : Prop := o.holds ∨ ∀ j, 8 ≤ (x.D j).val
/-- The release key, read from the shares of `R`. -/
def κ : K := x.v.outside.2 + (x.e.share 2).2 + (x.e.share 3).2 - onVec x.g.keys.1 x.e.d.xi - onDig x.g.keys.2.1 x.e.dg
/-- The true view at the coordinator's `c`. -/
def view : DealtWrap.View := x.e.d.view .V W.s x.v.c
def Passes : Prop := DealtWrap.Passes .V W.a₀.2 (image W.a₀.2 W.s) x.v.c x.view
def Accepted : Prop := accepts (LowerBounds.Exact.fixedHash W.H) 55 (.of W.a₀ (image W.a₀.2 W.s)) o.msg x.v.sig = pure True
/-- Member 3 locked at the challenge `c` and the request hash `rq`. -/
def Third (c : Fin 256 → ℤ) (rq : Dig) : Prop := ∃ r psi, x.σ.log.records slot 3 = some ⟨r, rq, .locked c psi⟩
end End
/-- Each run ends with a set and an entry. -/
def Ends : Prop := ∀ (W : World) ch o p, (∃ y, y ∈ W.ends ch (run W.H W.a₀ (image W.a₀.2 W.s) (W.points 1) o p)) ∧
  ∀ y ∈ W.ends ch (run W.H W.a₀ (image W.a₀.2 W.s) (W.points 1) o p), ∃ x : End W ch o p, (x.v, x.σ) = y

/-! ## An honest run -/
/-- **The messages add up.** After a load the vector is `D`. If the set can sign, the checks add up to `κ_S`, the message counts as signed, `c` is
the challenge of the dealer's `w₁`, the responses add up to `ψ`, and both members lock exactly if the true view passes. Then the locks add
up to `κ`, the mask opens, and the signature is accepted and counts as given. If the set cannot sign, no member takes step 1. -/
def Honest : Prop := ∀ W o (x : End W .none o {}), W.Ranged → let t := image W.a₀.2 W.s
  (x.v.vector = if o.holds then none else some x.D) ∧ (¬ x.Fit → ∀ i, x.σ.log.records slot i = none) ∧
  (x.Fit → (¬ o.holds → x.v.check = x.g.keys.2.2.2.1) ∧ x.σ.Signed o.msg ∧ x.v.c = cOf W.H (muOf W.H W.a₀ t o.msg) x.e.d.w1 ∧
    x.v.psi = x.view.2.1 ∧ (x.v.locked ↔ x.Passes) ∧
    (x.Passes → x.v.key = x.κ ∧ x.v.mask = x.e.m ∧ x.Accepted ∧ x.σ.Given W.H W.a₀ W.s o.msg x.v.sig))
/-- Under the bit and after a load, for each hash, matrix, short key and sharing, some `G` and some end give a pass. One point, no rate. -/
def MaySign : Prop := ∀ (W : World) o, ∃ G, World.Ranged { W with G := G } ∧ ∃ x : End { W with G := G } .none o {}, x.Fit ∧ x.Passes
/-- A uniform `r` gives a vector with all values from 8 on with chance at least 0.998. -/
def Loads : Prop := ∀ a : Vec 5 Fq, 998 / 1000 ≤ (unif (Vec 5 Fq)).toOuterMeasure {r | ∀ j, 8 ≤ ((a + r) j).val}
/-- **The rate.** With `G` as a random oracle, both members lock at least 0.998 times as often as Sign passes in the game with a stored value,
whose rate `DealtWrap.Witness.Often` bounds. -/
def Rate : Prop := ∀ (W : World) o, let t := image W.a₀.2 W.s
  998 / 1000 * Env.closed.Pr ((·.2 ≠ none) <$> sign (LowerBounds.Exact.fixedHash W.H) W.a₀.2 W.s .V (muOf W.H W.a₀ t o.msg)) ≤
    (Env.random Oracle.law).Pr ((·.1.locked = true) <$> (run W.H W.a₀ t (W.points 1) o {}).serve (answer W.H W.a₀ W.s W.points)
      ⟨fun _ => none, fun _ => none, .empty⟩)
/-- **The output.** With `G` as a random oracle, the assembled signature is accepted and counts as given at least 0.998 times as often as Sign
passes. -/
def Output : Prop := ∀ (W : World) o, let t := image W.a₀.2 W.s
  998 / 1000 * Env.closed.Pr ((·.2 ≠ none) <$> sign (LowerBounds.Exact.fixedHash W.H) W.a₀.2 W.s .V (muOf W.H W.a₀ t o.msg)) ≤
    (Env.random Oracle.law).Pr ((fun y => accepts (LowerBounds.Exact.fixedHash W.H) 55 (.of W.a₀ t) o.msg y.1.sig = pure True ∧
      y.2.Given W.H W.a₀ W.s o.msg y.1.sig) <$> (run W.H W.a₀ t (W.points 1) o {}).serve (answer W.H W.a₀ W.s W.points)
      ⟨fun _ => none, fun _ => none, .empty⟩)
/-- The honest coordinator as an adversary. It hands in the assembled signature if both members locked, and else one with no hash. -/
def replay : Adversary five := fun i => (fun v => (o.msg, if v.locked then v.sig else ⟨[], 0, fun _ => false⟩)) <$>
  run H i.1.1 i.1.2 ((i.2 1).getD 0) o {}
/-- It makes at most 4 calls of `G` and 14 others, so it meets the premise of the theorems. -/
def Meets : Prop := ∀ H o, Within (replay H o) 4 14
/-- In each setting a forger with no bound on its work and no call wins both games for sure, which tests the condition for a win alone.
The honest coordinator never wins either game with the signature that it assembled. -/
def Wins : Prop := (∀ (S : Setting) H expandA, ∃ B : Adversary S, Within B 0 0 ∧ ∀ strong, chance H expandA strong B = 1) ∧
  ∀ H expandA o strong, chance H expandA strong (replay H o) = 0

/-! ## Controls -/
/-- **What the locks add up to.** In each variant and for each plan, if both members lock, the sum misses `κ` by the terms in
`Δ` and `Δ'`, and by member 3's terms where its challenge or its request hash differs. Here `a` is the key to which the shares add up. -/
def Sums : Prop := ∀ W ch o p (x : End W ch o p), x.v.locked → x.e.m = W.G (.stream slot x.κ) ∧ ∃ c rq, x.Third c rq ∧
  let a := keyShare x.v.vector (x.g.keys, setValues o.holds W.a₀.2 W.s x.g.keys) + x.v.vector.elim 0 lowered
  x.v.key = x.κ + onVec x.g.keys.1 (x.e.d.xi + scale x.v.c a - p.report x.v.psi) + (onDig x.g.keys.2.1 x.e.dg - onDig x.g.keys.2.1 x.v.dg) +
    (∑ k, (c k - x.v.c k) • macShare x.v.vector (x.g.share 3) k + (onDig (x.g.share 3).2.1 rq - onDig (x.g.share 3).2.1 x.v.rq))
/-- The form in `Δ` at a vector that is not zero, and the form at two different digests, each vanish on uniform keys with chance at most
`M^-11`, and the check of a false vector gives `κ_S` with chance at most `q^-9`. The term in `U` and sums of forms are not covered. -/
def Forms : Prop :=
  (∀ a : Vec 5 (ZMod M), a ≠ 0 → (unif (Vec 5 K)).toOuterMeasure {Δ | onVec Δ a = 0} ≤ ((M : ℝ≥0∞) ^ 11)⁻¹) ∧
  (∀ d d' : Dig, d ≠ d' → (unif (Fin 27 → K)).toOuterMeasure {m | onDig m d - onDig m d' = 0} ≤ ((M : ℝ≥0∞) ^ 11)⁻¹) ∧
  ∀ A s Δ Δ' r κ D, size s.1 ≤ 4 → size s.2 ≤ 4 → ¬ Second A s → D ≠ modq s.1 + 4 + r → (unif (Place → Nine)).toOuterMeasure
    {g | check A (image A s) D ((Δ, Δ', r, κ, g), setValues false A s (Δ, Δ', r, κ, g)) = κ} ≤ ((q : ℝ≥0∞) ^ 9)⁻¹
/-- **Without `Δ`, the mask opens on any reported value that passes the test.** At some point the true view fails, for each short
key. The point shows only that such an end exists, and `Twins` that the first clause needs the change. -/
def NeedsMac : Prop := (∀ W o f (x : End W .mac o { report := f }), o.forSet.1.1 = 0 → x.v.locked → x.v.mask = x.e.m) ∧
  ∀ (W : World) o, ∃ G f, World.Ranged { W with G := G } ∧ ∃ x : End { W with G := G } .mac o { report := f }, x.v.locked ∧ ¬ x.Passes
/-- **Without `Δ'`, the mask opens on texts that the coordinator sealed itself,** if they pass the test. At some point the digest is false,
which shows only that such an end exists. -/
def NeedsDigest : Prop := (∀ W o w (x : End W .digest o { own := some w }), o.forSet.1.2.1 = 0 → x.v.locked → x.v.mask = x.e.m) ∧
  ∀ (W : World) o, ∃ G w, World.Ranged { W with G := G } ∧ ∃ x : End { W with G := G } .digest o { own := some w }, x.v.locked ∧ x.v.dg ≠ x.e.dg
/-- **Without `O`, two differing requests open the mask,** if the hash gives both messages one `μ`. The signature is accepted although neither
message is signed. At some point both members lock, which shows only that such an end exists. -/
def NeedsRequest : Prop := ∀ (W : World) o msg', msg' ≠ o.msg →
  muOf W.H W.a₀ (image W.a₀.2 W.s) msg' = muOf W.H W.a₀ (image W.a₀.2 W.s) o.msg →
  (∀ x : End W .request o { other := some msg' }, W.Ranged → x.v.locked →
    x.v.mask = x.e.m ∧ x.Accepted ∧ ¬ x.σ.Signed o.msg ∧ ¬ x.σ.Signed msg') ∧
  ∃ G, World.Ranged { W with G := G } ∧ ∃ x : End { W with G := G } .request o { other := some msg' }, x.v.locked
/-- The first clauses of these three controls fail for the protocol as it stands: at some point both members lock on a false value, on texts
of the coordinator, or on two requests under a constant hash, and the mask stays shut. -/
def Twins : Prop := ∀ W : World, let o : Side := ⟨true, 0, 0, []⟩
  (∃ G f, World.Ranged { W with G := G } ∧ ∃ x : End { W with G := G } .none o { report := f }, x.v.locked ∧ x.v.mask ≠ x.e.m) ∧
  (∃ G w, World.Ranged { W with G := G } ∧ ∃ x : End { W with G := G } .none o { own := some w }, x.v.locked ∧ x.v.mask ≠ x.e.m) ∧
  ((W.H = fun _ => 0) → ∃ G, World.Ranged { W with G := G } ∧ ∃ x : End { W with G := G } .none o { other := some [0] },
    x.v.locked ∧ x.v.mask ≠ x.e.m)
/-- **The lock does not catch a false vector:** the mask opens on a response under a key of the coordinator's shift. The protocol as it stands
locks only if the digest of the check is that of `κ_S`, and the sum of the checks is the form of `Forms`. Without the check, some point at the
zero matrix locks and opens the mask where the digests differ. -/
def NeedsCheck : Prop := (∀ W o δ (x : End W .check o { shift := δ }), x.v.locked → x.v.mask = x.e.m) ∧
  (∀ W o δ (x : End W .none o { shift := δ }), ¬ o.holds → x.v.locked → W.G (.tag 0 x.v.check) = W.G (.tag 0 x.g.keys.2.2.2.1) ∧
    x.v.check = check W.a₀.2 (image W.a₀.2 W.s) (x.D + δ) (x.g.keys, setValues false W.a₀.2 W.s x.g.keys)) ∧
  ∀ W : World, W.a₀.2 = 0 → ∃ G δ, World.Ranged { W with G := G } ∧ ∃ x : End { W with G := G } .check ⟨false, 0, 0, []⟩ { shift := δ },
    x.v.locked ∧ x.v.mask = x.e.m ∧ G (.tag 0 x.v.check) ≠ G (.tag 0 x.g.keys.2.2.2.1)
/-- **Without the public test in step 3, the mask of each attempt opens,** passing or not. At some point the true view fails, for
each short key. -/
def NeedsTest : Prop := (∀ W o (x : End W .test o {}), x.Fit → x.v.locked ∧ x.v.mask = x.e.m) ∧
  ∀ (W : World) o, ∃ G, World.Ranged { W with G := G } ∧ ∃ x : End { W with G := G } .test o {}, x.Fit ∧ ¬ x.Passes
/-- **Without the test `D' ≥ 8`, the true vector can pass its check while the shares add up to another key,** if some coefficient of `s₁` is
not -4. With the test they add up to `s₁`. This is algebra, with no run. -/
def NeedsRange : Prop := ∀ (A : Mat) (s : Pair), size s.1 ≤ 4 → size s.2 ≤ 4 →
  let sum (f : SetFree) := let D := modq s.1 + 4 + f.2.2.1; keyShare (some D) (f, setValues false A s f) + lowered D
  (∀ f, check A (image A s) (modq s.1 + 4 + f.2.2.1) (f, setValues false A s f) = f.2.2.2.1) ∧
  (∀ f, (∀ j, 8 ≤ ((modq s.1 + 4 + f.2.2.1) j).val) → sum f = fun i => ((s.1 i : ℤ) : ZMod M)) ∧
  ((∃ i, s.1 i ≠ -4) → ∃ f, sum f ≠ fun i => ((s.1 i : ℤ) : ZMod M))
/-- The game takes the test `D' < q` from its types, and a party must make it: `D + q` is the same vector modulo `q`, so it passes the check, and it
moves `D - 4` by -3559 modulo `M`. The lock does not catch such a shift (`NeedsCheck`). This is arithmetic, with no run. -/
def NeedsBelow : Prop := ∀ n : ℕ, ((n + q : ℕ) : Fq) = n ∧ ((n + q : ℕ) : ZMod M) = n - 3559
/-- **Without the mark, one nonce answers a second opening,** and the two sums differ by `(c - c') s₁`. No point with two different challenges
is claimed. With the mark the second opening gets no answer. -/
def NeedsMark : Prop := ∀ (W : World) o msg', o.holds → let B := twice W.H W.a₀ (image W.a₀.2 W.s) (W.points 1) o msg'
  (∀ y ∈ W.ends .mark B, ∃ a b, y.1.1.2 = some a ∧ y.1.2.2 = some b ∧ a - b = fun i => ((scale (y.1.1.1 - y.1.2.1) W.s.1 i : ℤ) : ZMod M)) ∧
  ∀ y ∈ W.ends .none B, y.1.1.2 ≠ none ∧ y.1.2.2 = none
/-- **`T` points give the key,** and the points of fewer than `T` parties have one distribution under all keys. -/
def NeedsThreshold : Prop :=
  (∀ (S : Setting) s, Injective S.number → (∀ i, S.number i ≠ 0) → 0 < S.T → #S.corrupt = S.T → ∀ points ∈ (sharing S s).support,
    ∑ i ∈ S.corrupt, weight S.corrupt i • (leaked points i).getD 0 = modq s.1) ∧
  ∀ (S : Setting) s s', S.Valid → (sharing S s).map leaked = (sharing S s').map leaked
/-- `Reduces` is false if `T` parties may be corrupt. The proof has `T = 1` and a forger that searches and reads its point as a switch. -/
def ThresholdWorks : Prop := ¬ ∀ (S : Setting) H expandA strong (B : Adversary S) n m,
  Injective S.number ∧ (∀ i, S.number i ≠ 0) ∧ #S.corrupt ≤ S.T → Within B n m →
  chance H expandA strong B ≤ (Common.World.plain H expandA).Pr (game _ strong (reduce H expandA B)) + machinery S expandA (reads n m)
/-- At the zero matrix each short key has a second one, so the term `δ_key` is 1 and its size is a property of ExpandA. -/
def ZeroMatrix : Prop := second (fun _ => 0) = 1
end DealtWrap.Protocol.Witness

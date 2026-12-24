import GyreHelped.Statement.Layer
/-! # The hosts that the proof of the reduction compares

The proof compares the honest holders of the signing layer with the reduction's simulator above the online game through a
host in the middle. Its state is the simulator's state, the online game's state with the draws of each attempt kept
(`GState`), and a list of the nonces whose round 3 has closed (`Closed`). On a hand-off and on rounds 1 and 2 it runs the
simulator above the online parties. At round 3 and on calls of `G` it takes one of two modes.

* With the honest holders' keys `K` (`mode = some K`) it answers as the honest holders do: when the coordinator's replies
  were false, the sum of each honest lock is uniform and the seed behind it is that sum less what the keys add, and `m̄` is
  masked by `G` at the seeds; a call of `G` at such a seed answers the mask.
* With no keys (`mode = none`) a shut lock's sums and masks are fresh uniform values, as in the simulator, and a call of `G`
  is a plain call of the random oracle.

Round 3 and calls of `G` draw first and then compute, so that the two modes differ only in what they compute. The two modes
agree until some call of `G` has reached the seed of an honest holder behind a shut lock (`Bad`). -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open LowerBounds.Exact (fixedHash)
open Gyre.Online (View Shown signature)
open scoped BigOperators

/-- `μ = H(H(pk) ‖ M')` under a fixed function `H`. -/
def muOf (H : Bytes → Out) (pk : PK) (msg : Bytes) : Bytes := take 64 (H (take 64 (H pk.encode) ++ msg))

theorem digest_fixed {Q : Type} {R : Q → Type} (H : Bytes → Out) (pk : PK) (msg : Bytes) :
    digest (fun x => (pure (H x) : Prog Q R Out)) pk msg = pure (muOf H pk msg) := rfl

/-! ## The online parties with each attempt's draws kept -/

/-- The draws of an attempt: the wide nonce `ξ`, the dither `u`, and the masks `(m, -m')`. -/
abbrev Hidden := Vec 5 Fq × Vec 6 (ZMod 16) × Pair

/-- One attempt of the online game, with its draws beside what it shows and signs. -/
def attemptG {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) :
    Prog Q R ((Shown × Option Sig) × Hidden) := do
  let e ← sample maskKey
  let xi ← sample (unif (Vec 5 Fq)); let u ← sample (unif (Vec 6 (ZMod 16)))
  let x := scaled A xi (image A e) u
  let w1 := rounded d x u
  let (ct, c) ← challengeOf hash mu w1
  let v : View := (w1, xi + 8 • scale c (modq s.1), x - 16 • scale c (modq s.2))
  pure ((if Passes d (image A s) c v then ((v, some e.1), some (signature A (image A s) ct c v e.1)) else ((v, none), none)),
    (xi, u, e))

/-- A nonce of the online game, with the draws of its attempt once made. -/
structure GNonce where (d : Vec 6 Fq) (att : Option Online.AttemptRec) (hid : Option Hidden)
/-- The state of the online game, with the draws of each attempt. -/
structure GState where (nonces : List GNonce) (count : ℕ) (log : List Bytes)
/-- The empty state. -/
def GState.empty : GState := ⟨[], 0, []⟩
/-- The state of the online game, without the draws. -/
def GState.forget (st : GState) : Online.State := ⟨st.nonces.map fun r => ⟨r.d, r.att⟩, st.count, st.log⟩
/-- The packed mask `m̄` of nonce `n`, of its mask `m` read modulo `q`, from the kept draws (zero if it has none). -/
def GState.mask (st : GState) (n : ℕ) : Fin 640 → Fq := match st.nonces[n]? with
  | some ⟨_, _, some h⟩ => packMask (modq h.2.2.1)
  | _ => 0

section Online
variable (H : Bytes → Out) (expandA : Rho → Mat) (a : Rho × Mat) (s : Pair)
/-- The parties of the online game under the key `s`, as in `Online.game`, keeping the draws of each attempt. -/
def gParties : (x : (W H expandA).Q ⊕ Online.Ask) → GState →
    (W H expandA).Prog (Two (W H expandA).R Online.Ask.Reply x × GState)
  | .inl y, st => (·, st) <$> call (R := (W H expandA).R) y
  | .inr (.nonce d), st => pure ((), { st with nonces := st.nonces ++ [⟨d, none, none⟩] })
  | .inr (.attempt n msg), st =>
    match st.nonces[n]? with
    | some ⟨d, none, _⟩ => do
      let mu ← digest (fun x => (pure (H x) : (W H expandA).Prog Out)) (PK.of a (image a.2 s)) msg
      let ((x, σ), h) ← attemptG (fixedHash H) a.2 s d mu
      pure (some x.1.1, ⟨st.nonces.set n ⟨d, some ⟨st.count, msg, mu, x, σ, none⟩, some h⟩, st.count + 1, msg :: st.log⟩)
    | _ => pure (none, st)
  | .inr (.reveal n w1), st =>
    match st.nonces[n]? with
    | some ⟨d, some t, h⟩ => if t.opened.isSome then pure (none, st) else do
      let st' := { st with nonces := st.nonces.set n ⟨d, some { t with opened := some w1 }, h⟩ }
      if w1 = t.shown.1.1 then pure (some (t.shown.1.2, t.shown.2), st')
      else pure (some (Online.atChallenge s (Wrapped.chal H t.mu t.shown.1.1) (Wrapped.chal H t.mu w1) t.shown.1, none), st')
    | _ => pure (none, st)
end Online

/-! ## Closed rounds 3 -/

/-- How round 3 of a nonce closed: its digest; whether the lock was shut, which happens when the coordinator's replies were
not the true values; for each holder the seed (open lock) or the sum of its lock (shut lock); the values of `G` that mask
`m̄`; the honest signers; what the corrupt parties add to each lock; and the gap `V(c*) - V*` of a shut lock. -/
structure Closed (L : LockField) (N : ℕ) where
  (d3 : D3) (shut : Bool) (v : Fin N → L.F) (G : Fin N → Fin 640 → Fq) (honest : Finset (Fin N)) (lc : Fin N → L.F)
  (gap : Fin L.ℓ → L.F)

/-- The seed of holder `i` behind a closed lock, under the keys `K`: the drawn seed of an open lock, and for a shut lock its
sum plus what the corrupt parties add, less `⟨Kᵢ, V(c*) - V*⟩`. -/
def Closed.seed {L : LockField} {N : ℕ} (K : Fin N → Fin L.ℓ → L.F) (f : Closed L N) (i : Fin N) : L.F :=
  if f.shut then f.v i + f.lc i - dot L (K i) f.gap else f.v i

/-- The middle host's state: the simulator's state, the online state with its draws, and the closed rounds 3. -/
abbrev MidSt (L : LockField) (N : ℕ) := (Sim L N × GState) × List (Closed L N)

/-- Under the keys of `mode`, the mask at the point `(d, j, g)` if it is the seed of an honest holder behind a shut lock. -/
def hitAt {L : LockField} {N : ℕ} (mode : Option (Fin N → Fin L.ℓ → L.F)) (fins : List (Closed L N)) (d : D3) (j : Fin N)
    (g : L.F) : Option (Fin 640 → Fq) :=
  match mode with
  | none => none
  | some K => (fins.find? fun f => f.shut ∧ f.d3 = d ∧ j ∈ f.honest ∧ g = f.seed K j).map fun f => f.G j

/-! ## The middle host -/

/-- The draws of round 3: seeds (or lock sums), fresh masks, and a uniform message. -/
abbrev Draws3 (L : LockField) (N : ℕ) := (Fin N → L.F) × (Fin N → Fin 640 → Fq) × Third L N

section Mid
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (held : Fin N → KeyShare L N)
  (mode : Option (Fin N → Fin L.ℓ → L.F))

/-- What the corrupt parties add to lock `i` of a nonce under the challenge `c`. -/
def lockCorrupt (r : SimNonce L N) (c : Fin 256 → ℤ) (i : Fin N) : L.F :=
  (∑ i' ∈ r.S ∩ C, ∑ k, c k • (weight r.S i' • (held i').2 i k)) + (r.corrupt C).2.2.2.2 i

/-- The simulator above the online parties with kept draws, for the asks other than round 3 and calls of `G`. -/
def viaSim (x : (W H expandA).Q ⊕ Ask L N) (u : MidSt L N) :
    (W H expandA).Prog (Two (W H expandA).R Ask.Reply x × MidSt L N) :=
  (fun r => (r.1.1, (r.1.2, r.2), u.2)) <$>
    (simulator H expandA L T (a, image a.2 s) C K held x u.1.1).serve (gParties H expandA a s) u.1.2

/-- The masks of a shut lock in each mode: fresh values without keys, and with keys `K'` the value of `G` at each honest
holder's seed where a call has reached it. -/
def shutG (mode : Option (Fin N → Fin L.ℓ → L.F)) (tbl : D3 × Fin N × L.F → Option (Fin 640 → Fq)) (z : Draws3 L N) (d3 : D3)
    (honest : Finset (Fin N)) (lc : Fin N → L.F) (gap : Fin L.ℓ → L.F) : Fin N → Fin 640 → Fq :=
  match mode with
  | none => z.2.1
  | some K' => fun i => if i ∈ honest then (tbl (d3, i, z.1 i + lc i - dot L (K' i) gap)).getD (z.2.1 i) else z.2.1 i

/-- The masks of a shut lock, as a function of its digest, honest signers, corrupt parts of the locks and gap. -/
abbrev ShutG (L : LockField) (N : ℕ) := D3 → Finset (Fin N) → (Fin N → L.F) → (Fin L.ℓ → L.F) → Fin N → Fin 640 → Fq

/-- What the message that closes round 3 gives: the sent value, the new table of `G`, and the closed round. An open lock
draws the seeds `z.1` and masks `G` at them; a shut lock takes `z.1` as the sums of the honest locks and the masks from
`gfun`. -/
def close3 (gfun : ShutG L N) (n : ℕ) (j : Fin N) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) (u : MidSt L N) (z : Draws3 L N)
    (r : SimNonce L N) (msg : Bytes) (e : Fin 308 → Fq) (c : Fin 256 → ℤ) :
    Third L N × (D3 × Fin N × L.F → Option (Fin 640 → Fq)) × Option (Closed L N) :=
  let st := u.1.1
  let honest := r.S \ C
  let others := honest.erase j
  let d3 : D3 := (n, msg, e, psi, psi')
  let PT := r.opened.getD (0, none)
  let Vc := L.pack (packE (digits r.d (r.w1.getD 0)), PT.1.1, PT.1.2)
  let lc := lockCorrupt L C held r c
  let corruptLock (i : Fin N) : L.F := dot L (K i) (Vc - pubPart L c (image a.2 s)) - lc i
  if L.pack (e, psi, psi') = Vc then
    let G (i : Fin N) : Fin 640 → Fq := (st.table (d3, i, z.1 i)).getD (z.2.1 i)
    let table := fun (k : D3 × Fin N × L.F) =>
      if k.1 = d3 ∧ k.2.1 ∈ honest ∧ k.2.2 = z.1 k.2.1 then some (G k.2.1) else st.table k
    let total : Third L N := (packMask (modq (PT.2.getD 0)) - (r.corrupt C).2.2.2.1 + ∑ i ∈ honest, G i,
      fun i => if i ∈ r.S then (if i ∈ C then corruptLock i else z.1 i - lc i) else 0)
    (total - ∑ i ∈ others, r.sent3 i, table, some ⟨d3, false, z.1, G, honest, lc, 0⟩)
  else
    let gap := Vc - L.pack (e, psi, psi')
    let G := gfun d3 honest lc gap
    let total : Third L N := (u.1.2.mask n - (r.corrupt C).2.2.2.1 + ∑ i ∈ honest, G i,
      fun i => if i ∈ r.S then (if i ∈ C then corruptLock i else z.1 i) else 0)
    (total - ∑ i ∈ others, r.sent3 i, st.table, some ⟨d3, true, z.1, G, honest, lc, gap⟩)

/-- What a round-3 message of a signer that passes the test gives: a uniform value, or the closing message. -/
def send3 (gfun : ShutG L N) (n : ℕ) (j : Fin N) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) (u : MidSt L N) (z : Draws3 L N)
    (r : SimNonce L N) (msg : Bytes) (e : Fin 308 → Fq) (c : Fin 256 → ℤ) :
    Third L N × (D3 × Fin N × L.F → Option (Fin 640 → Fq)) × Option (Closed L N) :=
  if ∀ i ∈ (r.S \ C).erase j, r.msg1 i = some msg ∧ r.e2 i = some e ∧ r.v3 i = some (psi, psi') then
    close3 L a s C K held gfun n j psi psi' u z r msg e c
  else (z.2.2, u.1.1.table, none)

/-- Round 3 of signer `j`, once it has its message and reply `E*` and has not sent round 3. -/
def step3 (gfun : ShutG L N) (n : ℕ) (j : Fin N) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) (u : MidSt L N) (z : Draws3 L N)
    (r : SimNonce L N) (msg : Bytes) (e : Fin 308 → Fq) : Option (Third L N) × MidSt L N :=
  let c := Wrapped.chal H (muOf H (PK.of a (image a.2 s)) msg) (highOfPacked r.d e)
  let r := { r with v3 := update r.v3 j (some (psi, psi')) }
  if Passes r.d (image a.2 s) c (highOfPacked r.d e, psi, psi') then
    let res := send3 L a s C K held gfun n j psi psi' u z r msg e c
    (some res.1, (({ nonces := u.1.1.nonces.set n { r with sent3 := update r.sent3 j res.1 }, table := res.2.1 }, u.1.2),
      u.2 ++ res.2.2.toList))
  else (none, (({ u.1.1 with nonces := u.1.1.nonces.set n r }, u.1.2), u.2))

/-- What round 3 gives from its draws in the middle host, with the masks of a shut lock given by `gfun`: the simulator's
round 3, with the closed round kept. -/
def finish3With (gfun : ShutG L N) (n : ℕ) (j : Fin N) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) (u : MidSt L N)
    (z : Draws3 L N) : Option (Third L N) × MidSt L N :=
  match u.1.1.nonces[n]? with
  | some r =>
    match r.msg1 j, r.e2 j with
    | some msg, some e =>
      if r.v3 j = none then step3 H L a s C K held gfun n j psi psi' u z r msg e else (none, u)
    | _, _ => (none, u)
  | none => (none, u)

/-- What round 3 gives from its draws in the middle host, in a mode. -/
def finish3 (n : ℕ) (j : Fin N) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) (u : MidSt L N) (z : Draws3 L N) :
    Option (Third L N) × MidSt L N :=
  finish3With H L a s C K held (shutG L mode u.1.1.table z) n j psi psi' u z

/-- Round 3 in the middle host: it draws, then computes. -/
def midRound3 (n : ℕ) (j : Fin N) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) (u : MidSt L N) :
    (W H expandA).Prog (Option (Third L N) × MidSt L N) :=
  (finish3 H L a s C K held mode n j psi psi' u) <$> sample (unif (Draws3 L N))

/-- What a call of `G` gives from a fresh value `v`. Under keys, a call at the seed of an honest holder behind a shut lock
answers the mask there; any other call is a call of the random oracle, which takes `v` at a new point. -/
def finishO (d : D3) (j : Fin N) (g : L.F) (u : MidSt L N) (v : Fin 640 → Fq) : (Fin 640 → Fq) × MidSt L N :=
  match hitAt mode u.2 d j g with
  | some w => (w, (({ u.1.1 with table := update u.1.1.table (d, j, g) (some w) }, u.1.2), u.2))
  | none => match u.1.1.table (d, j, g) with
    | some w => (w, u)
    | none => (v, (({ u.1.1 with table := update u.1.1.table (d, j, g) (some v) }, u.1.2), u.2))

/-- A call of `G` in the middle host. -/
def midOracle (d : D3) (j : Fin N) (g : L.F) (u : MidSt L N) : (W H expandA).Prog ((Fin 640 → Fq) × MidSt L N) :=
  (finishO L mode d j g u) <$> sample (unif (Fin 640 → Fq))

/-- The middle host. -/
def midParties : (x : (W H expandA).Q ⊕ Ask L N) → MidSt L N →
    (W H expandA).Prog (Two (W H expandA).R Ask.Reply x × MidSt L N)
  | .inl y, u => viaSim H expandA L T a s C K held (.inl y) u
  | .inr (.handoff d S named coord), u => viaSim H expandA L T a s C K held (.inr (.handoff d S named coord)) u
  | .inr (.round1 n j msg), u => viaSim H expandA L T a s C K held (.inr (.round1 n j msg)) u
  | .inr (.round2 n j e), u => viaSim H expandA L T a s C K held (.inr (.round2 n j e)) u
  | .inr (.round3 n j psi psi'), u => midRound3 H expandA L a s C K held mode n j psi psi' u
  | .inr (.oracle d j g), u => midOracle H expandA L mode d j g u

/-- The start of the middle host. -/
def MidSt.empty : MidSt L N := ((⟨[], fun _ => none⟩, GState.empty), [])
end Mid

/-- Some call of `G` has reached, under the keys `K`, the seed of an honest holder behind a shut lock: the table of `G` holds
a value there. -/
def Bad {L : LockField} {N : ℕ} (K : Fin N → Fin L.ℓ → L.F) (u : MidSt L N) : Prop :=
  ∃ f ∈ u.2, f.shut = true ∧ ∃ i ∈ f.honest, u.1.1.table (f.d3, i, f.seed K i) ≠ none

end GyreHelped.Layer

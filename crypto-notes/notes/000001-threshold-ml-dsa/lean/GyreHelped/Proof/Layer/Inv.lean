import GyreHelped.Proof.Layer.Kappa
/-! # What the middle host's states keep true

The steps of the middle host keep its records consistent: the online game's nonces stand beside the simulator's; only honest
signers have taken a round, in order; an online attempt exists exactly once round 1 has closed, and its draws are kept; it
is opened exactly once round 2 has closed, at the high bits of that round's reply; and a closed round 3 is kept exactly once
round 3 has closed under a digest whose test passes, with the honest signers, the corrupt parts of the locks and, for a shut
lock, its gap. The log of the online game lists the messages of the attempts, the table of `G` is finite, and it holds
the masks of an open lock at its seeds. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open Gyre.Online (View Shown signature)
open scoped BigOperators

section Inv
variable (H : Bytes → Out) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair) (C : Finset (Fin N))
  (K : Fin N → Fin L.ℓ → L.F) (held : Fin N → KeyShare L N)

/-- What an attempt shows and signs, from its draws `h` and `μ` after the opened value `D`. -/
def outcome (d : Vec 6 Fq) (mu : Bytes) (h : Hidden) : Shown × Option Sig :=
  let x := scaled a.2 h.1 (image a.2 h.2.2) h.2.1
  let w1 := rounded d x h.2.1
  let ct := take 48 (H (mu ++ w1Encode w1))
  let c := sampleInBall (H ct)
  let v : View := (w1, h.1 + 8 • scale c (modq s.1), x - 16 • scale c (modq s.2))
  if Passes d (image a.2 s) c v then ((v, some h.2.2.1), some (signature a.2 (image a.2 s) ct c v h.2.2.1))
  else ((v, none), none)

/-- The opening that round 2 gives at the reply `E*`: the true `(ψ, ψ')` at the challenge of `E*`'s high bits, and the mask
if those are the attempt's own high bits and the attempt passes. -/
def openAt (d : Vec 6 Fq) (t : Online.AttemptRec) (h : Hidden) (e : Fin 308 → Fq) :
    (Vec 5 Fq × Vec 6 Fq) × Option (Vec 5 ℤ) :=
  let x := scaled a.2 h.1 (image a.2 h.2.2) h.2.1
  let c := Wrapped.chal H t.mu (highOfPacked d e)
  ((h.1 + 8 • scale c (modq s.1), x - 16 • scale c (modq s.2)), if highOfPacked d e = t.shown.1.1 then t.shown.2 else none)

/-- Round 1 of a nonce has closed on a message: every honest signer has sent under it. -/
def Closed1 (r : SimNonce L N) (msg : Bytes) : Prop := ∀ i ∈ r.S \ C, r.msg1 i = some msg
/-- Round 2 of a nonce has closed on a message and reply. -/
def Closed2 (r : SimNonce L N) (msg : Bytes) (e : Fin 308 → Fq) : Prop :=
  ∀ i ∈ r.S \ C, r.msg1 i = some msg ∧ r.e2 i = some e
/-- Round 3 of a nonce has closed on a message and replies whose test passes. -/
def Closed3 (r : SimNonce L N) (msg : Bytes) (e : Fin 308 → Fq) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) : Prop :=
  (∀ i ∈ r.S \ C, r.msg1 i = some msg ∧ r.e2 i = some e ∧ r.v3 i = some (psi, psi')) ∧ pass3 H L a s r msg e psi psi'

/-- The record of a closed round 3 of nonce `n` fits the nonce. -/
def FinFits (n : ℕ) (r : SimNonce L N) (f : Closed L N) : Prop :=
  ∃ msg e psi psi', f.d3 = (n, msg, e, psi, psi') ∧ Closed3 H L a s C r msg e psi psi' ∧ f.honest = r.S \ C ∧
    f.lc = lockCorrupt L C held r (chalAt H L a s r msg e) ∧
    let PT := r.opened.getD (0, none)
    let Vc := L.pack (packE (digits r.d (r.w1.getD 0)), PT.1.1, PT.1.2)
    (f.shut = true ↔ L.pack (e, psi, psi') ≠ Vc) ∧ (f.shut = true → f.gap = Vc - L.pack (e, psi, psi'))

/-- What one nonce keeps true: its online record `o` beside its record `r`, with the closed rounds `fins`. -/
def NonceInv (n : ℕ) (r : SimNonce L N) (o : GNonce) (fins : List (Closed L N)) : Prop :=
  o.d = r.d ∧ #r.S = T ∧ (r.S \ C).Nonempty ∧
  (∀ j, r.msg1 j ≠ none → j ∈ r.S \ C) ∧ (∀ j, r.e2 j ≠ none → r.msg1 j ≠ none) ∧ (∀ j, r.v3 j ≠ none → r.e2 j ≠ none) ∧
  (match o.att with
    | none => o.hid = none ∧ r.w1 = none ∧ r.opened = none ∧ ∀ msg, ¬ Closed1 L C r msg
    | some t => ∃ h, o.hid = some h ∧ Closed1 L C r t.msg ∧ t.mu = muOf H (PK.of a (image a.2 s)) t.msg ∧
        (t.shown, t.sig) = outcome H a s r.d t.mu h ∧ r.w1 = some t.shown.1.1 ∧
        match t.opened with
        | none => r.opened = none ∧ ∀ e, ¬ Closed2 L C r t.msg e
        | some w => ∃ e, Closed2 L C r t.msg e ∧ w = highOfPacked r.d e ∧ r.opened = some (openAt H a s r.d t h e)) ∧
  ((∃ f ∈ fins, f.d3.1 = n) ↔ ∃ msg e psi psi', Closed3 H L a s C r msg e psi psi') ∧
  ∀ f ∈ fins, f.d3.1 = n → FinFits H L a s C held n r f

/-- **What the middle host's states keep true.** -/
def MidInv (u : MidSt L N) : Prop :=
  u.1.2.nonces.length = u.1.1.nonces.length ∧
  (∀ n r, u.1.1.nonces[n]? = some r → NonceInv H L T a s C held n r ((u.1.2.nonces[n]?).getD ⟨0, none, none⟩) u.2) ∧
  (u.2.map fun f => f.d3.1).Nodup ∧ (∀ f ∈ u.2, f.d3.1 < u.1.1.nonces.length) ∧
  (∀ m, m ∈ u.1.2.log ↔ ∃ o ∈ u.1.2.nonces, ∃ t, o.att = some t ∧ t.msg = m) ∧
  {k | u.1.1.table k ≠ none}.Finite ∧
  ∀ f ∈ u.2, f.shut = false → ∀ i ∈ f.honest, u.1.1.table (f.d3, i, f.v i) = some (f.G i)

end Inv
end GyreHelped.Layer

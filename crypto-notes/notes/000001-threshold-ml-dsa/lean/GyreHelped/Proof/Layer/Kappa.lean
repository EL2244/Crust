import GyreHelped.Proof.Layer.Mid
import Common.Tools.Product
/-! # The honest holders' state behind the middle host's state

The middle host keeps what the adversary has seen: the messages sent, the openings of the online attempts, and the rounds 3
that closed. The honest holders keep more: their own shares of each nonce, the pads under each digest, their seeds and the
table of `G` at them. Given the middle host's state, `kappa` is the law of the honest holders' state. For each nonce it draws,
independently of the other nonces:

* the attempt's values `(ξ, u, e)` if the online attempt has not yet drawn them;
* the honest shares: uniform but for their sum, which is the total less the corrupt parties' named shares;
* for each signer that has sent round 3 under a digest that has not closed, its seed and the value of `G` there, which is
  the table's value if a call has reached it and fresh otherwise;
* for each digest under which some honest signers have sent, the pads of the others: uniform but for their sum, which makes
  all pads sum to zero. The sent pads are what was sent less what the signer adds to it.

The proof that the honest holders answer as the middle host does with keys is a step of `lawWith_kernel` for this law. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open Common.Subgaussian (pi)
open scoped BigOperators

section Kappa
variable (H : Bytes → Out) (L : LockField) {N : ℕ} (a : Rho × Mat) (s : Pair) (C : Finset (Fin N))
  (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N)

/-- The law of an attempt's values, in the order in which the hand-off draws them. -/
def hidPrior : PMF Hidden := do
  let xi ← unif (Vec 5 Fq); let u ← unif (Vec 6 (ZMod 16)); let e ← maskKey; pure (xi, u, e)

/-- The total of a nonce's shares from its values: `ξ`, `x`, the packed digits, the packed mask `m̄` and the tags. -/
def totalOf (d : Vec 6 Fq) (h : Hidden) : Share L N :=
  let x := scaled a.2 h.1 (image a.2 h.2.2) h.2.1
  let E := packE (digits d (rounded d x h.2.1))
  (h.1, x, E, packMask (modq h.2.2.1), fun i => dot L (K i) (L.pack (E, h.1, x)))

/-- The challenge of rounds 2 and 3 under a message and a reply `E*`. -/
def chalAt (r : SimNonce L N) (msg : Bytes) (e : Fin 308 → Fq) : Fin 256 → ℤ :=
  Wrapped.chal H (muOf H (PK.of a (image a.2 s)) msg) (highOfPacked r.d e)

/-- The honest signers that have sent round 1 under a message. -/
def grp1 (r : SimNonce L N) (msg : Bytes) : Finset (Fin N) := (r.S \ C).filter fun i => r.msg1 i = some msg
/-- The honest signers that have sent round 2 under a message and reply. -/
def grp2 (r : SimNonce L N) (msg : Bytes) (e : Fin 308 → Fq) : Finset (Fin N) :=
  (r.S \ C).filter fun i => r.msg1 i = some msg ∧ r.e2 i = some e
/-- The honest signers that have taken round 3 under a message and replies. -/
def grp3 (r : SimNonce L N) (msg : Bytes) (e : Fin 308 → Fq) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) : Finset (Fin N) :=
  (r.S \ C).filter fun i => r.msg1 i = some msg ∧ r.e2 i = some e ∧ r.v3 i = some (psi, psi')
/-- The public test of round 3 under a message and replies. -/
def pass3 (r : SimNonce L N) (msg : Bytes) (e : Fin 308 → Fq) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) : Prop :=
  Passes r.d (image a.2 s) (chalAt H L a s r msg e) (highOfPacked r.d e, psi, psi')

/-- The seed of honest signer `j` of nonce `n` and the value of `G` there, once it has sent round 3: from the closed round, or
from the draws `gs` and `fr` while its digest is open. -/
def seedAt (n : ℕ) (r : SimNonce L N) (fin : Option (Closed L N)) (T : D3 × Fin N × L.F → Option (Fin 640 → Fq))
    (gs : Fin N → L.F) (fr : Fin N → Fin 640 → Fq) (j : Fin N) : Option (L.F × (Fin 640 → Fq)) :=
  match r.msg1 j, r.e2 j, r.v3 j with
  | some msg, some e, some v =>
    if j ∈ r.S \ C ∧ pass3 H L a s r msg e v.1 v.2 then
      match fin with
      | some f => if f.d3 = (n, msg, e, v.1, v.2) then some (f.seed K j, f.G j)
          else some (gs j, (T ((n, msg, e, v.1, v.2), j, gs j)).getD (fr j))
      | none => some (gs j, (T ((n, msg, e, v.1, v.2), j, gs j)).getD (fr j))
    else none
  | _, _, _ => none

/-- What signer `j` adds to its pad in round 1. -/
def known1 (share : Fin N → Share L N) (j : Fin N) : Fin 308 → Fq := (share j).2.2.1
/-- What signer `j` adds to its pad in round 2, under the challenge `c`. -/
def known2 (r : SimNonce L N) (share : Fin N → Share L N) (c : Fin 256 → ℤ) (j : Fin N) : Vec 5 Fq × Vec 6 Fq :=
  ((share j).1 + 8 • scale c (weight r.S j • (key j).1), (share j).2.1 + 16 • a.2.app (scale c (weight r.S j • (key j).1)))
/-- What signer `j` adds to its pad in round 3, with its seed and mask `z`. -/
def known3 (r : SimNonce L N) (share : Fin N → Share L N) (c : Fin 256 → ℤ) (e : Fin 308 → Fq) (psi : Vec 5 Fq)
    (psi' : Vec 6 Fq) (z : L.F × (Fin 640 → Fq)) (j : Fin N) : Third L N :=
  ((share j).2.2.2.1 + z.2, lockOf L r.S j (share j) (key j) (K j) z.1 c (image a.2 s) (L.pack (e, psi, psi')))

/-- The pads that the honest signers have sent in round 1 under a message. -/
def rev1 (r : SimNonce L N) (share : Fin N → Share L N) (msg : Bytes) : Fin N → Fin 308 → Fq := fun j =>
  if j ∈ grp1 L C r msg then r.sent1 j - known1 L share j else 0
/-- The pads that the honest signers have sent in round 2 under a message and reply. -/
def rev2 (r : SimNonce L N) (share : Fin N → Share L N) (msg : Bytes) (e : Fin 308 → Fq) :
    Fin N → Vec 5 Fq × Vec 6 Fq := fun j =>
  if j ∈ grp2 L C r msg e then r.sent2 j - known2 L a key r share (chalAt H L a s r msg e) j else 0
/-- The pads that the honest signers have sent in round 3 under a message and replies. -/
def rev3 (r : SimNonce L N) (share : Fin N → Share L N) (seeds : Fin N → Option (L.F × (Fin 640 → Fq))) (msg : Bytes)
    (e : Fin 308 → Fq) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) : Fin N → Third L N := fun j =>
  if j ∈ grp3 L C r msg e psi psi' then
    match seeds j with
    | some z => r.sent3 j - known3 L a s K key r share (chalAt H L a s r msg e) e psi psi' z j
    | none => 0
  else 0

/-- The law of the pads not yet sent in round 1, kept at the least signer of each message's group. -/
def comp1Law (r : SimNonce L N) (share : Fin N → Share L N) (j : Fin N) : PMF (Fin N → Fin 308 → Fq) :=
  match r.msg1 j with
  | some msg => if j ∈ r.S \ C ∧ (grp1 L C r msg).min = (j : WithTop (Fin N)) then
      fill ((r.S \ C) \ grp1 L C r msg) (-(∑ i ∈ grp1 L C r msg, rev1 L C r share msg i)) else PMF.pure 0
  | none => PMF.pure 0
/-- The law of the pads not yet sent in round 2, kept at the least signer of each group. -/
def comp2Law (r : SimNonce L N) (share : Fin N → Share L N) (j : Fin N) : PMF (Fin N → Vec 5 Fq × Vec 6 Fq) :=
  match r.msg1 j, r.e2 j with
  | some msg, some e => if j ∈ r.S \ C ∧ (grp2 L C r msg e).min = (j : WithTop (Fin N)) then
      fill ((r.S \ C) \ grp2 L C r msg e) (-(∑ i ∈ grp2 L C r msg e, rev2 H L a s C key r share msg e i)) else PMF.pure 0
  | _, _ => PMF.pure 0
/-- The law of the pads not yet sent in round 3, kept at the least signer of each group whose test passes. -/
def comp3Law (r : SimNonce L N) (share : Fin N → Share L N) (seeds : Fin N → Option (L.F × (Fin 640 → Fq))) (j : Fin N) :
    PMF (Fin N → Third L N) :=
  match r.msg1 j, r.e2 j, r.v3 j with
  | some msg, some e, some v =>
    if j ∈ r.S \ C ∧ pass3 H L a s r msg e v.1 v.2 ∧ (grp3 L C r msg e v.1 v.2).min = (j : WithTop (Fin N)) then
      fill ((r.S \ C) \ grp3 L C r msg e v.1 v.2) (-(∑ i ∈ grp3 L C r msg e v.1 v.2,
        rev3 H L a s C K key r share seeds msg e v.1 v.2 i)) else PMF.pure 0
  | _, _, _ => PMF.pure 0

/-- The pads of round 1 under a message: sent ones, and the rest from the group's least signer's draw. -/
def pads1Of (r : SimNonce L N) (share : Fin N → Share L N) (c1 : Fin N → Fin N → Fin 308 → Fq) (msg : Bytes) :
    Option (Fin N → Fin 308 → Fq) :=
  if h : (grp1 L C r msg).Nonempty then some (rev1 L C r share msg + c1 ((grp1 L C r msg).min' h)) else none
/-- The pads of round 2 under a message and reply. -/
def pads2Of (r : SimNonce L N) (share : Fin N → Share L N) (c2 : Fin N → Fin N → Vec 5 Fq × Vec 6 Fq)
    (k : Bytes × (Fin 308 → Fq)) : Option (Fin N → Vec 5 Fq × Vec 6 Fq) :=
  if h : (grp2 L C r k.1 k.2).Nonempty then
    some (rev2 H L a s C key r share k.1 k.2 + c2 ((grp2 L C r k.1 k.2).min' h)) else none
/-- The pads of round 3 under a message and replies whose test passes. -/
def pads3Of (r : SimNonce L N) (share : Fin N → Share L N) (seeds : Fin N → Option (L.F × (Fin 640 → Fq)))
    (c3 : Fin N → Fin N → Third L N) (k : Bytes × (Fin 308 → Fq) × Vec 5 Fq × Vec 6 Fq) : Option (Fin N → Third L N) :=
  if h : (grp3 L C r k.1 k.2.1 k.2.2.1 k.2.2.2).Nonempty ∧ pass3 H L a s r k.1 k.2.1 k.2.2.1 k.2.2.2 then
    some (rev3 H L a s C K key r share seeds k.1 k.2.1 k.2.2.1 k.2.2.2 + c3 ((grp3 L C r k.1 k.2.1 k.2.2.1 k.2.2.2).min' h.1))
  else none

/-- The honest holders' own part of one nonce: their shares, the pads under the nonce's digests, and each seed with its
mask. -/
structure NData (L : LockField) (N : ℕ) where
  (share : Fin N → Share L N) (p1 : Bytes → Option (Fin N → Fin 308 → Fq))
  (p2 : Bytes × (Fin 308 → Fq) → Option (Fin N → Vec 5 Fq × Vec 6 Fq))
  (p3 : Bytes × (Fin 308 → Fq) × Vec 5 Fq × Vec 6 Fq → Option (Fin N → Third L N))
  (seed : Fin N → Option (L.F × (Fin 640 → Fq)))

/-- The law of the honest holders' part of nonce `n`, given the middle host's record `r` of it, the online record `o`, its
closed round 3 if any, and the table of `G`. -/
def nDraw (n : ℕ) (r : SimNonce L N) (o : GNonce) (fin : Option (Closed L N)) (T : D3 × Fin N × L.F → Option (Fin 640 → Fq)) :
    PMF (NData L N) := do
  let h ← match o.hid with
    | some h => PMF.pure h
    | none => hidPrior
  let share ← fill (r.S \ C) (totalOf L a K r.d h - r.corrupt C)
  let gs ← unif (Fin N → L.F)
  let fr ← unif (Fin N → Fin 640 → Fq)
  let seeds := seedAt H L a s C K n r fin T gs fr
  let c1 ← pi (comp1Law L C r share)
  let c2 ← pi (comp2Law H L a s C key r share)
  let c3 ← pi (comp3Law H L a s C K key r share seeds)
  pure ⟨share, pads1Of L C r share c1, pads2Of H L a s C key r share c2, pads3Of H L a s C K key r share seeds c3, seeds⟩

/-- The value of `G` that honest signer `k.2.1` of nonce `n` drew at its seed, if `k` is that seed. -/
def seedEntry (n : ℕ) (r : SimNonce L N) (nd : NData L N) (k : D3 × Fin N × L.F) : Option (Fin 640 → Fq) :=
  match nd.seed k.2.1, r.msg1 k.2.1, r.e2 k.2.1, r.v3 k.2.1 with
  | some z, some msg, some e, some v => if k.1 = (n, msg, e, v.1, v.2) ∧ k.2.2 = z.1 then some z.2 else none
  | _, _, _, _ => none

/-- The honest holders' state from the middle host's state and each nonce's part. -/
def assemble (u : MidSt L N) (ds : List (NData L N)) : State L N where
  nonces := List.zipWith (fun r nd => ⟨r.d, r.S, nd.share, r.msg1, r.e2, r.v3⟩) u.1.1.nonces ds
  pads1 k := (ds[k.1]?).bind fun nd => nd.p1 k.2
  pads2 k := (ds[k.1]?).bind fun nd => nd.p2 k.2
  pads3 k := (ds[k.1]?).bind fun nd => nd.p3 k.2
  table k := (match u.1.1.nonces[k.1.1]?, ds[k.1.1]? with
    | some r, some nd => seedEntry L k.1.1 r nd k
    | _, _ => none).or (u.1.1.table k)

/-- The closed round 3 of nonce `n`, if any. -/
def finOf (u : MidSt L N) (n : ℕ) : Option (Closed L N) := u.2.find? fun f => f.d3.1 = n

/-- **The honest holders' state behind the middle host's state.** -/
def kappa (u : MidSt L N) : PMF (State L N) :=
  (u.1.1.nonces.zipIdx.mapM fun p => nDraw H L a s C K key p.2 p.1 ((u.1.2.nonces[p.2]?).getD ⟨0, none, none⟩)
    (finOf L u p.2) u.1.1.table).map (assemble L u)

end Kappa
end GyreHelped.Layer

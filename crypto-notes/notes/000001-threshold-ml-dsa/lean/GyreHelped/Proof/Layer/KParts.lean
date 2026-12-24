import GyreHelped.Proof.Layer.KLocal
/-! # The parts of `kappa` round by round

The groups, sent pads and drawn pads of rounds 1 and 2 are those of `Groups`, and the parts of a later round do not change
when a signer that has not reached that round takes an earlier one. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open scoped BigOperators

section Parts
variable (H : Bytes → Out) (L : LockField) {N : ℕ} (a : Rho × Mat) (s : Pair) (C : Finset (Fin N))
  (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N)

/-! ## Rounds 1 and 2 as groups -/

theorem grp1_eq (r : SimNonce L N) (msg : Bytes) : grp1 L C r msg = gGrp (r.S \ C) r.msg1 msg := by
  ext i; simp only [grp1, gGrp, mem_filter]
theorem rev1_eq (r : SimNonce L N) (share : Fin N → Share L N) :
    rev1 L C r share = gRev (r.S \ C) r.msg1 r.sent1 fun _ => known1 L share := by
  funext msg i; simp only [rev1, gRev, grp1_eq]
theorem comp1Law_eq (r : SimNonce L N) (share : Fin N → Share L N) :
    comp1Law L C r share = gComp (r.S \ C) r.msg1 r.sent1 fun _ => known1 L share := by
  funext i; unfold comp1Law gComp
  cases r.msg1 i <;> simp only [grp1_eq, rev1_eq]
theorem pads1Of_eq (r : SimNonce L N) (share : Fin N → Share L N) :
    pads1Of L C r share = gPads (r.S \ C) r.msg1 r.sent1 fun _ => known1 L share := by
  funext c msg; simp only [pads1Of, gPads, grp1_eq, rev1_eq]

/-- The digest of a signer's round 2, past the nonce: its message and the reply. -/
def dg2 (r : SimNonce L N) (i : Fin N) : Option (Bytes × (Fin 308 → Fq)) :=
  match r.msg1 i, r.e2 i with
  | some msg, some e => some (msg, e)
  | _, _ => none
theorem dg2_eq_some (r : SimNonce L N) (i : Fin N) (k : Bytes × (Fin 308 → Fq)) :
    dg2 L r i = some k ↔ r.msg1 i = some k.1 ∧ r.e2 i = some k.2 := by
  unfold dg2
  cases r.msg1 i <;> cases r.e2 i <;> simp [Prod.ext_iff]
/-- What a signer adds to its pad in round 2, by digest. -/
def known2At (r : SimNonce L N) (share : Fin N → Share L N) (k : Bytes × (Fin 308 → Fq)) : Fin N → Vec 5 Fq × Vec 6 Fq :=
  known2 L a key r share (chalAt H L a s r k.1 k.2)
theorem grp2_eq (r : SimNonce L N) (msg : Bytes) (e : Fin 308 → Fq) :
    grp2 L C r msg e = gGrp (r.S \ C) (dg2 L r) (msg, e) := by
  ext i; simp only [grp2, gGrp, mem_filter, dg2_eq_some]
theorem rev2_eq (r : SimNonce L N) (share : Fin N → Share L N) (msg : Bytes) (e : Fin 308 → Fq) :
    rev2 H L a s C key r share msg e = gRev (r.S \ C) (dg2 L r) r.sent2 (known2At H L a s key r share) (msg, e) := by
  funext i; simp only [rev2, gRev, grp2_eq, known2At]
theorem comp2Law_eq (r : SimNonce L N) (share : Fin N → Share L N) :
    comp2Law H L a s C key r share = gComp (r.S \ C) (dg2 L r) r.sent2 (known2At H L a s key r share) := by
  funext i; unfold comp2Law gComp dg2
  cases r.msg1 i <;> cases r.e2 i <;> simp only [grp2_eq, rev2_eq]
  rfl
theorem pads2Of_eq (r : SimNonce L N) (share : Fin N → Share L N) :
    pads2Of H L a s C key r share = gPads (r.S \ C) (dg2 L r) r.sent2 (known2At H L a s key r share) := by
  funext c k; simp only [pads2Of, gPads, grp2_eq, rev2_eq]

/-! ## Round 3 when an earlier round is taken -/

section Three
variable {r r' : SimNonce L N} (hd : r'.d = r.d) (hS : r'.S = r.S) (hv : r'.v3 = r.v3) (hs : r'.sent3 = r.sent3)
  (hm : ∀ i, r.v3 i ≠ none → r'.msg1 i = r.msg1 i ∧ r'.e2 i = r.e2 i)
include hd in
theorem chalAt_congr : chalAt H L a s r' = chalAt H L a s r := by
  funext msg e; simp only [chalAt, hd]
include hd in
theorem pass3_congr : pass3 H L a s r' = pass3 H L a s r := by
  funext msg e psi psi'; simp only [pass3, hd, chalAt_congr H L a s hd]
include hS hv hm in
theorem grp3_congr : grp3 L C r' = grp3 L C r := by
  funext msg e psi psi'; ext i
  simp only [grp3, mem_filter, hS, hv]
  by_cases h : r.v3 i = none
  · simp [h]
  · rw [(hm i h).1, (hm i h).2]
include hd hS hv hm in
theorem seedAt_congr' (n : ℕ) (fin : Option (Closed L N)) (tbl : D3 × Fin N × L.F → Option (Fin 640 → Fq)) (gs : Fin N → L.F)
    (fr : Fin N → Fin 640 → Fq) : seedAt H L a s C K n r' fin tbl gs fr = seedAt H L a s C K n r fin tbl gs fr := by
  funext i
  unfold seedAt
  rw [hv, hS, pass3_congr H L a s hd]
  by_cases h : r.v3 i = none
  · rw [h]; cases r.msg1 i <;> cases r.e2 i <;> cases r'.msg1 i <;> cases r'.e2 i <;> rfl
  · rw [(hm i h).1, (hm i h).2]
include hd hS hv hs hm in
theorem rev3_congr : rev3 H L a s C K key r' = rev3 H L a s C K key r := by
  funext share seeds msg e psi psi' i
  simp only [rev3, grp3_congr L C hS hv hm, chalAt_congr H L a s hd, hs, known3, hS]
include hd hS hv hs hm in
theorem comp3Law_congr : comp3Law H L a s C K key r' = comp3Law H L a s C K key r := by
  funext share seeds i
  unfold comp3Law
  rw [hv, hS, pass3_congr H L a s hd, grp3_congr L C hS hv hm, rev3_congr H L a s C K key hd hS hv hs hm]
  by_cases h : r.v3 i = none
  · rw [h]; cases r.msg1 i <;> cases r.e2 i <;> cases r'.msg1 i <;> cases r'.e2 i <;> rfl
  · rw [(hm i h).1, (hm i h).2]
include hd hS hv hs hm in
theorem pads3Of_congr : pads3Of H L a s C K key r' = pads3Of H L a s C K key r := by
  funext share seeds c k
  simp only [pads3Of, grp3_congr L C hS hv hm, pass3_congr H L a s hd, rev3_congr H L a s C K key hd hS hv hs hm]
include hv hm in
theorem seedEntry_congr (n : ℕ) (b : NData L N) (k : D3 × Fin N × L.F) : seedEntry L n r' b k = seedEntry L n r b k := by
  unfold seedEntry
  rw [hv]
  by_cases h : r.v3 k.2.1 = none
  · rw [h]; cases b.seed k.2.1 <;> cases r.msg1 k.2.1 <;> cases r.e2 k.2.1 <;> cases r'.msg1 k.2.1 <;>
      cases r'.e2 k.2.1 <;> rfl
  · rw [(hm _ h).1, (hm _ h).2]
end Three

end Parts
end GyreHelped.Layer

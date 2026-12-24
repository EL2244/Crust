import LedgerRules.VirtualLockStep
import LedgerRules.FactHomomorphism
/-! The instance virtLock commutes with every homomorphism of gate algebras. -/
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.VirtSlotLock
section
variable {W N B W' N' B' : Type} {f : Fn W N B W' N' B'} {A : Alg W N B} {A' : Alg W' N' B'} (h : Hom f A A') (r : Row W N B)
include h
theorem wd_hom (k) : f.w (r.ws.getD k A.z) = (r.map f).ws.getD k A'.z := by rw [← h.z]; exact (getD_hom ..).symm
theorem nm_hom (k) : f.n (r.ns.getD k (A.cN 0)) = (r.map f).ns.getD k (A'.cN 0) := by rw [← h.cN]; exact (getD_hom ..).symm
theorem lk_hom : f.b (lk A r) = lk A' (r.map f) := by unfold lk; rw [← h.cB]; exact (getD_hom ..).symm
theorem n_hom : f.n (n A r) = n A' (r.map f) := nm_hom h r 0
theorem nz_hom : f.b (nz A r) = nz A' (r.map f) := by hom h [nz, y, wd_hom h]
theorem step_hom : f.b (step A r) = step A' (r.map f) := by hom h [step, lk_hom h, nz_hom h]
theorem key_hom (q) : f.w (key A r q) = key A' (r.map f) (f.w q) := by hom h [key, s, n, lk_hom h, wd_hom h, nm_hom h]
theorem a_hom (q) : f.w (a A r q) = a A' (r.map f) (f.w q) := by hom h [a, th, R, y, lk_hom h, wd_hom h, key_hom h]
theorem word_hom (q x b) : f.w (word A r q x b) = word A' (r.map f) (f.w q) (f.n x) b := by
  hom h [word, wOf, xp, ip, i, key_hom h, nz_hom h, nm_hom h]
theorem leaf_hom (q x) : f.w (leaf A r q x) = leaf A' (r.map f) (f.w q) (f.n x) := by
  hom h [leaf, wOf, j, y, key_hom h, wd_hom h, nm_hom h]
theorem chk_hom (age q x) : chk A' (r.map f) age (f.w q) (f.n x) = mapC f (chk A r age q x) := by
  hom h [chk, lfOf, xp, n, w, i, j, R, lk_hom h, step_hom h, nz_hom h, key_hom h, wd_hom h, nm_hom h]; rfl
end

end LedgerRules.ChainCircuits.VirtSlotLock
namespace LedgerRules.ChainCircuits
open VirtSlotLock
theorem virtLock_nat (age d) : (virtLock age d).Nat where
  a h q r := VirtSlotLock.a_hom h r q
  g h q x r := Prod.ext (word_hom h r q x 0).symm (word_hom h r q x 1).symm
  leaf h q x r := Prod.ext (step_hom h r).symm (VirtSlotLock.leaf_hom h r q x).symm
  key h q _ r := Prod.ext (lk_hom h r).symm (Prod.ext (VirtSlotLock.key_hom h r q).symm (n_hom h r).symm)
  chk h q x r := chk_hom h r age q x
#print axioms virtLock_nat
end LedgerRules.ChainCircuits

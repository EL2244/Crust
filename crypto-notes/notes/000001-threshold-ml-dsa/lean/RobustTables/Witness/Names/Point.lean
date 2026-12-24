import RobustTables.Witness.Names.Plan
import Common.Tools.Norm

/-! # A false point that the verifier refuses -/
noncomputable section
namespace RobustTables.Witness.Names
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Valid signature)
variable {p : Profile} {X : Firm p} {C : Finset p.Party} {key : Key} {t : Twist X} {H : Bytes → Out} {V : Vault p} {l : Listing p} {e : Name → Vec 5 Fq}
  {x : Position} {y : Plus} {r : Fin 16} {j : p.Party} {ε : ℝ}

variable (X) in
/-- A value for the first bundle that moves the first place of the decoded response by `2^21`. -/
def far (S : Finset p.Party) (j : p.Party) : Vec 5 Fq := fun n =>
  if n = 0 then Ring.inverse (∑ s with s.val = 0, X.R.ptsQ.weight (X.R.lanes.x s) S j) * 2 ^ 21 else 0
/-- This value at the point of one signer adds `2^21` at the first place. -/
theorem decode_far (ok : X.Ok ε) {S : Finset p.Party} (hj : j ∈ S) :
    Clerk.decode (R := X.R) ∅ S (fun i => if i ∈ ({j} : Finset p.Party) then far X S i else 0) 0 = 2 ^ 21 := by
  have one (f : Fin (p.T - p.f) → Fq) : ∑ s with s.val = 0, f s = f (Sound.Lanes.lane ok.rings 0) :=
    sum_eq_single_of_mem _ (by simp [Sound.Lanes.lane]) fun s hs ne => (ne (Fin.ext ((mem_filter.1 hs).2.trans (Nat.zero_mod _).symm))).elim
  rw [Clerk.decode, Sound.Lanes.sum_lane ok.rings, sdiff_empty, sum_eq_single_of_mem j hj fun i _ ne => by rw [if_neg (by simpa using ne)]; exact mul_zero _,
    if_pos (mem_singleton_self j), far, if_pos (Fin.ext (Nat.zero_div _)), one, ← mul_assoc,
    Ring.mul_inverse_cancel _ (Points.isUnit_weight (ok.rings.lanes _) S j), one_mul]
/-- The value is not zero. -/
theorem far_ne (ok : X.Ok ε) {S : Finset p.Party} (hj : j ∈ S) : far X S j ≠ 0 := fun z => by
  have h := decode_far ok hj
  rw [show (fun i => if i ∈ ({j} : Finset p.Party) then far X S i else 0) = 0 from funext fun i => by
    split
    · next m => rw [mem_singleton.1 m, z]; rfl
    · rfl] at h
  simp only [Clerk.decode, Pi.zero_apply, mul_zero, sum_const_zero] at h
  exact absurd h (by decide +kernel)
/-- The verifier accepts short responses alone. -/
theorem valid_short {k : PK} {m : Bytes} {σ : Sig} (h : Valid H k m σ) : size (centred σ.z) < 524288 - 196 := by
  simp only [Valid, accepts, verify, recompute, digest, pure_bind] at h
  exact (of_eq_true (Prog.ret.inj h)).1.1
/-- The response of the signature from the points as they were sent. -/
theorem shifted_z : (shifted C key t H V l e x y r).z = (sigAt H key V l x y r (e x.attempt, 0)).z + shift C t l.signers := by
  simp only [shifted, sigAt, Profile.assemble, signature]; abel
/-- **With this false point the verifier refuses,** if it accepts the signature of the true values. -/
theorem shifted_far (ok : X.Ok ε) (hj : j ∈ l.signers) (ht : t.point = far X) (h : Valid H key.pub.pk l.msg (sigAt H key V l x y r (e x.attempt, 0))) :
    ¬ Valid H key.pub.pk l.msg (shifted {j} key t H V l e x y r) := fun h' => by
  have a := valid_short h
  have b := valid_short h'
  have c := size_sub (shifted {j} key t H V l e x y r).z (sigAt H key V l x y r (e x.attempt, 0)).z
  rw [shifted_z, add_sub_cancel_left, ← shifted_z] at c
  have d := natAbs_le_size (centred (shift {j} t l.signers)) 0
  rw [centred, shift, ht, decode_far ok hj, show ((2 ^ 21 : Fq).valMinAbs).natAbs = 2 ^ 21 by decide +kernel, ← ht, ← shift] at d
  omega
/-- With true points it is the signature of the true values. -/
theorem shifted_zero (ht : t.point = 0) : shifted C key t H V l e x y r = sigAt H key V l x y r (e x.attempt, 0) := by
  have z : shift C t l.signers = 0 := funext fun i => by simp [shift, ht, Clerk.decode]
  rw [shifted, z, add_zero]; rfl

end RobustTables.Witness.Names

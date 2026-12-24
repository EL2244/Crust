import MoulinProg.KLog
import MoulinProg.KNoiseB
import MoulinProg.KKeyCode
/-! Places of a key generation as numbers, and loads and stores on parts of a byte array. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem keyNums {R : Par} {i : Place} {hd px a : Vec} (hg : R.kind = .keygen) (hh : HdrK R i hd px a) :
    oA R = 68728 ∧ oB R = 575144 ∧ oQ1 R = 609488 ∧ oX R = 625320 ∧ oY R = 808096 ∧ oZ R = 990872 ∧ oN R = 1332040 ∧ oC R = 1413128 ∧
    1795208 ≤ a.size ∧ a.size < 2 ^ 40 ∧ Bnd a 256 := by
  have e := hh.eng
  have nr : R.kind ≠ .reshare := by rw [hg]; decide
  have nb : R.kind ≠ .batch := by rw [hg]; decide
  have m2 : R.M2 = 338 := by rw [Par.M2]
  have m3 : R.nsm = 22628 + 9186 := by rw [Par.nsm]
  have m4 : R.nP = 4265 := by rw [Par.nP]
  have m5 : R.nq = 3926 := by rw [Par.nq]
  have m6 : R.c1 = R.nsm + 12 * (4 + 2 * 972 + 2 * R.M2) := by rw [Par.c1]
  have m7 : nprod R = 45475 := by rw [nprod]
  have m8 : nsq R = 22628 := by rw [nsq]
  have m9 : nrel R = 42646 := by rw [nrel]
  have m0 : chkSec R.M2 = 96 * (1944 + 6 * R.M2 + 8) := by rw [chkSec]
  have c0 : R.cntP false = R.c1 := by rw [Par.cntP, if_neg nr, if_neg (by decide)]
  have c1 : R.cntP true = R.nP + 12 := by rw [Par.cntP, if_neg nr, if_pos rfl]
  have c2 : R.cntQ false = 32 := by rw [Par.cntQ, if_neg nr, if_neg (by decide)]
  have c3 : R.cntQ true = R.nq + 32 := by rw [Par.cntQ, if_neg nr, if_pos rfl]
  have p1 : prK R = nprod R - nsq R := by rw [prK, if_neg nr]
  have p2 : rlK R = nrel R := by rw [rlK, if_neg nr]
  have q1 : outP R = 5604 := by unfold outP; rw [hg]
  have q2 : outQ R = 3926 := by unfold outQ; rw [hg]
  have a0 : outEnd R = 8192 + 8 * outP R + 4 * outQ R := by rw [outEnd, if_neg nb, kitAt]
  have a1 : oE R = oC R + chkSec R.M2 := by rw [oE, if_neg nr]
  have u0 : oA R = outEnd R := by rw [oA]
  have u1 : oB R = oA R + 8 * R.cntP false := by rw [oB]
  have u2 : oQ0 R = oB R + 8 * R.cntP true := by rw [oQ0]
  have u3 : oQ1 R = oQ0 R + 4 * R.cntQ false := by rw [oQ1]
  have u4 : oX R = oQ1 R + 4 * R.cntQ true := by rw [oX]
  have u5 : oY R = oX R + 8 * prK R := by rw [oY]
  have u6 : oZ R = oY R + 8 * prK R := by rw [oZ]
  have u7 : oN R = oZ R + 8 * rlK R := by rw [oN]
  have u8 : oC R = oN R + 81088 := by rw [oC]
  have u9 : esK R = oE R - oA R := by rw [esK]
  have e1 := e.1; have e2 := e.2.1; have e3 := e.2.2.1
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, e.2.2.2, hh.bsx⟩
theorem keyD {R : Par} {d : Vec} (h : IsD R d) : d.size = 18 ∧ rd d 0 = oA R ∧ rd d 1 = oB R ∧ rd d 3 = oQ1 R ∧ rd d 4 = oX R ∧ rd d 5 = oY R ∧
    rd d 6 = oZ R ∧ rd d 11 = oN R := by
  have e := fun k => rd_of_toList (i := k) h
  exact ⟨size_of_toList h, e 0, e 1, e 3, e 4, e 5, e 6, e 11⟩
section
variable {a x : Vec} {o o' n m : Nat} {f : Nat → FP}
theorem ld8 (h : W8 a o n f) (ba : Bnd a 256) (e : o' = o) (em : m = 8 * n) (hx : x.size = n) (hn : n < 2 ^ 40) :
    j_ld.Does O [] [x, slice a o' m] fun _ out => IsP (out 0) n f := by
  subst e em
  have := Wd.slice (s := 8) h (u := o') (l := 8 * n) (Nat.le_refl _) (Nat.le_refl _) h.1
  rw [Nat.sub_self] at this
  exact ld_spec O Md.P hx this ba.slice hn
theorem W8.at (h : W8 a o n f) {k l o' : Nat} {g : Nat → FP} (e : o' = o + 8 * k) (hl : k + l ≤ n) (hg : ∀ j, j < l → f (k + j) = g j) : W8 a o' l g :=
  e ▸ Wd.congr (s := 8) (Wd.sub (s := 8) h hl) hg
theorem W8.one (h : ∀ j, j < n → W8 a (o + 8 * j) 1 fun _ => f j) (hs : o + 8 * n ≤ a.size) : W8 a o n f :=
  ⟨hs, fun j hj => (h j hj).2 0 (by omega)⟩
theorem nat_eq {r : Nat} {v : FP} (h : r < 16291530649) (e : (nat r : FP) = v) : r = v.val := by rw [← e]; exact (val_nat h).symm
end
end Threshold.JPf

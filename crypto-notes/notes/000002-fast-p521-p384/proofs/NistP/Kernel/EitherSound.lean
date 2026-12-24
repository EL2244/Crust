import NistP.Word.LanesTopSound
import NistP.Kernel.Either
import NistP.Word.LanesSound
import NistP.Word.NormSound
namespace NistP.Word.Lanes
open Isa Isa.Sym

theorem cat_copies (σ : Nat → W) (a : Atom) : ∀ n, catNat σ (List.replicate n ⟨a, 63, 1⟩) = ((a.eval σ).toNat >>> 63 % 2) * (2 ^ n - 1)
  | 0 => by simp [catNat]
  | n + 1 => by
    rw [List.replicate_succ, catNat, cat_copies σ a n]
    have : 0 < 2 ^ n := Nat.two_pow_pos n
    rcases Nat.mod_two_eq_zero_or_one ((a.eval σ).toNat >>> 63) with h | h <;> simp only [Nat.pow_one, h] <;> omega

theorem sar_copies (x : W) : x.sshiftRight 63 = BitVec.ofNat 64 ((x.toNat >>> 63 % 2) * (2 ^ 64 - 1)) := by
  have h := x.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sshiftRight, BitVec.toNat_ofNat, BitVec.msb_eq_decide]
  simp only [Nat.shiftRight_eq_div_pow]
  split <;> rename_i c <;> simp only [decide_eq_true_eq] at c <;> omega

theorem exec_signCopies (fn v) (s : Stmt) : Stmt.exec fn v (signCopies s) = Stmt.exec fn v s := by
  unfold signCopies
  split
  · rename_i a w c
    cases e : Nat.beq w.toNat 63
    · rfl
    · have e := Nat.eq_of_beq_eq_true e
      simp only [cond_true, Stmt.exec, catEval, cat_copies, Op.eval, Atom.eval, e, Nat.min_self]
      rw [sar_copies]
  · rfl

theorem unsar_eval (F : Calls) (f : Fn) (x : List W) : (unsar f).eval F x = f.eval F x := by
  simp only [Fn.eval, Fn.nodes, unsar, List.foldl_map, exec_signCopies]

theorem sameByConsts_sound {F f g groups} (e : sameByConsts f g groups = true) (x : List W) : f.eval F x = g.eval F x := by
  unfold sameByConsts at e
  simp only [Bool.and_eq_true, beq_eq, decide_eq_true_eq] at e
  apply List.ext_getElem (by simp [Fn.eval, e.1.1])
  intro j h1 h2
  obtain ⟨p, hp, hj⟩ := List.any_eq_true.1 (allBelow_spec e.1.2 j (by simpa [Fn.eval] using h1))
  have e2 := e.2
  split at e2
  case h_2 => cases e2
  rename_i P Q hf hg
  have c := List.all_eq_true.1 e2 p hp
  simp only [sameConsts, Bool.and_eq_true] at c
  have a := constLanes_sound hf c.1 F x
  rw [unsar_eval] at a
  have b := constLanes_sound hg c.2 F x
  simp only [inTable, decide_eq_true_eq] at a b
  have := List.map_inj_left.1 (Option.some.inj (a.symm.trans b)) j (by simpa using hj)
  simpa [List.getD_eq_getElem?_getD, h1, h2] using this

theorem sameEither_sound {F f g groups} (e : sameEither f g groups = true) (x : List W) : f.eval F x = g.eval F x :=
  (Bool.or_eq_true_iff.1 e).elim (sameByConsts_sound · x) (sameByCases_sound · x)

theorem lanesFirst_sound {F f g groups} (e : lanesFirst f g groups = true) (x : List W) : f.eval F x = g.eval F x :=
  (Bool.or_eq_true_iff.1 e).elim (sameByLanes_sound · F x) (sameByCases_sound · x)

end NistP.Word.Lanes

import Glaze.Game.Proof.Line.ToolsRun
import Glaze.Game.Proof.Line.BitsDieLaw
import Glaze.Game.Statement.LineBits
/-! # A draw below a bound, from fair bits -/
noncomputable section
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open Classical Cost Cost.Val
open Data (code)
open scoped ENNReal
open Cost.Leak (ex_map)
variable {n s : ℕ}

instance : Flips bits := ⟨fun _ => ⟨rfl, rfl⟩⟩
theorem ex_bits (a : Val) (s : ℕ) :
    Ex bits 0 shut (.pair a (num s)) (sample (Common.unif (Fin (2 ^ s)))) (fun x w => w = num x.val) (.draw 1) (s + 1) :=
  Ex.coded (l := Common.unif (Fin (2 ^ s))) rfl fun _ _ => rfl
/-- On (the bound, its length): a remainder. -/
abbrev modCode : Cost.Code := .comp (ap .mod .snd (ap .add (.comp .fst .fst) (.num 1))) (.pair .id (.comp (.draw 1) (.pair .id (ap .add .snd (.num 285)))))
theorem ex_mod (hs : n.size = s) (short : s < 128) : Ex bits 0 shut (.pair (num n) (num s))
    (sample ((Common.unif (Fin (2 ^ (s + 285)))).map fun x => x.val % (n + 1))) (upto n) modCode (420 * (s + 2) + 340) := by
  have a : s.size ≤ 7 := Nat.size_le.2 short
  have b : Nat.size 285 = 9 := by decide +kernel
  have c : (n + 1).size ≤ s + 1 := Nat.size_le.2 (by have := Nat.lt_size_self n; rw [hs] at this; rw [pow_succ]; omega)
  have D := (ex_bits (.pair (num n) (num s)) (s + 285)).after (v := .pair (num n) (num s)) (c' := .pair .id (ap .add .snd (.num 285))) rfl
  refine (Ex.alike (alike_map _ _) (ex_map (r' := upto n) (m' := 414 * (s + 2) + s + 20) D fun z => ?_)).mono (fun _ _ => id) (by
    simp only [Op.run, fst, snd, nat]; omega)
  rw [z.ok]
  refine ⟨_, _, rfl, ⟨rfl, Nat.le_of_lt_succ (Nat.mod_lt _ n.succ_pos)⟩, ?_⟩
  have := Nat.mul_le_mul (show z.a.val.size + 1 ≤ 414 by have := Nat.size_le.2 z.a.isLt; omega) (show (n + 1).size + 1 ≤ s + 2 by omega)
  simp only [Op.run, fst, snd, nat, Nat.size_one]; omega
/-- On (the bound, its length): one try. -/
abbrev tryBitsCode : Cost.Code := .comp (.ite (ap .sub .snd (.comp .fst .fst)) (.num 0) (.pair (.num 1) .snd)) (.pair .id (.draw 1))
theorem ex_tryBits (hs : n.size = s) : Ex bits 0 shut (.pair (num n) (num s)) (sample (tryBits n s)) (maybe (upto n)) tryBitsCode (3 * s + 16) := by
  refine (Ex.alike (alike_map _ _) (ex_map (r' := maybe (upto n)) (m' := 2 * s + 12) (ex_bits (num n) s) fun z => ?_)).mono (fun _ _ => id) (by omega)
  rw [z.ok]
  have := Nat.size_le.2 z.a.isLt
  have e : run bits (ap .sub .snd (.comp .fst .fst)) (.pair (.pair (num n) (num s)) (num z.a.val)) =
      pure (num (z.a.val - n), 1 + (1 + 1 + 1) + 1 + (z.a.val.size + n.size + 1) + 1) := rfl
  by_cases h : z.a.val ≤ n
  · rw [Nat.sub_eq_zero_of_le h] at e
    rw [if_pos h]
    exact ⟨.pair (num 1) (num z.a.val), _, run_else e rfl, ⟨rfl, rfl, h⟩, by simp only [Nat.size_one]; omega⟩
  · rw [if_neg h]
    exact ⟨_, _, run_then e (fun g => by have := Val.num.inj g; omega) rfl, rfl, by simp only [Nat.size_zero]; omega⟩
abbrev triesCode : Cost.Code := .comp (loopOn tryBitsCode (.num 0)) (.pair (.num 285) .id)
theorem ex_tries (hs : n.size = s) : Ex bits 0 shut (.pair (num n) (num s)) (sample (Heavy.loop (tryBits n s) (pure 0) 285)) (upto n) triesCode (855 * s + 10300) := by
  have b : Nat.size 285 = 9 := by decide +kernel
  exact ((ex_loopOn (n := 285) (ex_tryBits hs) (⟨_, _, rfl, ⟨rfl, n.zero_le⟩, le_rfl⟩ : Ev bits _ 0 (upto n) (.num 0) 1)).after
    (c' := .pair (.num 285) .id) (k := Nat.size 285 + 1 + 1 + 1) rfl).mono (fun _ _ => id) (by rw [b]; omega)
abbrev dieCode : Cost.Code := .comp (.ite (ap .shr .snd (.num 7)) triesCode modCode) (.pair (ap .add .snd (.num 0)) (ap .bits .snd (.num 0)))
theorem ex_either {q : PMF ℕ} {m : ℕ} (long : 128 ≤ s → Ex bits 0 shut (.pair (num n) (num s)) (sample q) (upto n) triesCode m)
    (short : s < 128 → Ex bits 0 shut (.pair (num n) (num s)) (sample q) (upto n) modCode m) :
    Ex bits 0 shut (.pair (num n) (num s)) (sample q) (upto n) (.ite (ap .shr .snd (.num 7)) triesCode modCode) (m + s + 12) := ⟨by
  have a : s.size ≤ s := Nat.size_le.2 Nat.lt_two_pow_self
  have b : Nat.size 7 = 3 := by decide +kernel
  rw [run]
  change Cost.Sim _ _ _ _ (Prog.bind (if num (s / 2 ^ 7) = num 0 then _ else _) _)
  by_cases h : s < 128
  · rw [if_pos (congrArg num (by omega))]
    exact (short h).out.right _ fun _ _ _ g => ⟨g.1, by have := g.2; simp only [Op.run, fst, snd, nat]; omega⟩
  · rw [if_neg fun g => by have := Val.num.inj g; omega]
    exact (long (by omega)).out.right _ fun _ _ _ g => ⟨g.1, by have := g.2; simp only [Op.run, fst, snd, nat]; omega⟩⟩
/-- Code on bits for a number up to the second part of the input. -/
theorem die_made : Cost.Made 180 fun k => ∀ v : Val, ∃ q : PMF ℕ, Ex bits 0 shut v (sample q) (upto v.snd.nat) k (1024 * (v.snd.size + 1)) ∧
    Common.excess ((Common.unif (Fin (v.snd.nat + 1))).map Fin.val) q ≤ 2⁻¹ ^ 285 := by
  refine ⟨dieCode, fun v => ?_, by decide +kernel⟩
  have le : v.snd.nat.size + 1 ≤ v.snd.size := by cases v.snd <;> simp [nat, Val.size]
  have e : run bits (.pair (ap .add .snd (.num 0)) (ap .bits .snd (.num 0))) v =
      pure (.pair (num v.snd.nat) (num v.snd.nat.size), v.snd.nat.size + 5 + (v.snd.nat.size + 5) + 1) := by
    change Prog.ret (Val.pair (num v.snd.nat) (num v.snd.nat.size), 1 + (Nat.size 0 + 1) + 1 + (v.snd.nat.size + Nat.size 0 + 1) + 1 +
      (1 + (Nat.size 0 + 1) + 1 + (v.snd.nat.size + Nat.size 0 + 1) + 1) + 1) = Prog.ret _
    exact congrArg Prog.ret (Prod.ext rfl (by simp only [Nat.size_zero]; omega))
  generalize v.snd.nat = n at *
  obtain ⟨s, hs⟩ : ∃ s, n.size = s := ⟨_, rfl⟩
  have hi : n < 2 ^ s := hs ▸ Nat.lt_size_self n
  rw [hs] at e le
  by_cases h : s < 128
  · refine ⟨_, ((ex_either (fun g => absurd h (by omega)) fun _ => ex_mod hs h).after e).mono (fun _ _ => id) (by omega), (excess_mod n _).trans ?_⟩
    refine ENNReal.div_le_of_le_mul ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_left_comm, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, mul_one]
    exact_mod_cast hi
  · refine ⟨_, ((ex_either (fun _ => ex_tries hs) fun g => absurd g h).after e).mono (fun _ _ => id) (by omega), excess_tries ?_ hi 285⟩
    obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
    have := Nat.lt_size.1 (show j < n.size by omega)
    rw [pow_succ]; omega

end Glaze.Game.Line

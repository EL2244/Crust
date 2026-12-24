import NistP.Small.Aeneas.Params.New
import NistP.Small.Aeneas.Params.Ok
import NistP.Small.Aeneas.Exact
/-! # Parameters::new makes the constants and shapes of the dumps -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp Result

namespace Param
theorem constant_cpu (D : Dump) (w cpu i : ℕ) : (forCpu (D.chosen w) cpu).constant i = D.constant i := by
  have : ((forCpu (D.chosen w) cpu).constants.drop (slot i)).take 9 = (D.constants.drop (slot i)).take 9 :=
    List.ext_getElem? fun j => by
      simp only [List.getElem?_take, List.getElem?_drop, slot, forCpu, Dump.chosen]
      split
      · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      · rfl
  exact congrArg (List.foldr _ 0) this

theorem wants (D : Dump) : (D.run 0).want.length = 2 * D.form.size + 1 ∧ (D.run 1).want.length = D.form.size + 1 ∧ (D.run 2).want.length = 2 * D.form.size + 1 ∧ (D.run 12).want.length = D.form.size + 1 := by
  simp only [Dump.run, Dump.plain]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (try split_ifs) <;> simp [Dump.make, Dump.places]

theorem fine_cpu {C R} {D : Dump} (h : D.Fine C R) (w cpu) : (forCpu (D.chosen w) cpu).Fine C R := by
  have a := wants D
  have b := wants (forCpu (D.chosen w) cpu)
  unfold Dump.Fine at h ⊢
  simp only [a, b, Dump.consts, constant_cpu] at h ⊢
  exact h
theorem ok_cpu {C R} {D : Dump} (h : D.Fine C R) (w cpu) : @Dump.Ok (exact C) C (forCpu (D.chosen w) cpu) R := ⟨fine_cpu h w cpu, fun _ => exact_gives _ _, fun _ => exact_gives _ _, fun _ => exact_opens _⟩

theorem ifma384_fit : Fit params384 true false 16 8 (8, 8, 1, 7) Lit.ifma384 := by decide +kernel
theorem ifma128384_fit : Fit params384 true false 16 8 (8, 8, 1, 7) Lit.ifma128384 := by decide +kernel
theorem avx2384_fit : Fit params384 true false 16 4 (8, 8, 1, 7) Lit.avx2384 := by decide +kernel
theorem mulx384_fit : Fit params384 false false 12 4 (4, 14, 1, 3) Lit.mulx384 := by decide +kernel
theorem sve384_fit : Fit params384 false false 16 8 (4, 16, 1, 3) Lit.sve384 := by decide +kernel
theorem words384_fit : Fit params384 false false 12 8 (4, 14, 1, 3) Lit.words384 := by decide +kernel
theorem neon384_fit : Fit params384 false false 16 8 (4, 16, 1, 3) Lit.neon384 := by decide +kernel
theorem portable384_fit : Fit params384 false false 12 4 (4, 16, 2, 0) Lit.portable384 := by decide +kernel
theorem ifma521_fit : Fit params521 true false 22 8 (8, 11, 1, 0) Lit.ifma521 := by decide +kernel
theorem ifma128521_fit : Fit params521 true false 22 8 (8, 11, 1, 0) Lit.ifma128521 := by decide +kernel
theorem avx2521_fit : Fit params521 true false 18 4 (8, 10, 1, 0) Lit.avx2521 := by decide +kernel
theorem mulx521_fit : Fit params521 false false 18 4 (8, 10, 1, 0) Lit.mulx521 := by decide +kernel
theorem sve521_fit : Fit params521 false false 18 8 (10, 8, 1, 0) Lit.sve521 := by decide +kernel
theorem neon521_fit : Fit params521 false false 18 8 (10, 8, 1, 0) Lit.neon521 := by decide +kernel
theorem portable521_fit : Fit params521 false false 18 4 (6, 15, 2, 0) Lit.portable521 := by decide +kernel

theorem set_lt (k cpu) : setOf k cpu < 15 := by unfold setOf; cases k <;> dsimp only <;> split_ifs <;> decide
theorem set_val (k cpu) : (⟨.ofNat _ (setOf k cpu)⟩ : Usize).val = setOf k cpu :=
  Nat.mod_eq_of_lt (by have := set_lt k cpu; cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *] <;> omega)

def bestOf : field.Kind → Option (ℕ × ℕ × ℕ × ℕ)
  | .Ifma384 => some (8, 8, 1, 7)
  | .Narrow384 => some (8, 8, 1, 7)
  | .Avx2384 => some (8, 8, 1, 7)
  | .Mulx384 => some (4, 14, 1, 3)
  | .Sve384 => some (4, 16, 1, 3)
  | .Words384 => some (4, 14, 1, 3)
  | .Neon384 => some (4, 16, 1, 3)
  | .P384 => some (4, 16, 2, 0)
  | .Ifma521 => some (8, 11, 1, 0)
  | .Narrow521 => some (8, 11, 1, 0)
  | .Avx2521 => some (8, 10, 1, 0)
  | .Mulx521 => some (8, 10, 1, 0)
  | .Sve521 => some (10, 8, 1, 0)
  | .Neon521 => some (10, 8, 1, 0)
  | .P521 => some (6, 15, 2, 0)
  | _ => none
def number : field.Kind → ℕ
  | .P384 => 0
  | .P521 => 1
  | .Mulx384 => 2
  | .Mulx521 => 3
  | .Avx2384 => 4
  | .Avx2521 => 5
  | .Ifma384 => 6
  | .Ifma521 => 7
  | .Neon384 => 8
  | .Neon521 => 9
  | .Sve384 => 10
  | .Sve521 => 11
  | .Words384 => 12
  | .Narrow384 => 13
  | .Narrow521 => 14
  | .Open384 => 15
theorem best (f : field.Field) {l} (h : bestOf f.kind = some l) {way : Usize} (hw : way.val ≤ 10 := by decide) : layouts.layout f way ⦃ Gives f.bits.val (f.unit.val == 1) true l ⦄ := by
  unfold layouts.layout
  apply spec_bind (show (way >>> 8#i32 : Result Usize) ⦃ c => c.val = 0 ⦄ by
    have : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
    step*; simp [*, Nat.shiftRight_eq_div_pow]; omega); intro c e
  unfold layouts.BEST
  simp only [e, top_eq, sums_eq, lift, bind_tc_ok]
  have cast (k : ℕ) (hk : k < 16) (x : Isize) (e : x.val = k) : (IScalar.hcast .Usize x).val = k := by
    simp_scalar; rw [e]; cases System.Platform.numBits_eq <;> simp [*] <;> omega
  have q : (IScalar.hcast .Usize (read_discriminant f.kind)).val = number f.kind := cast _ (by cases f.kind <;> decide) _ (by cases f.kind <;> simp [read_discriminant, field.Kind.read_discriminant, number])
  generalize IScalar.hcast .Usize (read_discriminant f.kind) = i at q
  generalize f.kind = k at h q
  cases k <;> cases h <;> simp only [number] at q <;> step as ⟨a, ea⟩ <;> simp [Gives, ea, q]

theorem named {C} {K : Kit C} {D : Dump} {cpu w s} (hw : K.f.bits.val / 521 = w) (w2 : w < 2) (hs : K.f.set.val = s) (s13 : s < 15) (e : K.D = forCpu (D.chosen (choiceOf (w == 1) s)) cpu) : Named K := fun c a b =>
  spec_mono (routine_spec hw w2 hs s13 c a (by omega)) fun r q => by rw [e, UScalar.eq_equiv, q]; simp [Dump.has, forCpu, Dump.chosen]
end Param
open Param

theorem ok384 (cpu k) : @Dump.Ok (exact P384) P384 (kit384 cpu k).D (kit384 cpu k).R := by
  cases k <;> dsimp only [kit384] <;> apply ok_cpu <;> with_reducible first | exact ifma384_fine | exact ifma128384_fine | exact avx2384_fine | exact mulx384_fine | exact sve384_fine | exact words384_fine | exact neon384_fine | exact portable384_fine
theorem ok521 (cpu k) : @Dump.Ok (exact P521) P521 (kit521 cpu k).D (kit521 cpu k).R := by
  cases k <;> dsimp only [kit521] <;> (try split) <;> apply ok_cpu <;> with_reducible first | exact ifma521_fine | exact ifma128521_fine | exact avx2521_fine | exact mulx521_fine | exact sve521_fine | exact neon521_fine | exact portable521_fine

theorem named384 (cpu k) : Named (kit384 cpu k) := by cases k <;> exact named (w := 0) (show 384 / 521 = 0 by norm_num) (by decide) (set_val _ _) (set_lt _ _) rfl
theorem named521 (cpu k) : Named (kit521 cpu k) := by cases k <;> dsimp only [kit521] <;> (try split) <;> exact named (w := 1) (show 521 / 521 = 1 by norm_num) (by decide) (set_val _ _) (set_lt _ _) rfl

theorem params384' (cpu) : curve.Parameters.new 384#usize cpu 0#usize ⦃ c => Params (at384 cpu) c ⦄ := by
  have ch := choose384 cpu
  unfold at384 at *
  generalize kind384 cpu = k at *
  cases k
  case Ifma384 => exact new_spec _ _ _ _ _ (.inl rfl) rfl rfl ch rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (best _ rfl) rfl ifma384_fit (choice_spec (w := 0) (show 384 / 521 = 0 by norm_num) (by decide) (set_val _ _) (set_lt _ _))
  case Narrow384 => exact new_spec _ _ _ _ _ (.inl rfl) rfl rfl ch rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (best _ rfl) rfl ifma128384_fit (choice_spec (w := 0) (show 384 / 521 = 0 by norm_num) (by decide) (set_val _ _) (set_lt _ _))
  case Avx2384 => exact new_spec _ _ _ _ _ (.inl rfl) rfl rfl ch rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (best _ rfl) rfl avx2384_fit (choice_spec (w := 0) (show 384 / 521 = 0 by norm_num) (by decide) (set_val _ _) (set_lt _ _))
  case Mulx384 => exact new_spec _ _ _ _ _ (.inl rfl) rfl rfl ch rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (best _ rfl) rfl mulx384_fit (choice_spec (w := 0) (show 384 / 521 = 0 by norm_num) (by decide) (set_val _ _) (set_lt _ _))
  case Sve384 => exact new_spec _ _ _ _ _ (.inl rfl) rfl rfl ch rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (best _ rfl) rfl sve384_fit (choice_spec (w := 0) (show 384 / 521 = 0 by norm_num) (by decide) (set_val _ _) (set_lt _ _))
  case Words384 => exact new_spec _ _ _ _ _ (.inl rfl) rfl rfl ch rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (best _ rfl) rfl words384_fit (choice_spec (w := 0) (show 384 / 521 = 0 by norm_num) (by decide) (set_val _ _) (set_lt _ _))
  case Neon384 => exact new_spec _ _ _ _ _ (.inl rfl) rfl rfl ch rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (best _ rfl) rfl neon384_fit (choice_spec (w := 0) (show 384 / 521 = 0 by norm_num) (by decide) (set_val _ _) (set_lt _ _))
  all_goals exact new_spec _ _ _ _ _ (.inl rfl) rfl rfl ch rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (best _ rfl) rfl portable384_fit (choice_spec (w := 0) (show 384 / 521 = 0 by norm_num) (by decide) (set_val _ _) (set_lt _ _))

theorem params521' (cpu) : curve.Parameters.new 521#usize cpu 0#usize ⦃ c => Params (at521 cpu) c ⦄ := by
  have ch := choose521 cpu
  unfold at521 at *
  generalize kind521 cpu = k at *
  cases k
  case Ifma521 => exact new_spec _ _ _ _ _ (.inr rfl) rfl rfl ch rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (best _ rfl) rfl ifma521_fit (choice_spec (w := 1) (show 521 / 521 = 1 by norm_num) (by decide) (set_val _ _) (set_lt _ _))
  case Narrow521 => exact new_spec _ _ _ _ _ (.inr rfl) rfl rfl ch rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (best _ rfl) rfl ifma128521_fit (choice_spec (w := 1) (show 521 / 521 = 1 by norm_num) (by decide) (set_val _ _) (set_lt _ _))
  case Avx2521 => exact new_spec _ _ _ _ _ (.inr rfl) rfl rfl ch rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (best _ rfl) rfl avx2521_fit (choice_spec (w := 1) (show 521 / 521 = 1 by norm_num) (by decide) (set_val _ _) (set_lt _ _))
  case Mulx521 => exact new_spec _ _ _ _ _ (.inr rfl) rfl rfl ch rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (best _ rfl) rfl mulx521_fit (choice_spec (w := 1) (show 521 / 521 = 1 by norm_num) (by decide) (set_val _ _) (set_lt _ _))
  case Sve521 => exact new_spec _ _ _ _ _ (.inr rfl) rfl rfl ch rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (best _ rfl) rfl sve521_fit (choice_spec (w := 1) (show 521 / 521 = 1 by norm_num) (by decide) (set_val _ _) (set_lt _ _))
  case Neon521 => exact new_spec _ _ _ _ _ (.inr rfl) rfl rfl ch rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (best _ rfl) rfl neon521_fit (choice_spec (w := 1) (show 521 / 521 = 1 by norm_num) (by decide) (set_val _ _) (set_lt _ _))
  all_goals exact new_spec _ _ _ _ _ (.inr rfl) rfl rfl ch rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (best _ rfl) rfl portable521_fit (choice_spec (w := 1) (show 521 / 521 = 1 by norm_num) (by decide) (set_val _ _) (set_lt _ _))

theorem layout384 (cpu k) : (kit384 cpu k).layout = 0 := by cases k <;> rfl
theorem layout521 (cpu k) : (kit521 cpu k).layout = 0 := by cases k <;> rfl
theorem method384 (cpu k) : (kit384 cpu k).D.method = 0 := by cases k <;> simp only [kit384, forCpu, Dump.chosen] <;> decide +kernel
theorem method521 (cpu k) : (kit521 cpu k).D.method = 0 := by cases k <;> simp only [kit521] <;> (try split) <;> simp only [forCpu, Dump.chosen] <;> decide +kernel

end NistP.Small.Aeneas

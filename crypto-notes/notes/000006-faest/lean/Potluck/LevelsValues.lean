import Potluck.Spec.LevelsValues
import Potluck.Levels
import Faest.Proof.LevelsIdle
namespace Faest.Levels
open Ctx

theorem gap_one {a b η v : Rat} (ha : a ≤ 1) (hb : 0 ≤ b) (hη : 0 ≤ η) (hv : 1 ≤ v) : max 0 (a - (1 + η) * b) ≤ v := by
  have := Rat.mul_nonneg hη hb
  grind

theorem prob_one (p : Prog Sig.empty Bool) : p.prob ≤ 1 := by
  rw [Prog.prob_eq]; exact Prog.expect_le _ fun _ => ind_le_one _

theorem eq_le {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl

theorem half (p M : Rat) (h : M ≠ 0) : p * M / (2 * M * M) = p / 2 / M := by grind

theorem ow_aes {p N Y : Rat} (hp : 0 ≤ p) (hN : 0 < N) (hY : N ≤ (1 + 1 / 2 ^ 10) * Y) :
    p / (3 / 4 * N) + p / Y ≤ (1 + 1 / 2 ^ 10) * (7 / 3 * p / N) := by
  rw [show (1 + 1 / 2 ^ 10 : Rat) = 1025 / 1024 by decide +kernel] at *
  have a : p / Y ≤ p / (1024 / 1025 * N) := div2 hp Rat.le_refl (by grind) (by grind)
  have b : p / (3 / 4 * N) = 4 / 3 * (p / N) := by grind
  have c : p / (1024 / 1025 * N) = 1025 / 1024 * (p / N) := by grind
  have d : 7 / 3 * p / N = 7 / 3 * (p / N) := by grind
  have e := rat_div_nn hp (Rat.le_of_lt hN)
  rw [c] at a
  rw [b, d]
  generalize p / N = u at *
  generalize p / Y = v at *
  grind

theorem ow_em {p N : Rat} (hp : 0 ≤ p) (hN : 0 < N) (h : 4096 * p ≤ N) :
    min (5 * p / (3 * (N - p))) (p / (3 / 4 * N - 2 * p)) + p / (N - p) ≤ (1 + 1 / 2 ^ 10) * (7 / 3 * p / N) := by
  rw [show (1 + 1 / 2 ^ 10 : Rat) = 1025 / 1024 by decide +kernel] at *
  have a : p / (N - p) ≤ p / (1024 / 1025 * N) := div2 hp Rat.le_refl (by grind) (by grind)
  have a' : p / (3 / 4 * N - 2 * p) ≤ p / (768 / 1025 * N) := div2 hp Rat.le_refl (by grind) (by grind)
  have b : p / (768 / 1025 * N) = 1025 / 768 * (p / N) := by grind
  have c : p / (1024 / 1025 * N) = 1025 / 1024 * (p / N) := by grind
  have d : 7 / 3 * p / N = 7 / 3 * (p / N) := by grind
  rw [c] at a
  rw [b] at a'
  rw [d]
  generalize p / N = u at *
  generalize p / (N - p) = v at *
  generalize p / (3 / 4 * N - 2 * p) = w at *
  generalize 5 * p / (3 * (N - p)) = x at *
  grind

variable {C : Ctx} {V : Values} {t n : Nat}

theorem tree_one {B} (h : ∀ j, B.AtMost C.isTree j → 1 ≤ V.tree t j) : C.HidingLe V .tree t B :=
  fun j _ h1 _ => gap_one (prob_one _) (prob_nn _) (eta_nn _) (h j h1)
theorem mu_one {B} (h : ∀ l j, C.MuBounded (C.muAdv B l) j C.muBlocks → 1 ≤ V.mu (C.work t j)) : C.HidingLe V .mu t B :=
  fun j _ l _ h1 => gap_one (prob_one _) (prob_nn _) (eta_nn _) (h l j h1)
theorem prp_one {B} (h : ∀ l j, C.MuBounded (C.muAdv B l) j C.muBlocks → 1 ≤ V.prp (C.work t j)) : C.HidingLe V .prp t B :=
  fun j _ l _ h1 _ => gap_one (prob_one _) (prob_nn _) (eta_nn _) (h l j h1)
theorem ow_one {S} {tested : PK C.P → Prog S (List C.Key)} {I p}
    (h : ∀ k, (∀ pk, (tested pk).Always (·.length ≤ k)) → 1 ≤ V.ow (p + k)) : C.OwLe V p tested I :=
  fun k hk => Rat.le_trans (prob_one _) (h k hk)
theorem binding_one {strong B D} (h : C.P.em = true → 1 ≤ V.inj (C.work t n))
    (h' : strong = true → ∀ j, D.AtMost C.isSprNew j → 1 ≤ V.spr (C.work t j) j) : C.BindingLe V strong t n B D :=
  ⟨fun e => Rat.le_trans (prob_one _) (h e), fun e j _ hj => Rat.le_trans (prob_one _) (h' e j hj)⟩

end Levels
open Levels

theorem onlyValues : OnlyValues := fun C V t n => by
  refine ⟨fun _ => tree_one, fun _ => ⟨mu_one, prp_one⟩, fun _ _ _ _ => ow_one, fun _ _ _ => binding_one, fun m strong => ?_⟩
  have hid (B) : C.HidingLe ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 1, fun _ _ => 1, fun _ _ => 1⟩ m t B := by
    cases m
    · exact tree_one fun _ _ => Rat.le_refl
    · exact mu_one fun _ _ _ => Rat.le_refl
    · exact prp_one fun _ _ _ => Rat.le_refl
  refine ⟨fun A => ?_, fun A => ⟨hid _, ow_one fun _ _ => Rat.le_refl, binding_one (fun _ => Rat.le_refl) fun _ _ _ => Rat.le_refl⟩⟩
  cases strong <;>
    exact ⟨hid _, ow_one fun _ _ => Rat.le_refl, binding_one (fun _ => Rat.le_refl) fun _ _ _ => Rat.le_refl⟩

theorem genericAbove : GenericAbove := by
  intro s T b t n p C
  have a : 2 * C.P.L + 1 ≤ C.W ∧ 2 * C.P.L * Ctx.nblk (2 * C.P.lam) ≤ C.W ∧ Ctx.nblk (2 * C.P.lam) ≤ 4 ∧ 100 ≤ C.W := by
    show let C := faest s (T0 _) false; 2 * C.P.L + 1 ≤ C.W ∧ 2 * C.P.L * Ctx.nblk (2 * C.P.lam) ≤ C.W ∧ Ctx.nblk (2 * C.P.lam) ≤ 4 ∧ 100 ≤ C.W
    clear C T; cases s <;> decide +kernel
  have N := two C.P.lam
  refine ⟨div N ?_, div N ?_, Rat.le_refl, fun h1 h2 => ?_, fun h => ?_⟩
  · have h : n * ((if C.P.em then 1 else 2) * C.P.L + 1) ≤ n * C.W := Nat.mul_le_mul_left _ (by split <;> omega)
    have h := cast h
    have e : ((C.work t n : Nat) : Rat) = (t + C.W : Nat) + (n * C.W : Nat) := by
      rw [← Rat.natCast_add]; congr 1; simp only [Ctx.work, Nat.add_mul]; omega
    have w : (100 : Rat) ≤ (t + C.W : Nat) := cast (a := 100) (by omega)
    rw [Rat.natCast_mul] at h
    have z := @nn n
    have y := @nn (n * C.W)
    rw [e, show (4.02 : Rat) = 402 / 100 by decide +kernel, show (2.0001 : Rat) = 20001 / 10000 by decide +kernel,
      show (1 + 1 / 2 ^ 45 : Rat) = 35184372088833 / 35184372088832 by decide +kernel]
    generalize (n : Rat) * (((if C.P.em then 1 else 2) * C.P.L + 1 : Nat) : Rat) = u at *
    grind
  · have h : (2 * C.P.L * n + 1) * Ctx.nblk (2 * C.P.lam) ≤ C.work t n := by
      have := Nat.mul_le_mul_left n a.2.1
      simp only [Ctx.work, Nat.add_mul, Nat.one_mul]
      rw [Nat.mul_right_comm, Nat.mul_comm]; omega
    have h := cast (show C.work t n + (2 * C.P.L * n + 1) * Ctx.nblk (2 * C.P.lam) ≤ 2 * C.work t n by omega)
    have w : (100 : Rat) ≤ (C.work t n : Nat) := cast (a := 100) (by simp only [Ctx.work, Nat.add_mul]; omega)
    rw [Rat.natCast_mul 2] at h
    rw [show (2 ^ 36 : Rat) = 68719476736 by decide +kernel]
    grind
  · have h2 := cast h2
    have h1 := cast (show 2 * C.P.L ≤ p by omega)
    have h3 := cast a.2.2.1
    simp only [Rat.natCast_mul, Rat.natCast_pow] at h1 h2
    show (1.01 : Rat) * ((Ctx.nblk (2 * C.P.lam) : Nat) * p * p / (2 * 2 ^ C.P.lam * 2 ^ C.P.lam) + C.P.L / 2 ^ C.P.lam) ≤ (p + C.P.L) / 2 ^ C.P.lam
    have k : ((Ctx.nblk (2 * C.P.lam) : Nat) : Rat) * p * p / (2 * 2 ^ C.P.lam * 2 ^ C.P.lam) ≤ p / 2 / 2 ^ C.P.lam := by
      have z := @nn p
      have q := mul z (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h3 z) h2)
      have := div (Rat.mul_pos (Rat.mul_pos (show (0 : Rat) < 2 by decide) N) N) q
      refine Rat.le_trans (by rw [Rat.mul_comm (p : Rat)]; exact Rat.le_refl) (Rat.le_trans this ?_)
      exact eq_le (half _ _ (Rat.ne_of_gt N))
    have u := Rat.le_of_lt (Rat.inv_pos.2 N)
    have v := Rat.mul_le_mul_of_nonneg_right h1 u
    have x := Rat.mul_nonneg (@nn p) u
    rw [show (1.01 : Rat) = 101 / 100 by decide +kernel]
    generalize ((Ctx.nblk (2 * C.P.lam) : Nat) : Rat) * p * p / (2 * 2 ^ C.P.lam * 2 ^ C.P.lam) = r at *
    simp only [Rat.div_def _ (2 ^ _)] at *
    grind
  · simp only [Ctx.ideal, Ctx.generic]
    split
    · refine ow_aes nn N ?_
      rename_i e
      show (2 : Rat) ^ s.params.lam ≤ _ * ((if s.params.lam = 128 then 2 ^ 128 else 2 ^ 128 * (2 ^ 128 - 1) : Nat) : Rat)
      clear e h N a C T; cases s <;> decide +kernel
    · have h := cast (h (by simpa using ‹¬(!C.P.em) = true›))
      rw [Rat.natCast_mul, Rat.natCast_pow 2 C.P.lam] at h
      have h : 4096 * (p : Rat) ≤ 2 ^ C.P.lam := h
      have z := @nn p
      rw [ite_eq_left (by grind)]
      exact ow_em z N h

end Faest

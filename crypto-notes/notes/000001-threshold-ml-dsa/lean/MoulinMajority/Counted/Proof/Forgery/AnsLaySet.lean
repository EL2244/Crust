import MoulinMajority.Counted.Proof.Forgery.AnsLayEnd
import MoulinMajority.Counted.Proof.Forgery.AnsLayLive
open Cost MoulinMajority.Counted.Programs
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option exponentiation.threshold 2100
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Forgery.Ans
open Cost.Val Cost.Circuit Cost.Circuit.Ab' Cost.Circuit.Lazy
variable {L : Lent} {a g b u : ℕ} {X Y Y₁ Y₂ Y₃ : Ab'} {t₁ t₂ t₃ : Shape} {C : Val} {l : ℕ → ℕ} {s₀ s₁ s₂ : ℕ}

theorem set_short (h : u ≤ 6656) : Gt' L a g (.pair Ans.rest setX) (node (node (kn (num 9)) (Ab'.nat u 0)) Y) (node (Ab'.nat u 0) zero) 35 := by
  have test := gt_comp (h' := gt_pair (h := gt_comp (h' := (inferInstance : Gt' L a g (.pair Ans.rest (.num 6656))
    (node (node (kn (num 9)) (Ab'.nat u 0)) Y) _ _)) (h := gt_dead h)) (h' := gt_num (i := 1))) (h := gt_eq₂ (h := ⟨rfl⟩))
  refine (gt_pair (h := inferInstance) (h' := gt_ite (h := test) (h' := branch_zero))).le ?_
  rw [no_slack (by simp +ground only []; omega)]
  simp +ground only []; omega
theorem flag_zero : Gt' L a g flag (node X zero) zero 7 := Gt'.le (Gt'.into inferInstance (.refl _)) (by decide)
instance (priority := 1200) siz_span {i w : ℕ} : Siz (Ab'.span i w) (max (w + 1) 3) := ⟨le_rfl⟩
abbrev setAb (u : ℕ) (Y₁ Y₂ Y₃ : Ab') (C : Val) : Ab' :=
  node (node (kn (num 9)) (Ab'.span 6657 u)) (node Y₁ (node Y₂ (node Y₃ (tb C (reg 2049)))))
theorem set_long (h : 6657 ≤ u) : ∃ f, Tot L a g setX (setAb u Y₁ Y₂ Y₃ C) 2049 0 f (fun _ => 0) (fun n => 6663 + min n 2050 + 2 * a) ∧
    ∀ n, f n ≤ u - 6656 + u / 2 ^ 60 + min n 2050 + 80 := by
  have test : Gt' L a g (ap .eq (ap .shr Ans.rest (.num 6656)) (.num 1)) (setAb u Y₁ Y₂ Y₃ C) (Ab'.nat 1 1) _ :=
    Gt'.into inferInstance (span_in le_rfl)
  have key : Gt' L a g (.pair (.comp .snd (.comp .snd (.comp .snd .snd))) (ap .low Ans.rest (.num 6657))) (setAb u Y₁ Y₂ Y₃ C)
      (node (tb C (reg 2049)) (reg 6657)) _ := Gt'.into inferInstance (nodes (.refl _) (span_reg (min_le_right ..)))
  obtain ⟨F, N, h1, h2⟩ := tot_gate test (tot_get key (by decide)) (by decide)
  refine ⟨_, ⟨F, N, h1, fun d n e => (h2 d n e).trans (add_le_add le_rfl (Nat.mul_le_mul_right a ?_))⟩, fun n => ?_⟩
  · simp +ground only []; omega
  · simp +ground only []; generalize min n 2050 = m; omega
theorem set_has (h : 6657 ≤ u) : (setAb u (around t₁) (around t₂) (around t₃) C).Has
    (.node (site 0 u 0 0) (.node t₁ (.node t₂ (.node t₃ (.table C (.bits 2049)))))) :=
  ⟨trivial, ⟨trivial, rfl, u, ⟨by omega, h⟩, le_rfl, rfl⟩, trivial, around_has t₁, trivial, around_has t₂, trivial, around_has t₃,
    _, rfl, reg_bits (by decide) le_rfl⟩
theorem lays_keyH (r : Row l 0 [s₀, s₁, s₂, 3408, 3, 7753, 0, 0, 2, 1, 1, 16, 2879, 960, 1, 6657]) :
    Lays l false b (.node t₁ (.node t₂ (.node t₃ (.table C (.bits 2049))))) keyH 0 := fun a _ g u v w => by
  by_cases c : u ≤ 6656
  · have := flag_zero (L := lends false) (a := a) (g := g) (X := Ab'.nat u 0)
    refine (tot_after (set_short c) (nz_topLive (k := 2049) (nz_no flag_zero (nz_keep inferInstance (by decide))) (Gt'.sh inferInstance)
      Nat.size_pow (by decide) (by decide)).tot).row ⟨trivial, ⟨trivial, rfl, string_has u⟩, around_has _⟩ r (by decide) (W := 2049) rfl
      fun n p h1 h2 => ?_
    simp +ground only [sponge]
    refine ⟨by omega, ?_, by omega⟩
    split_ifs <;> omega
  · obtain ⟨f, h, hf⟩ := set_long (L := lends false) (a := a) (g := g) (Y₁ := around t₁) (Y₂ := around t₂) (Y₃ := around t₃) (C := C) (not_le.1 c)
    refine (tot_with (X := Ab'.span 6657 u) (nz_top (k := 2049) (nz_ite (nz_flag (by decide))
      ((nz_rest (k := 1) (by decide) (by decide)).le (w' := 2048) (s' := 0) le_rfl le_rfl fun _ => ⟨le_rfl, le_rfl, le_rfl⟩)
      (nz_keep inferInstance (by decide)) (by decide)) Nat.size_pow (by decide) (by decide)) inferInstance h).row (set_has (not_le.1 c)) r (by decide)
      (W := 2049) rfl fun n p h1 h2 => ?_
    have := hf (max 2 (max (if n ≤ 1 then 0 else n + 1) 0))
    simp +ground only [sponge]
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs at * <;> omega
theorem lays_sisH (r : Row l 0 [s₀, s₁, s₂, 1204, 3, 7753, 0, 0, 2, 1, 1, 0, 2100, 960, 1, 6657]) :
    Lays l true b (.node t₁ (.node t₂ (.node t₃ (.table C (.bits 2049))))) sisH 0 := fun a _ g u v w => by
  by_cases c : u ≤ 6656
  · refine (tot_after (set_short c) (nz_no flag_zero (nz_ask gt_id)).tot).row ⟨trivial, ⟨trivial, rfl, string_has u⟩, around_has _⟩ r (by decide)
      (W := 2049) rfl fun n p h1 h2 => ?_
    simp +ground only [sponge]
    refine ⟨by omega, ?_, by omega⟩
    split_ifs <;> omega
  · obtain ⟨f, h, hf⟩ := set_long (L := lends true) (a := a) (g := g) (Y₁ := around t₁) (Y₂ := around t₂) (Y₃ := around t₃) (C := C) (not_le.1 c)
    refine (tot_with (X := Ab'.span 6657 u) (nz_ite (w := 2050) (s := 2050) (nz_flag (by decide))
      ((nz_top (k := 2049) (nz_rest (k := 1) (by decide) (by decide)) Nat.size_pow (by decide) (by decide)).le (by decide) (by decide)
        fun _ => ⟨le_rfl, le_rfl, le_rfl⟩)
      ((nz_ask (w := u) (s := 0) (gt_id.into (span_in le_rfl))).le (by decide) (by decide) fun _ => ⟨le_rfl, le_rfl, le_rfl⟩) (by decide))
      inferInstance h).row (set_has (not_le.1 c)) r (by decide) (W := 2049) rfl fun n p h1 h2 => ?_
    have := hf (max 2 (max (if n ≤ 1 then 0 else n + 1) 0))
    simp +ground only [sponge]
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs at * <;> omega
end MoulinMajority.Counted.Forgery.Ans

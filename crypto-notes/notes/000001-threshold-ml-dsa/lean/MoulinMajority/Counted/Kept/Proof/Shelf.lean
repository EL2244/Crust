import MoulinMajority.Counted.Kept.Proof.ShelfLay
import MoulinMajority.Counted.Kept.Proof.ShelfValue
import MoulinMajority.Counted.Proof.Forgery.Plan
open Cost MoulinMajority.Counted.Programs
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Kept
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Forgery Cost.Circuit Cost.Circuit.Ab' MoulinMajority.Counted.Forgery.Ans
open MoulinMajority.Counted.Programs (Shelf)
namespace Gen
variable {low : Bool} {a g b p : ℕ} {c : ℕ → ℕ} {t : List ℕ} {N S : Val} {T : Shape}

abbrev carryAt (p : ℕ) : Shape := .node (.node (.cell p nought' nought') (.bits 1)) (.bits 552)
theorem span_eq {s : Shape} (h : (Ab'.span p p).Has s) : s = .cell p nought' nought' := by
  obtain ⟨_, h1, h2, rfl⟩ := h; rw [le_antisymm h2 h1.2]
theorem carry_eq {s : Shape} (h : (carryAb p).Has s) : s = carryAt p := by
  rw [live_node h, live_node h.2.1, span_eq h.2.1.2.1, span_eq h.2.1.2.2, span_eq h.2.2]; rfl
theorem carry_has (h : 1 ≤ p) : (carryAb p).Has (carryAt p) :=
  ⟨trivial, ⟨trivial, ⟨p, ⟨h, le_rfl⟩, le_rfl, rfl⟩, span_bits le_rfl le_rfl le_rfl⟩, span_bits (by decide) le_rfl le_rfl⟩
theorem steps_laid : ∃ p, 1 ≤ p ∧ p ≤ 513 ∧ ∀ m, ∃ r ∈ lay bare a g step (stepIn m (if m = 0 then nought' else carryAt p)),
    r.out = .node (carryAt p) r.out.right ∧ r.pre + (r.back .all).1 ≤ 1717 := by
  have blk : (Ab'.span 1088 1088).Has (.bits 1088) := span_bits (by decide) le_rfl le_rfl
  obtain ⟨x, x1, x2, x3⟩ := (gt_first (L := bare) (a := a) (g := g) (i := 0)).out (stepIn 0 nought') ⟨trivial, ⟨trivial, rfl, blk⟩, trivial, rfl, rfl⟩
  obtain ⟨p, p1, p2, e⟩ := x2.2.1.2.1.2.1
  refine ⟨p, p1.1, p2, fun m => ?_⟩
  split_ifs with h
  · subst h
    refine ⟨x, x1, ?_, (x3 _).trans (by decide)⟩
    rw [← carry_eq (p := p) ⟨x2.2.1.1, ⟨x2.2.1.2.1.1, ⟨p, ⟨p1.1, le_rfl⟩, le_rfl, e⟩, x2.2.1.2.1.2.2⟩, x2.2.1.2.2⟩]
    exact live_node x2
  · obtain ⟨y, y1, y2, y3⟩ := (gt_later (L := bare) (a := a) (g := g) (i := m) (p := p)).out (stepIn m (carryAt p))
      ⟨trivial, ⟨trivial, rfl, blk⟩, trivial, carry_has p1.1, rfl⟩
    exact ⟨y, y1, by rw [← carry_eq y2.2.1]; exact live_node y2, y3 _⟩
theorem end_laid (r : Row c 3 t row) (hb₀ : 1 ≤ b) (hb : b ≤ 300) (ha : b ≤ a) (hp₀ : 1 ≤ p) (hp : p ≤ 513) {y z i j : ℕ}
    (hy : y.size = 8 * i + 1) (hz : z.size = 8 * j + 1) (h : blocks y + blocks z ≠ 0) :
    ∃ x ∈ lay (lanes low a 0 2 (.table S (.bits 268435457))) a g fin
      (endShape 0 y z (if blocks z = 0 then nought' else carryAt p) (.node (.table N (.bits b)) T)),
      ∀ d, x.pre + (x.back d).1 + 3 ≤ ends c a g 3 ((top y).size + (top z).size) (y.size + z.size) (perms 3 d) := by
  have y0 : y ≠ 0 := by rintro rfl; simp at hy
  have z0 : z ≠ 0 := by rintro rfl; simp at hz
  have has {C : Ab'} {s : Shape} (hc : C.Has s) : (finAb N b y.size z.size (top y).size (top z).size C (around T)).Has
      (endShape 0 y z s (.node (.table N (.bits b)) T)) :=
    ⟨trivial, ⟨trivial, rfl, trivial, rfl, trivial, span_bits (top_pos y0) (top_pos y0) le_rfl, span_bits (top_pos z0) (top_pos z0) le_rfl⟩,
      trivial, hc, trivial, ⟨_, rfl, span_bits hb₀ hb₀ le_rfl⟩, around_has T⟩
  have u1 := top_le y; have v1 := top_le z; have u2 := size_top y; have v2 := size_top z
  have s1 : y.size.size ≤ (y.size + z.size).size := Nat.size_le_size (Nat.le_add_right ..)
  have s2 : z.size.size ≤ (y.size + z.size).size := Nat.size_le_size (Nat.le_add_left ..)
  have e1 : blocks y = (y.size - 1) / 1088 := rfl
  have e2 : blocks z = (z.size - 1) / 1088 := rfl
  have s3 : y.size ≤ 193 → y.size.size ≤ 8 := fun q => Nat.size_le.2 (by omega)
  generalize (top y).size = u at *; generalize (top z).size = v at *; generalize y.size = i' at *; generalize z.size = j' at *
  by_cases tied : i' = 113 ∧ j' = 1121
  · obtain ⟨rfl, rfl⟩ := tied
    obtain rfl : u = 113 := by omega
    obtain rfl : v = 33 := by omega
    obtain ⟨n, n1, n2⟩ := mid_yes (L := lanes low a 0 2 (.table S (.bits 268435457))) (a := a) (g := g) (N := N) hb
    rw [if_neg (by omega)]
    exact ends_near r hb ha (by decide) (by decide) (by decide) (gt_long hp₀ hp v1) n1 (by simp +ground only []; omega) (has (carry_has hp₀))
  obtain ⟨n, n1, n2⟩ := mid_no hb u1 v1 (tie_no (L := lanes low a 0 2 (.table S (.bits 268435457))) (a := a) (g := g) (N := N) tied)
  have s4 : i' = 113 → i'.size = 7 := by rintro rfl; decide +kernel
  split_ifs with m
  · exact ends_far r hb ha (by omega) u1 v1 (gt_brief v1 (by omega)) n1 (by split_ifs at n2 <;> omega) (has rfl)
  by_cases near : i' ≤ 193 ∧ j' ≤ 25337
  · exact ends_near r hb ha near.1 near.2 (by omega) (gt_long hp₀ hp v1) n1 (by have := s3 near.1; split_ifs at n2 <;> omega) (has (carry_has hp₀))
  · exact ends_far r hb ha near u1 v1 (gt_long hp₀ hp v1) n1 (by split_ifs at n2 <;> omega) (has (carry_has hp₀))
end Gen
variable {G : Setup} {E : Library} {c : ℕ → ℕ} {b : ℕ} {below : Bool} {a₀ a₁ a₂ a₄ : Code} {shelf : Programs.Shelf G} {rho : Shared.Gauss.Key} {A : Mat}
  {set : Chain.Cover} {v : Val}

theorem serves_genS (hb : 1 ≤ b) (hb' : b ≤ 300) (h : Reads shelf rho A set b v)
    (r : Row c 3 [1717, 2] [19273, 0, 7, 525, 3, 1, 1, 899, 1274, 1731, 2, 2, 4882, 1088, 1]) :
    Serves G E c b below 3 chainS (Ans.dispatch a₀ a₁ a₂ Ans.genS a₄) (upForm b) v := by
  obtain ⟨i, j, l, t₁, t₂, t₃, h₁, -, -, rfl⟩ := h
  intro a ha g
  rw [if_neg (by decide)]
  have cN : Ans.cells 300 t₁.snd t₁.snd := ⟨rfl, fun k => let ⟨n, p, q⟩ := h₁.1.2.2.1 k; ⟨n, p, q.trans hb'⟩⟩
  obtain ⟨p, p1, p2, st⟩ := Gen.steps_laid (a := a) (g := g)
  obtain ⟨o, o1, o2, o3⟩ : Flows bare a g (.comp .fst .snd) (.node (.table t₁.snd (.bits b)) (.node (.table t₂.snd (.bits (2 ^ 28 + 1)))
    (.node (.known (Data.code (rho, A))) (.table t₃.snd (.bits 2049))))) (.table t₂.snd (.bits (2 ^ 28 + 1))) fun _ => 3 := flows_snd.comp flows_fst
  have o4 : o.pre ≤ 3 := le_of_add_le_left (o3 .none)
  rw [show 2 ^ 28 + 1 = 268435457 by norm_num] at o2
  refine ⟨o, o1, fun m => if m = 0 then nought' else Gen.carryAt p, rfl, fun m => ⟨?_, ?_⟩, fun v x y z hv => ?_⟩
  · beta_reduce
    split_ifs
    · decide
    · have := (Gen.carry_has p1).whole
      simp only [rd, txt, Need.fst, Need.snd, Need.cut] at this; omega
  · obtain ⟨x, x1, x2, x3⟩ := st m
    exact ⟨x, x1, x2, by rw [r.takes]; exact Nat.add_le_add_right x3 _⟩
  obtain ⟨rfl, rfl, u, u', rfl, rfl⟩ := calls_g hv
  intro m ℓ hm
  have hm' : blocks (Cost.pack u) + blocks (Cost.pack u') ≠ 0 := by rwa [show blocks 0 = 0 from rfl, Nat.zero_add] at hm
  rw [o2]
  refine ⟨?_, fun w _ => ?_⟩
  · obtain ⟨x, x1, x2⟩ := Gen.end_laid (low := below) (g := g) (S := t₂.snd) (N := t₁.snd) r hb hb' ha p1 p2 (size_pack u) (size_pack u') hm'
    refine ⟨x, x1, fun d => ?_⟩
    have := x2 d
    rw [show (top 0).size = 0 from rfl, show Nat.size 0 = 0 from rfl, Nat.zero_add, Nat.zero_add]; beta_reduce; omega
  · obtain ⟨k, k1, k2⟩ := Gen.link (E := E) (S := t₂.snd) (t := pair (Data.code (rho, A)) t₃.snd) cN (pack_ne u) (pack_ne u') hm' w
    exact ⟨k, k1, k2.trans dispatch_g.symm⟩
end MoulinMajority.Counted.Kept

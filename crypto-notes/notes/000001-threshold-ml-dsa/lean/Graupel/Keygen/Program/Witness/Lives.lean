import Graupel.Keygen.Program.Witness.Spec
import Graupel.Keygen.Program.Proof.Gives
import MoulinUnaided.Witness.Joined
/-! # The program has 14 rounds, and it passes with true rows when all cells hold -1 -/
noncomputable section
namespace Graupel.Keygen.Program.Witness
open Classical Finset Layout
open Moulin (Fp)
open Moulin.Engine (Setup Scene Results Var)
open MoulinUnaided.Engine.Witness (All Runs Plain Halts InRun truly fresh)
variable {G : Setup} {τ V : ℕ → Fp}
attribute [local irreducible] shown forms

/-! ## True values -/
theorem truly_of (one : τ one = 1) (products : ∀ a b, (a / 16384, b / 16384) ∈ pairs → a % 16384 = b % 16384 → τ (prod a b) = τ a * τ b)
    (h : Openings τ V) : Truly τ V := by
  have meets {a b} (m : Meets a b) : τ (prod a b) = τ a * τ b := by
    obtain ⟨j, hj, j1, -, e⟩ := m
    have : pairs.idxOf (a / 16384, b / 16384) = j := by unfold prod at e; omega
    exact products a b (List.idxOf_lt_length_iff.1 (by rw [this, pairs_len]; exact hj)) j1.1
  have line {l i} (hl : l ∈ order) (hi : i < l.len) : told V l i = value V l i τ - (l.mask i).elim 0 cell τ := h _ _ (forms_at V hl hi)
  refine ⟨⟨one, products, fun a s => ?_, fun hl hi e => by rw [line hl hi, e]; rfl, fun i hi => ?_⟩,
    fun c hc => (line (by decide) hc).trans (sub_zero _), fun x hx => (line (by decide) hx).trans (sub_zero _)⟩
  · have := source_shown s
    rw [← meets (meets_source s).1]
    exact h _ (cell _) (by
      rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 this).1), List.getElem?_map, this]; rfl)
  · rw [line (by decide) hi]
    simp only [value, cube, Line.mask, Option.elim, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, cell,
      meets (meets_twin (t := 153728 + i) (by omega)), line (l := .trits) (by decide) hi,
      meets (meets_trit (t := 153728 + i) (by omega) (by omega))]
    ring
theorem came_openings (τ : ℕ → Fp) : Openings τ ((came τ 14).getD · 0) := fun i f e => by
  have a := congrArg (·[i]?) (came_eq τ 14 le_rfl)
  rw [show before (14 + 4) = order from before_last] at a
  simp only [List.getElem?_map, e, Option.map_some] at a
  simp only [List.getD_eq_getElem?_getD, a, Option.getD_some]
/-- The opened values when all cells hold -1. -/
def minus (i : ℕ) : Fp := (came (places fun _ => -1) 14).getD i 0
/-- These values are true, and they pass all tests, since all bits are 0. -/
theorem minus_passes : Truly (places fun _ => -1) minus ∧ Tests minus := by
  have T : Truly (places fun _ => -1) minus := truly_of (places_one _) (places_prod _) (came_openings _)
  have h := T.toOpened
  have sq1 {a} (s : Source a) : sq minus a = 1 := by rw [h.sq a s, places_low _ (meets_source s).2]; ring
  have S : Squares minus := fun a s => by rw [sq1 s]; exact ⟨IsSquare.one, one_ne_zero⟩
  have good (c) (hc : c < 6) : told minus .good c = 1 := by
    rw [T.good c hc, h.good S hc, if_pos]
    rw [numeral, sum_eq_zero fun j hj => ?_]
    · decide
    have s : Source (free (163200 + 44 * c + j)) := .inr ⟨_, by have := mem_range.1 hj; omega, rfl⟩
    have : bitOf minus c j (places fun _ => -1) = 0 := by
      simp only [bitOf, bit, Pi.smul_apply, Pi.add_apply, smul_eq_mul, unit, cell, h.one, sq1 s, Moulin.Proof.Wit.root_one,
        places_low _ (meets_source s).2]
      ring
    rw [bitsOf, this, if_neg zero_ne_one, mul_zero]
  refine ⟨T, S, fun n => ⟨fun _ i hi => ?_, fun _ => ⟨fun c hc => .inr (good c hc), ?_⟩⟩⟩
  · rw [h.cubes i hi, places_low _ ((twin_lt (by omega) (by decide)).trans (by decide))]
    exact ⟨⟨_, rfl⟩, by decide +kernel⟩
  · rw [goods, List.filter_eq_self.2 fun c hc => decide_eq_true (good c (List.mem_range.1 hc))]; decide
theorem Same.passes_at {W : ℕ → Fp} {n : ℕ} (h : Same (before (n + 1)) V W) (p : Passes W n) : Passes V n := by
  refine ⟨?_, ?_⟩ <;> rintro rfl
  · exact fun i hi => h.told .cubes (by decide) i hi ▸ p.1 rfl i hi
  · have e := h.told .good (by decide)
    rw [goods, List.filter_congr fun c hc => by rw [e c (List.mem_range.1 hc)]]
    exact ⟨fun c hc => e c hc ▸ (p.2 rfl).1 c hc, (p.2 rfl).2⟩

/-! ## The rounds -/
theorem forms_sub {n : ℕ} (lo : 4 ≤ n) (hi : n < 18) {f} (hf : f ∈ forms V (rounds n)) : f ∈ forms V order := by
  unfold forms at hf ⊢
  obtain ⟨l, hl, hf⟩ := List.mem_flatMap.1 hf
  exact List.mem_flatMap.2 ⟨l, List.mem_flatMap.2 ⟨n, List.mem_range'_1.2 ⟨lo, hi⟩, hl⟩, hf⟩
theorem steps_clear (t : Moulin.Engine.Task G) : ∀ f n say y, 4 ≤ n → n + f ≤ 18 →
    All (fun f => ∀ p c, (layout t).Shown t p c → f.1 (.inr (p, c)) = 0) (steps (G := G) f n say y)
  | 0, _, _, _, _, _ => trivial
  | f + 1, n, say, y, lo, hi => by
    rw [steps]
    refine ⟨List.forall_mem_map.2 fun g hg p c s => ite_eq_right_iff.2 fun _ => forms_clear (forms_sub lo (by omega) hg) s, fun _ => ?_⟩
    dsimp only
    split_ifs
    exacts [steps_clear t f _ _ _ (by omega) (by omega), trivial]
theorem steps_runs : ∀ f n say y, Runs (steps (G := G) f n say y) f
  | 0, _, _, _ => fun _ => rfl
  | f + 1, n, say, y => by
    rw [steps]
    refine ⟨f.succ_pos, fun _ => ?_⟩
    dsimp only
    split_ifs
    exacts [steps_runs f .., nofun]
theorem plain {t : Moulin.Engine.Task G} (h : t.new ⊆ t.old) : Plain t (layout t) 14 := by
  refine ⟨fun cells g => ?_, ⟨by omega, fun cells g => ?_⟩, fun n => absurd h n⟩ <;> simp only [layout] <;> split_ifs
  exacts [steps_clear t _ _ _ _ le_rfl le_rfl, trivial, steps_runs .., nofun]
/-- On true values the program follows the list came, and so it ends in outputs if the tests pass on that list. -/
theorem steps_live (t : Moulin.Engine.Task G) {z : Cells} (T : Tests ((came (places z) 14).getD · 0)) (g y) : ∀ f m say h, m + f = 14 →
    (truly ((layout t).exact z) g y (steps (G := G) f (m + 4) say (came (places z) m)) h).1 =
      some ⟨[], listed (form ∘ kept ((came (places z) 14).getD · 0))⟩
  | 0, _, _, _, rfl => rfl
  | f + 1, m, say, h, e => by
    have told (V) : ((forms V (rounds (m + 4))).map form).map (fun f => f.on ((layout t).exact z) + f.2) =
        (forms V (rounds (m + 4))).map (· (places z)) := (List.map_map ..).trans (List.map_congr_left fun f hf =>
      Function.comp_apply.trans (form_on t (forms_mem (List.mem_append_right _ (forms_sub (by omega) (by omega) hf))) z))
    rw [steps, truly]
    dsimp only
    rw [told, List.take_of_length_le (List.length_map _).le, ← came, if_pos (Same.passes_at (came_same _ (n := m + 1) (by omega)) (T.2 _))]
    exact steps_live t T g y f (m + 1) _ _ (by omega)
/-- The outputs when all cells hold -1. -/
def outputs : Results := ⟨[], listed (form ∘ kept minus)⟩
theorem gives_outputs (t : Moulin.Engine.Task G) (D : Scene G) (g x) (e : D.L = layout t) (hz : fresh D x = fun _ => -1) :
    (MoulinUnaided.Engine.Witness.ran D g x).1 = some outputs := by
  have run (cells g) (h : ∀ p c, (layout t).Shown D.t p c → cells p c = -1 * -1) :
      (layout t).run cells g = steps 14 4 t.to.isSome (came (places fun _ => -1) 0) := by
    have : (shown.map fun a => cells (.ofNat 192 (a / 16384 - 95)) (.ofNat 16384 a)) = came (places fun _ => -1) 0 :=
      List.map_congr_left fun a ha => by
        have := shown_iff.1 ha
        rw [h _ _ (show _ ∈ shown by convert ha; simp only [Fin.val_ofNat]; omega), places, if_neg (by omega), if_pos (by unfold one; omega)]
    simp only [layout, this]
    exact if_pos fun a s => by rw [(came_same _ (Nat.zero_le _)).sq a s]; exact minus_passes.2.1 a s
  simp only [MoulinUnaided.Engine.Witness.ran, hz, e, Moulin.Engine.program]
  rw [run _ _ fun _ _ s => by exact if_pos s]
  exact steps_live t minus_passes.2 _ _ 14 0 _ _ rfl
theorem lives (t : Moulin.Engine.Task G) (D : Scene G) (g x) (e : D.L = layout t) (hz : fresh D x = fun _ => -1) : ¬ Halts D g x :=
  fun c => Option.some_ne_none _ ((gives_outputs t D g x e hz).symm.trans c)

/-! ## The rows -/
/-- No output reads an opened square, so shares that sum to the true values at all other cells sum to all rows of a draw. -/
theorem rows_true {D : Scene G} (e : D.L = layout D.t) (old : D.t.old.Nonempty) {σ : Moulin.Engine.Party G → Var → Fp}
    (h : ∀ v, InRun D.L v → (∀ p c, v = .inr (p, c) → ¬ D.L.Shown D.t p c) → ∑ j ∈ D.t.old, σ j v = D.L.exact (fun _ => -1) v) :
    ∃ d ∈ Whole.Drawn.law.support, ∑ j ∈ D.t.old, held (unlisted (outputs.held.map (D.share j (σ j)))) = d.whole := by
  refine ⟨_, laws ▸ (PMF.mem_support_map_iff ..).2 ⟨picks minus (places fun _ => -1), PMF.mem_support_uniformOfFintype _, rfl⟩, ?_⟩
  simp only [outputs, unlisted_map, Function.comp_apply]
  rw [← minus_passes.1.whole minus_passes.2, ← held_sum]
  refine congrArg _ (funext fun o => ?_)
  rw [Finset.sum_apply, MoulinUnaided.Engine.Witness.Calm.sum_share D old, ← form_on D.t (kept_mem o), ← e,
    MoulinUnaided.Engine.Witness.Calm.on_congr fun v hv => (Finset.sum_apply v _ σ).trans (h v ?_ ?_)]
  · simp only [e, InRun, layout, List.length_map, pairs_len]
    rcases v with x | x <;> exact not_not.1 fun c => hv (if_neg c)
  · intro p c q s
    rw [e] at s
    exact hv (q ▸ ite_eq_right_iff.2 fun _ => Clear.unread (kept_clear o) s)
end Graupel.Keygen.Program.Witness

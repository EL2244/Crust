import Refine.LargeEngine.Statement.Folded
import Refine.LargeEngine.Proof.Layout
/-! # The levels leave one entry -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Rust large_engine Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program

theorem upTo_all {l : List ℕ} (h : ∀ b ∈ l, 1 ≤ b) {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ l.prod) : l.foldl upTo n = 1 := by
  induction l generalizing n with
  | nil => simp at h2 ⊢; omega
  | cons b l ih =>
    have hb := h b (by simp)
    refine ih (fun c hc => h c (by simp [hc])) ((Nat.le_div_iff_mul_le hb).2 (by omega)) (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb).2 ?_))
    rw [List.prod_cons, mul_comm] at h2
    rw [Nat.succ_mul]; omega

/-- The lengths after one level. -/
theorem taken {P : Plan} {pts : List Vector} {me l : ℕ} {ρ : Ring} {S : Sided ρ} {sums : Grid} {g : Common.Bytes} {y : Bool × Sided ρ}
    (e : S.takeLevel P pts me l sums g = some y) (h : S.y.length = S.s.length) : let L := layout P.steps.val ρ
    y.2.s.length = upTo S.s.length L.blocks[l]! + (if l = 0 then upTo L.stars L.blocks[l]! else 0) + (if l + 1 = L.stay then L.each * L.width else 0) ∧
    y.2.y.length = y.2.s.length ∧ (l + 1 = L.stay ∨ S.rows.groups = [] → y.2.rows.groups = []) := by
  obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 e
  dsimp only
  split_ifs <;> simp [Sided.fold, Sided.spreadStars, Sided.weigh, Sided.spreadGroups, basisAt, List.length_flatMap, Nat.add_assoc, *] <;>
    rintro (c | c) <;> omega

theorem layout_tail (l : List Step) (ρ : Ring) : let L := layout l ρ
    L.stay = 1 ∧ L.blocks.drop 1 = least (1 + upTo L.stars L.blocks[0]! + L.each * L.width) ∨
    L.stay = 2 ∧ L.blocks.drop 2 = least (upTo (1 + upTo L.stars L.blocks[0]!) L.blocks[1]! + L.each * L.width) := by
  unfold layout
  dsimp only
  split
  · exact .inr ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩

theorem oneLeft_holds : OneLeft := fun W P pts me ρ test g S hP e => by
  intro n hs
  obtain ⟨-, -, h1, h3, h4, -, -, -, -, -, -, h5⟩ := Build.layouts_holds W P ρ hP.toShaped hP.mass
  obtain ⟨x, -, e⟩ := Option.map_eq_some_iff.1 e
  have s0 : (S 0).s.length = 3 ∧ (S 0).y.length = (S 0).s.length := by rw [← e]; exact ⟨rfl, rfl⟩
  set L := layout P.steps.val ρ with hL
  have hn : n = L.blocks.length := rfl
  clear_value n
  have step : ∀ l < n, (S l).y.length = (S l).s.length → (S (l + 1)).s.length = upTo (S l).s.length L.blocks[l]! +
      (if l = 0 then upTo L.stars L.blocks[l]! else 0) + (if l + 1 = L.stay then L.each * L.width else 0) ∧
      (S (l + 1)).y.length = (S (l + 1)).s.length ∧ (l + 1 = L.stay ∨ (S l).rows.groups = [] → (S (l + 1)).rows.groups = []) := fun l hl h => by
    obtain ⟨sums, g, ok, e⟩ := hs l hl
    exact taken e h
  have same : ∀ l ≤ n, (S l).y.length = (S l).s.length := fun l hl => by
    induction l with
    | zero => exact s0.2
    | succ l ih => exact (step l hl (ih (by omega))).2.1
  have late : ∀ k, L.stay + k ≤ n → 1 ≤ L.stay → (S L.stay).rows.groups = [] →
      (S (L.stay + k)).s.length = ((L.blocks.drop L.stay).take k).foldl upTo (S L.stay).s.length ∧ (S (L.stay + k)).rows.groups = [] :=
    fun k hk h1 h0 => by
      induction k with
      | zero => exact ⟨rfl, h0⟩
      | succ k ih =>
        obtain ⟨p1, -, p3⟩ := step (L.stay + k) hk (same _ (by omega))
        have lt : k < (L.blocks.drop L.stay).length := by simp only [List.length_drop]; omega
        refine ⟨?_, p3 (.inr (ih (by omega)).2)⟩
        rw [List.take_succ_eq_append_getElem lt, List.foldl_concat, ← (ih (by omega)).1, List.getElem_drop, ← getElem!_pos]
        exact p1.trans (by rw [if_neg (by omega), if_neg (by omega)]; rfl)
  have one : upTo 3 L.blocks[0]! = 1 := by
    refine Nat.div_eq_of_lt_le (by omega) (by omega)
  have key : 1 ≤ L.stay ∧ (S L.stay).rows.groups = [] ∧ 1 ≤ (S L.stay).s.length ∧ L.blocks.drop L.stay = least (S L.stay).s.length := by
    rcases layout_tail P.steps.val ρ with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← hL] at e1 e2 <;> rw [e1] at h4 ⊢
    · obtain ⟨p1, -, p3⟩ := step 0 (by omega) s0.2
      have p1 : (S 1).s.length = upTo (S 0).s.length L.blocks[0]! + upTo L.stars L.blocks[0]! + L.each * L.width := by
        rw [p1, if_pos rfl, if_pos e1.symm]
      rw [s0.1, one] at p1
      exact ⟨le_rfl, p3 (.inl e1.symm), by omega, p1 ▸ e2⟩
    · obtain ⟨p0, -, -⟩ := step 0 (by omega) s0.2
      obtain ⟨p1, -, p3⟩ := step 1 (by omega) (same 1 (by omega))
      have p0 : (S 1).s.length = upTo (S 0).s.length L.blocks[0]! + upTo L.stars L.blocks[0]! := by
        rw [p0, if_pos rfl, if_neg (by omega)]; rfl
      have p1 : (S 2).s.length = upTo (S 1).s.length L.blocks[1]! + L.each * L.width := by rw [p1, if_neg (by omega), if_pos e1.symm]; rfl
      rw [p0, s0.1, one] at p1
      have b1 := h1 L.blocks[1]! (by rw [getElem!_pos _ 1 h4]; exact List.getElem_mem _)
      have : 1 ≤ upTo (1 + upTo L.stars L.blocks[0]!) L.blocks[1]! := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
      exact ⟨by omega, p3 (.inl e1.symm), by omega, p1 ▸ e2⟩
  obtain ⟨k1, k2, k3, k4⟩ := key
  obtain ⟨p1, p2⟩ := late (n - L.stay) (by omega) k1 k2
  rw [show L.stay + (n - L.stay) = n by omega] at p1 p2
  rw [List.take_of_length_le (by simp only [List.length_drop]; omega),
    upTo_all (fun b hb => by have := h1 b (List.mem_of_mem_drop hb); omega) k3 (k4 ▸ h5 _)] at p1
  exact ⟨p1, (same n le_rfl).trans p1, p2⟩

end Refine.LargeEngine

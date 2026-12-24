import DepthBound.Final
import DepthBound.Fourier
/-! Theorem 1 for attackers that add the oracle's values to their answer registers. -/
open Finset Classical Matrix
noncomputable section
namespace DepthBound

variable {Pos X Sym Dg Y Last Wit M : Type} {h R n : ℕ} [Fintype Pos] [Fintype X] [Fintype Y] [AddCommGroup Y] [Fintype M]
  {F : Format Pos X Sym Dg Y h R} {P : Iop F Last Wit} (A : Attacker M X Y n) (log : M → Finset (X × Y))
  {T D q : ℕ} {p ε : ℝ}

theorem four_ne {v : St M X Y n → ℂ} {w : St M X Y n} (k : (four *ᵥ v) w ≠ 0) : ∃ w', w'.1 = w.1 ∧ v w' ≠ 0 := by
  rw [four_ap] at k
  obtain ⟨η, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero k
  exact ⟨(w.1, w.2.1, η), rfl, (mul_ne_zero_iff.1 k).2⟩

namespace Attacker
theorem state_free (k : A.Queries 0) (H H' : X → Y) : ∀ t ≤ A.S, A.state H t = A.state H' t
  | 0, _ => rfl
  | t + 1, l => by
    have z : ∀ m, A.wid t m = 0 := fun m => sum_eq_zero_iff.1 (Nat.le_zero.1 (k m)) t (mem_range.2 l)
    rw [state, state, state_free k H H' t (by omega)]
    congr 1
    funext w
    simp [batch, z]
theorem core_final : A.core.final = fun H => four *ᵥ A.final H := funext fun H => A.core_state H _
theorem core_logged (l : A.Logged log) (H w) (k : A.core.final H w ≠ 0) : ∀ q ∈ log w.1, H q.1 = q.2 := by
  rw [core_final] at k
  obtain ⟨w', e, k⟩ := four_ne k
  exact e ▸ l H w' k
theorem short_final (ct : Pos → Y → Y) : (A.core.comp fun x => ct (F.pos x)).final =
    fun H => four *ᵥ A.final (F.short ct H) := funext fun H => (Core.comp_state _ _ H _).trans (A.core_state _ _)
theorem short_logged (l : A.Logged log) (ct : Pos → Y → Y) (H w) (k : (A.core.comp fun x => ct (F.pos x)).final H w ≠ 0) :
    ∀ q ∈ log w.1, F.short ct H q.1 = q.2 := A.core_logged log l _ w (by rw [short_final] at k; rwa [core_final])
theorem check_final : (A.core.check fun w => log w.1).final = fun H => four *ᵥ A.checked log H := by
  ext1 H
  rw [Core.check_final, core_final]
  refine (four_cut (fun m => ∀ q ∈ log m, H q.1 = q.2) (A.final H)).symm.trans (congrArg _ (funext fun w => ?_))
  simp only [cut, checked]
  congr
theorem check_logged (H w) (k : (A.core.check fun w => log w.1).final H w ≠ 0) : ∀ q ∈ log w.1, H q.1 = q.2 := by
  rw [Core.check_final] at k
  exact cut_on _ _ w k
theorem check_queries (a : A.Queries T) (lq : ∀ m, (log m).card ≤ q) (w) :
    ∑ s ∈ range (A.core.check fun w => log w.1).S, (A.core.check fun w => log w.1).wid s w ≤ T + q := by
  show ∑ s ∈ range (A.S + 1), (if s < A.S then A.wid s w.1 else (log w.1).card) ≤ _
  rw [sum_range_succ, if_neg (lt_irrefl _), Finset.sum_congr rfl fun s k => if_pos (mem_range.1 k)]
  exact add_le_add (a _) (lq _)
theorem check_depth (a : A.Depth D) (w) : ((range (A.core.check fun w => log w.1).S).filter fun s =>
    (A.core.check fun w => log w.1).wid s w ≠ 0).card ≤ D + 1 := by
  show ((range (A.S + 1)).filter fun s => (if s < A.S then A.wid s w.1 else (log w.1).card) ≠ 0).card ≤ _
  refine (card_le_card (t := insert A.S ((range A.S).filter fun s => A.wid s w.1 ≠ 0)) fun s k => ?_).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right (a _) 1))
  simp only [mem_filter, mem_range, mem_insert] at k ⊢
  by_cases c : s < A.S
  · exact Or.inr ⟨c, by simpa [c] using k.2⟩
  · omega
end Attacker

theorem entries_le (qs : A.Queries T) :
    compressed A.final (fun _ Γ => T < (univ.filter fun x => Γ x ≠ none).card) = 0 := by
  refine le_antisymm ((compressed_four _ fun _ Γ => T < (univ.filter fun x => Γ x ≠ none).card).trans ?_)
    (compressed_nonneg _ _)
  rw [← A.core_final]
  refine (Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun Γ _ => ?_).le
  split_ifs with c
  · have := A.core.flow_entries (fun _ _ => True) (fun _ _ => True) A.S w Γ
    rw [Core.flow_true] at this
    rw [show amp A.core.final w Γ = 0 from by_contra fun e => c.not_ge ((this e).trans (qs w.1))]
    simp
  · rfl

/-- A false statement accepted in the real run is a failure of extraction. -/
theorem cheat_out (ct : Pos → Y → Y) (out : M → Record Pos X Y Last) : real (fun H => A.final (F.short ct H))
      (fun H w => P.Verifies (F.short ct H) (out w.1) ∧ ∀ u, ¬ P.rel (F.claim (out w.1)) u)
    ≤ compressed (fun H => A.checked (fun m => (out m).pairs) (F.short ct H))
      fun w Γ => P.Lost (out w.1).pairs (F.shortDB ct Γ) := by
  refine le_trans ?_ (compressed_mono _ (E := fun w _ => P.Accepting (out w.1) ∧ ∀ u, ¬ P.rel (F.claim (out w.1)) u)
    fun w Γ a => ⟨_, a.1, fun c k => mem_image_of_mem _ k, Or.inr (a.2 _)⟩)
  rw [compressed_view]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun H _ => Finset.sum_le_sum fun w _ => ?_) (Nat.cast_nonneg _)
  split_ifs with a b
  · simp only [Attacker.checked]
    rw [if_pos fun q k => by obtain ⟨c, j, rfl⟩ := mem_image.1 k; exact a.1.2 c j]
  · exact absurd ⟨a.1.1, a.2⟩ b
  · positivity
  · rfl

section short
variable {ct : Pos → Y → Y} (ht : ∀ a y, F.dig (ct a y) = F.dig y) (re : (P.wide ct).RoundErrors ε) (fl : F.Flat p)
  (qs : A.Queries T) (small : T * p ≤ 1 / 2 ^ 20) (l : A.Logged log) (lc : ∀ m, (log m).card ≤ T)
include ht re fl qs small l lc
theorem short_a (d : A.Depth D) : compressed (fun H => A.final (F.short ct H))
    (fun w Γ => P.Lost (log w.1) (F.shortDB ct Γ)) ≤ boundA (Fintype.card Pos) h D T ε p := by
  have := core_a (A.core.comp fun x => ct (F.pos x)) fl small (fun w => qs w.1) ht (fun w => log w.1) (fun w => lc w.1)
    (A.short_logged log l ct) re fun w => d w.1
  rw [A.short_final] at this
  exact (compressed_four _ fun m Γ => P.Lost (log m) (F.shortDB ct Γ)).trans this
theorem short_b : compressed (fun H => A.final (F.short ct H))
    (fun w Γ => P.Lost (log w.1) (F.shortDB ct Γ)) ≤ boundB T ε p := by
  have := core_b (A.core.comp fun x => ct (F.pos x)) fl small (fun w => qs w.1) ht (fun w => log w.1) (fun w => lc w.1)
    (A.short_logged log l ct) re
  rw [A.short_final] at this
  exact (compressed_four _ fun m Γ => P.Lost (log m) (F.shortDB ct Γ)).trans this
omit small l lc
theorem checked_short (few : (T + q : ℕ) * p ≤ 1 / 2 ^ 20) (lq : ∀ m, (log m).card ≤ q) :
    (∀ D, A.Depth D → compressed (fun H => A.checked log (F.short ct H))
      (fun w Γ => P.Lost (log w.1) (F.shortDB ct Γ)) ≤ boundA (Fintype.card Pos) h (D + 1) (T + q) ε p) ∧
    compressed (fun H => A.checked log (F.short ct H)) (fun w Γ => P.Lost (log w.1) (F.shortDB ct Γ))
      ≤ boundB (T + q) ε p := by
  have e : ((A.core.check fun w => log w.1).comp fun x => ct (F.pos x)).final =
      fun H => four *ᵥ A.checked log (F.short ct H) :=
    funext fun H => (Core.comp_state _ _ H _).trans (congrFun (A.check_final log) _)
  have tr : ∀ H w, ((A.core.check fun w => log w.1).comp fun x => ct (F.pos x)).final H w ≠ 0 →
      ∀ q ∈ log w.1, F.short ct H q.1 = q.2 := fun H w k => A.check_logged log _ w (by
    rw [e] at k; rwa [A.check_final])
  have four := compressed_four (fun H => A.checked log (F.short ct H)) fun m Γ => P.Lost (log m) (F.shortDB ct Γ)
  rw [← e] at four
  exact ⟨fun D d => four.trans (core_a ((A.core.check fun w => log w.1).comp fun x => ct (F.pos x)) fl few
      (A.check_queries log qs lq) ht (fun w => log w.1)
      (fun w => (lq w.1).trans (Nat.le_add_left _ _)) tr re (A.check_depth log d)),
    four.trans (core_b ((A.core.check fun w => log w.1).comp fun x => ct (F.pos x)) fl few
      (A.check_queries log qs lq) ht (fun w => log w.1)
      (fun w => (lq w.1).trans (Nat.le_add_left _ _)) tr re)⟩
end short

variable (re : P.RoundErrors ε) (fl : F.Flat p) (qs : A.Queries T)
include re fl qs
theorem logged_a (small : T * p ≤ 1 / 2 ^ 20) (d : A.Depth D) (l : A.Logged log) (lc : ∀ m, (log m).card ≤ T) :
    compressed A.final (fun w Γ => P.Lost (log w.1) Γ) ≤ boundA (Fintype.card Pos) h D T ε p := by
  simpa only [shortDB_id, short_id] using short_a A log (ct := fun _ y => y) (fun _ _ => rfl) re fl qs small l lc d
theorem logged_b (small : T * p ≤ 1 / 2 ^ 20) (l : A.Logged log) (lc : ∀ m, (log m).card ≤ T) :
    compressed A.final (fun w Γ => P.Lost (log w.1) Γ) ≤ boundB T ε p := by
  simpa only [shortDB_id, short_id] using short_b A log (ct := fun _ y => y) (fun _ _ => rfl) re fl qs small l lc

end DepthBound

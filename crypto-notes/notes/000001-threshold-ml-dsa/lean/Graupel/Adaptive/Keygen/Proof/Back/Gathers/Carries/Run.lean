import Graupel.Adaptive.Keygen.Proof.Back.Gathers.Carries.Pads
/-! # The offset on its way through the pads: whole runs, split by the values that are moved in the end -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back.Gather.Carry
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Padded honest lead)
open Graupel.Keygen.Whole.Mirror (with_left)
open Graupel.Adaptive.Keygen.Pads (Cover)
open scoped ENNReal
variable {T N : ℕ} {h : Party} {D : Tape} {E : Evaluator} {F : Primitives E} {o : Padded} {τ : Type}
  {H' H : Host T N D F τ} {J : ℕ → Finset Party → τ → Prop} (fits : Fits h o H' H J)

variable (h J) in
def Kept (s : Stand τ × Moved) : Prop := s.1.1 = plain s.1.1 ∧ J (s.1.1.round h) s.1.1.fallen s.1.2.2
/-- A relation that holds with full chance against some law holds of each value. -/
theorem of_coupled {α β : Type} {p : PMF α} {p' : PMF β} {I : α → Prop} (c : Coupled (fun a _ => I a) 1 0 p p') :
    ∀ a ∈ p.support, I a := fun a ha => by
  by_contra n
  have := c (fun x => ind (x = a)) (fun _ => 0) (fun _ => ind_le_one _) fun x _ i => (ind_neg fun e : x = a => n (e ▸ i)).le
  rw [mean_const, mul_zero, add_zero] at this
  refine ha (le_antisymm (le_trans ?_ ((ENNReal.le_tsum a).trans this)) zero_le)
  exact (mul_one _).ge.trans (mul_le_mul_right (ind_pos rfl).ge _)
include fits
/-- An answer keeps the order, and only a fall moves values. -/
theorem moves (x : Pads.Call T N F) {s} (k : Kept h J s) : ∀ r ∈ (marked o H' x s).support, Kept h J r.2 ∧
    (r.2.1.1.fallen = s.1.1.fallen ∧ r.2.2 = s.2 ∨
      ∃ i ∈ honest N s.1.1.fallen, r.2.1.1.fallen = insert i s.1.1.fallen ∧ r.2.2 = next N o i s.1.1.fallen s.2) := by
  obtain ⟨⟨c, tb, t⟩, m⟩ := s
  obtain ⟨e, j⟩ := k
  dsimp only at e j ⊢
  have near : Near J 0 (c.round h) c.fallen (tb, t) (tb, t) :=
    ⟨fun z => by simp only [shift, Pi.zero_apply, ite_self, add_zero, Option.map_id'], rfl, j⟩
  intro r hr
  obtain ⟨y₀, hy₀, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rw [padded_eq] at hy₀
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy₀
  clear hr hy₀
  dsimp only [Kept] at hy ⊢
  have still (x : Call T N F ⊕ Names) (a : ∀ i r O u, x ≠ .inl (.reply i r O u)) (b : ∀ i, x ≠ .inl (.fall i)) {y}
      (hy : y ∈ (lawWith (pads H') ((·, c) <$> call (Sum.inl x)) (tb, t)).support) : y.1.2 = c ∧ J (c.round h) c.fallen y.2.2 := by
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
    rw [lawWith_call] at hz
    exact ⟨rfl, of_coupled ((call_near fits x a b near).mono (fun _ _ u => u.2.2.2) le_rfl le_rfl) z hz⟩
  rcases x with ((x | z | ⟨i, r, O, u⟩ | i) | σ) | z
  · obtain ⟨a, b⟩ := still (.inl (.move x)) nofun nofun hy; rw [a]; exact ⟨⟨e, b⟩, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨a, b⟩ := still (.inl (.stream z)) nofun nofun hy; rw [a]; exact ⟨⟨e, b⟩, .inl ⟨rfl, rfl⟩⟩
  · simp only [Pads.answer] at hy
    rcases q : (c.view i).take (c.round i) r with _ | p <;> rw [q] at hy
    · rw [mem_lawWith_pure.1 hy]; exact ⟨⟨e, j⟩, .inl ⟨rfl, rfl⟩⟩
    obtain ⟨v, hv, hy⟩ := mem_lawWith_seq.1 hy
    have jv := of_coupled ((views_near fits p near).mono (fun _ _ u => u.2.2.2) le_rfl le_rfl) v hv
    obtain ⟨w, hw, hy⟩ := mem_lawWith_seq.1 hy
    have near' : Near J 0 (c.round h) c.fallen v.2 v.2 :=
      ⟨fun z => by simp only [shift, Pi.zero_apply, ite_self, add_zero, Option.map_id'], rfl, jv⟩
    have jw := of_coupled ((total_near (H' := H') (H := H) c i (c.round i + 1) v.1 near').mono (fun _ _ u => u.2.2.2) le_rfl le_rfl) w (e ▸ hw)
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨w, tb', t'⟩ := w
    rw [Pads.game, lawWith_call, pads_left] at hz
    obtain ⟨⟨a, t''⟩, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
    have got : J (if a.isSome ∧ i = h then c.round h + 1 else c.round h) c.fallen t'' := by
      by_cases n : i = h
      · subst n
        rw [fits.own _ _ _ _ _ _ jw] at ha
        obtain ⟨b, hb, u⟩ := (PMF.mem_support_map_iff ..).1 ha
        cases u
        simpa only [Option.isSome_map] using (fits.reply _ _ _ _ _ _ _ jw b hb).2
      · rw [fits.same _ _ fun _ _ _ u => n (by cases u; rfl)] at ha
        exact (fits.reply _ _ _ _ _ _ _ jw _ ha).2
    rcases a with _ | a
    · exact ⟨⟨e, by simpa using got⟩, .inl ⟨rfl, rfl⟩⟩
    refine ⟨⟨by rw [e]; rfl, ?_⟩, .inl ⟨rfl, rfl⟩⟩
    show J (update c.round i (c.round i + 1) h) c.fallen t''
    by_cases n : i = h
    · subst n; rw [update_self]; simpa using got
    · rw [update_of_ne (Ne.symm n)]; simpa [n] using got
  · simp only [Pads.answer] at hy
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
    rw [Pads.game, lawWith_call, pads_left, fits.same (.inl (.fall i)) _ nofun] at hz
    obtain ⟨⟨_ | a, t'⟩, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz <;> obtain ⟨b, b'⟩ := fits.fall i _ _ _ j _ ha
    · exact ⟨⟨e, b'⟩, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨⟨by rw [e]; rfl, b'⟩, .inr ⟨i, b rfl, rfl, rfl⟩⟩
  · obtain ⟨a, b⟩ := still (.inr σ) nofun nofun hy; rw [a]; exact ⟨⟨e, b⟩, .inl ⟨rfl, rfl⟩⟩
  · simp only [Pads.answer] at hy
    split_ifs at hy
    · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
      exact ⟨⟨e, of_coupled ((pad_near (H' := H') (H := H) c z near).mono (fun _ _ u => u.2.2.2) le_rfl le_rfl) w (e ▸ hw)⟩, .inl ⟨rfl, rfl⟩⟩
    · rw [mem_lawWith_pure.1 hy]; exact ⟨⟨e, j⟩, .inl ⟨rfl, rfl⟩⟩
/-- **Whole runs**, for a verdict that is 0 unless h is the least honest party. -/
theorem carried (zero : o.2.2.2 = 0) {α : Type} (φ : α → τ → ℝ≥0∞) (le : ∀ a t, φ a t ≤ 1)
    (cell : ∀ a ι C t, J ι C t → φ a t ≠ 0 → h ∈ honest N C ∧ lead N C = h) {t : τ} (start : J 22 ∅ t)
    (A : Prog (Pads.Call T N F) (Pads.Call.Ans T N D F) α) :
    mean (lawWith (padded D Cover.fell H') A (.start 0, fun _ => none, t)) (fun r => φ r.1 r.2.2.2) ≤
      mean (lawWith (padded D (carry N o) H) A (.start (carrier N o), fun _ => none, t)) fun r => φ r.1 r.2.2.2 := by
  have abs := lawWith_abs (h := marked o H') Prod.fst (h' := padded D Cover.fell H')
    (fun x s => (PMF.map_comp ..).trans (PMF.map_id _)) A ((.start 0, fun _ => none, t), 0)
  rw [← abs, mean_map]
  have := Adaptive.cells _ _ _ _ _ _ (marked o H') (padded D (carry N o) H) (.pure ((.start 0, fun _ => none, t), 0))
    (.pure (.start (carrier N o), fun _ => none, t)) (·.2) (·.1.moved) (fun μ s => Kept h J s → Flow N h o μ s.1.1.fallen s.2)
    (fun μ s s' => Kept h J s ∧ Linked N h o J μ s s') (fun r => φ r.1 r.2.1.2.2) (fun r => φ r.1 r.2.2.2) ?_ ?_ ?_ ?_ (fun _ => le ..) ?_ A
  · simpa only [PMF.pure_bind] using this
  · exact fun r ne k => let ⟨a, b⟩ := cell _ _ _ _ k.2 ne; .done a b
  · intro μ x s shut r hr opens
    rw [Classical.not_imp] at shut
    obtain ⟨k, ⟨a, b⟩ | ⟨i, hi, a, b⟩⟩ := moves fits x shut.1 r hr <;> have f := opens k <;> rw [a, b] at f
    exacts [shut.2 f, shut.2 (f.before zero hi)]
  · exact fun μ => Coupled.pure (.inr ⟨⟨rfl, start⟩, rfl, rfl, rfl, fun _ => rfl, rfl, start⟩)
  · rintro μ x s s' opens ⟨k, e⟩
    exact (with_left (linked_step fits x (opens k) e) fun r hr => (moves fits x k r hr).1).mono
      (fun _ _ u => .inr ⟨u.2.1, u.1, u.2.2⟩) le_rfl le_rfl
  · rintro a s s' ⟨-, -, m, -, -, e, -⟩ -
    exact ⟨m, by rw [e]⟩
end Graupel.Adaptive.Keygen.Back.Gather.Carry

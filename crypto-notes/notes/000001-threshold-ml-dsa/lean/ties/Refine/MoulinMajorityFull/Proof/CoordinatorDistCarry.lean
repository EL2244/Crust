import Refine.MoulinMajorityFull.Proof.CoordinatorPlan
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
namespace Lifted
variable {G : Setup} {α β γ δ ε σ : Type} {X : Tables} {Halts : List Point → Prop} {F : α → Prop} {F' : β → Prop} {R : α → β → Prop}
  {ans : (x : ByteMove G ⊕ Option (ByteBlame.CoordRuns G × ByteBlame.View G)) → σ → PMF (Two ByteMove.Reply (Asks G) x × σ)}

theorem bind_le (p : PMF γ) {f : γ → PMF δ} {g : γ → PMF ε} {S T} (h : ∀ a, (f a).toOuterMeasure S ≤ (g a).toOuterMeasure T) :
    (p.bind f).toOuterMeasure S ≤ (p.bind g).toOuterMeasure T := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right (h a) _
theorem mass_le (p : PMF γ) (S) : p.toOuterMeasure S ≤ 1 :=
  (p.toOuterMeasure.mono (Set.subset_univ S)).trans_eq ((p.toOuterMeasure_apply_eq_one_iff _).2 (Set.subset_univ _))
theorem logged_grows (p : Play G α) : ∀ log s, ∀ e ∈ (distOn ans (logged p log) s).support, log ⊆ e.1.2 := by
  induction p with
  | ret a => intro log s e h; rw [logged, distOn, PMF.mem_support_pure_iff] at h; rewrite [h]; exact List.Subset.refl _
  | draw d k ih =>
    intro log s e h
    rw [logged, distOn, PMF.mem_support_bind_iff] at h
    obtain ⟨b, -, h⟩ := h
    exact ih b log s e h
  | ask x k ih =>
    intro log s e h
    rw [logged, distOn, PMF.mem_support_bind_iff] at h
    obtain ⟨r, -, h⟩ := h
    refine List.Subset.trans ?_ (ih r.1 _ r.2 e h)
    split <;> first | exact List.subset_cons_self _ _ | exact List.Subset.refl _
theorem logged_ask {x k} (h : ∀ y, x = .inl y → y.isOra = false) (log) :
    logged (.ask x k : Play G α) log = .ask x fun r => logged (k r) log := by
  rcases x with y | y
  · cases y <;> first | rfl | cases h _ rfl
  · rfl
variable (hX : AtTables X ans) (mono : ∀ l l', l ⊆ l' → Halts l → Halts l')
include hX mono
theorem tracks_right {E : α → σ → Prop} {E' : β → σ → Prop} (hR : ∀ a b s, R a b → E' b s → E a s) (hF : ∀ a s, F a → E a s)
    (hF' : ∀ b s, F' b → ¬ E' b s) {log} {p : Play G α} {q : Play G β} (h : Tracks X Halts F F' R log p q) : ∀ s,
    (distOn ans q s).toOuterMeasure {e | E' e.1 e.2} ≤ (distOn ans (logged p log) s).toOuterMeasure {e | E e.1.1 e.2 ∨ Halts e.1.2} := by
  induction h with
  | halts h => exact fun s => (mass_le _ _).trans_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun e u =>
      .inr (mono _ _ (logged_grows _ _ _ e u) h)).symm
  | free h => exact fun s => (mass_le _ _).trans_eq (by simp [logged, distOn, PMF.toOuterMeasure_pure_apply, hF _ s h])
  | free' h => intro s; simp [distOn, PMF.toOuterMeasure_pure_apply, hF' _ s h]
  | ret h =>
    intro s
    simp only [logged, distOn, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq]
    split_ifs with a c
    exacts [le_rfl, (c (.inl (hR _ _ s h a))).elim, zero_le, le_rfl]
  | ora _ ih => intro s; rw [logged, distOn, hX.1, PMF.pure_bind]; exact ih s
  | fn _ ih => intro s; rw [logged, distOn, hX.2, PMF.pure_bind]; exact ih s
  | ora' _ ih => intro s; rw [distOn, hX.1, PMF.pure_bind]; exact ih s
  | fn' _ ih => intro s; rw [distOn, hX.2, PMF.pure_bind]; exact ih s
  | ask h _ ih => intro s; rw [logged_ask h, distOn, distOn]; exact bind_le _ fun r => ih r.1 r.2
  | draw _ ih => intro s; rw [logged, distOn, distOn]; exact bind_le _ fun r => ih r s
theorem tracks_left {E : α → σ → Prop} {E' : β → σ → Prop} (hR : ∀ a b s, R a b → E a s → E' b s) (hF : ∀ a s, F a → ¬ E a s)
    {log} {p : Play G α} {q : Play G β} (h : Tracks X Halts F (fun _ => False) R log p q) : ∀ s,
    (distOn ans (logged p log) s).toOuterMeasure {e | E e.1.1 e.2 ∧ ¬ Halts e.1.2} ≤ (distOn ans q s).toOuterMeasure {e | E' e.1 e.2} := by
  induction h with
  | halts h => exact fun s => le_of_eq_of_le ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun e u v =>
      v.2 (mono _ _ (logged_grows _ _ _ e u) h))) (zero_le)
  | free h => intro s; simp [logged, distOn, PMF.toOuterMeasure_pure_apply, hF _ s h]
  | free' h => exact h.elim
  | ret h =>
    intro s
    simp only [logged, distOn, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq]
    split_ifs with a c
    exacts [le_rfl, (c (hR _ _ s h a.1)).elim, zero_le, le_rfl]
  | ora _ ih => intro s; rw [logged, distOn, hX.1, PMF.pure_bind]; exact ih s
  | fn _ ih => intro s; rw [logged, distOn, hX.2, PMF.pure_bind]; exact ih s
  | ora' _ ih => intro s; rw [distOn, hX.1, PMF.pure_bind]; exact ih s
  | fn' _ ih => intro s; rw [distOn, hX.2, PMF.pure_bind]; exact ih s
  | ask h _ ih => intro s; rw [logged_ask h, distOn, distOn]; exact bind_le _ fun r => ih r.1 r.2
  | draw _ ih => intro s; rw [logged, distOn, distOn]; exact bind_le _ fun r => ih r s
end Lifted

theorem carries (modelled' : Modelled) (ahead' : Ahead) : Carries := by
  intro G k X Halts C ok mono coded' n σ ans s bad hX
  let E (x : Except Quit (Driven G) × ByteBlame.CoordRuns G) (s : σ) := ¬ Off x ∧ ∀ y, Reads x y → bad y s
  have a := Lifted.tracks_right hX mono (E := E) (E' := E) (R := Eq) (F := fun x => x.1 = .error .broke) (F' := fun x => x.1 = .error .other)
    (fun _ _ _ e h => e ▸ h) (fun x _ e => ⟨fun o => o.elim (fun o => nomatch e.symm.trans o) (fun o => nomatch e.symm.trans o), fun _ ⟨_, _, r, _⟩ => (nomatch e.symm.trans r)⟩)
    (fun _ _ o h => h.1 (.inr o)) (coded' n) s
  have b := Lifted.tracks_left hX (fun _ _ u h => h.mono u) (E := E) (E' := bad) (R := Reads) (F := Off) (fun _ _ _ r h => h.2 _ r) (fun _ _ o h => h.1 o)
    (modelled' G k X n ok) s
  rw [← ahead'] at b
  refine a.trans (le_trans (MeasureTheory.measure_mono fun e h => ?_) ((MeasureTheory.measure_union_le _ _).trans (add_le_add b le_rfl)))
  by_cases c : Clash X e.1.2
  · exact .inr (.inr c)
  · exact h.imp (fun h => ⟨h, c⟩) .inl
end Refine.MoulinMajorityFull.Coordinator

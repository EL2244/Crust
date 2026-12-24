import Sylvanite.Proof.Math.Nizk.RomZkDefs
import Sylvanite.Proof.Math.Nizk.Prob
import Sylvanite.Proof.Math.Oracle.Basic
/-! General facts on oracle programs for the zero-knowledge proof. -/
open ENNReal
namespace Sylvanite
open Privacy Nizk

section Prob
variable {α β γ C ι : Type}

theorem Pr_exists_list_le (p : PMF α) (E : ι → α → Prop) {ε : ℝ≥0∞} (l : List ι)
    (h : ∀ i ∈ l, Pr p (E i) ≤ ε) : Pr p (fun a => ∃ i ∈ l, E i a) ≤ l.length * ε := by
  induction l with
  | nil => simp [Pr_false]
  | cons i l ih =>
    have e : (fun a => ∃ j ∈ i :: l, E j a) = fun a => E i a ∨ ∃ j ∈ l, E j a := by
      funext a; simp
    rw [e]
    refine (Pr_or _ _ _).trans ?_
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact add_le_add (ih fun j hj => h j (by simp [hj])) (h i (by simp))

/-- A bound on `bad` given `V c` holds on average, when the rest is drawn from `V c` alone. -/
theorem Ex_cond_le {ε : ℝ≥0∞} (p0 : PMF C) (V : C → β) (κ : β → PMF γ) (bad : C → γ → Prop)
    (h : ∀ v, ∀ o ∈ (κ v).support,
      Pr p0 (fun c => V c = v ∧ bad c o) ≤ ε * Pr p0 (fun c => V c = v)) :
    Ex p0 (fun c => Pr (κ (V c)) (bad c)) ≤ ε := by
  classical
  have h1 : Ex p0 (fun c => Pr (κ (V c)) (bad c)) =
      ∑' v, ∑' o, κ v o * Pr p0 (fun c => V c = v ∧ bad c o) := by
    simp only [Ex, Pr_eq_tsum, ← ENNReal.tsum_mul_left]
    symm
    refine (tsum_congr fun v => ENNReal.tsum_comm).trans (ENNReal.tsum_comm.trans ?_)
    refine tsum_congr fun c => ?_
    rw [tsum_eq_single (V c)]
    · refine tsum_congr fun o => ?_
      by_cases hb : bad c o <;> simp [hb, mul_comm]
    · intro v hv
      simp [Ne.symm hv]
  have h2 : ∑' v, Pr p0 (fun c => V c = v) = 1 := by
    rw [← (p0.map V).tsum_coe]
    refine tsum_congr fun v => ?_
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]; rfl
  rw [h1]
  calc _ ≤ ∑' v, ∑' o, κ v o * (ε * Pr p0 (fun c => V c = v)) :=
        ENNReal.tsum_le_tsum fun v => ENNReal.tsum_le_tsum fun o => by
          by_cases ho : κ v o = 0
          · simp [ho]
          · exact mul_le_mul_right (h v o ho) _
    _ = ε := by
        simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        rw [ENNReal.tsum_mul_left, h2, mul_one]

end Prob

variable {Q : Type} {R : Q → Type} {α β σ S : Type}

namespace Comp.Slots
variable {slot : Q → S}

theorem mono {c : Comp Q R α} {A B : Set S} (h : Slots slot c A) (hAB : A ⊆ B) :
    Slots slot c B := by
  induction h generalizing B with
  | pure a A => exact .pure _ _
  | query q k A hq _ ih => exact .query _ _ _ (hAB hq) fun r => ih r (by gcongr)

theorem trace_congr {c : Comp Q R α} {A : Set S} (h : Slots slot c A) {H H' : ∀ q, R q}
    (hH : ∀ q, slot q ∈ A → H q = H' q) : c.trace H = c.trace H' := by
  induction h with
  | pure a A => rfl
  | query q k A hq _ ih =>
    simp only [Comp.trace, ← hH q hq, ih (H q) fun q' hq' => hH q' hq'.1]

theorem trace_mem {c : Comp Q R α} {A : Set S} (h : Slots slot c A) (H : ∀ q, R q) :
    ∀ e ∈ (c.trace H).2, slot e.1 ∈ A := by
  induction h with
  | pure a A => simp [Comp.trace]
  | query q k A hq _ ih =>
    intro e he
    simp only [Comp.trace, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact (ih _ e he).1
    · exact hq

end Comp.Slots

variable [DecidableEq Q]

theorem Log.get_ne_none {L : Log Q R} {q : Q} : L.get q ≠ none ↔ ∃ e ∈ L, e.1 = q := by
  simp [Log.get, List.dlookup_eq_none, List.keys]

theorem Log.get_append (L L' : Log Q R) (q : Q) :
    Log.get (L ++ L') q = (L.get q).or (L'.get q) := List.dlookup_append _ _ _

theorem ro_log {Dd : ∀ q, PMF (R q)} {q : Q} {L : Log Q R} {o : R q × Log Q R}
    (h : o ∈ (ro Dd q L).support) : o.2 = L ∨ o.2 = ⟨q, o.1⟩ :: L := by
  unfold ro at h
  split at h
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at h
    exact .inl (by rw [h])
  · simp only [PMF.support_map, Set.mem_image] at h
    obtain ⟨r, -, rfl⟩ := h
    exact .inr rfl

theorem Comp.run_ro_log {Dd : ∀ q, PMF (R q)} {c : Comp Q R α} {n : ℕ} (hc : c.QBound n)
    {L : Log Q R} {o : α × Log Q R} (h : o ∈ (c.run (ro Dd) L).support) :
    ∃ E, o.2 = E ++ L ∧ E.length ≤ n := by
  induction hc generalizing L with
  | pure a n =>
    simp only [Comp.run, PMF.support_pure, Set.mem_singleton_iff] at h
    exact ⟨[], by rw [h]; rfl, Nat.zero_le _⟩
  | query q k n _ ih =>
    simp only [Comp.run, PMF.mem_support_bind_iff] at h
    obtain ⟨x, hx, h⟩ := h
    obtain ⟨E, hE, hn⟩ := ih _ h
    rcases ro_log hx with e | e
    · exact ⟨E, e ▸ hE, by omega⟩
    · exact ⟨E ++ [⟨q, x.1⟩], by rw [hE, e]; simp, by simp; omega⟩
  | sample p k n _ ih =>
    simp only [Comp.run, PMF.mem_support_bind_iff] at h
    obtain ⟨x, -, h⟩ := h
    exact ih _ h

theorem Pr_eq_one_of_support {p : PMF α} {E : α → Prop} (h : ∀ a ∈ p.support, E a) :
    1 ≤ Pr p E := by
  rw [← Pr_true p]; exact Pr_mono p fun a ha _ => h a ha

/-- Two tables that agree outside `Hid` look the same until a query in `Hid` is asked. -/
theorem Comp.run_hidden (Dd : ∀ q, PMF (R q)) (Hid : Set Q) (c : Comp Q R α) (L L' : Log Q R)
    (h : ∀ q ∉ Hid, L.get q = L'.get q) :
    Close (Pr (c.run (ro Dd) L') fun o => ∃ q ∈ Hid, o.2.get q ≠ none)
      ((c.run (ro Dd) L).map Prod.fst) ((c.run (ro Dd) L').map Prod.fst) := by
  induction c generalizing L L' with
  | pure a => exact Close.of_eq (by simp [Comp.run, PMF.pure_map])
  | sample p k ih =>
    simp only [Comp.run, PMF.map_bind, Pr_bind]
    exact Close.bind_left_ex p _ fun b _ => ih b L L' h
  | query q k ih =>
    by_cases hq : q ∈ Hid
    · refine (Close.one _ _).mono (Pr_eq_one_of_support fun o ho => ⟨q, hq, ?_⟩)
      simp only [Comp.run, PMF.mem_support_bind_iff] at ho
      obtain ⟨x, hx, ho⟩ := ho
      rw [run_ro_le Dd _ _ o ho q _ (ro_get Dd hx)]; simp
    · have e := h q hq
      simp only [Comp.run, ro, e]
      cases L'.get q with
      | some r => simpa only [PMF.pure_bind] using ih r L L' h
      | none =>
        simp only [PMF.bind_map, PMF.map_bind, Pr_bind, Function.comp_def]
        refine Close.bind_left_ex _ _ fun r _ => ih r _ _ fun q' hq' => ?_
        by_cases e' : q' = q
        · subst e'; rw [Log.get_cons_self, Log.get_cons_self]
        · rw [Log.get_cons_ne e', Log.get_cons_ne e', h q' hq']

/-- The lazy oracle and a tape give the same run unless the program asks something in `L`. -/
theorem TapeLaw.run_close [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {slot : Q → S} {A B : Set S}
    {T : Type} [Fintype T] [Nonempty T] (tl : TapeLaw R slot A T) {c : Comp Q R α}
    (hc : Comp.Slots slot c B) (hB : B ⊆ A) (L : Log Q R) :
    Close (Pr (U T) fun t => ∃ e ∈ (c.trace (tl.ans t)).2, L.get e.1 ≠ none)
      (c.run (ro (unif R)) L)
      ((U T).map fun t => ((c.trace (tl.ans t)).1, (c.trace (tl.ans t)).2 ++ L)) := by
  induction hc generalizing L with
  | pure a B =>
    refine Close.of_eq ?_
    simp only [Comp.run, Comp.trace, List.nil_append]
    exact (PMF.map_const _ _).symm
  | query q k B hq hk ih =>
    cases hL : L.get q with
    | some r =>
      refine (Close.one _ _).mono (Pr_eq_one_of_support fun t _ =>
        ⟨⟨q, tl.ans t q⟩, by simp [Comp.trace], by simp [hL]⟩)
    | none =>
      have hA := hB hq
      have key : ∀ t r, (Comp.query q k).trace (tl.ans (tl.upd t q r)) =
          (((k r).trace (tl.ans t)).1, ((k r).trace (tl.ans t)).2 ++ [⟨q, r⟩]) := fun t r => by
        simp only [Comp.trace, tl.ans_same t q r hA]
        rw [(hk r).trace_congr fun q' hq' => tl.ans_other t q r q' hq'.2]
      rw [← tl.resample q hA]
      simp only [Comp.run, ro, hL, PMF.bind_map, PMF.map_bind, PMF.map_comp, Pr_bind, Pr_map,
        Function.comp_def, key]
      refine Close.bind_left_ex _ _ fun r _ => ?_
      have := ih r (fun s hs => hB hs.1) (⟨q, r⟩ :: L)
      simp only [List.append_assoc, List.singleton_append]
      refine this.mono (Pr_mono _ fun t _ ⟨e, he, he'⟩ => ⟨e, by simp [he], ?_⟩)
      rwa [Log.get_cons_ne] at he'
      intro e'
      exact ((hk r).trace_mem _ e he).2 (by rw [e']; rfl)

end Sylvanite

import Ogive.Proof.Terms.FairSteps
import Ogive.Proof.Terms.RiskClash
/-! # Terms: a hit within the charge Φ has the chance Φ at most -/
noncomputable section
namespace Ogive
open Classical Function Common Common.Hop
open scoped ENNReal
namespace Terms
variable {𝒯 : Terms} {Φ : ℝ≥0∞} {s : 𝒯.State}

/-- The books after a call, with the flag taken down. -/
def State.after (s : 𝒯.State) (a : 𝒯.Vals) (x : 𝒯.Call) (y : x.Reply) : 𝒯.State := { s.note a x y with charge := s.charge + s.cost x, hit := False }
def Deep.clear (st : 𝒯.Deep) : 𝒯.Deep := { st with s := { st.s with hit := False } }
theorem clear_next (h : ¬ s.hit) (a : 𝒯.Vals) (x : 𝒯.Call) (y T G) : Deep.clear ⟨s.next a x y, T, G⟩ = ⟨s.after a x y, T, G⟩ := by
  simp only [Deep.clear, State.next, State.after, if_neg h]
theorem mem_kernel {x : 𝒯.Call} {st : 𝒯.Deep} {r} (h : r ∈ (kernel x st).support) : ∃ a, r.2.s = st.s.next a x r.1 := by
  obtain ⟨s, T, G⟩ := st
  cases x <;> simp only [kernel] at h <;> (try split_ifs at h) <;>
    simp only [PMF.support_map, PMF.support_pure, Set.mem_image, Set.mem_singleton_iff] at h <;>
    first | (subst h; exact ⟨_, rfl⟩) | (obtain ⟨_, _, rfl⟩ := h; exact ⟨_, rfl⟩)
variable (Φ) in
/-- The chance of a hit within the charge Φ. -/
def risk (p : Prog 𝒯.Call Call.Reply Bool) (st : 𝒯.Deep) : ℝ≥0∞ := val kernel (fun _ st => ind (st.s.hit ∧ st.s.charge ≤ Φ)) p st
theorem risk_le (p) (st : 𝒯.Deep) : risk Φ p st ≤ ind (st.s.charge ≤ Φ) :=
  val_le_falls (fun st : 𝒯.Deep => ind (st.s.charge ≤ Φ)) (fun _ _ => ind_mono And.right) (fun x st => (avg_le_avg fun r hr => by
    obtain ⟨a, e⟩ := mem_kernel hr
    refine ind_mono fun k => le_trans ?_ k
    rw [e]; simp only [State.next]; split_ifs
    exacts [le_rfl, le_self_add]).trans (avg_const _ _).le) p st
theorem risk_clear (p) (st : 𝒯.Deep) : risk Φ p st ≤ ind st.s.hit + risk Φ p st.clear := by
  by_cases h : st.s.hit
  · rw [ind_pos h]; exact ((risk_le p st).trans (ind_le_one _)).trans le_self_add
  · have : st.clear = st := by rw [Deep.clear, ← eq_false h]
    rw [this]; exact le_add_self
theorem write_congr' {a a' : 𝒯.Vals} {T : Tab 𝒯.W} {l : List 𝒯.H} (h : ∀ x ∈ l, a x = a' x ∧ 𝒯.point x a = 𝒯.point x a') :
    write a T l = write a' T l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have key (z : 𝒯.Z) (p : 𝒯.W z = 𝒯.V x) (z' : 𝒯.Z) (p' : 𝒯.W z' = 𝒯.V x) (e : z = z') (U : Tab 𝒯.W) (v : 𝒯.V x) :
        update U z (some (cast p.symm v)) = update U z' (some (cast p'.symm v)) := by subst e; rfl
    simp only [write, List.foldr_cons] at ih ⊢
    rw [ih fun y hy => h y (List.mem_cons_of_mem _ hy), ← (h x (List.mem_cons_self ..)).1]
    exact key _ (𝒯.same x a) _ (𝒯.same x a') (h x (List.mem_cons_self ..)).2 _ _

theorem mem_write {a : 𝒯.Vals} {G : Tab 𝒯.W} {l : List 𝒯.H} {z : 𝒯.Z} (h : write a G l z ≠ none) : G z ≠ none ∨ ∃ y ∈ l, 𝒯.point y a = z := by
  induction l with
  | nil => exact .inl h
  | cons y l ih =>
    by_cases e : z = 𝒯.point y a
    · exact .inr ⟨y, List.mem_cons_self .., e.symm⟩
    · rw [write, List.foldr_cons, update_of_ne e] at h
      exact (ih h).imp_right fun ⟨y, hy, k⟩ => ⟨y, List.mem_cons_of_mem _ hy, k⟩
/-- One call, after which the flag is taken down. -/
theorem Below.step (h : ¬ s.hit) (sane : s.Sane) {x : 𝒯.Call} (fin : s.prices x ≠ ⊤) {c : ℝ≥0∞} {F : x.Reply → 𝒯.Deep → ℝ≥0∞} {G : Tab 𝒯.W}
    (k : Posted s G) (b : ∀ r a G, Posted (s.after a x r) G → Below (s.after a x r).made (s.after a x r).facts c fun T => F r ⟨s.after a x r, T, G⟩) :
    Below s.made s.facts c fun T => avg (kernel x ⟨s, T, G⟩) fun r => F r.1 r.2.clear := by
  have more {z} {l : List 𝒯.Fact} (n : G z ≠ none) : z ∈ s.asked ∨ ∃ h ∈ s.made, Fact.at h z ∈ l ++ s.facts :=
    (k.table z n).imp_right fun ⟨y, hy, e⟩ => ⟨y, hy, List.mem_append_right _ e⟩
  cases x with
  | ask z =>
    simp only [kernel, avg_map, comp_def, clear_next h]
    refine Below.draw _ fun r hr => b r.1 𝒯.blank r.2 ⟨?_, fun z' n => ?_⟩
    · have := k.heard
      have := Option.length_toList_le (o := 𝒯.mark z r.1)
      simp only [State.after, State.note, List.length_append, List.length_cons]; omega
    · by_cases e : z' = z
      · exact .inl (e ▸ List.mem_cons_self ..)
      · have : G z' ≠ none := by rcases mem_call hr with t | t <;> rw [t] at n <;> simpa only [update_of_ne e] using n
        exact (k.table z' this).imp_left (List.mem_cons_of_mem _)
  | test t =>
    simp only [kernel, avg_pure, clear_next h]
    exact b false 𝒯.blank G ⟨k.1, k.2⟩
  | note d =>
    simp only [kernel, avg_pure, clear_next h]
    exact b () 𝒯.blank G ⟨k.1, k.2⟩
  | get y =>
    simp only [kernel, avg_pure, clear_next h]
    refine Below.reveal (fun a => [.has y (a y)]) (F := fun a T => F (a y) ⟨s.after a (.get y) (a y), T, G⟩) (fun a => by simp [Fact.Holds])
      (fun a a' e => ?_) (fun a => by simpa [Fact.reads, State.prices, State.fee_ne_top] using fin)
      fun a => b _ a G ⟨k.1, fun z n => more (l := [_]) n⟩
    have : a' y = a y := e _ (List.mem_singleton_self _)
    simp only [State.after, State.note, this, and_self]
  | look y =>
    simp only [kernel, avg_pure, clear_next h]
    refine Below.reveal (fun a => [.seen y (𝒯.view y a)]) (F := fun a T => F (𝒯.view y a) ⟨s.after a (.look y) (𝒯.view y a), T, G⟩)
      (fun a => by simp [Fact.Holds]) (fun a a' e => ?_) (fun a => by simpa [Fact.reads, State.prices, State.fee_ne_top] using fin)
      fun a => b _ a G ⟨k.1, fun z n => more (l := [_]) n⟩
    have : 𝒯.view y a' = 𝒯.view y a := e _ (List.mem_singleton_self _)
    simp only [State.after, State.note, this, and_self]
  | unlock P =>
    simp only [kernel, avg_pure, clear_next h]
    refine Below.reveal (fun a => (s.shut.filter P).map (fun h => Fact.has h (a h)) ++ (s.shut.filter P).map fun h => Fact.at h (𝒯.point h a))
      (F := fun a T => F () ⟨s.after a (.unlock P) (), T, write a G (s.shut.filter P)⟩) (fun a φ hφ => ?_) (fun a a' e => ?_) (fun a φ hφ => ?_)
      fun a => b () a (write a G (s.shut.filter P)) ⟨k.1, fun z n => (mem_write n).elim more fun ⟨y, hy, e⟩ => .inr ⟨y, sane.shut y (List.mem_filter.1 hy).1, ?_⟩⟩
    · simp only [List.mem_append, List.mem_map] at hφ
      rcases hφ with ⟨y, _, rfl⟩ | ⟨y, _, rfl⟩ <;> rfl
    · have k (y) (hy : y ∈ s.shut.filter P) : a' y = a y ∧ 𝒯.point y a' = 𝒯.point y a :=
        ⟨e _ (List.mem_append_left _ (List.mem_map_of_mem hy)), e _ (List.mem_append_right _ (List.mem_map_of_mem hy))⟩
      have k' (y) (hy : y ∈ s.shut.filter fun h => P h ∧ 𝒯.own h) : a' y = a y ∧ 𝒯.point y a' = 𝒯.point y a :=
        k y (List.mem_filter.2 ⟨(List.mem_filter.1 hy).1, decide_eq_true (of_decide_eq_true (List.mem_filter.1 hy).2).1⟩)
      simp only [State.after, State.note, write_congr' k, write_congr' k', List.map_congr_left fun y hy => congrArg (Fact.has y) (k y hy).1,
        List.map_congr_left fun y hy => congrArg (Fact.at y) (k y hy).2, and_self]
    · simp only [List.mem_append, List.mem_map] at hφ
      rcases hφ with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact fun d hd => List.mem_singleton.1 hd ▸ sane.shut y (List.mem_filter.1 hy).1
      · exact sane.needs y (sane.shut y (List.mem_filter.1 hy).1)
    · exact e ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hy))
  | make y =>
    by_cases m : y ∈ s.made
    · simp only [kernel, if_pos m, avg_pure, clear_next h]
      have := b () 𝒯.blank G
      simp only [State.after, State.note, if_pos m] at this ⊢
      exact this ⟨k.1, k.2⟩
    · simp only [kernel, if_neg m, avg_map, comp_def, clear_next h]
      have := b () 𝒯.blank G
      simp only [State.after, State.note, if_neg m] at this ⊢
      exact Below.touch m sane.facts (this ⟨k.1, fun z n => (k.table z n).imp_right fun ⟨d, hd, e⟩ => ⟨d, List.mem_cons_of_mem _ hd, e⟩⟩)
  | bind y =>
    by_cases m : y ∈ s.made
    · simp only [kernel, if_pos m, avg_pure, clear_next h]
      have := b () 𝒯.blank G
      simp only [State.after, State.note, if_pos m] at this ⊢
      exact this ⟨k.1, k.2⟩
    have n : ∀ d ∈ 𝒯.needs y, d ∈ s.made := by
      simp only [State.prices, if_neg m] at fin
      split_ifs at fin
      · exact (fin rfl).elim
      · exact State.fee_ne_top.1 (ENNReal.add_ne_top.1 fin).1
    simp only [kernel, if_neg m, avg_map, comp_def, clear_next h, fill_update]
    refine Below.reveal (fun a => [.at y (𝒯.point y a)]) (F := fun a T => avg (lazyT 𝒯.ν (call (𝒯.point y a)) G) fun r =>
      F () ⟨s.after (update a y (cast (𝒯.same y a) r.1)) (.bind y) (), update T y (some (cast (𝒯.same y a) r.1)), r.2⟩)
      (fun a => by simp [Fact.Holds]) (fun a a' e => ?_) (fun a => by simpa [Fact.reads] using n) fun a => Below.draw _ fun r hr => ?_
    · have e : 𝒯.point y a' = 𝒯.point y a := e _ (List.mem_singleton_self _)
      refine ⟨by rw [e], funext fun T => ?_⟩
      have key (Ψ : 𝒯.Z → 𝒯.V y → Tab 𝒯.W → ℝ≥0∞) (z : 𝒯.Z) (p : 𝒯.W z = 𝒯.V y) (z' : 𝒯.Z) (p' : 𝒯.W z' = 𝒯.V y) (e : z = z') :
          avg (lazyT 𝒯.ν (call z) G) (fun r => Ψ z (cast p r.1) r.2) = avg (lazyT 𝒯.ν (call z') G) fun r => Ψ z' (cast p' r.1) r.2 := by subst e; rfl
      simp only [State.after, State.note, if_neg m, update_self, point_update]
      exact key (fun z v G => F () ⟨{ s with
        made := y :: s.made, facts := .has y v :: .at y z :: s.facts, charge := s.charge + s.cost (.bind y), hit := False }, update T y (some v), G⟩)
        (𝒯.point y a') (𝒯.same y a') (𝒯.point y a) (𝒯.same y a) e
    · have := b () (update a y (cast (𝒯.same y a) r.1)) r.2
      refine Below.set (facts := Fact.at y (𝒯.point y a) :: s.facts) m (List.forall_mem_cons.2 ⟨n, sane.facts⟩) _
        (F := fun T => F () ⟨s.after (update a y (cast (𝒯.same y a) r.1)) (.bind y) (), T, r.2⟩) ?_
      simp only [State.after, State.note, if_neg m, update_self, point_update] at this ⊢
      refine this ⟨k.1, fun z t => ?_⟩
      by_cases e : z = 𝒯.point y a
      · subst e; exact .inr ⟨y, List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
      · have : G z ≠ none := by rcases mem_call hr with u | u <;> rw [u] at t <;> simpa only [update_of_ne e] using t
        exact (more (l := [_, _]) this).imp_right fun ⟨d, hd, e⟩ => ⟨d, List.mem_cons_of_mem _ hd, e⟩

theorem below_risk (top : Φ ≠ ⊤) (p : Prog 𝒯.Call Call.Reply Bool) :
    ∀ (s : 𝒯.State) G, ¬ s.hit → s.Sane → Posted s G → Below s.made s.facts (Φ - s.charge) fun T => risk Φ p ⟨s, T, G⟩ := by
  induction p with
  | ret b => exact fun s G h _ _ m _ => by simp only [risk, val_ret, ind_neg fun x : s.hit ∧ _ => h x.1, mul_zero, tsum_zero, zero_le]
  | draw q k ih => exact fun s G h sane b => by simp only [risk, val_draw]; exact Below.draw q fun y _ => ih y s G h sane b
  | ask x k ih =>
    intro s G h sane b m f
    simp only [risk, val_ask]
    by_cases c : s.charge + s.cost x ≤ Φ
    · have fin : s.cost x ≠ ⊤ := ne_top_of_le_ne_top top (le_add_self.trans c)
      have rest := Below.step h sane (ENNReal.add_ne_top.1 fin).1 (c := Φ - (s.charge + s.cost x)) (F := fun r st => risk Φ (k r) st) b
        (fun r a G b => ih r (s.after a x r) G id (let n := sane.next a r fin; ⟨n.1, n.2, n.3⟩) b) m f
      refine le_trans ?_ ((add_le_add (f.hit h sane b fin) rest).trans ?_)
      · rw [← ENNReal.tsum_add]
        refine ENNReal.tsum_le_tsum fun T => ?_
        rw [← mul_add, ← Key.avg_add]
        exact mul_le_mul_right (avg_le_avg fun r _ => risk_clear _ _) _
      · rw [← add_mul]
        refine mul_le_mul_left (ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top top (le_self_add.trans c)) ?_) _
        rw [← add_assoc]
        exact (add_tsub_cancel_of_le c).le
    · refine le_trans (le_of_eq (ENNReal.tsum_eq_zero.2 fun T => mul_eq_zero_of_right _ (le_antisymm ?_ zero_le))) zero_le
      refine (avg_le_avg fun r hr => (risk_le _ _).trans (ind_neg ?_).le).trans (avg_const _ 0).le
      obtain ⟨a, e⟩ := mem_kernel hr
      rwa [e, State.next_charge h]
end Terms
theorem termsRisk : TermsRisk := fun 𝒯 p Φ => by
  by_cases top : Φ = ⊤
  · exact top ▸ le_top
  have := Terms.below_risk top p .start (fun _ => none) id Terms.State.sane_start ⟨le_rfl, fun _ n => (n rfl).elim⟩ _ Terms.fair_start
  rw [tsum_eq_single (fun _ => none) fun T h => by rw [ind_neg h, zero_mul], tsum_eq_single (fun _ => none) fun T h => ind_neg h,
    ind_pos rfl, one_mul, mul_one] at this
  exact this.trans tsub_le_self
end Ogive

import QuorumLock.Proof.Span.FirstCalls
import QuorumLock.Proof.Hiding.Resample
/-! # No check passes under a second key -/
open Finset
open scoped BigOperators ENNReal

namespace QuorumLock.Opening.Checks
open Shared.QueryTrees QuorumLock.Adaptive

variable {I O α : Type} [DecidableEq I] [Fintype O] [Nonempty O]

def FreshHit (G : I → O) (bad : I → O → Prop) : Alg I O α → Finset I → Prop
  | .ret _, _ => False
  | .ask a c, A => if a ∈ A then FreshHit G bad (c (G a)) A else bad a (G a) ∨ FreshHit G bad (c (G a)) (insert a A)

variable [Fintype I]

theorem freshHit_le (bad : I → O → Prop) (p : ℝ≥0∞) (hp : ∀ a, Ex (unif O) (fun v => ind (bad a v)) ≤ p) :
    ∀ (t : Alg I O α) (Q : ℕ), t.Bound (fun _ => True) Q → ∀ (A : Finset I) (g0 : I → O),
      Ex (unif (I → O)) (fun G => ind (FreshHit (ow A g0 G) bad t A)) ≤ Q * p
  | .ret _, Q, _, A, g0 => by simp [FreshHit, ind]
  | .ask a c, Q, hb, A, g0 => by
    obtain ⟨Q', rfl, hc⟩ := (Alg.bound_ask.1 hb).1 trivial
    by_cases ha : a ∈ A
    · have e : ∀ G, FreshHit (ow A g0 G) bad (.ask a c) A = FreshHit (ow A g0 G) bad (c (g0 a)) A := by
        intro G; simp only [FreshHit, if_pos ha, ow]
      simp only [e]
      refine le_trans (freshHit_le bad p hp (c (g0 a)) Q' (hc _) A g0) ?_
      gcongr; simp
    · have hsplit : ∀ G v, ow A g0 (Function.update G a v) = ow (insert a A) (Function.update g0 a v) G := by
        intro G v; funext i
        by_cases hi : i = a
        · subst hi; simp [ow, ha]
        · by_cases hA : i ∈ A <;> simp [ow, hi, hA]
      have hval : ∀ G v, ow (insert a A) (Function.update g0 a v) G a = v := by intro G v; simp [ow]
      have e : ∀ v G, FreshHit (ow A g0 (Function.update G a v)) bad (.ask a c) A =
          (bad a v ∨ FreshHit (ow (insert a A) (Function.update g0 a v) G) bad (c v) (insert a A)) := by
        intro v G
        simp only [FreshHit, if_neg ha, hsplit, hval]
      rw [Ex_ufun_update a]
      simp only [e]
      calc _ ≤ Ex (unif O) fun v => ind (bad a v) + (Q' : ℝ≥0∞) * p := by
            refine Ex_mono _ fun v => ?_
            refine le_trans (Ex_mono _ fun G => ind_or _ _) ?_
            rw [Ex_add, Ex_const]
            exact add_le_add le_rfl (freshHit_le bad p hp (c v) Q' (hc _) _ _)
        _ ≤ p + Q' * p := by rw [Ex_add, Ex_const]; exact add_le_add (hp a) le_rfl
        _ = _ := by push_cast; ring

theorem asked_freshHit (G : I → O) (bad : I → O → Prop) :
    ∀ (t : Alg I O α) (A : Finset I), (∀ q ∈ A, ¬ bad q (G q)) → (∃ q ∈ t.asked G, bad q (G q)) → FreshHit G bad t A
  | .ret _, _, _, ⟨q, hq, _⟩ => by simp at hq
  | .ask a c, A, hA, ⟨q, hq, hb⟩ => by
    simp only [Alg.asked_ask, List.mem_cons] at hq
    simp only [FreshHit]
    by_cases ha : a ∈ A
    · rw [if_pos ha]
      rcases hq with rfl | hq
      · exact absurd hb (hA _ ha)
      · exact asked_freshHit G bad (c (G a)) A hA ⟨q, hq, hb⟩
    · rw [if_neg ha]
      by_cases hba : bad a (G a)
      · exact Or.inl hba
      · right
        refine asked_freshHit G bad (c (G a)) (insert a A) (fun q' hq' => ?_) ?_
        · rw [Finset.mem_insert] at hq'
          rcases hq' with rfl | hq'
          · exact hba
          · exact hA q' hq'
        · rcases hq with rfl | hq
          · exact absurd hb hba
          · exact ⟨q, hq, hb⟩

variable {J : Type} [Fintype J] [DecidableEq J]

open Classical in
noncomputable def reroute (tgt : J → I) (c : J → O) : Alg I O α → Alg I O α
  | .ret a => .ret a
  | .ask a k => if h : ∃ j, tgt j = a then reroute tgt c (k (c h.choose)) else .ask a fun o => reroute tgt c (k o)

theorem reroute_bound (tgt : J → I) (c : J → O) : ∀ (t : Alg I O α) (Q : ℕ), t.Bound (fun _ => True) Q →
    (reroute tgt c t).Bound (fun _ => True) Q
  | .ret _, _, _ => by simp [reroute]
  | .ask a k, Q, hb => by
    obtain ⟨Q', rfl, hk⟩ := (Alg.bound_ask.1 hb).1 trivial
    simp only [reroute]
    split_ifs
    · exact (reroute_bound tgt c _ Q' (hk _)).mono (by omega)
    · exact Alg.bound_ask.2 ⟨fun _ => ⟨Q', rfl, fun o => reroute_bound tgt c _ Q' (hk o)⟩, fun h => absurd trivial h⟩

theorem reroute_asked (tgt : J → I) (htgt : Function.Injective tgt) (c : J → O) (G : I → O) :
    ∀ (t : Alg I O α) (q : I), q ∈ t.asked (Function.extend tgt c G) → (∀ j, tgt j ≠ q) →
      q ∈ (reroute tgt c t).asked G
  | .ret _, _, hq, _ => by simp at hq
  | .ask a k, q, hq, hoff => by
    classical
    simp only [Alg.asked_ask, List.mem_cons] at hq
    simp only [reroute]
    split_ifs with h
    · have ha : Function.extend tgt c G a = c h.choose := by
        have := htgt.extend_apply c G h.choose
        rw [h.choose_spec] at this
        exact this
      rcases hq with rfl | hq
      · exact absurd h.choose_spec (hoff _)
      · rw [ha] at hq
        exact reroute_asked tgt htgt c G _ q hq hoff
    · have ha : Function.extend tgt c G a = G a := Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => h ⟨j, hj⟩
      simp only [Alg.asked_ask, List.mem_cons]
      rcases hq with rfl | hq
      · exact Or.inl rfl
      · rw [ha] at hq
        exact Or.inr (reroute_asked tgt htgt c G _ q hq hoff)

theorem checks_bind_tree (tgt : J → I) (htgt : Function.Injective tgt) (nm : I → Option J)
    (hnm : ∀ j, nm (tgt j) = some j) (Q : ℕ) (t : (J → O) → Alg I O α) (ht : ∀ c, (t c).Bound (fun _ => True) Q) :
    Ex (unif (I → O)) (fun G => ind (∃ q ∈ (t (fun j => G (tgt j))).asked G, ∃ j, nm q = some j ∧ q ≠ tgt j ∧
      G q = G (tgt j))) ≤ Q * (Fintype.card O : ℝ≥0∞)⁻¹ := by
  classical
  rw [Ex_extend tgt htgt, Ex_comm]
  refine Ex_le_const _ fun c => ?_
  set bad : I → O → Prop := fun q v => (∀ j, tgt j ≠ q) ∧ ∃ j, nm q = some j ∧ v = c j
  have hext : ∀ G : I → O, ∀ j, Function.extend tgt c G (tgt j) = c j := fun G j => htgt.extend_apply c G j
  have hoff : ∀ G : I → O, ∀ q, (∀ j, tgt j ≠ q) → Function.extend tgt c G q = G q :=
    fun G q hq => Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hq j hj
  have hp : ∀ a, Ex (unif O) (fun v => ind (bad a v)) ≤ (Fintype.card O : ℝ≥0∞)⁻¹ := by
    intro a
    by_cases h : (∀ j, tgt j ≠ a) ∧ ∃ j, nm a = some j
    · obtain ⟨_, j, hj⟩ := h
      refine le_trans (Ex_mono _ fun v => ind_mono fun hv => ?_) (le_of_eq (Ex_unif_hit (c j)))
      obtain ⟨_, j', hj', hv⟩ := hv
      rw [hj] at hj'; cases hj'; exact hv
    · refine le_trans (Ex_le_const (c := 0) _ fun v => ?_) (by simp)
      rw [ind_of_not]; intro hv; exact h ⟨hv.1, hv.2.imp fun j hj => hj.1⟩
  have hA := freshHit_le bad _ hp (reroute tgt c (t c)) Q (reroute_bound tgt c _ Q (ht c)) ∅ (fun _ => Classical.arbitrary _)
  have how : ∀ G : I → O, ow ∅ (fun _ => Classical.arbitrary _) G = G := fun G => by funext i; simp [ow]
  simp only [how] at hA
  refine le_trans (Ex_mono _ fun G0 => ind_mono fun hE => ?_) hA
  simp only [hext] at hE
  obtain ⟨q, hq, j, hj, hne, hv⟩ := hE
  have hoffq : ∀ j', tgt j' ≠ q := by
    intro j' hj'
    subst hj'
    rw [hnm] at hj
    cases hj
    exact hne rfl
  refine asked_freshHit G0 bad _ ∅ (by simp) ⟨q, reroute_asked tgt htgt c G0 _ q hq hoffq, hoffq, j, hj, ?_⟩
  rw [← hoff G0 q hoffq]; exact hv

end QuorumLock.Opening.Checks

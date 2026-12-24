import Graupel.Adaptive.Statement
noncomputable section
namespace Graupel.Adaptive
open Classical Finset
variable {N : ℕ} {D Γ : Type} [DecidableEq D] [AddCommGroup Γ]

/-- Adds γ at one place of the tape. -/
def bump (t : Tape N D Γ) (d : D) (i j : Fin N) (γ : Γ) : Tape N D Γ :=
  fun d' i' j' => t d' i' j' + if d' = d ∧ i' = i ∧ j' = j then γ else 0

theorem view_bump (env : _root_.Adaptive.Env (Act N D) (D → Fin N → Fin N → Option Γ)) (t : Tape N D Γ) (d : D) (i j : Fin N)
    (γ : Γ) : ∀ n, (∀ a ∈ (_root_.Adaptive.view gate env t n).map Prod.fst, ¬ a.Shows d i j) →
      _root_.Adaptive.view gate env (bump t d i j γ) n = _root_.Adaptive.view gate env t n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [_root_.Adaptive.view, List.map_cons, List.mem_cons, forall_eq_or_imp] at h ⊢
    rw [view_bump env t d i j γ n h.2]
    congr 2
    funext d' i' j'
    simp only [gate, bump]
    split_ifs with h1 h2
    · obtain ⟨rfl, rfl, rfl⟩ := h2; exact absurd h1 h.1
    · simp
    · rfl

theorem key_bump (S : Finset (Fin N)) (t : Tape N D Γ) (d : D) (i j : Fin N) (hj : j ∈ S.erase i) (γ : Γ) :
    key S (bump t d i j γ) d i = key S t d i + γ := by
  simp only [key, bump, sum_add_distrib, true_and]
  rw [sum_ite_eq' _ j fun _ => γ, if_pos hj]

omit [DecidableEq D] in
theorem Open.place {S : Finset (Fin N)} {as : List (Act N D)} {d : D} {i : Fin N} (h : Open S as d i) :
    ∃ j ∈ S.erase i, ∀ a ∈ as, ¬ a.Shows d i j := by
  obtain ⟨hi, j, hj, h1, h2⟩ := h
  refine ⟨j, hj, fun a ha s => ?_⟩
  cases a with
  | send j' d' => obtain ⟨rfl, rfl⟩ := s; exact h2 ha
  | corrupt j' => rcases s with rfl | rfl <;> contradiction

theorem bump_bump (t : Tape N D Γ) (d : D) (i j : Fin N) (γ : Γ) : bump (bump t d i j γ) d i j (-γ) = t := by
  funext d' i' j'
  simp only [bump]
  split_ifs <;> simp

theorem gate_holds : Gate := by
  intro N D Γ _ _ _ _ S env n A guess V
  let O (v : Seen N D Γ) : Prop := Aims S v (guess v)
  let J (v : Seen N D Γ) : Fin N := if h : O v then h.place.choose else (guess v).2.1
  have hJ (v) (h : O v) : J v ∈ (S (guess v).1).erase (guess v).2.1 ∧
      ∀ a ∈ v.map Prod.fst, ¬ a.Shows (guess v).1 (guess v).2.1 (J v) := by
    simp only [J, dif_pos h]; exact h.place.choose_spec
  let B (t : Tape N D Γ) (γ : Γ) : Tape N D Γ := bump t (guess (V t)).1 (guess (V t)).2.1 (J (V t)) γ
  let K (t : Tape N D Γ) : Γ := key (S (guess (V t)).1) t (guess (V t)).1 (guess (V t)).2.1
  have hv (t) (h : O (V t)) (γ) : V (B t γ) = V t := view_bump env _ _ _ _ _ n (hJ _ h).2
  have hk (t) (h : O (V t)) (γ) : K (B t γ) = K t + γ := by
    simp only [K, hv t h]; exact key_bump _ t _ _ _ (hJ _ h).1 γ
  have back (t) (h : O (V t)) (γ) : B (B t γ) (-γ) = t := by
    have := bump_bump t (guess (V t)).1 (guess (V t)).2.1 (J (V t)) γ
    rw [← hv t h γ] at this
    simp only [B] at this ⊢
    rw [hv t h γ] at this ⊢
    exact this
  rw [← Nat.card_eq_fintype_card (α := Γ), ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun x => ⟨B x.1.1 x.2, by rw [hv _ x.1.2.2.1]; exact ⟨x.1.2.1, x.1.2.2.1⟩⟩
      invFun := fun t => (⟨B t.1 ((guess (V t.1)).2.2 - K t.1), by
        rw [hv _ t.2.2]
        refine ⟨t.2.1, t.2.2, ?_⟩
        have := hk _ t.2.2 ((guess (V t.1)).2.2 - K t.1)
        simp only [K, hv _ t.2.2] at this
        rw [Hits, this]; simp⟩, -((guess (V t.1)).2.2 - K t.1))
      left_inv := ?_, right_inv := fun t => Subtype.ext (back _ t.2.2 _) }
  rintro ⟨⟨t, ht⟩, γ⟩
  have e : (guess (V (B t γ))).2.2 - K (B t γ) = -γ := by
    have : K t = (guess (V t)).2.2 := ht.2.2
    rw [hk t ht.2.1, hv t ht.2.1, this]; simp
  refine Prod.ext (Subtype.ext ?_) ?_
  · simp only [e]; exact back t ht.2.1 γ
  · simp only [e, neg_neg]

theorem gateMany_holds : GateMany := by
  intro N D Γ _ _ _ _ S env n Q asks V hQ
  rcases isEmpty_or_nonempty (D × Fin N × Γ) with h | ⟨⟨g0⟩⟩
  · have : IsEmpty {t : Tape N D Γ // ∃ k ≤ n, ∃ g ∈ asks (V t k), Aims S (V t k) g ∧ Hits S t g} :=
      ⟨fun ⟨_, _, _, g, _⟩ => h.false g⟩
    simp
  have one (k l : ℕ) := gate_holds N D Γ S env k (fun v => l < (asks v).length) fun v => (asks v).getD l g0
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at one ⊢
  let E (k l : ℕ) : Finset (Tape N D Γ) := {t | l < (asks (V t k)).length ∧ Aims S (V t k) ((asks (V t k)).getD l g0) ∧
    Hits S t ((asks (V t k)).getD l g0)}
  have len (t k) (hk : k ∈ range (n + 1)) : (asks (V t k)).length ≤ Q :=
    (single_le_sum (f := fun k => (asks (V t k)).length) (fun _ _ => Nat.zero_le _) hk).trans (hQ t)
  have sub : ({t | ∃ k ≤ n, ∃ g ∈ asks (V t k), Aims S (V t k) g ∧ Hits S t g} : Finset (Tape N D Γ)) ⊆
      (range (n + 1)).biUnion fun k => (range Q).biUnion fun l => E k l := by
    intro t ht
    obtain ⟨k, hk, g, hg, h⟩ := (mem_filter.1 ht).2
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hg
    have hk' : k ∈ range (n + 1) := mem_range.2 (by omega)
    refine mem_biUnion.2 ⟨k, hk', mem_biUnion.2 ⟨l, mem_range.2 (hl.trans_le (len t k hk')), mem_filter.2 ⟨mem_univ _, hl, ?_⟩⟩⟩
    rwa [List.getD_eq_getElem _ _ hl]
  calc _ ≤ (∑ k ∈ range (n + 1), ∑ l ∈ range Q, #(E k l)) * Fintype.card Γ :=
        Nat.mul_le_mul_right _ ((card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun k _ => card_biUnion_le)))
    _ ≤ ∑ k ∈ range (n + 1), ∑ l ∈ range Q, ∑ t : Tape N D Γ, if l < (asks (V t k)).length then 1 else 0 := by
        rw [sum_mul]
        refine sum_le_sum fun k _ => ?_
        rw [sum_mul]
        refine sum_le_sum fun l _ => ((one k l).trans_le (card_le_card fun t ht => ?_)).trans (card_filter ..).le
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2.1⟩
    _ = ∑ t : Tape N D Γ, ∑ k ∈ range (n + 1), ∑ l ∈ range Q, if l < (asks (V t k)).length then 1 else 0 := by
        rw [sum_comm (s := univ)]
        exact sum_congr rfl fun k _ => sum_comm
    _ ≤ ∑ t : Tape N D Γ, Q := by
        refine sum_le_sum fun t _ => le_trans (sum_le_sum fun k _ => ?_) (hQ t)
        rw [← card_filter]
        exact (card_le_card fun l hl => mem_range.2 (mem_filter.1 hl).2).trans (card_range _).le
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]

end Graupel.Adaptive

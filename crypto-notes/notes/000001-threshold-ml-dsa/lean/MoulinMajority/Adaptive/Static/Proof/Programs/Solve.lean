-- Counterpart under static corruption: `MoulinMajority.Proof.Programs.Solve`.
import MoulinMajority.Adaptive.Static.Proof.Programs.Fill
import MoulinMajority.Adaptive.Static.Proof.Programs.Within
open Moulin
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {β : Type}

theorem readsBelow_of {n : Bool → ℕ} {x : Relation Affine} (hv : x.v ∈ belowSub n)
    (hp : ∀ z ∈ x.pairs, z.1 ∈ belowSub n ∧ z.2 ∈ belowSub n) : ReadsBelow n x := by
  intro v v' h
  have h' : ∀ b k, k < n b → v b k = v' b k := h
  simp only [Relation.truth, onPoints, read]
  congr 1
  · congr 1; apply List.map_congr_left; intro z hz
    rw [(hp z hz).1 v' v h', (hp z hz).2 v' v h']
  · exact hv v' v h'
theorem walk_prefix : ∀ (p : Program Affine β) (n : Bool → ℕ) (s : List OpenedRelation) (γ : List (Broadcast G)) b seen γ',
    walk p n s γ = some (b, seen, γ') → ∃ l, seen = s ++ l
  | .done _, _, _, _, _, _, _, h => by simp [walk] at h; exact ⟨[], by simp [h.2.1]⟩
  | .fail, _, _, _, _, _, _, h => by simp [walk] at h
  | .step _ _, _, _, [], _, _, _, h => by simp [walk] at h
  | .step c k, n, s, r :: γ, b, seen, γ', h => by
    obtain ⟨l, hl⟩ := walk_prefix _ _ _ γ b seen γ' h
    rw [hl, List.append_assoc]; exact ⟨_, rfl⟩
theorem results_map_fst : ∀ (c : List (Relation Affine)) (n : Bool → ℕ) (y : List Fp), y.length = c.length →
    (results c n y).map (·.1) = y
  | [], _, [], _ => rfl
  | x :: c, n, y :: ys, h => by
    rw [results_cons, List.map_cons, results_map_fst c _ ys (by simpa using h)]
theorem eval_cell_one (v : Dealt) (b : Bool) (N : ℕ) (a : Fp) : read v (cell b N + a • (1 : Affine)) = v b N + a := by
  show (cell b N) v + a • (1 : Affine) v = v b N + a
  have h1 : (1 : Affine) v = 1 := rfl
  rw [h1, smul_eq_mul, mul_one]
  rfl

theorem solve_core : ∀ (p : Program Affine β) (n : Bool → ℕ) (seen₀ : List OpenedRelation) (γ : List (Broadcast G)) (b : β)
    (seen : List OpenedRelation) (γ' : List (Broadcast G)) (s w cl pr : ℕ) (m : Bool → ℕ) (A B : Submodule Fp Affine),
    walk p n seen₀ γ = some (b, seen, γ') → p.Uses (fun _ => True) s w cl pr m → p.Reads (fun _ _ _ => True) A B →
    A ≤ belowSub n → ∃ (M : Finset (Bool × ℕ)) (fill : Dealt → Dealt), (∀ z ∈ M, n z.1 ≤ z.2 ∧ z.2 < n z.1 + m z.1) ∧
      (∀ v v', (∀ b k, (b, k) ∉ M → v b k = v' b k) → fill v = fill v') ∧ (∀ v b k, (b, k) ∉ M → fill v b k = v b k) ∧
      (∀ v, Met v seen → ∀ z ∈ M, v z.1 z.2 = fill v z.1 z.2) ∧
      ∃ ys : List (List Fp), ∀ v (last : List (List Fp) → Prop → β → Prop), p.Sem (fill v) last →
        ∃ P, last ys P b ∧ (Met (fill v) seen ↔ Met (fill v) seen₀ ∧ P)
  | .done b', n, seen₀, γ, b, seen, γ', s, w, cl, pr, m, A, B, hw, hu, hr, hA => by
    simp only [walk, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl, rfl⟩ := hw
    exact ⟨∅, id, by simp, fun v v' h => funext fun b => funext fun k => h b k (by simp), fun _ _ _ _ => rfl, by simp,
      [], fun v last hs => ⟨True, hs, by simp⟩⟩
  | .fail, _, _, _, _, _, _, _, _, _, _, _, _, _, hw, _, _, _ => by simp [walk] at hw
  | .step _ _, _, _, [], _, _, _, _, _, _, _, _, _, _, hw, _, _, _ => by simp [walk] at hw
  | .step c k, n, seen₀, r₀ :: γ, b, seen, γ', s, w, cl, pr, m, A, B, hw, hu, hr, hA => by
    have hw' : walk (k (results c n ((List.range c.length).map fun j => (r₀.sum j).1))) (assign c n).2
      (seen₀ ++ entries c n ((List.range c.length).map fun j => (r₀.sum j).1)) γ = some (b, seen, γ') := hw
    have hy : ((List.range c.length).map fun j => (r₀.sum j).1).length = c.length := by simp
    generalize (List.range c.length).map (fun j => (r₀.sum j).1) = y at hy hw'
    simp only [Program.Uses] at hu
    simp only [Program.Reads] at hr
    obtain ⟨-, -, -, -, u4, u5⟩ := hu
    have hRB : ∀ x ∈ c, ReadsBelow n x := fun x hx =>
      readsBelow_of (hA (hr.1 x hx).1) fun z hz => ⟨hA ((hr.1 x hx).2 z hz).1, hA ((hr.1 x hx).2 z hz).2⟩
    have hf := results_fitted c n y hy
    have hcur : ∀ b, (assign c n).2 b = n b + masksOf c b := assign_cursor c n
    have ht : ∀ b, n b + masksOf c b ≤ (assign c n).2 b := fun b => (hcur b).ge
    obtain ⟨M₂, fill₂, r₂, d₂, o₂, e₂, ys₂, s₂⟩ := solve_core (k (results c n y)) (assign c n).2 (seen₀ ++ entries c n y) γ b
      seen γ' (s - 1) w (cl - c.length) (pr - productsOf c) (fun b => m b - masksOf c b) _ _ hw' (u5 _ hf.length_eq.symm)
      (hr.2 _ hf) (sup_le (hA.trans (belowSub_mono fun b => by rw [hcur]; omega))
        (masked_below (p := fun _ => True) hy ht fun b _ N hN => below_cell hN))
    have hcell : ∀ z ∈ flightCells c n, z ∉ M₂ := fun z hz hz₂ => by
      have := (flightCells_range c n z hz).2; have := (r₂ z hz₂).1; rw [hcur] at this; omega
    have hlow₂ : ∀ b' k', k' < n b' → (b', k') ∉ M₂ := fun b' k' hk h => by
      have := (r₂ _ h).1; rw [hcur] at this; simp at this; omega
    have hlow₁ : ∀ b' k', k' < n b' → (b', k') ∉ flightCells c n := fun b' k' hk h => by
      have := (flightCells_range c n _ h).1; simp at this; omega
    refine ⟨flightCells c n ∪ M₂, fun v => fill₂ (fillFlight c n y v), ?_, ?_, ?_, ?_, y :: ys₂, ?_⟩
    · intro z hz
      rcases mem_union.1 hz with hz | hz
      · have := flightCells_range c n z hz; have := u4 z.1; omega
      · have := r₂ z hz; rw [hcur] at this; have := u4 z.1; omega
    · intro v v' h
      apply d₂
      intro b' k' hk
      by_cases hc : (b', k') ∈ flightCells c n
      · exact fillFlight_dep c n y v v' hy hRB (fun _ => le_rfl)
          (fun b k hk => h b k fun hm => (mem_union.1 hm).elim (hlow₁ b k hk) (hlow₂ b k hk)) (b', k') hc
      · rw [fillFlight_off c n y v b' k' hc, fillFlight_off c n y v' b' k' hc]
        exact h b' k' fun hm => (mem_union.1 hm).elim hc hk
    · intro v b' k' hk
      show fill₂ (fillFlight c n y v) b' k' = v b' k'
      rw [o₂ _ b' k' fun h => hk (mem_union_right _ h), fillFlight_off c n y v b' k' fun h => hk (mem_union_left _ h)]
    · intro v hv
      obtain ⟨l, hl⟩ := walk_prefix _ _ _ γ b seen γ' hw'
      have hE : Met v (entries c n y) := by rw [hl, met_append, met_append] at hv; exact hv.1.2
      have hff : fillFlight c n y v = v := by
        funext b' k'
        by_cases hc : (b', k') ∈ flightCells c n
        · exact (met_fill c n y v hy hE (b', k') hc).symm
        · exact fillFlight_off c n y v b' k' hc
      intro z hz
      simp only [hff]
      rcases mem_union.1 hz with hz | hz
      · exact (o₂ v z.1 z.2 (hcell z hz)).symm
      · exact e₂ v hv z hz
    · intro v last hs
      have hbelow : ∀ b' k', k' < n b' → fill₂ (fillFlight c n y v) b' k' = v b' k' := fun b' k' hk => by
        rw [o₂ _ b' k' (hlow₂ b' k' hk), fillFlight_off c n y v b' k' (hlow₁ b' k' hk)]
      have hon : ∀ z ∈ flightCells c n, fill₂ (fillFlight c n y v) z.1 z.2 = fillFlight c n y v z.1 z.2 :=
        fun z hz => o₂ _ z.1 z.2 (hcell z hz)
      have hmeet : List.Forall₂ (MeetsAt (fill₂ (fillFlight c n y v))) c (results c n y) := by
        rw [List.forall₂_iff_zip]
        refine ⟨hf.length_eq, fun {x r} hz => ⟨(List.forall₂_iff_zip.1 hf).2 hz, fun hm => ?_⟩⟩
        obtain ⟨b', hb'⟩ := Option.ne_none_iff_exists'.1 hm
        obtain ⟨N, hN, e, hv⟩ := results_fill c n y v hy hRB (fun _ => le_rfl) (x, r) hz b' hb'
        simp only at e hv
        rw [e, eval_cell_one, hon (b', N) hN]
        simp only at hv ⊢
        rw [hv, sub_add_cancel]
        exact hRB x (List.of_mem_zip hz).1 v _ fun b k hk => (hbelow b k hk).symm
      simp only [Program.Sem] at hs
      obtain ⟨P', h1, h2⟩ := s₂ (fillFlight c n y v) _ (hs _ hmeet)
      rw [results_map_fst c n y hy] at h1
      refine ⟨_, h1, ?_⟩
      rw [h2, met_append, met_filled c n y v _ hy hRB (fun _ => le_rfl) hon hbelow]
      tauto

theorem solves : Solves := by
  intro G β p n seen₀ γ b seen γ' s w cl pr m A B hw hu hr hA
  obtain ⟨M, fill, hr', hd, ho, he, hs⟩ := solve_core p n seen₀ γ b seen γ' s w cl pr m A B hw hu hr hA
  refine ⟨M, fill, hr', hd, ho, fun v => ?_, hs⟩
  have self : ∀ v, (∀ z ∈ M, v z.1 z.2 = fill v z.1 z.2) → fill v = v := fun v h => funext fun b => funext fun k => by
    by_cases hm : (b, k) ∈ M
    · exact (h (b, k) hm).symm
    · exact ho v b k hm
  constructor
  · intro hv; have e := he v hv; exact ⟨e, by rw [self v e]; exact hv⟩
  · rintro ⟨e, hv⟩; rwa [self v e] at hv
end MoulinMajority.Adaptive

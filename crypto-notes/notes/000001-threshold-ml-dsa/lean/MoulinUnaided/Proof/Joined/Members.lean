import MoulinUnaided.Statement.Joined
import MoulinUnaided.Statement.ProgramsGive
import MoulinUnaided.Proof.Placing.Run
import MoulinUnaided.Proof.Placing.A5
/-! # Members and parties -/
noncomputable section
namespace MoulinUnaided.Joined
open Common Common.Threshold Moulin Finset Classical Function
variable {Z : Members} {C : Finset ℕ} {R : ℕ}

/-- The setup of the black box with these memberships. -/
abbrev box (Z : Members) (C : Finset ℕ) (R : ℕ) : Box.Setup :=
  ⟨Z.n, 0, 0, 0, 0, (Z.setup C R).C, Z.home, (Z.setup C R).point, Z.T, fun _ => .c128, R⟩
abbrev Members.on (Z : Members) (ρ : ℕ) : Finset (Fin Z.n) := {j | Z.home j = ρ}
theorem mem_bad {j : Fin Z.n} : j ∈ (Z.setup C R).C ↔ Z.card j ∈ C := by simp
theorem member_none {S : Finset (Fin Z.n)} {i : ℕ} (h : i ∉ S.image Z.card) : Z.member S i = none := by
  rw [Members.member, filter_eq_empty_iff.2 fun j hj e => h (mem_image.2 ⟨j, hj, e⟩)]; rfl
theorem task_S (key : Key) (t : Job Z C R) : (taskOf key t).S = t.old.image Z.card := by
  obtain ⟨_ | _ | _⟩ := t <;> rfl
theorem old_on {t : Job Z C R} (ht : t.Ok) : ∃ ρ, t.old ⊆ Z.on ρ := by
  obtain ⟨ρ | ⟨S, ρ, _⟩ | ⟨S, ρ, _⟩⟩ := t
  exacts [⟨ρ, subset_rfl⟩, ⟨ρ, ht.2.1⟩, ⟨ρ, ht.2.1⟩]
theorem rules_ok (n : ℕ) : (rules n : Engine.Rules (Z.setup C R)).Ok := fun t ht =>
  Proof.Names.fits _ ht (Proof.Placing.placingOk _ (by
    obtain ⟨_ | ⟨S, ρ, no, K⟩ | _⟩ := t
    · trivial
    · obtain ⟨-, -, -, h4, h32, -⟩ := ht
      exact ⟨by omega, by omega⟩
    · trivial)) _

variable (hZ : Z.Ok C) {ρ : ℕ}
include hZ
theorem card_mono (ρ : ℕ) : StrictMonoOn Z.card (Z.on ρ) := fun i hi j hj =>
  hZ.1 i j ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm)
theorem member_card {S : Finset (Fin Z.n)} (hS : S ⊆ Z.on ρ) {j} (hj : j ∈ S) : Z.member S (Z.card j) = some j := by
  have : S.filter (Z.card · = Z.card j) = {j} := eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hj, rfl⟩, fun i hi =>
    (card_mono hZ ρ).injOn (hS (mem_filter.1 hi).1) (hS hj) (mem_filter.1 hi).2⟩
  rw [Members.member, this]; rfl
omit hZ in
theorem bad_image (ρ : ℕ) {d : DecidablePred (· ∈ C)} :
    @filter _ _ d (Z.com ρ).parties = (Z.on ρ ∩ (Z.setup C R).C).image Z.card := by
  ext i
  simp only [Members.com, mem_filter, mem_image, mem_inter]
  exact ⟨fun ⟨⟨j, hj, e⟩, h⟩ => ⟨j, ⟨hj, mem_univ _, e ▸ h⟩, e⟩, fun ⟨j, ⟨hj, h⟩, e⟩ => ⟨⟨j, hj, e⟩, e ▸ h.2⟩⟩
theorem card_parties (ρ : ℕ) : #(Z.com ρ).parties = #(Z.on ρ) := card_image_of_injOn (card_mono hZ ρ).injOn
theorem card_bad (ρ : ℕ) {d : DecidablePred (· ∈ C)} : #(@filter _ _ d (Z.com ρ).parties) = #(Z.on ρ ∩ (Z.setup C R).C) := by
  rw [bad_image (R := R)]
  exact card_image_of_injOn ((card_mono hZ ρ).injOn.mono (coe_subset.2 inter_subset_left))
theorem setup_ok : (Z.setup C R).Ok := by
  refine ⟨fun j => ?_, fun ρ => ⟨fun i hi j hj h => ?_, ?_⟩⟩
  · have m : Z.card j ∈ (Z.com (Z.home j)).parties := mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, rfl⟩)
    refine ⟨card_pos.2 ⟨Z.card j, (mem_filter (p := (· ≤ Z.card j))).2 ⟨m, le_rfl⟩⟩, le_trans (card_filter_le (Z.com (Z.home j)).parties _) ?_⟩
    rcases hZ.2 (Z.home j) with h | h
    exacts [h.2.2.1, absurd m (h.1 ▸ notMem_empty _)]
  · have lt := card_mono hZ ρ hi hj h
    show MoulinUnaided.rank (Z.com (Z.home i)).parties (Z.card i) < MoulinUnaided.rank (Z.com (Z.home j)).parties (Z.card j)
    rw [show Z.home i = ρ from (mem_filter.1 hi).2, show Z.home j = ρ from (mem_filter.1 hj).2]
    exact card_lt_card ⟨fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.trans lt.le⟩, fun h =>
      (mem_filter.1 (h (x := Z.card j) (mem_filter.2 ⟨mem_image_of_mem _ hj, Nat.le_refl _⟩))).2.not_gt lt⟩
  · have e₁ := card_parties hZ ρ
    rcases hZ.2 ρ with ⟨a, b, c, d⟩ | ⟨a, b, c⟩
    · exact ⟨a, b.trans c, card_bad (R := R) hZ ρ ▸ d, .inr (e₁ ▸ b)⟩
    · have e : Z.on ρ = ∅ := image_eq_empty.1 a
      exact ⟨b, c, (card_le_card inter_subset_left).trans_lt (by rw [show (Z.setup C R).on ρ = ∅ from e]; exact b.trans_lt' two_pos), .inl e⟩
theorem box_ok : (box Z C R).Ok := setup_ok (R := R) hZ
theorem lead_eq (key : Key) {t : Job Z C R} (ht : t.Ok) {h} (hh : (Engine.honest t.old).head? = some h) :
    (taskOf key t).lead (· ∈ C) = Z.card h := by
  obtain ⟨ρ, hρ⟩ := old_on ht
  obtain ⟨l, e⟩ := List.head?_eq_some_iff.1 hh
  have m (j) : j ∈ h :: l ↔ j ∈ t.old ∧ Z.card j ∉ C := by rw [← e, Engine.honest, mem_sort, mem_sdiff, mem_bad]
  have so : (h :: l).Pairwise (· ≤ ·) := e ▸ pairwise_sort _ _
  have hm := (m h).1 List.mem_cons_self
  refine IsLeast.csInf_eq ⟨⟨task_S key t ▸ mem_image_of_mem _ hm.1, hm.2⟩, fun i ⟨hi, hb⟩ => ?_⟩
  obtain ⟨j, hj, rfl⟩ := mem_image.1 (task_S key t ▸ hi)
  refine (card_mono hZ ρ).monotoneOn (hρ hm.1) (hρ hj) ?_
  rcases List.mem_cons.1 ((m j).2 ⟨hj, hb⟩) with rfl | hl
  exacts [le_rfl, List.rel_of_pairwise_cons so hl]
variable (K : Type) [_root_.Field K] {j : Fin Z.n} (hj : j ∈ Z.on ρ)
include hj
theorem vanish_eq : vanish K (Z.com ρ) (· ∈ C) (Z.card j) = Box.lag (G := box Z C R) K ρ j := by
  rw [vanish, bad_image (R := R) ρ,
    prod_image ((card_mono hZ ρ).injOn.mono (coe_subset.2 inter_subset_left))]
  refine prod_congr rfl fun c hc => ?_
  simp only [Box.node, Option.elim_some, (mem_filter.1 hj).2, show Z.home c = ρ from (mem_filter.1 (mem_inter.1 hc).1).2, div_eq_mul_inv]
theorem sharing_eq {V : Type} [AddCommGroup V] [Module K V] (k : V) (ψ : Fin 127 → V) :
    sharing K (Z.com ρ) (· ∈ C) k ψ (Z.card j) = Box.curve (G := box Z C R) K ρ k ψ j := by
  rw [sharing, vanish_eq (R := R) hZ K hj, card_bad (R := R) hZ ρ]
  simp only [Box.curve, Box.node, Option.elim_some, (mem_filter.1 hj).2]
  rfl
end MoulinUnaided.Joined

import LargeRobust.Statement.Blame
import MoulinCores.Proof.Join.Figures

/-! # The gate, the locks, decoding and figures -/
noncomputable section
namespace LargeRobust
open Common SeedEngine Finset Function Classical Polynomial
open MoulinCores (bits)
open MoulinCores.Join

theorem gate : Gate := by
  intro H L K M r C same
  refine ⟨fun j hj l hl ⟨ℓ, m, s, ne⟩ => ne ((s.resolve_left hl).trans ?_), fun j l ℓ ν x f record => ?_⟩
  · rw [Run.own, Run.own, same l hl j hj, Sym2.eq_swap]
  have own (b : Bool) : r.own (Run.pair j l b) (Run.pair j l (!b)) ℓ = r.mark s(j, l) ℓ (r.key (Run.pair j l b) (Run.pair j l (!b))) := by
    cases b
    · exact congrArg (r.mark · ℓ _) Sym2.eq_swap
    · rfl
  refine ⟨fun b n => by_contra fun hb => ?_, fun ne c => ?_⟩
  · obtain ⟨e₁, e₂, -⟩ := f b hb
    rcases n with n | ⟨-, b', k, hk, pr, n⟩
    · exact n (e₂.trans e₁.symm)
    · exact n (by rw [(record b hb).2 b' k hk pr, e₂, own])
  by_cases e : ∀ b, x.signed b = x.shown b
  swap; · obtain ⟨b, e⟩ := not_forall.1 e; exact ⟨b, .inl e⟩
  have d : x.signed true ≠ x.signed false := by rwa [e, e]
  obtain ⟨b, k, hk, pr⟩ : ∃ b, ∃ k ∈ x.key b, r.print s(j, l) k = ν := by
    rcases c with c | c | c
    exacts [⟨true, _, (f true c).2.2.trans (if_pos d), (record true c).1.symm⟩, ⟨false, _, (f false c).2.2.trans (if_pos d), (record false c).1.symm⟩, c]
  by_cases z : r.mark s(j, l) ℓ k = x.signed true
  exacts [⟨false, .inr ⟨d, b, k, hk, pr, z ▸ d⟩⟩, ⟨true, .inr ⟨d, b, k, hk, pr, z⟩⟩]
theorem complaint : Complaint := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h =>
  ⟨fun ne => by_contra fun z => ne (sum_congr rfl fun l hl => by_contra fun e => z ⟨l, hl, e⟩),
    fun l ne e => by_contra fun hl => ne (by rw [(h l hl).1, (h l hl).2.2 ((h l hl).2.1.symm.trans e)])⟩

theorem locked : Locked := by
  intro H L s run
  have inv : (∀ j ∈ s.openA, j ∈ L ∧ j ∈ s.openX ∧ j ∉ s.first) ∧ (∀ j ∈ s.openX, j ∈ L ∧ j ∉ s.second) ∧ (s.set.Nonempty → L ⊆ s.first) ∧
      (s.ready.Nonempty → L ⊆ s.second) := by
    induction run with
    | refl => simp
    | tail _ t ih =>
      obtain ⟨a, b, c, d⟩ := ih
      cases t with
      | first hj hx => exact ⟨fun i hi => ⟨(a i hi).1, (a i hi).2.1, by rintro (rfl | e); exacts [hx (a _ hi).2.1, (a i hi).2.2 e]⟩, b,
          fun e => (c e).trans (Set.subset_insert ..), d⟩
      | set _ e => exact ⟨a, b, fun _ => e, d⟩
      | second _ hx => exact ⟨a, fun i hi => ⟨(b i hi).1, by rintro (rfl | e); exacts [hx hi, (b i hi).2 e]⟩, c, fun e => (d e).trans (Set.subset_insert ..)⟩
      | ready _ e => exact ⟨a, b, c, fun _ => e⟩
      | «open» hj hs =>
        refine ⟨fun i hi => ?_, by rintro i (rfl | e); exacts [⟨hj, hs⟩, b i e], c, d⟩
        dsimp only at hi; split_ifs at hi with e
        · exact ⟨(a i hi).1, .inr (a i hi).2.1, (a i hi).2.2⟩
        · rcases hi with rfl | hi; exacts [⟨hj, .inl rfl, e⟩, ⟨(a i hi).1, .inr (a i hi).2.1, (a i hi).2.2⟩]
  exact ⟨fun e => ⟨inv.2.2.1 e, Set.eq_empty_of_forall_notMem fun j hj => (inv.1 j hj).2.2 (inv.2.2.1 e (inv.1 j hj).1)⟩,
    fun e => ⟨inv.2.2.2 e, Set.eq_empty_of_forall_notMem fun j hj => (inv.2.1 j hj).2 (inv.2.2.2 e (inv.2.1 j hj).1)⟩⟩

/-- A polynomial of degree under #G that vanishes at the points of G is zero. -/
theorem zero_of_points {H R : Type} [CommRing R] (π : Points H R) (G : Finset H) {P : R[X]} (hd : P.natDegree < #G) (h : ∀ j ∈ G, P.eval (π.x j) = 0) : P = 0 := by
  induction G using Finset.induction_on generalizing P with
  | empty => simp at hd
  | insert a G ha ih =>
    obtain ⟨S, rfl⟩ := dvd_iff_isRoot.2 (h a (mem_insert_self ..))
    by_cases z : S = 0
    · rw [z, mul_zero]
    nontriviality R
    rw [card_insert_of_notMem ha, (monic_X_sub_C _).natDegree_mul' z, natDegree_X_sub_C] at hd
    refine (z (ih (by omega) fun j hj => ?_)).elim
    have := h j (mem_insert_of_mem hj)
    rw [eval_mul, eval_sub, eval_X, eval_C] at this
    exact (π.apart j a (by rintro rfl; exact ha hj)).mul_right_eq_zero.1 this
theorem eq_of_points {H R : Type} [CommRing R] (π : Points H R) (G : Finset H) {P T : R[X]} {d : ℕ} (hP : P.natDegree ≤ d) (hT : T.natDegree ≤ d) (hd : d < #G)
    (h : ∀ j ∈ G, P.eval (π.x j) = T.eval (π.x j)) : P = T :=
  sub_eq_zero.1 (zero_of_points π G (((natDegree_sub_le ..).trans (max_le hP hT)).trans_lt hd) fun j hj => by rw [eval_sub, h j hj, sub_self])
theorem decodes : Decodes := by
  intro N f R _ π C G y P T hC hG hP hT true fit
  have e : P = T := eq_of_points π (G \ C) hP hT (by have := le_card_sdiff C G; omega) fun j hj => by
    rw [← fit j (mem_sdiff.1 hj).1, true j (mem_sdiff.1 hj).2]
  exact ⟨e, fun j ne => by_contra fun hj => ne (e ▸ true j hj)⟩
theorem candidates : Candidates := by
  intro N f d R ι _ π C G y P T hG deg true fit ne
  by_contra small
  refine ne (funext fun t => eq_of_points π (G \ C) (deg t).1 (deg t).2 (by have := card_sdiff_add_card_inter G C; omega) fun j hj => ?_)
  rw [← fit t j (mem_sdiff.1 hj).1, true t j (mem_sdiff.1 hj).2]

set_option exponentiation.threshold 600 in
theorem figures : Figures := by
  refine ⟨fun h v b k h0 hh hv b0 hb hk => ?_, by rw [bits_ofNat]; norm_num [q], by rw [bits_ofNat]; norm_num [q], by norm_num, by norm_num, by norm_num⟩
  rw [bits_ofNat, bits_ofNat]
  have a : (2 * h + b) / k ≤ (2 * h + b) / 2 ^ 256 := by gcongr
  have : (2 * h + b) / 2 ^ 256 < (3 * 2 ^ 128 : ℝ) / 2 ^ 256 := by gcongr; linarith
  have : (4 * h + v) * (1 / 2 ^ 256) ≤ (5 * 2 ^ 128 : ℝ) * (1 / 2 ^ 256) := by gcongr; linarith
  norm_num at *; linarith

end LargeRobust

-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.ShapeFields`.
import MoulinHelped.Adaptive.Static.Proof.Packed.ShapeReads
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {t : Task G}

theorem plain_of {n : ℕ} {x : Affine} (h : x ∈ plainSub t n) : Plain t n x := h
theorem kept_of {n : ℕ} {x : Affine} (h : x ∈ keptSub t n) : KeptOnly t n x := h

variable (F : Facts t) (hc : CoinsProf)
include F hc

theorem Facts.less_in (r : Broadcast G) {n : ℕ} (hn : n ∈ Icc 4 10) (x : ℕ → Affine)
    (hx : ∀ j < zeroed t n, x j ∈ plainSub t (place t false 11)) (hx' : place t false n ≤ place t false 11) :
    ∀ y ∈ less t r n x, y.l ∈ plainSub t (place t false 11) ∧ PairsIn (plainSub t (place t false n)) y.pairs ∧
      ∀ s < t.slots, y.z s ∈ keptSub t (place t true 11) := by
  have k7 : keptSub t (place t true 7) ≤ keptSub t (place t true 11) := kept_mono (place_mono t true (by norm_num))
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · obtain ⟨h1, h2, h3⟩ := F.leading_in r hn y hy
    exact ⟨by rw [h1]; exact Submodule.zero_mem _, h2, fun s hs => k7 (h3 s hs)⟩
  · simp only [List.mem_map] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    have hn' : n ∈ Icc 4 11 := by simp at hn ⊢; omega
    obtain ⟨hv, hp⟩ := F.claims_in hc hn' w.1 (List.fst_mem_of_mem_zipIdx hw)
    have hj := List.snd_lt_of_mem_zipIdx hw
    rw [claims_len F hc hn', if_neg (by simp at hn; omega)] at hj
    exact ⟨Submodule.sub_mem _ (plain_mono hx' hv) (hx _ (by omega)), hp, fun _ _ => Submodule.zero_mem _⟩

theorem Facts.shows (γ : ℕ → Broadcast G) : ∀ n ∈ Icc 3 11, ∀ x ∈ showsAt t (γ 3) n, Plain t (place t false n) x.l ∧
    ∀ p ∈ x.pairs, Plain t (place t false n) p.1 ∧ Plain t (place t false n) p.2 := by
  have cf : (count t false).1 = rest t false + start t 11 + 24 := by simp [count]
  intro n hn x hx
  unfold showsAt at hx
  split_ifs at hx with h3 h11
  · subst h3
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨m, hm, rfl⟩ := hx
    have : plainValue t m ∈ plainSub t (place t false 3) :=
      a_plain (by rw [start_11]; unfold roots at hm; omega) (by rw [place_3, cf]; rw [start_11]; unfold roots at hm; omega)
    exact ⟨plain_of (Submodule.zero_mem _), fun p hp => by simp at hp; subst hp; exact ⟨this, this⟩⟩
  · have hn' : n ∈ Icc 4 10 := by simp at hn ⊢; omega
    have hpl : place t false 3 ≤ place t false n := place_mono t false (by simp at hn'; omega)
    rw [place_3] at hpl
    rcases List.mem_append.1 hx with hy | hy
    · obtain ⟨h1, h2, -⟩ := F.leading_in (γ 3) hn' x hy
      exact ⟨by rw [h1]; exact plain_of (Submodule.zero_mem _), fun p hp => ⟨h2 p hp |>.1, h2 p hp |>.2⟩⟩
    · simp only [List.mem_map] at hy
      obtain ⟨w, hw, rfl⟩ := hy
      have hn4 : n ∈ Icc 4 11 := by simp at hn' ⊢; omega
      obtain ⟨hv, hp⟩ := F.claims_in hc hn4 w.1 (List.fst_mem_of_mem_zipIdx hw)
      have hj := List.snd_lt_of_mem_zipIdx hw
      rw [claims_len F hc hn4, if_neg (by simp at hn'; omega)] at hj
      have hs : start t n + w.2 < start t 11 := by
        have e := start_succ t (n := n) (by simp at hn'; omega)
        have : start t (n + 1) ≤ start t 11 :=
          Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico le_rfl (by simp at hn'; omega))
        omega
      exact ⟨plain_of (Submodule.sub_mem _ hv (a_plain hs (by omega))), fun p hp' => ⟨hp p hp' |>.1, hp p hp' |>.2⟩⟩
  · have h11 : n = 11 := by simp at hn; omega
    subst h11
    simp only [List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨hv, hp⟩ := F.claims_in hc (n := 11) (by simp) w hw
    exact ⟨hv, fun p hp' => ⟨hp p hp' |>.1, hp p hp' |>.2⟩⟩
theorem Facts.checked (γ : ℕ → Broadcast G) : ∀ x ∈ Packed.checked t γ, Plain t (place t false 11) x.l ∧
    (∀ s < t.slots, KeptOnly t (place t true 11) (x.z s)) ∧ ∀ p ∈ x.pairs, Plain t (place t false 11) p.1 ∧ Plain t (place t false 11) p.2 := by
  have cf : (count t false).1 = rest t false + start t 11 + 24 := by simp [count]
  have k7 : keptSub t (place t true 7) ≤ keptSub t (place t true 11) := kept_mono (place_mono t true (by norm_num))
  intro x hx
  simp only [Packed.checked, List.mem_flatMap] at hx
  obtain ⟨n, hn, hx⟩ := hx
  have hn3 : 3 ≤ n ∧ n ≤ 11 := by
    rw [List.mem_range'] at hn; obtain ⟨i, hi, rfl⟩ := hn; omega
  have hl : place t false n ≤ place t false 11 := place_mono t false (by omega)
  unfold checkedAt at hx
  split_ifs at hx with h3 h11
  · subst h3
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨m, hm, hx⟩ := hx
    have p4 : plainSub t (place t false 4) ≤ plainSub t (place t false 11) := plain_mono (place_mono t false (by norm_num))
    have ha : plainValue t m ∈ plainSub t (place t false 11) := p4 (plain_mono (place_mono t false (by norm_num))
      (a_plain (t := t) (n := place t false 3) (by rw [start_11]; unfold roots at hm; omega)
        (by rw [place_3, cf, start_11]; unfold roots at hm; omega)))
    have hb : given t false 3 m ∈ plainSub t (place t false 11) :=
      p4 (given_plain (t := t) (n := 3) le_rfl (by rw [gives_false]; simp; omega))
    have hb' : given t false 3 (roots t + m) ∈ plainSub t (place t false 11) :=
      p4 (given_plain (t := t) (n := 3) le_rfl (by rw [gives_false]; simp; omega))
    rcases hx with rfl | rfl
    · refine ⟨plain_of (Submodule.zero_mem _), fun _ _ => kept_of (Submodule.zero_mem _), fun p hp => ?_⟩
      simp only [List.mem_singleton] at hp; subst hp
      exact ⟨Submodule.sub_mem _ ha hb, Submodule.add_mem _ ha hb⟩
    · refine ⟨plain_of (Submodule.neg_mem _ (one_plain _)), fun _ _ => kept_of (Submodule.zero_mem _), fun p hp => ?_⟩
      simp only [List.mem_singleton] at hp; subst hp
      exact ⟨hb', hb⟩
  · have hn' : n ∈ Icc 4 10 := by simp; omega
    obtain ⟨h1, h2, h3⟩ := F.less_in hc (γ 3) hn' (out t n) (fun j hj => plain_mono
      (place_mono t false (by omega)) (out_plain (by omega) hj)) hl x hx
    exact ⟨h1, h3, fun p hp => ⟨plain_mono hl (h2 p hp).1, plain_mono hl (h2 p hp).2⟩⟩
  · simp only [List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨hv, hp⟩ := F.claims_in hc (n := 11) (by simp) w.1 (List.fst_mem_of_mem_zipIdx hw)
    have hj := List.snd_lt_of_mem_zipIdx hw
    rw [claims_len F hc (by simp)] at hj
    simp at hj
    exact ⟨hv, fun s hs => k7 (got_kept F γ hs (by omega)), fun p hp' => ⟨hp p hp' |>.1, hp p hp' |>.2⟩⟩

omit hc in
theorem Facts.nxOf_kept (r : Broadcast G) {τ : ℕ} (hτ : τ < t.attempts) (g : ℕ) : nonceCoeffs t r τ g ∈ keptSub t (place t true 7) := by
  have hc := F.c_pos; have hck := F.c_k
  refine mem_below (fun g hg => ?_) g
  refine F.nx_kept r ?_ ?_
  · have : polysPerVector t = polysPerUnit t * (11 * t.attempts) := by unfold polysPerVector; ring
    rw [this]
    exact split_lt (Nat.mod_lt _ (by omega)) (by omega)
  · exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by have := Nat.mod_lt g (show 0 < 256 by norm_num); rw [Nat.mul_comm]; omega)
omit hc in
theorem Facts.spent (γ : ℕ → Broadcast G) : ∀ x ∈ crossRelations t (γ 3), KeptOnly t (place t true 7) x.2 ∧
    ∀ p ∈ x.1, KeptOnly t (place t true 7) p.1 ∧ KeptOnly t (place t true 7) p.2 := by
  have ct : (count t true).1 ≤ place t true 7 := by rw [place_true_7]; omega
  intro x hx
  simp only [crossRelations, List.mem_map, List.mem_range] at hx
  obtain ⟨n, hn, rfl⟩ := hx
  refine ⟨kept_of (Submodule.neg_mem _ (kept_kept (by omega) ct)), fun p hp => ?_⟩
  simp only [List.mem_map, List.mem_range] at hp
  obtain ⟨b, hb, rfl⟩ := hp
  have hτ : n / 256 < t.attempts := (Nat.div_lt_iff_lt_mul (by norm_num)).2 (by omega)
  constructor
  · dsimp only
    exact kept_of (Submodule.smul_mem _ (scaleOf t.row b)
      (Prog.mem_slot' (x := nonceCoeffs t (γ 3) (n / 256)) (fun i => F.nxOf_kept (γ 3) hτ _) _))
  · dsimp only
    exact kept_of (Prog.mem_slot' (x := keptValue t) (fun i => kept_kept (by have := i.2; omega) ct) _)
theorem Facts.outs (γ : ℕ → Broadcast G) : ∀ x n, KeptOnly t (place t true 7) ((Packed.outs t γ).shared x n) := by
  have ct : (count t true).1 ≤ place t true 7 := by rw [place_true_7]; omega
  have lt (τ : ℕ) (h : (coinOf t γ τ).isSome) : τ < t.attempts := by
    by_contra c
    simp [coinOf, c] at h
  intro x n
  cases x with
  | keyMask => exact kept_of (mem_below (x := keptValue t) (fun j hj => kept_kept (m := j) (by omega) ct) n)
  | nonce τ =>
    show KeptOnly t _ (if (coinOf t γ τ).isSome then nonceCoeffs t (γ 3) τ n else 0)
    split_ifs with h
    · exact F.nxOf_kept (γ 3) (lt τ h) n
    · exact kept_of (Submodule.zero_mem _)
  | cross τ =>
    show KeptOnly t _ (if (coinOf t γ τ).isSome ∧ n < 256 then keptValue t (2816 + 256 * τ + n) + ((γ 7).sum (256 * τ + n)).1 • 1 else 0)
    split_ifs with h
    · have := lt τ h.1
      refine kept_of (Submodule.add_mem _ (kept_kept ?_ ct) (Submodule.smul_mem _ _ (one_kept _)))
      have : 256 * (τ + 1) ≤ 256 * t.attempts := Nat.mul_le_mul_left _ this
      omega
    · exact kept_of (Submodule.zero_mem _)
  | noise τ =>
    show KeptOnly t _ ((coinOf t γ τ).getD 0 n)
    cases h : coinOf t γ τ with
    | none => exact kept_of (Submodule.zero_mem _)
    | some f =>
      simp only [Option.getD_some]
      have hτ : τ < t.attempts := lt τ (by rw [h]; rfl)
      unfold coinOf at h
      rw [if_pos hτ] at h
      cases he : ends t γ (τ % t.slots) with
      | none => rw [he] at h; cases h
      | some y =>
        rw [he] at h
        exact kept_of (ends_kept F hc γ (Nat.mod_lt _ (by have := F.k2; omega)) he (τ / t.slots) f h n)
  | macKeys => exact kept_of (mem_below (x := fun n => cell true (mid t + n)) (fun j hj => cell_guard hj ct) n)
  | _ => exact kept_of (Submodule.zero_mem _)
end MoulinHelped.Adaptive.Packed

import MoulinHelped.Proof.Selection.WideJudge
open MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset
variable {G : Setup} {ρ : ℕ}

theorem misfitValue_spec {x : Party G → Vals} {s : List (Party G)} {v : Party G → Twin} (h : misfitValue ρ x s = some v) :
    fit G.point s.toFinset (G.f ρ) v = none := by
  unfold misfitValue at h; split_ifs at h with hk
  obtain rfl := Option.some.inj h
  exact Nat.find_spec hk
theorem misfitValue_none {x : Party G → Vals} {s : List (Party G)} (h : misfitValue ρ x s = none) :
    (fit G.point s.toFinset (G.f ρ) x).isSome := by
  unfold misfitValue at h; split_ifs at h with hk
  push Not at hk
  have hc : ∀ k, ∃ c : ℕ → Twin, ∀ j ∈ s.toFinset, x j k = curve (G.f ρ) c (G.point j) := fun k =>
    fit_isSome.1 (by rw [Option.isSome_iff_ne_none]; exact hk k)
  choose c hc using hc
  exact fit_isSome.2 ⟨fun m k => c k m, fun j hj => funext fun k => by rw [hc k j hj, curve_index]⟩

theorem off_ne_nil {v : Party G → Twin} {s : List (Party G)} (h : fit G.point s.toFinset (G.f ρ) v = none) (c : ℕ → Twin) :
    off ρ v c s ≠ [] := by
  intro h0
  rw [off, List.filter_eq_nil_iff] at h0
  have : (fit G.point s.toFinset (G.f ρ) v).isSome := fit_isSome.2 ⟨c, fun j hj => by
    have := h0 j (List.mem_toFinset.1 hj); simp at this; exact this.symm⟩
  rw [h] at this; simp at this

theorem judge_in (p : Selector G) (S : List (Party G)) (x : Party G → Vals) :
    ∀ n named, ∃ l, (blameByDecoding ρ p S x n named).1 = named ++ l ∧ ∀ i ∈ l, i ∈ S := by
  intro n
  induction n with
  | zero => intro named; exact ⟨[], by simp [blameByDecoding], by simp⟩
  | succ n ih =>
    intro named
    simp only [blameByDecoding]
    cases misfitValue ρ x (S.filter (· ∉ named)) with
    | none => exact ⟨[], by simp, by simp⟩
    | some v =>
      simp only [Option.elim]
      split
      · rename_i c _
        split_ifs
        · exact ⟨[], by simp, by simp⟩
        · obtain ⟨l, hl, hlS⟩ := ih (named ++ off ρ v c (S.filter (· ∉ named)))
          refine ⟨off ρ v c (S.filter (· ∉ named)) ++ l, by rw [hl, List.append_assoc], fun i hi => ?_⟩
          rcases List.mem_append.1 hi with h | h
          · exact (List.mem_filter.1 (List.mem_filter.1 h).1).1
          · exact hlS i h
      · exact ⟨[], by simp, by simp⟩

theorem judge_value (p : Selector G) (S : List (Party G)) (x : Party G → Vals) :
    ∀ n named N v, blameByDecoding ρ p S x n named = (N, some v) → fit G.point (S.filter (· ∉ N)).toFinset (G.f ρ) v = none := by
  intro n
  induction n with
  | zero => intro named N v h; simp [blameByDecoding] at h
  | succ n ih =>
    intro named N v h
    simp only [blameByDecoding] at h
    cases hm : misfitValue ρ x (S.filter (· ∉ named)) with
    | none => rw [hm] at h; simp at h
    | some w =>
      rw [hm] at h
      simp only [Option.elim] at h
      split at h
      · split_ifs at h
        · obtain ⟨rfl, h'⟩ := Prod.mk.inj h; cases h'; exact misfitValue_spec hm
        · exact ih _ _ _ h
      · obtain ⟨rfl, h'⟩ := Prod.mk.inj h; cases h'; exact misfitValue_spec hm

theorem judge_none (p : Selector G) (S : List (Party G)) (x : Party G → Vals) (n : ℕ) (named : List (Party G))
    (h2 : (blameByDecoding ρ p S x (n + 1) named).2 = none) (h1 : (blameByDecoding ρ p S x (n + 1) named).1 = named) :
    misfitValue ρ x (S.filter (· ∉ named)) = none := by
  simp only [blameByDecoding] at h1 h2
  cases hm : misfitValue ρ x (S.filter (· ∉ named)) with
  | none => rfl
  | some w =>
    exfalso
    rw [hm] at h1 h2
    simp only [Option.elim] at h1 h2
    split at h2
    · rename_i c hdec
      simp only [hdec] at h1
      split_ifs at h1 h2
      obtain ⟨l, hl, -⟩ := judge_in (ρ := ρ) p S x n (named ++ off ρ w c (S.filter (· ∉ named)))
      rw [hl] at h1
      have := congrArg List.length h1
      simp only [List.length_append] at this
      have := List.length_pos_of_ne_nil (off_ne_nil (misfitValue_spec hm) c)
      omega
    · simp at h2

theorem decode_honest (hG : G.Ok) {L : Finset (Party G)} {S : List (Party G)} (hS : S.Nodup) (hSon : ∀ i ∈ S, i ∈ G.members ρ)
    {v : Party G → Twin} {A : ℕ → Twin} (hA : ∀ j ∈ S, j ∉ L → v j = curve (G.f ρ) A (G.point j))
    (hfew : 2 * #(L ∩ S.toFinset) + G.f ρ + 1 ≤ S.length) : ∃ c, decode ρ v S = some c ∧ ∀ m ≤ G.f ρ, c m = A m := by
  have hoffA : (off ρ v A S).toFinset ⊆ L ∩ S.toFinset := by
    intro i hi
    simp only [off, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hi
    refine mem_inter.2 ⟨?_, List.mem_toFinset.2 hi.1⟩
    by_contra hiL
    exact hi.2 (hA i hi.1 hiL).symm
  have hndA : (off ρ v A S).Nodup := hS.filter _
  have hoffAlen : (off ρ v A S).length ≤ #(L ∩ S.toFinset) := by
    rw [← List.toFinset_card_of_nodup hndA]; exact card_le_card hoffA
  have hcond : G.f ρ < S.length ∧ ∃ c, (off ρ v c S).length ≤ (S.length - G.f ρ - 1) / 2 := ⟨by omega, A, by omega⟩
  refine ⟨hcond.2.choose, dif_pos hcond, ?_⟩
  set c := hcond.2.choose
  have hcspec : (off ρ v c S).length ≤ (S.length - G.f ρ - 1) / 2 := hcond.2.choose_spec
  have hndc : (off ρ v c S).Nodup := hS.filter _
  set Sf := S.toFinset
  set T := (Sf \ (off ρ v c S).toFinset) \ (off ρ v A S).toFinset with hTdef
  have hT : G.f ρ + 1 ≤ #T := by
    have t1 : #T + #((Sf \ (off ρ v c S).toFinset) ∩ (off ρ v A S).toFinset) = #(Sf \ (off ρ v c S).toFinset) :=
      card_sdiff_add_card_inter _ _
    have t2 := card_sdiff_add_card_inter Sf (off ρ v c S).toFinset
    have t3 := card_le_card (inter_subset_right : Sf ∩ (off ρ v c S).toFinset ⊆ _)
    have t4 := card_le_card (inter_subset_right : (Sf \ (off ρ v c S).toFinset) ∩ (off ρ v A S).toFinset ⊆ _)
    have t5 : #Sf = S.length := List.toFinset_card_of_nodup hS
    rw [List.toFinset_card_of_nodup hndc] at t3
    rw [List.toFinset_card_of_nodup hndA] at t4
    omega
  have hTS : ∀ j ∈ T, j ∈ S ∧ curve (G.f ρ) c (G.point j) = v j ∧ curve (G.f ρ) A (G.point j) = v j := by
    intro j hj
    simp only [T, Sf, mem_sdiff, List.mem_toFinset, off, List.mem_filter, decide_eq_true_eq, not_and, not_not] at hj
    exact ⟨hj.1.1, hj.1.2 hj.1.1, hj.2 hj.1.1⟩
  exact curve_unique ((point_injOn hG ρ).mono fun j hj => hSon j (hTS j hj).1) (fun j _ => (point_le hG j).2) hT
    fun j hj => (hTS j hj).2.1.trans (hTS j hj).2.2.symm
end MoulinHelped

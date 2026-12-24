import MoulinHelped.Witness.Packed.AtLock
open MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.Wit
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {G : Setup}

theorem lookup_snoc {α β : Type} [BEq α] [LawfulBEq α] (a : α) (b : β) :
    ∀ (l : List (α × β)), l.lookup a = none → (l ++ [(a, b)]).lookup a = some b
  | [], _ => by simp
  | p :: l, h => by
    by_cases hp : a = p.1
    · subst hp; simp [List.lookup] at h
    · have hb : (a == p.1) = false := by simpa using hp
      simp only [List.lookup, hb, List.cons_append] at h ⊢
      exact lookup_snoc a b l h
theorem passedAfter_lookup (P : List (SessionId G × (Party G → OutputShares))) (I : SessionId G) : ((passedAfter P I).lookup I).isSome := by
  unfold passedAfter; split
  · assumption
  · rename_i h
    have h' : P.lookup I = none := by cases e : P.lookup I <;> simp_all
    rw [lookup_snoc I 0 P h']; rfl
theorem cut_cut {a b b' : ℕ} (h : b' ≤ b) (v : Vals) : cut (a, b') (cut (a, b) v) = cut (a, b') v := by
  funext i; simp only [cut]; congr 1
  · split_ifs <;> rfl
  · split_ifs <;> first | rfl | omega
theorem cut_curve (n : ℕ × ℕ) (f : ℕ) (c : ℕ → Vals) (e : ℕ) : cut n (curve f c e) = curve f (fun k => cut n (c k)) e := by
  funext i
  simp only [cut, curve, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.fst_mul, Prod.snd_mul] <;> split_ifs <;> simp

variable {g : Oracles} {z : Play five} {key : KeyInfo} {T : Table five} {δ : Row → ℕ → Pair} {y₀ y z' : Play five}
  {x : Move five}

theorem cK_surj (h : key.committee = 0) (L : ℕ) {i : ℕ} (h1 : L ≤ i) (h2 : i < L + 4) : ∃ j ∈ hon (tk key), cK key L j = i := by
  have hsub : (hon (tk key)).image (cK key L) ⊆ Ico L (L + 4) := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    have := List.idxOf_lt_length_of_mem ((mem_sort (· ≤ ·)).2 hj)
    rw [length_sort, hon_tp_card h] at this
    simp only [cK, numberedC, mem_Ico]; omega
  have heq := eq_of_subset_of_card_le hsub (by
    rw [Nat.card_Ico, card_image_of_injOn (numberedC_inj _ _), hon_tp_card h]; omega)
  have hi : i ∈ Ico L (L + 4) := mem_Ico.2 ⟨h1, h2⟩
  rw [← heq] at hi
  obtain ⟨j, hj, e⟩ := mem_image.1 hi
  exact ⟨j, hj, e⟩

theorem mate_y (h5 : KeyFive g five z key) (ha : AtLock g key z T δ y₀ y z' x) {j : Party five} (hj : j ∈ hon (tk key)) :
    y.1.peerRun (DK (tk key) (vK key z.1.runs.length T δ) 18) j =
      some (runK (tk key) T δ (vK key z.1.runs.length T δ) (if j ∈ ({s0} : Finset (Party five)) then 17 + 1 else 17) j) := by
  obtain ⟨-, hhome, -, -, -, -, -, -, hmake, -⟩ := h5
  have hr := ha.half₁.runs j hj
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 hr
  have hrid : ∀ m, 1 ≤ m → (runK (tk key) T δ (vK key z.1.runs.length T δ) m j).transcript.sid =
      (DK (tk key) (vK key z.1.runs.length T δ) 18).sid := fun m hm => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [runK_dg, DK_rid, DK_rid]
  unfold World.peerRun
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨?_, cK key z.1.runs.length j, hlt, hget, fun i hi => ?_⟩
  · simp only [decide_eq_true_eq]
    refine ⟨runK_seat .., ?_, ?_⟩ <;> rw [hrid _ (by split_ifs <;> omega)]
    · rw [DK_rid]; rfl
  · have hiy : i < y.1.runs.length := lt_trans hi hlt
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_and]
    intro hs hsome hr'
    by_cases hiL : i < z.1.runs.length
    · have e := (ha.keep i hiL).2.1
      rw [List.getElem?_eq_getElem hiy, List.getElem?_eq_getElem hiL] at e
      have ht := hmake _ (List.getElem_mem hiL)
      have e' := Option.some.inj e
      rw [e', DK_rid] at hr'
      simp only [Transcript.sid, Option.map_eq_some_iff] at hr'
      obtain ⟨_, _, he⟩ := hr'
      have := congrArg (·.1) he
      simp only [ridK] at this
      rw [ht] at this
      exact absurd this (by simp [tk, tp])
    · obtain ⟨j', hj', e'⟩ := cK_surj hhome z.1.runs.length (i := i) (by omega) (by rw [ha.length.2.1] at hiy; omega)
      have hr'' := ha.half₁.runs j' hj'
      rw [e', List.getElem?_eq_getElem hiy, Option.some.injEq] at hr''
      rw [hr'', runK_seat] at hs
      subst hs
      exact absurd e' (by omega)

theorem holds_y (h5 : KeyFive g five z key) (ha : AtLock g key z T δ y₀ y z' x) {j : Party five} (hj : j ∈ hon (tk key)) :
    y.1.holds (DK (tk key) (vK key z.1.runs.length T δ) 18) j =
      ownT T (runK (tk key) T δ (vK key z.1.runs.length T δ) (if j ∈ ({s0} : Finset (Party five)) then 17 + 1 else 17) j) := by
  unfold World.holds
  rw [mate_y h5 ha hj]
  simp only [Option.elim]
  apply own_eq_ownT
  have hm : ∃ m, (if j ∈ ({s0} : Finset (Party five)) then 17 + 1 else 17) = m + 1 := ⟨if j ∈ ({s0} : Finset (Party five)) then 17 else 16, by split_ifs <;> rfl⟩
  obtain ⟨m, hm⟩ := hm
  rw [hm, runK_dg, DK_rid, Option.bind_some, ha.half₁.table (.inl (by omega))]

theorem points_y (h5 : KeyFive g five z key) (ha : AtLock g key z T δ y₀ y z' x) {j : Party five} (hj : j ∈ hon (tk key))
    (b : Bool) : y.1.pointsK (DK (tk key) (vK key z.1.runs.length T δ) 18) b j =
      pointsOf (tk key) (oOf (tk key) (hubK (tk key) z.1.runs.length) T (dithOf (tk key) δ)) b j := by
  have ht : Ok (tk key) := tp_pack h5.2.1
  have hjC : j ∉ five.corrupt := (mem_sdiff.1 hj).2
  have h17 : (runK (tk key) T δ (vK key z.1.runs.length T δ) 17 j).own.1.received =
      (oOf (tk key) (hubK (tk key) z.1.runs.length) T (dithOf (tk key) δ) j).received :=
    runK_handed ht (by omega) (ha.goes.mono (by omega)) j
  have h18 : (runK (tk key) T δ (vK key z.1.runs.length T δ) (17 + 1) j).own.1.received =
      (runK (tk key) T δ (vK key z.1.runs.length T δ) 17 j).own.1.received := by
    rw [runK_own_succ]
    simp only [heard, runK_dg, DK, List.length_reverse, LK_length]
    funext b' i' x'
    exact hands_keep ht.packed (by
      have e : place (tk key) b' (17 + 1) = place (tk key) b' 11 := place_high (by omega)
      rw [e]; omega) _ _ i'
  unfold World.pointsK pointsOf
  rw [holds_y h5 ha hj]
  funext n
  apply points_congr
  · rw [ownT_keys hjC]; exact (build_keys _ _ _ _ 17 j).symm
  · show (runK (tk key) T δ _ _ j).own.1.received b j n = _
    split_ifs
    · rw [h18, h17]
    · rw [h17]

theorem values_congr' {t : Task five} {x x' : Bool → Party five → Vals} (h : ∀ b, ∀ j ∈ core t b, x b j = x' b j) :
    values t x = values t x' := by
  funext b n
  simp only [values, through]
  split_ifs
  · congr 1; exact congrFun (sum_congr rfl fun j hj => by rw [h true j hj]) n
  · congr 1; exact congrFun (sum_congr rfl fun j hj => by rw [h false j hj]) (n / t.slots)
end MoulinHelped.Packed.Wit

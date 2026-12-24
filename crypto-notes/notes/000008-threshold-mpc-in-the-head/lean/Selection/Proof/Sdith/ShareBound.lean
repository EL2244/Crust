import Selection.Spec.Sdith.Share
import Selection.Proof.Count.Share
import Selection.Proof.Sdith.ShareParts1
import Selection.Proof.Sdith.ShareParts2
import Selection.Proof.Sdith.ShareParts3
import Selection.Proof.Sdith.ShareParts4
import Selection.Proof.Sdith.ShareParts5
import Selection.Proof.Sdith.ShareParts6
import Selection.Proof.Sdith.ShareParts7
import Selection.Proof.Sdith.ShareParts8
import Selection.Proof.Sdith.ShareParts9
import Selection.Proof.Sdith.Work
/-! The share of admissible index vectors, from the count of sets of leaves with many inner ancestors. -/
namespace Selection.Sdith
open Faest Faest.Enum Seeds Count
variable {P : Params}

theorem cover_length (L hid v) : (hiddenBelow L hid v).cover.length + (hiddenBelow L hid v).leaves.length =
    (hiddenBelow L hid v).inner.length + 1 := by
  fun_induction hiddenBelow L hid v <;> simp [Paths.cover, Paths.leaves, Paths.inner] <;> omega

theorem mem_shapes {L a hid S} (M : Marks L hid S) (hL : L ≤ 2 ^ a) (v d : Nat) (hd : 2 ^ d ≤ v) (hv : v < 2 * L)
    (h : hid v = true) : ∃ e, ((hiddenBelow L hid v).leaves, e) ∈ shapes L a d v ∧
      e + (hiddenBelow L hid v).inner.length + d = a * (hiddenBelow L hid v).leaves.length + 1 := by
  have h0 := Nat.two_pow_pos d
  fun_induction hiddenBelow L hid v generalizing d with
  | case1 v h' => simp [h] at h'
  | case3 v _ h' =>
    have : d < a + 1 := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by rw [Nat.pow_succ]; omega)
    rw [shapes, ite_eq_right h']
    exact ⟨_, List.mem_singleton.2 rfl, by simp [Paths.inner, Paths.leaves]; omega⟩
  | case2 v _ h' il ir =>
    have il := il (d + 1) (by rw [Nat.pow_succ]; omega) (by omega)
    have ir := ir (d + 1) (by rw [Nat.pow_succ]; omega) (by omega)
    have op (u) (hu : hid u = false) : hiddenBelow L hid u = .opened u := by rw [hiddenBelow]; simp [hu]
    rw [shapes, ite_eq_left h']
    simp only [Paths.leaves, Paths.inner, List.mem_append, List.mem_flatMap, List.mem_map, List.length_append,
      List.length_cons, Nat.mul_add]
    cases hl : hid (2 * v) <;> cases hr : hid (2 * v + 1)
    · obtain ⟨u, hu, hd⟩ := (M.iff v h'.1).1 h
      rcases hd.cases with e | e | e
      · have := M.range u hu; omega
      · rw [(M.iff _ (by omega)).2 ⟨u, hu, e⟩] at hl; cases hl
      · rw [(M.iff _ (by omega)).2 ⟨u, hu, e⟩] at hr; cases hr
    · obtain ⟨e, h1, h2⟩ := ir hr (Nat.two_pow_pos _)
      rw [op _ hl]
      exact ⟨e, .inl (.inr h1), by simp only [Paths.leaves, Paths.inner, List.length_nil]; omega⟩
    · obtain ⟨e, h1, h2⟩ := il hl (Nat.two_pow_pos _)
      rw [op _ hr]
      exact ⟨e, .inl (.inl (by simpa [Paths.leaves] using h1)), by simp only [Paths.leaves, Paths.inner, List.length_nil]; omega⟩
    · obtain ⟨e, h1, h2⟩ := il hl (Nat.two_pow_pos _)
      obtain ⟨e', h3, h4⟩ := ir hr (Nat.two_pow_pos _)
      exact ⟨_, .inr ⟨_, h1, _, h3, rfl⟩, by omega⟩

theorem indices_inj {i i' : Indices P} (h : i.paths.leaves = i'.paths.leaves) : i.val = i'.val := by
  have hk : 0 < P.kappa := by cases P <;> decide
  have get (e) (he : e < P.tau) : i.get e = i'.get e := by
    have := (mem_paths_leaves i).2 (mem_leaves.2 ⟨e, he, rfl⟩)
    rw [h, mem_paths_leaves] at this
    obtain ⟨e', he', q⟩ := mem_leaves.1 this
    have q' : i.get e * P.tau + e = i'.get e' * P.tau + e' := by omega
    have := congrArg (· % P.tau) q'
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt he'] at this
    subst this
    exact Nat.eq_of_mul_eq_mul_right (m := P.tau) (by omega) (by omega)
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  have := congrArg (·.getLsbD (j % P.kappa)) (BitVec.eq_of_toNat_eq (get _ (Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ hj))))
  simpa only [BitVec.getLsbD_extractLsb', Nat.mod_lt _ hk, decide_true, Bool.true_and, Nat.div_add_mod'] using this

theorem counted {a Q : Nat} (ha : P.leaves ≤ 2 ^ a) (hQ : a * P.tau + 2 ≤ Q + P.tOpen + P.tau) (i : Indices P)
    (h : P.tOpen < i.cover.length) : ∃ s ∈ shapes P.leaves a 0 1, Counted P.tau Q s ∧ s.1 = i.paths.leaves := by
  obtain ⟨e, h1, h2⟩ := mem_shapes (marks i) ha 1 0 (by decide) (by have := one_lt_leaves P; omega) (hidden_root i)
  have h3 := cover_length P.leaves (hiddenIn i) 1
  rw [← paths_eq, length_paths_leaves] at h2 h3
  refine ⟨_, h1, ⟨fun e he => ⟨_, (mem_paths_leaves i).2 (mem_leaves.2 ⟨e, he, rfl⟩), ?_⟩, ?_⟩, rfl⟩
  · rw [Params.leaves, Nat.add_assoc, Nat.mul_add_mod, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt he]
  · rw [Indices.cover] at h; dsimp only; omega

theorem share_ge {a Q c : Nat} (ha : P.leaves ≤ 2 ^ a) (hQ : a * P.tau + 2 ≤ Q + P.tOpen + P.tau)
    (hc : count P.tau Q (shapes P.leaves a 0 1) ≤ c) : 1 - (c + 1 : Nat) / (2 ^ (P.tau * P.kappa) : Nat) ≤ share P := by
  let long (x : BitVec (P.tau * P.kappa)) : Bool := x ≠ 0 ∧ (admissible x).isNone
  let leaves (x : BitVec (P.tau * P.kappa)) := if h : x ≠ 0 then (Indices.mk x h).paths.leaves else []
  have h1 : (elems.filter long).length ≤ c := by
    refine Nat.le_trans (length_le_count (nodup.sublist List.filter_sublist) leaves (fun x hx y hy e => ?_) fun x hx => ?_) hc
    · have hx := (of_decide_eq_true (List.mem_filter.1 hx).2).1
      have hy := (of_decide_eq_true (List.mem_filter.1 hy).2).1
      simp only [leaves, dite_eq_left hx, dite_eq_left hy] at e
      exact indices_inj e
    · obtain ⟨hx, hn⟩ := of_decide_eq_true (List.mem_filter.1 hx).2
      simp only [leaves, dite_eq_left hx]
      exact counted ha hQ ⟨x, hx⟩ (Nat.lt_of_not_le fun h => by simp [admissible, h] at hn; exact hx hn)
  have h2 := avg_ind_le_length (p := fun x => ¬(admissible (P := P) x).isSome) (0 :: elems.filter long) fun x h => by
    by_cases e : x = 0 <;> simp_all [long, complete]
  have h3 : avg (fun x => ind ((admissible (P := P) x).isSome = true) + ind (¬(admissible (P := P) x).isSome)) = 1 := by
    rw [avg_congr (g := fun _ => 1) fun x => by unfold ind; split <;> simp_all <;> grind, avg_const]
  have h4 : ((0 :: elems.filter long).length : Rat) ≤ (c + 1 : Nat) := by exact_mod_cast Nat.succ_le_succ h1
  have h5 := div_le_div_right' (Rat.natCast_nonneg (a := 2 ^ (P.tau * P.kappa))) h4
  rw [avg_add, ← Share.share_eq] at h3
  rw [card_bitVec] at h2
  grind

theorem fast_sum : sum 65 (fun i => fastPart i) = 22008159421534604637261940396367969617340224340864 := by
  simp only [sum, fastPart0, fastPart1, fastPart2, fastPart3, fastPart4, fastPart5, fastPart6, fastPart7, fastPart8, fastPart9,
    fastPart10, fastPart11, fastPart12, fastPart13, fastPart14, fastPart15, fastPart16, fastPart17, fastPart18,
    fastPart19, fastPart20, fastPart21, fastPart22, fastPart23, fastPart24, fastPart25, fastPart26, fastPart27,
    fastPart28, fastPart29, fastPart30, fastPart31, fastPart32, fastPart33, fastPart34, fastPart35, fastPart36,
    fastPart37, fastPart38, fastPart39, fastPart40, fastPart41, fastPart42, fastPart43, fastPart44, fastPart45,
    fastPart46, fastPart47, fastPart48, fastPart49, fastPart50, fastPart51, fastPart52, fastPart53, fastPart54,
    fastPart55, fastPart56, fastPart57, fastPart58, fastPart59, fastPart60, fastPart61, fastPart62, fastPart63,
    fastPart64]
  decide +kernel

theorem short_sum : sum 3 (fun i => shortPart i) = 4147938628974440649119675818994807994654763568 := by
  simp only [sum, shortPart0, shortPart1, shortPart2]
  decide +kernel

theorem hash_sum : sum 129 (fun i => hashPart i) = 5324250464797658835656069772268996178312972282222828 := by
  simp only [sum, hashPart0, hashPart1, hashPart2, hashPart3, hashPart4, hashPart5, hashPart6, hashPart7, hashPart8,
    hashPart9, hashPart10, hashPart11, hashPart12, hashPart13, hashPart14, hashPart15, hashPart16, hashPart17,
    hashPart18, hashPart19, hashPart20, hashPart21, hashPart22, hashPart23, hashPart24, hashPart25, hashPart26,
    hashPart27, hashPart28, hashPart29, hashPart30, hashPart31, hashPart32, hashPart33, hashPart34, hashPart35,
    hashPart36, hashPart37, hashPart38, hashPart39, hashPart40, hashPart41, hashPart42, hashPart43, hashPart44,
    hashPart45, hashPart46, hashPart47, hashPart48, hashPart49, hashPart50, hashPart51, hashPart52, hashPart53,
    hashPart54, hashPart55, hashPart56, hashPart57, hashPart58, hashPart59, hashPart60, hashPart61, hashPart62,
    hashPart63, hashPart64, hashPart65, hashPart66, hashPart67, hashPart68, hashPart69, hashPart70, hashPart71,
    hashPart72, hashPart73, hashPart74, hashPart75, hashPart76, hashPart77, hashPart78, hashPart79, hashPart80,
    hashPart81, hashPart82, hashPart83, hashPart84, hashPart85, hashPart86, hashPart87, hashPart88, hashPart89,
    hashPart90, hashPart91, hashPart92, hashPart93, hashPart94, hashPart95, hashPart96, hashPart97, hashPart98,
    hashPart99, hashPart100, hashPart101, hashPart102, hashPart103, hashPart104, hashPart105, hashPart106, hashPart107,
    hashPart108, hashPart109, hashPart110, hashPart111, hashPart112, hashPart113, hashPart114, hashPart115,
    hashPart116, hashPart117, hashPart118, hashPart119, hashPart120, hashPart121, hashPart122, hashPart123,
    hashPart124, hashPart125, hashPart126, hashPart127, hashPart128]
  decide +kernel

theorem fast_count : count 17 292 (shapes 2176 24 0 1) ≤ 771 * 2 ^ 119 / 1000 - 1 := by
  have := count_le (s := 8703271343170747456754614318271391074) (c := 2 ^ 147) fast_fits.1 fast_fits.2 (by decide) (by decide)
    (by decide) (by decide) fast_sum (by decide +kernel) (by decide +kernel) (by decide) (by exact_mod_cast fast_crude)
    (by decide +kernel)
  simp only [Nat.reduceAdd] at this
  omega

theorem short_count : count 11 212 (shapes 22528 30 0 1) ≤ 754 * 2 ^ 121 / 1000 - 1 := by
  have := count_le (s := 22047744744794032220282212754542406006) (c := 2 ^ 141) short_fits.1 short_fits.2 (by decide) (by decide)
    (by decide) (by decide) short_sum (by decide +kernel) (by decide +kernel) (by decide) (by exact_mod_cast short_crude)
    (by decide +kernel)
  simp only [Nat.reduceAdd] at this
  omega

theorem hash_count : count 18 327 (shapes 2304 25 0 1) ≤ 771 * 2 ^ 126 / 1000 - 1 := by
  have := count_le (s := 1179504640045926683577137706410028146688) (c := 2 ^ 154) hash_fits.1 hash_fits.2 (by decide)
    (by decide) (by decide) (by decide) hash_sum (by decide +kernel) (by decide +kernel) (by decide)
    (by exact_mod_cast hash_crude) (by decide +kernel)
  simp only [Nat.reduceAdd] at this
  omega

theorem shareBound : ShareBound :=
  ⟨Rat.le_trans (by decide +kernel) (share_ge (P := .fast) (by decide) (by decide) hash_count),
   Rat.le_trans (by decide +kernel) (share_ge (P := .fastCipher) (by decide) (by decide) fast_count),
   Rat.le_trans (by decide +kernel) (share_ge (P := .short) (by decide) (by decide) short_count),
   Rat.le_trans (by decide +kernel) (share_ge (P := .shortCipher) (by decide) (by decide) short_count)⟩

theorem selCallsRandom : SelCallsRandom := fun P H => by
  have of (hP : P.cipher) (h : 0.229 ≤ share P) := (selCallsFromShare P H _ hP (by decide +kernel) h).2 Rat.le_refl
  have no (hP : P.cipher = false) : (randomIndices H).expect selCalls ≤ 2 ^ 14 :=
    Prog.expect_le _ fun _ => Rat.le_trans (selCalls_hash hP) (by decide +kernel)
  cases P
  · exact no rfl
  · exact of rfl shareBound.2.1
  · exact no rfl
  · exact of rfl (Rat.le_trans (by decide +kernel) shareBound.2.2.2)

theorem signs : Signs := fun P H => by
  have h0 : 0.229 ≤ share P := by
    cases P
    · exact shareBound.1
    · exact shareBound.2.1
    · exact Rat.le_trans (by decide +kernel) shareBound.2.2.1
    · exact Rat.le_trans (by decide +kernel) shareBound.2.2.2
  have miss {a : Rat} (h : 1 / 2 ^ 20 ≤ 0.229 * a) (ha : 0 ≤ a ∧ a ≤ 1) : (1 - share P * a) ^ 2 ^ 32 ≤ 1 / 2 ^ 4096 :=
    Scheme.all_miss (Rat.le_trans h (Rat.mul_le_mul_of_nonneg_right h0 ha.1))
      (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Share.share_le_one P) ha.1) (by rw [Rat.one_mul]; exact ha.2))
  refine Scheme.rarelyFails (δ := 1 / 2 ^ 4096) (correct P) (fun R => ?_) (by cases P <;> decide +kernel)
  have := selWork P H R _ (Nat.le_refl _)
  simp only [Scheme.all_iff_none, mean, icm] at this
  simp only [Prog.bind_eq, Prog.pure_eq, Prog.expect_bind, Prog.expect_pure] at this ⊢
  split at this
  · exact Rat.le_trans this (miss (by cases P <;> decide +kernel) (by cases P <;> decide +kernel))
  · rw [this, Rat.div_def]
    exact miss (by cases P <;> decide +kernel) (by cases P <;> decide +kernel)

end Selection.Sdith

import Refine.MoulinHelped.Proof.Select.Parts
open MoulinMajority MoulinHelped
/-! # The set that a pick takes -/
noncomputable section
namespace Refine.Helped.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset
variable {G : Setup} {ρ n t : ℕ} {σ : ℕ → Party G}

theorem sort_sdiff (n : ℕ) (g : Finset ℕ) : (Icc 1 n \ g).sort (· ≤ ·) = (List.range' 1 n).filter (· ∉ g) := by
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (pairwise_sort _ _) ((List.pairwise_le_range' ).filter _) ?_
  rw [List.perm_ext_iff_of_nodup (sort_nodup _ _) ((List.nodup_range' ..).filter _)]
  intro i; simp [List.mem_range'_1]; omega
theorem vec_of_spec {T : Type} (c : core.clone.Clone T) (hc : ∀ x, c.clone x = ok x) (s : Slice T) :
    alloc.slice.Slice.to_vec c s ⦃ r => r.val = s.val ⦄ :=
  spec_mono (alloc.slice.Slice.to_vec_spec c s fun x _ => hc x) fun r h => by rw [h]; rfl
theorem plan_take_loop_spec (e : Usize) (gone : U128) (h1 : 1 ≤ e.val) (he : e.val ≤ 129) :
    select.Selector.take_loop ⟨1#usize, e⟩ gone (alloc.vec.Vec.new U8) ⦃ r => nums r.val = (Icc 1 (e.val - 1) \ bits gone).sort (· ≤ ·) ⦄ := by
  unfold select.Selector.take_loop
  rw [sort_sdiff]
  refine span_loop _ (fun i (k : alloc.vec.Vec U8) => nums k.val = (List.range' 1 (i - 1)).filter (· ∉ bits gone)) _ _ _ _
    (by simpa using h1) (by simp) ?_ ?_
  · intro i it it' k h0 hi e hI
    simp only [select.Selector.take_loop.body, e, bind_tc_ok]
    have h0' : 1 ≤ i.val := by simpa using h0
    have hk : k.val.length ≤ i.val := by
      have := congrArg List.length hI
      have h2 := List.length_filter_le (fun x => decide (x ∉ bits gone)) (List.range' 1 (i.val - 1))
      simp only [List.length_map, List.length_range'] at this h2; omega
    have hc : (UScalar.cast .U8 i).val = i.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    have er : List.range' 1 (i.val + 1 - 1) = List.range' 1 (i.val - 1) ++ [i.val] := by
      rw [show i.val + 1 - 1 = i.val - 1 + 1 by omega, List.range'_1_concat]; congr 2; omega
    step as ⟨s, hs⟩
    rw [← hs] at hc
    step as ⟨b, hb⟩
    step as ⟨c, hc'⟩
    have e2 := and_eq_zero hc'
    rw [hb, hc, disjoint_singleton_left] at e2
    split_ifs with hz
    · step as ⟨s', hs'⟩
      step as ⟨k1, hk1⟩
      rw [er, List.filter_append, ← hI, hk1, hs', ← hs]; simp [e2.1 hz, hc]
    · rw [spec_ok]; dsimp only; rw [er, List.filter_append, ← hI]; simpa using mt e2.2 hz
  · intro it b e hI
    simp only [select.Selector.take_loop.body, e, bind_tc_ok]
    simpa using hI
theorem plan_take_spec (P : select.Selector) (out U : U128) (whole l : Slice (U8 × U8)) (hn : P.n.val ≤ 128) (hw : Plain 128 whole.val)
    (hw' : whole.val.length ≤ 64) (hl : Plain 128 l.val) (hU : IsLeastCover (edges (amongL l.val (endsOf whole.val))).toFinset (bits U))
    (ht : P.t.val ≤ #(Icc 1 P.n.val \ (bits out ∪ bits U ∪ endsOf whole.val))) :
    select.Selector.take P out whole U l ⦃ k P' => P' = { P with matched := P'.matched } ∧
      (∃ M, P'.matched.val = whole.val ++ M ∧ M ⊆ amongL l.val (endsOf whole.val) ∧ (edges M).Pairwise Disjoint ∧ bits U ⊆ endsOf M) ∧
      (let S := (Icc 1 P.n.val \ (bits out ∪ bits U ∪ endsOf whole.val)).sort (· ≤ ·);
        nums k.allowed.val = S ∧ nums k.parties.val = if P.wide = true then S else S.take P.t.val) ∧
      k.attempts.val = (if P.failed = true then 4 else P.attempts.val) ∧ k.wide = P.wide ⦄ := by
  unfold select.Selector.take
  refine spec_bind (vec_of_spec _ (fun _ => rfl) whole) fun v hv' => ?_
  step as ⟨e, he⟩
  step as ⟨r, hr⟩
  rw [he] at hr
  have hr' : Plain 128 (alloc.vec.Vec.deref r).val := by rw [deref_val, hr]; exact hl.sub (amongL_sublist _ _).subset
  have hU' : IsLeastCover (edges (alloc.vec.Vec.deref r).val).toFinset (bits U) := by rwa [deref_val, hr]
  step as ⟨M, hM1, hM2, hM3⟩
  rw [deref_val, hr] at hM1
  have hM : Plain 128 M.val := hl.sub (List.Subset.trans hM1 (amongL_sublist _ _).subset)
  have hMl : M.val.length ≤ 64 := by
    have := card_le_card hM.endsOf_subset
    rw [hM.card_endsOf hM2] at this; simp at this; omega
  refine spec_bind (extend_spec _ (fun _ => rfl) v _ (by rw [deref_val, hv']; scalar_tac)) fun v3 hv3 => ?_
  rw [deref_val, hv'] at hv3
  step as ⟨a, ha⟩
  step as ⟨e', he'⟩
  step as ⟨g, hg⟩
  step as ⟨m, hm⟩
  refine spec_bind (plan_take_loop_spec m g (by omega) (by omega)) fun S hS => ?_
  rw [bits_or_of hg, bits_or_of ha, he', hm, Nat.add_sub_cancel] at hS
  have hSl : P.t.val ≤ S.val.length := by
    have := congrArg List.length hS; rw [List.length_map, length_sort] at this; omega
  obtain ⟨c, ec, hc⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := S.slice) fun _ _ => rfl)
  rw [show alloc.vec.CloneVec.clone core.clone.CloneU8 S = ok S by simp [alloc.vec.CloneVec.clone, ec, ← hc], bind_tc_ok]
  refine spec_bind (Pₘ := fun S1 : alloc.vec.Vec U8 => nums S1.val = if P.wide = true then nums S.val else (nums S.val).take P.t.val) ?_ fun S1 hS1 => ?_
  · split_ifs
    · simp
    · step as ⟨s2, hs2⟩
      refine spec_mono (vec_of_spec _ (fun _ => rfl) s2) fun s3 this => ?_
      rw [this, hs2]; simp [List.slice, List.map_take]
  · rw [hS] at hS1
    by_cases hf : P.failed = true <;> [rw [if_pos hf]; rw [if_neg hf]] <;> exact (spec_ok _).2 ⟨rfl, ⟨_, hv3, hM1, hM2, hM3⟩, hS, hS1, by simp [hf, select.ATTEMPTS_AFTER_A_FAILURE], rfl⟩

theorem exists_search {l : List (Finset (Party G))} {b : ℤ} {U : Finset (Party G)} {M : List (Finset (Party G))}
    (hU : IsLeastCover l.toFinset U) (hb : #U ≤ b) (hM : M ⊆ l ∧ M.Pairwise Disjoint ∧ ∀ i ∈ U, ∃ e ∈ M, i ∈ e) :
    ∃ z : Search G, z.cover l b = some U ∧ z.pairs U l = M := by
  refine ⟨⟨fun l' b' => if l' = l ∧ b' = b then some U else textSearch.cover l' b',
    fun U' l' => if U' = U ∧ l' = l then M else textSearch.pairs U' l', fun l' b' => ?_, fun l' U' h1 h2 => ?_⟩, by simp, by simp⟩
  · split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun V hV => by obtain rfl := Option.some.inj hV; exact ⟨hU, hb⟩, by simp⟩
    · exact textSearch.least l' b'
  · split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; exact hM
    · exact textSearch.holds l' U' h1 h2
theorem findSome_down {β : Type} {f : ℕ → Option β} {j : ℕ} {y : β} (hj : f j = some y) : ∀ m, j < m → (∀ i, j < i → i < m → f i = none) →
    (List.range m).reverse.findSome? f = some y
  | m + 1, h, hn => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.findSome?_cons]
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl | h'
    · rw [hj]
    · rw [hn m h' (by omega)]; exact findSome_down hj m h' fun i a b => hn i a (by omega)
theorem Committee.cand_eq (R : Committee G ρ n t σ) (z : Search G) {q : Selector G} {l : List (U8 × U8)} (hq : q.disputes = pairsOf σ l) (hl : Plain n l)
    {out : Finset ℕ} (ho : out ⊆ Icc 1 n) (j : ℕ) : let l' := amongL l out; let w := (spaced l').take j
    q.cand ρ z (out.image σ) j = (z.cover (pairsOf σ (amongL l' (endsOf w))) (n - t - #out - 2 * j)).map fun U =>
      (pairsOf σ w ++ z.pairs U (pairsOf σ (amongL l' (endsOf w))), (G.members ρ \ (out.image σ ∪ U ∪ (endsOf w).image σ)).sort (· ≤ ·)) := by
  intro l' w
  have h1 : Plain n l' := hl.sub (amongL_sublist _ _).subset
  have h2 : Plain n w := h1.sub ((List.take_sublist _ _).trans (spaced_sublist _)).subset
  have e : (pairsOf σ (spaced l')).take j = pairsOf σ w := List.map_take.symm
  simp only [Selector.cand, hq, R.among_pairsOf hl ho, R.places_eq, R.card_image ho]
  rw [R.apart_pairsOf h1, e, ends_pairsOf, R.among_pairsOf h1 h2.endsOf_subset]
theorem Committee.cand_none (R : Committee G ρ n t σ) (z : Search G) {q : Selector G} {l : List (U8 × U8)} (hq : q.disputes = pairsOf σ l) (hl : Plain n l)
    {out : Finset ℕ} (ho : out ⊆ Icc 1 n) {j : ℕ} (h : Misses (amongL l out) (spaced (amongL l out)) (n - t - #out) j) :
    q.cand ρ z (out.image σ) j = none := by
  rw [R.cand_eq z hq hl ho, Option.map_eq_none_iff, ← Option.not_isSome_iff_eq_none,
    R.search_some z (hl.sub ((amongL_sublist _ _).trans (amongL_sublist _ _)).subset)]
  rintro ⟨U, h1, h2⟩
  have := h U h1; omega
end Refine.Helped.Plan

import Refine.MoulinHelped.Proof.Select.Take
open MoulinHelped
/-! # A pick in the game's terms -/
noncomputable section
namespace Refine.Helped.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset
variable {G : Setup} {ρ n t attempts : ℕ} {σ : ℕ → Party G} {a : List (Party G)}

theorem prep_eq (R : Committee G ρ n t σ) {P : select.Selector} (h : Sound n t (G.f ρ) attempts P) {v : alloc.vec.Vec U8} {b1 b2 : Bool} {m : Finset ℕ}
    (hm : m = (nums P.named.val).toFinset ∪ (nums P.queue.val).toFinset ∪ (nums P.suspects.val).toFinset)
    (h1 : (v.val, b1) = if P.suspects.val ≠ [] ∧ min P.f.val (n - t) / 2 < #m + (spaced (amongL P.pairs.val m)).length then ([], true)
      else (P.suspects.val, P.wide)) (h2 : b2 = (b1 && decide (2 * P.named.val.length < P.f.val))) :
    planner σ { P with suspects := v, wide := b2, bounded := false } a = (planner σ P a).prep ρ := by
  have hs := h.sizes
  have hm' : m ⊆ Icc 1 n := hm ▸ union_subset (union_subset h.named.1.nums_subset h.queue.1.nums_subset) h.suspects.1.nums_subset
  have e1 : (planner σ P a).marked = m.image σ := by
    simp only [Selector.marked, planner, List.toFinset_append, partiesOf_toFinset, hm, image_union]
  have e2 : (apart (among (planner σ P a).disputes (m.image σ))).length = (spaced (amongL P.pairs.val m)).length := by
    rw [show (planner σ P a).disputes = pairsOf σ P.pairs.val from rfl, R.among_pairsOf h.pairs.1 hm',
      R.apart_pairsOf (h.pairs.1.sub (amongL_sublist _ _).subset), pairsOf_length]
  have e3 : ((planner σ P a).suspects ≠ [] ∧ min (G.f ρ : ℤ) (places G ρ) / 2 < #(planner σ P a).marked +
      (apart (among (planner σ P a).disputes (planner σ P a).marked)).length) ↔
      (P.suspects.val ≠ [] ∧ min P.f.val (n - t) / 2 < #m + (spaced (amongL P.pairs.val m)).length) := by
    rw [e1, e2, R.card_image hm', R.places_eq, hs.2.2.1]
    exact and_congr (by simp [planner]) (by omega)
  unfold Selector.prep
  simp only [e3]
  split_ifs at h1 ⊢ <;> obtain ⟨h3, rfl⟩ := Prod.mk.inj h1 <;> simp [planner, h2, h3, hs.2.2.1]
theorem pick_none {p : Selector G} (z : Search G) {out} (ho : (p.prep ρ).outOf ρ z = out) (h : (p.prep ρ).stuck = true ∨
    ∀ j ≤ (apart (among (p.prep ρ).disputes out)).length, (p.prep ρ).cand ρ z out j = none) : p.pick ρ z = (p.prep ρ, none) := by
  rw [pick_split]; dsimp only; rw [ho]
  rcases h with h | h
  · cases List.findSome? _ _ <;> simp [h, Option.filter]
  · rw [List.findSome?_eq_none_iff.2 fun j hj => h j (by simp at hj; omega)]; rfl
structure Once (ρ : ℕ) (σ : ℕ → Party G) (a : List (Party G)) (n t attempts : ℕ) (P : select.Selector) (o : Option select.Pick) (P' : select.Selector) : Prop where
  sound : Sound n t (G.f ρ) attempts P'
  given : ∀ k ∈ o, Given n attempts P' k ∧ (nums k.parties.val).Pairwise (· < ·)
  stop : P'.bounded = true → o = none ∧ planner σ P' a = (planner σ P a).prep ρ ∧ Hard n t P'
  pick : P'.bounded = false → ∃ z, (planner σ P a).pick ρ z = (planner σ P' (o.elim a (partiesOf σ ·.allowed.val)), o.map (partiesOf σ ·.parties.val))
theorem once_take (R : Committee G ρ n t σ) {P Q P' : select.Selector} (hQ : Sound n t (G.f ρ) attempts Q) (e : planner σ Q a = (planner σ P a).prep ρ)
    (hb : Q.bounded = false) (hst : Q.stuck = false) {out U : Finset ℕ} (ho : out ⊆ Icc 1 n) (hsus : (nums Q.suspects.val).toFinset ⊆ out)
    (hout : ∀ z, (planner σ Q a).outOf ρ z = out.image σ) {l : List (U8 × U8)} (hl : l = amongL Q.pairs.val out) {j : ℕ}
    (hj : j ≤ (spaced l).length) (hc : 2 * j + #U + #out + t ≤ n) (hU : MoulinMajority.IsLeastCover (edges (amongL l (endsOf ((spaced l).take j)))).toFinset U)
    (hU' : U ⊆ endsOf l) (hm : ∀ i, j < i → i ≤ (spaced l).length → Misses l (spaced l) (n - t - #out) i) {k : select.Pick}
    (h1 : P' = { Q with matched := P'.matched }) {M} (h2 : P'.matched.val = (spaced l).take j ++ M)
    (h3 : M ⊆ amongL l (endsOf ((spaced l).take j))) (h4 : (edges M).Pairwise Disjoint) (h5 : U ⊆ endsOf M)
    (h6 : let S := (Icc 1 n \ (out ∪ U ∪ endsOf ((spaced l).take j))).sort (· ≤ ·)
      nums k.allowed.val = S ∧ nums k.parties.val = if Q.wide = true then S else S.take t)
    (h7 : k.attempts.val = if Q.failed = true then 4 else attempts) (h8 : k.wide = Q.wide) : Once ρ σ a n t attempts P (some k) P' := by
  obtain ⟨h9, h6⟩ := h6
  have hl' : Plain n l := hl ▸ hQ.pairs.1.sub (amongL_sublist _ _).subset
  have hw : Plain n ((spaced l).take j) := hl'.sub ((List.take_sublist _ _).trans (spaced_sublist _)).subset
  have hr : Plain n (amongL l (endsOf ((spaced l).take j))) := hl'.sub (amongL_sublist _ _).subset
  have hM := hr.sub h3
  have hg : out ∪ U ∪ endsOf ((spaced l).take j) ⊆ Icc 1 n := union_subset (union_subset ho (hU'.trans hl'.endsOf_subset)) hw.endsOf_subset
  have hk : (nums k.parties.val).Sublist ((Icc 1 n \ (out ∪ U ∪ endsOf ((spaced l).take j))).sort (· ≤ ·)) := by
    rw [h6]; split_ifs; exacts [.refl _, List.take_sublist _ _]
  have hk' (s) (hs : s ∈ k.parties.val) := mem_sdiff.1 ((mem_sort _).1 (hk.subset (List.mem_map_of_mem hs)))
  have hd : (edges ((spaced l).take j ++ M)).Pairwise Disjoint := by
    rw [edges, List.map_append, List.pairwise_append]
    refine ⟨(spaced_pairwise l).sublist ((List.take_sublist _ _).map _), h4, ?_⟩
    simp only [List.forall_mem_map]
    exact fun a ha b hb => (disjoint_endsOf.1 (by simpa using (List.mem_filter.1 (h3 hb)).2) a ha).symm
  refine ⟨?_, ?_, fun x => by rw [h1] at x; simp [hb] at x, fun _ => ?_⟩
  · rw [h1]
    refine ⟨hQ.sizes, hQ.named, hQ.queue, hQ.suspects, hQ.pairs, ?_, hQ.few⟩
    dsimp only; rw [h2]
    refine ⟨fun p hp => (List.mem_append.1 hp).elim (hw p) (hM p), ?_⟩
    rw [edges, List.pairwise_map] at hd
    exact hd.imp fun {a b} x e => by subst e; simpa [edge] using disjoint_self.1 x
  · intro k' hk''
    obtain rfl := Option.some.inj hk''
    refine ⟨⟨fun s hs => mem_Icc.1 (hk' s hs).1, fun s hs x => (hk' s hs).2 ?_, by rw [h1]; exact h7, by rw [h1]; exact h8,
      fun s hs => mem_Icc.1 (mem_sdiff.1 ((mem_sort _).1 (show s.val ∈ (Icc 1 n \ (out ∪ U ∪ endsOf ((spaced l).take j))).sort (· ≤ ·) by rw [← h9]; exact List.mem_map_of_mem hs))).1, ?_, ?_, ?_⟩,
      (sortedLT_sort _).pairwise.sublist hk⟩
    · rw [h1] at x
      exact mem_union_left _ (mem_union_left _ (hsus (List.mem_toFinset.2 (List.mem_map_of_mem x))))
    · rw [Rising, h9]
      exact .cons (fun s hs => (mem_Icc.1 (mem_sdiff.1 ((mem_sort _).1 hs)).1).1) (sortedLT_sort _).pairwise
    · have e1 := congrArg List.length h9
      have := le_card_sdiff (out ∪ U ∪ endsOf ((spaced l).take j)) (Icc 1 n)
      have := card_union_le (out ∪ U) (endsOf ((spaced l).take j))
      have := card_union_le out U
      have := hw.card_endsOf ((spaced_pairwise _).sublist ((List.take_sublist _ _).map _))
      have := List.length_take_le j (spaced l)
      rw [h1]; simp only [List.length_map, length_sort, Nat.card_Icc, hQ.sizes.2.1] at *; omega
    · rw [h1]; dsimp only
      refine List.map_injective_iff.2 (show Function.Injective (fun x : U8 => x.val) from fun _ _ u => UScalar.eq_of_val_eq u) ?_
      rw [show k.parties.val.map _ = nums k.parties.val from rfl, h6, ← h9, hQ.sizes.2.1]
      split_ifs <;> simp [List.map_take]
  · obtain ⟨z, z1, z2⟩ := exists_search (M := pairsOf σ M) (b := n - t - #out - 2 * j) (R.least_up hr hU)
      (by have := card_image_le (s := U) (f := σ); omega) ⟨List.map_subset _ h3, R.pairwise_up hM h4, fun i hi => by
        obtain ⟨s, hs, rfl⟩ := mem_image.1 hi
        obtain ⟨p, hp, hs⟩ := mem_endsOf.1 (h5 hs)
        exact ⟨_, pairsOf_eq M ▸ List.mem_map_of_mem hp, mem_image_of_mem _ hs⟩⟩
    refine ⟨z, ?_⟩
    have c := R.cand_eq z (q := planner σ Q a) rfl hQ.pairs.1 ho j
    dsimp only at c
    rw [← hl, z1, Option.map_some, z2, ← image_union, ← image_union, R.on, ← image_sdiff_of_injOn R.inj hg, R.sort_image sdiff_subset] at c
    have hlen : (apart (among (planner σ Q a).disputes (out.image σ))).length = (spaced l).length := by
      rw [show (planner σ Q a).disputes = pairsOf σ Q.pairs.val from rfl, R.among_pairsOf hQ.pairs.1 ho, ← hl, R.apart_pairsOf hl', pairsOf_length]
    rw [pick_split]; dsimp only
    rw [← e, hout, hlen, findSome_down c _ (by omega) fun i a b =>
      R.cand_none z rfl hQ.pairs.1 ho (hl ▸ hm i a (by omega))]
    have : (planner σ Q a).stuck = false := hst
    simp only [Option.filter, this, Bool.false_eq_true, not_false_eq_true, decide_true, if_true, Option.elim, Option.map_some]
    refine Prod.ext ?_ ?_
    · rw [h1]; simp [planner, h2, hst, partiesOf_eq, h9]
    · dsimp only
      rw [partiesOf_eq, h6, R.t, show (planner σ Q a).wide = Q.wide from rfl]
      split_ifs <;> simp [List.map_take]

end Refine.Helped.Plan

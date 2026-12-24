import Refine.MoulinSealed.Proof.ChainTags
import Refine.MoulinSealed.Proof.ChainWrap
import Refine.MoulinSealed.Proof.ChainHonest
/-! # Findings spare the parties that follow the model, and a wrapped reply meets its reader -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le span_loop slice_eq array_eq
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} (R : Reading G)

theorem tags_map {A : List (Party G)} (nd : A.Nodup) (w) {j} (hj : j ∈ A) : tagsFor A w j =
    (A.erase j).map fun a => piece 48 (if A.idxOf j < A.idxOf a then A.idxOf j else A.idxOf j - 1) ((w a).getD []) := by
  rw [show (A.erase j).map (fun a => piece 48 (if A.idxOf j < A.idxOf a then A.idxOf j else A.idxOf j - 1) ((w a).getD [])) = ((A.erase j).map some).map
    (·.elim [] fun a => piece 48 (if A.idxOf j < A.idxOf a then A.idxOf j else A.idxOf j - 1) ((w a).getD [])) by rw [List.map_map]; rfl, ← places_but nd hj, List.map_map]
  refine List.map_congr_left fun k hk => ?_
  have hk := List.mem_range.1 (List.mem_filter.1 hk).1
  simp only [Function.comp, List.getElem?_eq_getElem hk, Option.bind_some, Option.elim_some, nd.idxOf_getElem]
theorem erase_at {α : Type} [DecidableEq α] {A : List α} (nd : A.Nodup) {j a} (hj : j ∈ A) (ha : a ∈ A) (ne : a ≠ j) :
    (A.erase a)[if A.idxOf j < A.idxOf a then A.idxOf j else A.idxOf j - 1]? = some j := by
  have hr := List.idxOf_lt_length_of_mem hj
  have : A.idxOf a ≠ A.idxOf j := fun c => ne ((List.idxOf_inj ha).1 c)
  rw [← List.eraseIdx_idxOf_eq_erase, List.getElem?_eraseIdx]
  by_cases c : A.idxOf j < A.idxOf a
  · rw [if_pos c, if_pos c, List.getElem?_eq_getElem hr, List.getElem_idxOf]
  · rw [if_neg c, if_neg (by omega), show A.idxOf j - 1 + 1 = A.idxOf j by omega, List.getElem?_eq_getElem hr, List.getElem_idxOf]
theorem spares_claim : ∀ l v set (s e H : Finset (Party G)) (K : Party G → Party G → Dig) (hedge : Party G → Dig) (m : Party G → Bytes) w, H ⊆ s →
    (∀ a ∈ H, ∀ b ∈ H, K a b = K b a) → (∀ j ∈ H, 48 + (m j).length ≤ 2 ^ 25) →
    (∀ j ∈ H, w j = some (closedBytes (R.asks j (K j) (hedge j) (.close l v s (decide (j ∈ e)) (m j))))) →
    let got (a j) := sent (s.sort (· ≤ ·)) w j a; let due (a j) : Mark := R.point (.keyed (K j a) (.mark l a j v))
    let other (p : ℕ) := ∃ c ∈ s \ H, p = G.point c
    match opening R l v set (s.sort (· ≤ ·)) e w with
    | .found x => (∀ p ∈ x.silent, other p) ∧ (∀ p ∈ x.disputes, other p.1 ∨ other p.2) ∧ ∀ p ∈ x.cheaters, other p ∨
        ∃ j ∈ H, p = G.point j ∧ ∃ a ∈ others s j, got a j ≠ due a j ∧ R.point (.markHash v a j (got a j)) = R.point (.markHash v a j (due a j))
    | .hand h => ∀ j ∈ H, h j = [] ∨ h j = (others s j).flatMap (fun a => List.ofFn (got a j)) ∧ (∃ a ∈ others s j, got a j ≠ due a j) ∧
        ∀ a ∈ others s j, a ∈ H → got a j = due a j
    | .opened shown sums => ∀ j ∈ H, sums j = List.ofFn (total ((others s j).map (due · j))) → shown j = some (m j) := by
  intro l v set s e H K hedge m w sub sym cap hw got due other
  let mark (a b : Party G) : Mark := R.point (.keyed (K a b) (.mark l a b v))
  let sum (j : Party G) : Mark := total ((others s j).map (due · j))
  let hashed (a j : Party G) (y : Mark) : Dig := R.point (.markHash v a j y)
  have nd := Finset.sort_nodup s (· ≤ ·)
  have mem (j) : j ∈ s.sort (· ≤ ·) ↔ j ∈ s := Finset.mem_sort _
  have oth (j) := others_erase s j
  have gotA (a j) : got a j = sent (s.sort (· ≤ ·)) w j a := rfl
  clear_value got
  generalize s.sort (· ≤ ·) = A at nd mem oth gotA ⊢
  have inA (j) (hj : j ∈ H) : j ∈ A := (mem j).2 (sub hj)
  have fl {α : Type} {n : ℕ} (f : α → Fin n → Fin 256) (L : List α) : (L.flatMap fun j => List.ofFn (f j)).length = n * L.length := by simp [List.length_flatMap, mul_comm]
  have pre (j) (hj : j ∈ H) : (((A.erase j).flatMap fun a => List.ofFn (mark j a))).length = 48 * (A.length - 1) := by
    rw [fl, List.length_erase_of_mem (inA j hj)]
  have form (j) (hj : j ∈ H) : ∃ x, w j = some (((A.erase j).flatMap fun a => List.ofFn (mark j a)) ++ x ++
      Sealed.under (R.point (.cover l (sum j) v j)) (List.replicate 48 0 ++ m j)) ∧ 48 * (A.length - 1) + x.length = head A e j ∧
      (j ∈ e → x = (A.erase j).flatMap fun a => List.ofFn (hashed a j (due a j))) := by
    refine ⟨_, by rw [hw j hj, asks_close, closedBytes, List.flatMap_map, ← oth], ?_⟩
    by_cases c : j ∈ e
    · simp only [c, decide_true, if_true, head, List.flatMap_map]
      exact ⟨by rw [fl, oth, List.length_erase_of_mem (inA j hj)]; omega, fun _ => by rw [oth]⟩
    · simp [c, head]
  have pick (j) (hj : j ∈ A) (a) (ha : a ∈ A.erase j) : got a j = fix 48 (piece 48 (if A.idxOf j < A.idxOf a then A.idxOf j else A.idxOf j - 1) ((w a).getD [])) := by
    have := List.idxOf_lt_length_of_mem ha
    rw [gotA, sent, tags_map nd w hj, List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map, List.getElem_idxOf]
  have good (j) (hj : j ∈ H) (a) (ha : a ∈ A.erase j) (h : a ∈ H) : got a j = due a j := by
    obtain ⟨x, ex, -⟩ := form a h
    rw [pick j (inA j hj) a ha, ex, Option.getD_some, List.append_assoc, piece_flat _ _ _ _ (erase_at nd (inA j hj) (inA a h) (nd.mem_erase_iff.1 ha).1), fix_ofFn]
    dsimp only [mark, due]; rw [sym a h j hj]
  have sums (j) (hj : j ∈ A) : sumFor A w j = total ((A.erase j).map (got · j)) := by
    rw [sumFor, tags_map nd w hj, List.map_map]; exact congrArg total (List.map_congr_left fun a ha => (pick j hj a ha).symm)
  have bodies (j) (hj : j ∈ H) (c : sumFor A w j = sum j) : body R l v A e w j = List.replicate 48 0 ++ m j := by
    obtain ⟨x, ex, lx, -⟩ := form j hj
    rw [body, c, ex, Option.getD_some, List.drop_left' (by rw [List.length_append, pre j hj, lx])]
    exact over_under _ _ _ _ (by rw [List.length_append, List.length_replicate]; exact cap j hj)
  have shut (j) (hj : j ∈ H) (c : Shut R l v A e w j) : ∃ a ∈ A.erase j, got a j ≠ due a j := by
    by_contra n
    push Not at n
    exact c (by rw [bodies j hj ((sums j (inA j hj)).trans (by dsimp only [sum]; rw [oth, List.map_congr_left n])), List.take_left' (List.length_replicate ..)])
  have miss (j) (hj : j ∈ H) (he : j ∈ e) (a) : a ∈ missed R v A w j ↔ a ∈ A.erase j ∧ hashed a j (got a j) ≠ hashed a j (due a j) := by
    obtain ⟨x, ex, -, hx⟩ := form j hj
    have key (k) (hk : (A.erase j)[k]? = some a) : (List.ofFn (R.point (.markHash v a j (fix 48 ((tagsFor A w j).getD k [])))) ≠
        piece 64 k (((w j).getD []).drop (48 * (A.length - 1)))) ↔ hashed a j (got a j) ≠ hashed a j (due a j) := by
      obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hk
      rw [ex, Option.getD_some, List.append_assoc, List.drop_left' (pre j hj), hx he, piece_flat _ _ _ _ hk, gotA, sent, (nd.erase j).idxOf_getElem]
      exact List.ofFn_injective.ne_iff
    simp only [missed, List.mem_map, List.mem_filter, List.mem_zipIdx_iff_getElem?, decide_eq_true_eq]
    refine ⟨?_, fun ⟨ha, c⟩ => ?_⟩
    · rintro ⟨⟨b, k⟩, ⟨hk, c⟩, rfl⟩; exact ⟨List.mem_of_getElem? hk, (key k hk).1 c⟩
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 ha; exact ⟨(a, k), ⟨hk, (key k hk).2 c⟩, rfl⟩
  have long (j) (hj : j ∈ H) : ∃ y, w j = some y ∧ head A e j + 48 ≤ y.length ∧ blamed set (G.point j) y = none := by
    obtain ⟨x, ex, lx, -⟩ := form j hj
    refine ⟨_, ex, ?_, ?_⟩
    · simp only [List.length_append, pre j hj, Sealed.under, List.length_mapIdx, List.length_replicate]; omega
    · unfold blamed; split
      · next b c => have := congrArg List.length c; simp only [List.length_append, Sealed.under, List.length_mapIdx, List.length_replicate, List.length_singleton] at this; omega
      · rfl
  have out {j} (hj : j ∈ A) (n : j ∉ H) : other (G.point j) := ⟨j, Finset.mem_sdiff.2 ⟨(mem j).1 hj, n⟩, rfl⟩
  unfold opening
  dsimp only
  split_ifs with c1 c2 c3
  · simp only [lacks, List.mem_map, List.mem_filter, List.mem_filterMap, decide_eq_true_eq]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨j, ⟨hj, c⟩, rfl⟩; exact out hj fun h => by obtain ⟨y, a, -⟩ := long j h; rw [a] at c; cases c
    · rintro p ⟨j, hj, c⟩
      obtain ⟨b, c, rfl⟩ := Option.map_eq_some_iff.1 c
      exact .inl (out hj fun h => by obtain ⟨y, a, -, d⟩ := long j h; rw [a, Option.bind_some, d] at c; cases c)
    · rintro _ ⟨j, ⟨hj, y, a, -, c⟩, rfl⟩
      exact .inl (out hj fun h => by obtain ⟨z, b, d, -⟩ := long j h; cases Option.some.inj (b.symm.trans a); omega)
  · simp only [List.mem_map, List.mem_filter, List.mem_flatMap, decide_eq_true_eq]
    refine ⟨nofun, ?_, ?_⟩
    · rintro _ ⟨j, ⟨hj, -, he⟩, a, ha, rfl⟩
      by_cases h : j ∈ H
      · obtain ⟨b, c⟩ := (miss j h he a).1 ha
        exact .inr (out (List.mem_of_mem_erase b) fun n => c (by rw [good j h a b n]))
      · exact .inl (out hj h)
    · rintro _ ⟨j, ⟨⟨hj, c, he⟩, no⟩, rfl⟩
      by_cases h : j ∈ H
      · obtain ⟨a, ha, d⟩ := shut j h c
        exact .inr ⟨j, h, rfl, a, oth j ▸ ha, d, not_not.1 fun n => List.not_mem_nil (no ▸ (miss j h he a).2 ⟨ha, n⟩)⟩
      · exact .inl (out hj h)
  · intro j hj
    dsimp only
    split
    · next c =>
      have x := not_not.1 c1
      have d1 := congrArg Found.cheaters x; have d2 := congrArg Found.disputes x; have d3 := congrArg Found.silent x
      simp only [lacks, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.filterMap_eq_nil_iff, decide_eq_true_eq] at d1 d2 d3
      have full : Full A w := fun a ha => by
        obtain ⟨y, ey⟩ := Option.ne_none_iff_exists'.1 (d3 a ha)
        have := not_lt.1 fun x => d1 a ha ⟨y, ey, by simpa [ey] using d2 a ha, x⟩
        exact ⟨y, ey, by unfold head at this; split at this <;> omega⟩
      have t := (full.tags c.1).2
      rw [tags_map nd w c.1] at t ⊢
      refine .inr ⟨?_, oth j ▸ shut j hj c.2, fun a ha => good j hj a (oth j ▸ ha)⟩
      rw [oth, ← List.flatMap_def]
      exact List.flatMap_congr fun a ha => by rw [pick j c.1 a ha, ofFn_fix _ _ (t _ (List.mem_map_of_mem ha))]
    · exact .inl rfl
  · intro j hj c
    dsimp only at c ⊢
    rw [if_pos (inA j hj)] at c ⊢
    rw [bodies j hj (List.ofFn_injective c), List.drop_left' (List.length_replicate ..)]
theorem meets_claim (hw : System.Platform.numBits = 64) : letI := R.X.ext; ∀ (c : sealed.chain.Chain) session o (y : wire.Reply) (p : Usize) i keys hedge (own : Party G → Bytes) (sum : Party G → Option Mark)
    handed tags, c.on = true → c.round.val < 2 ^ 32 → R.listed.length ≤ 256 → R.listed[p.val]? = some i → y.common.val.length < 2 ^ 32 →
    owned y.private.val = R.listed.map own → (∀ j ∈ R.listed, (own j).length < 2 ^ 60) → (∀ x ∈ o.sums.val, x.val.length < 2 ^ 60) →
    (∀ (q : ℕ) j, R.listed[q]? = some j → (owned o.sums.val).getD q [] = (sum j).elim [] List.ofFn) → R.own handed tags = own i →
    c.wrap session o y ⦃ z => z.1.to p ⦃ out => ∃ inner list, Tested R i keys hedge (sum i) (bytes out.val) (.inr (inner, list)) ∧
      unframe inner = (bytes y.common.val, own i) ∧
      digest z.2.view = R.X.hashOf "view" [bytes (if c.round.val = 1 then session else c.view).val, (unframe inner).1, list] ⦄ ⦄ := by
  intro c session o y p i keys hedge own sum handed tags on hr few hp hc ho small hs es eo
  have mx : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, hw]
  have lp := (List.getElem?_eq_some_iff.1 hp).1
  have ly : y.private.val.length = R.listed.length := by simpa [owned] using congrArg List.length ho
  have parts : ((owned y.private.val).mapIdx fun p x => x ++ (owned o.sums.val).getD p []) = R.listed.map fun j => own j ++ (sum j).elim [] List.ofFn :=
    List.ext_getElem (by simp [ho]) fun k a b => by
      have hk : k < R.listed.length := by simpa using b
      simp only [List.getElem_mapIdx, ho, List.getElem_map, es k _ (List.getElem?_eq_getElem hk)]
  refine spec_mono (wrap_claim R hw c session o y on hr (List.length_pos_iff.1 (by omega)) (by omega) (fun x hx => ?_) hs) fun z ⟨h1, h2, _, _, h3⟩ => ?_
  · obtain ⟨j, hj, e⟩ := List.mem_map.1 (show bytes x.val ∈ R.listed.map own by rw [← ho]; exact List.mem_map_of_mem hx)
    rw [← bytes_length, ← e]; exact small j hj
  rw [parts] at h2 h3
  have lz : z.1.private.val.length = R.listed.length := by simpa [owned] using congrArg List.length h2
  have zp : bytes z.1.private.val[p.val].val = own i ++ (sum i).elim [] List.ofFn ++ hashes R (R.listed.map fun j => own j ++ (sum j).elim [] List.ofFn) := by
    have := List.getElem_of_eq h2 (i := p.val) (by simp [owned]; omega)
    simpa only [owned, List.getElem_map, (List.getElem?_eq_some_iff.1 hp).2] using this
  have T := passes_claim R i keys hedge (bytes y.common.val) own sum handed tags (by simpa using hc) eo
  have l4 : (le 4 (bytes y.common.val).length).length = 4 := by simp [le]
  have iv : integer (le 4 (bytes y.common.val).length) = (bytes y.common.val).length := by simp [integer, le, List.range_succ]; omega
  have un : unframe (le 4 (bytes y.common.val).length ++ bytes y.common.val ++ own i) = (bytes y.common.val, own i) := by
    simp only [unframe, List.append_assoc]; rw [List.take_left' l4, List.drop_left' l4, iv, List.drop_left, List.take_left]
  have lq : z.1.private.val[p.val].val.length < 2 ^ 61 := by
    have a := small i (List.mem_of_getElem? hp); have b := congrArg List.length zp
    have d : ((sum i).elim [] List.ofFn).length ≤ 48 := by cases sum i <;> simp
    simp only [bytes_length, List.length_append, hashes, List.length_flatMap, List.length_ofFn, List.map_const', List.sum_replicate, List.length_map, smul_eq_mul] at b
    omega
  unfold wire.Reply.to wire.Reply.shared
  simp only [Std.lift, bind_tc_ok, LawfulMonad.bind_assoc, h1]
  refine spec_bind (to_vec' _ (fun _ => rfl) _) fun v ev => ?_
  have lv : v.val.length = 4 := by rw [ev]; simp
  have dc : y.common.deref.val = y.common.val := Slice.from_val ..
  refine spec_bind (extend_spec v _ (by rw [dc]; omega)) fun u eu => ?_
  step as ⟨x, ex⟩
  have dx : x.deref.val = x.val := Slice.from_val ..
  refine spec_mono (extend_spec u _ (by rw [dx, eu, dc, ex, List.length_append]; omega)) fun out e => ⟨_, _, ?_, un, by rw [un]; exact h3⟩
  rw [e, eu, dx, dc, ex, bytes_append, bytes_append, zp, ev, Array.val_to_slice, Rust.u32_to_le, show (UScalar.cast .U32 y.common.len).val = (bytes y.common.val).length by
    simp only [UScalar.cast_val_eq, alloc.vec.Vec.len_val, alloc.vec.Vec.length, bytes_length]; exact Nat.mod_eq_of_lt hc]
  simp only [List.append_assoc] at T ⊢; exact T
end Refine.MoulinSealed

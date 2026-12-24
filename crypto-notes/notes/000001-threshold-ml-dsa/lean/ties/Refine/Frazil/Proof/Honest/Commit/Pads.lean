import Refine.Frazil.Proof.Honest.Team
import Refine.Frazil.Proof.Commit.Spread
import Refine.SeedEngine.Proof.Hash.Residues
/-! # The terms of one holder at Commit, and how far it reads each stream -/
noncomputable section
namespace Refine.Frazil.Honest.Commit
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open Refine.Frazil.Proof.Commit
open frazil.profile (Profile)
open Common (Bytes)

/-- The next n values of a stream, and the place after them. -/
def next (t : Tape) (n i : ℕ) : List ℕ × ℕ := (manyBelowQ t n i).getD ([], 0)
theorem moved_get {plus : Bool} {x l : List ℕ} {c : ℕ} (h : l.length = x.length) (hl : ∀ y ∈ l, y < q) (hc : c < x.length) :
    ((moved q plus x l)[c]! : Fq) = x[c]! + signed plus (l[c]! : Fq) := by
  have hc' : c < l.length := h ▸ hc
  have e : (moved q plus x l)[c]! = (if plus then x[c] + l[c] else x[c] + (q - l[c])) % q := by
    rw [getElem!_pos _ c (by simp [moved, h, hc])]; simp [moved]
  rw [e, getElem!_pos x c hc, getElem!_pos l c hc', ZMod.natCast_mod]
  cases plus
  · have := (hl _ (List.getElem_mem hc')).le
    simp only [signed, Bool.false_eq_true, if_false, Nat.cast_add, Nat.cast_sub this, ZMod.natCast_self, zero_sub]
  · simp [signed]
theorem moved_lt {plus : Bool} {x l : List ℕ} : ∀ y ∈ moved q plus x l, y < q := fun y hy => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  simp only [moved, List.getElem_zipWith]
  exact Nat.mod_lt _ q_pos
theorem fold_pads {t : ℕ → Tape} {j n : ℕ} : ∀ {L : List ℕ} {x : List ℕ} {h : Heads} {y : List ℕ × Heads}, L.Nodup → x.length = n → (∀ v ∈ x, v < q) →
    L.foldlM (init := (x, h)) (fun s l => (manyBelowQ (t l) n (s.2 l)).map fun d =>
      (moved q (j < l) s.1 d.1, Function.update s.2 l d.2)) = some y →
    y.1.length = n ∧ (∀ v ∈ y.1, v < q) ∧ (∀ l, y.2 l = if l ∈ L then (next (t l) n (h l)).2 else h l) ∧
      ∀ c < n, (y.1[c]! : Fq) = x[c]! + (L.map fun l => signed (decide (j < l)) ((next (t l) n (h l)).1[c]! : Fq)).sum
  | [], x, h, y, _, hx, lt, e => by
    cases e; exact ⟨hx, lt, fun l => by simp, fun c _ => by simp⟩
  | a :: L, x, h, y, nd, hx, lt, e => by
    rw [List.foldlM_cons] at e
    obtain ⟨s, es, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨d, ed, rfl⟩ := Option.map_eq_some_iff.1 es
    obtain ⟨ld, lq, -⟩ := manyBelowQ_facts (l := d.1) (j := d.2) ed
    have na : a ∉ L := (List.nodup_cons.1 nd).1
    have nx : next (t a) n (h a) = d := by rw [next, ed]; rfl
    obtain ⟨h1, h2, h3, h4⟩ := fold_pads (List.nodup_cons.1 nd).2 (by simp [moved, hx, ld]) moved_lt e
    have same : ∀ l ∈ L, Function.update h a d.2 l = h l := fun l hl => Function.update_of_ne (ne_of_mem_of_not_mem hl na) _ _
    refine ⟨h1, h2, fun l => ?_, fun c hc => ?_⟩
    · rw [h3]
      by_cases c : l = a
      · subst c; simp [na, nx]
      · by_cases m : l ∈ L
        · simp [m, same l m]
        · simp [m, c]
    · rw [h4 c hc, moved_get (ld.trans hx.symm) lq (hx ▸ hc), List.map_cons, List.sum_cons, nx, add_assoc]
      congr 2
      exact congrArg _ (List.map_congr_left fun l hl => by rw [same l hl])

/-- How far a stream is read before piece k, if the pieces b read len values each. -/
def headAt (t : Tape) (b : ℕ → Prop) (len : ℕ → ℕ) (h : ℕ) : ℕ → ℕ
  | 0 => h
  | k + 1 => if b k then (next t (len k) (headAt t b len h k)).2 else headAt t b len h k
/-- Both holders send piece k. -/
def Both (p : Profile) (a x j l k : ℕ) : Prop := l ≠ j ∧ (panel p a x k).testBit j ∧ (panel p a x k).testBit l
theorem both_symm (p : Profile) (a x j l : ℕ) : Both p a x j l = Both p a x l j :=
  funext fun k => propext ⟨fun h => ⟨h.1.symm, h.2.2, h.2.1⟩, fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
def len (p : Profile) (a k : ℕ) : ℕ := (placesOf p a k).length
theorem mem_others {p : Profile} (hp : Listed p) {a x j l k : ℕ} (hj : (panel p a x k).testBit j) :
    l ∈ (rising (panel p a x k)).erase j ↔ Both p a x j l k := by
  rw [(rising_nodup _).mem_erase_iff, mem_rising, Both]
  refine ⟨fun h => ⟨h.1, hj, h.2.2⟩, fun h => ⟨h.1, ?_, h.2.2⟩⟩
  have := h.2.2; have := hp.sizes
  rw [panel_loose hp.toLoose, testBit_arc, decide_eq_true_eq] at *
  omega

section
variable (sh : key.Share) (t : ℕ → Tape) (x : items.Nonce) (attempt : ℕ) (seed : Bytes) (a : ℕ) (v : List ℕ) (h : Heads)
/-- What the holder has after the pieces under k. -/
structure Upto (k : ℕ) (r : List ℕ × Heads) : Prop where
  length : r.1.length = (placesTo sh.group.profile a attempt sh.me.val k).length
  low : ∀ y ∈ r.1, y < q
  heads : ∀ l, r.2 l = headAt (t l) (Both sh.group.profile a attempt sh.me.val l) (len sh.group.profile a) (h l) k
  values : ∀ k' < k, let p := sh.group.profile; let U := panel p a attempt k'; let at' := (placesTo p a attempt sh.me.val k').length
    U.testBit sh.me.val → ∀ c < len p a k', (r.1[at' + c]! : Fq) = term sh x a U v (cut p (places a) k' + c) (noiseAt p seed a (at' + c)) +
      (((rising U).erase sh.me.val).map fun l => signed (decide (sh.me.val < l))
        ((next (t l) (len p a k') (headAt (t l) (Both p a attempt sh.me.val l) (len p a) (h l) k')).1[c]! : Fq)).sum
theorem upto (hp : Listed sh.group.profile) : ∀ k r,
    (piecesTo sh.group.profile a attempt sh.me.val k).foldlM (init := (([] : List ℕ), h)) (fun s k =>
      (covered t sh.me.val (panel sh.group.profile a attempt k) ((placesOf sh.group.profile a k).mapIdx fun c i =>
        (term sh x a (panel sh.group.profile a attempt k) v i (noiseAt sh.group.profile seed a (s.1.length + c))).val) s.2).map
        fun r => (s.1 ++ r.1, r.2)) = some r → Upto sh t x attempt seed a v h k r
  | 0, r, e => by
    cases e
    exact ⟨rfl, by simp, fun _ => rfl, fun _ c => absurd c (Nat.not_lt_zero _)⟩
  | k + 1, r, e => by
    rw [piecesTo_succ] at e
    by_cases c : (panel sh.group.profile a attempt k).testBit sh.me.val
    · rw [if_pos c, List.foldlM_append] at e
      obtain ⟨s, es, e⟩ := Option.bind_eq_some_iff.1 e
      have ih := upto hp k s es
      simp only [List.foldlM_cons, List.foldlM_nil, bind_pure] at e
      obtain ⟨y, ey, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨h1, h2, h3, h4⟩ := fold_pads ((rising_nodup _).erase _) rfl (fun y hy => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
        rw [List.getElem_mapIdx]; exact ZMod.val_lt _) ey
      rw [List.length_mapIdx] at h1 h3 h4
      refine ⟨by rw [placesTo_succ, if_pos c, List.length_append, List.length_append, ih.length, h1],
        fun y hy => (List.mem_append.1 hy).elim (ih.low y) (h2 y), fun l => ?_, fun k' hk => ?_⟩
      · show y.2 l = _
        rw [h3, headAt, ← ih.heads]
        exact if_congr (mem_others hp c) rfl rfl
      · intro p U at' hU i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with lt | rfl
        · have : at' + i < s.1.length := by
            have := placesTo_mono (p := p) (a := a) (x := attempt) (j := sh.me.val) (Nat.succ_le_of_lt lt)
            rw [placesTo_succ, if_pos hU, List.length_append] at this
            rw [ih.length]; exact (Nat.add_lt_add_left hi _).trans_le this
          rw [← ih.values k' lt hU i hi, getElem!_pos s.1 _ this, getElem!_pos _ _ (by rw [List.length_append]; omega),
            List.getElem_append_left this]
        · have e1 : (s.1 ++ y.1)[at' + i]! = y.1[i]! := by
            have : at' = s.1.length := ih.length.symm
            rw [this, getElem!_pos y.1 i (h1 ▸ hi), getElem!_pos _ _ (by rw [List.length_append, h1]; exact Nat.add_lt_add_left hi _),
              List.getElem_append_right (Nat.le_add_right ..)]
            simp
          show ((s.1 ++ y.1)[at' + i]! : Fq) = _
          rw [e1, h4 i hi, getElem!_pos _ i (by rw [List.length_mapIdx]; exact hi), List.getElem_mapIdx, ZMod.natCast_zmod_val, ih.length]
          simp only [ih.heads, placesOf, List.getElem_range', one_mul]
          rfl
    · rw [if_neg c, List.append_nil] at e
      have ih := upto hp k r e
      refine ⟨by rw [placesTo_succ, if_neg c, List.append_nil, ih.length], ih.low, fun l => ?_, fun k' hk => ?_⟩
      · rw [headAt, if_neg fun b => c b.2.1, ih.heads]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with lt | rfl
        · exact ih.values k' lt
        · exact fun hU => absurd hU c
theorem part_facts (hp : Listed sh.group.profile) {r} (e : partTerms sh t x attempt seed a v h = some r) :
    Upto sh t x attempt seed a v h sh.group.profile.n.val r := by
  simp only [partTerms, if_neg hp.bare.guarded] at e
  exact upto sh t x attempt seed a v h hp _ r e
end

/-! ## Places -/
theorem lookup_idx {i : ℕ} : ∀ {l v : List ℕ}, l.length ≤ v.length → i ∈ l → (l.zip v).lookup i = some v[l.idxOf i]!
  | a :: l, y :: v, hl, hi => by
    by_cases c : i = a
    · subst c; simp
    · have m : i ∈ l := (List.mem_cons.1 hi).resolve_left c
      rw [List.zip_cons_cons, List.lookup_cons, show (i == a) = false by simpa using c, List.idxOf_cons_ne _ (Ne.symm c),
        lookup_idx (by simpa using hl) m]
      simp
  | _ :: _, [], hl, _ => by simp at hl
variable {p : Profile} (hp : Listed p) {a x j k i : ℕ}
include hp
theorem in_piece (hi : i ∈ placesOf p a k) : cut p (places a) k ≤ i ∧ i < cut p (places a) (k + 1) ∧ i - cut p (places a) k < len p a k := by
  have := List.mem_range'_1.1 hi
  have := cut_succ hp.served (places a) k
  rw [len, placesOf_length]; omega
theorem place_at (hi : i ∈ placesOf p a k) : ∀ m, k < m → if (panel p a x k).testBit j then i ∈ placesTo p a x j m ∧
    (placesTo p a x j m).idxOf i = (placesTo p a x j k).length + (i - cut p (places a) k) else i ∉ placesTo p a x j m := by
  obtain ⟨lo, hi', -⟩ := in_piece hp hi
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    have out : i ∉ placesTo p a x j k := fun c => by have := (placesTo_below hp.served).2 i c; omega
    rw [placesTo_succ]
    split_ifs with c
    · refine ⟨List.mem_append_right _ hi, ?_⟩
      rw [List.idxOf_append_of_notMem out]
      congr 1
      have e : i = (placesOf p a k)[i - cut p (places a) k]'(by rw [placesOf_length]; omega) := by simp [placesOf]; omega
      conv_lhs => rw [e]
      exact List.Nodup.idxOf_getElem (List.nodup_range' ..) ..
    · simpa using out
  | succ m hm ih =>
    have out : i ∉ placesOf p a m := fun c => by
      have := (in_piece hp c).1; have := (cut_le hp.toTabled (places a)).2.2 (k + 1) m hm; omega
    rw [placesTo_succ]
    split_ifs at ih ⊢ with c d d
    · exact ⟨List.mem_append_left _ ih.1, by rw [List.idxOf_append_of_mem ih.1, ih.2]⟩
    · simpa using ih
    · simp [ih, out]
    · simpa using ih

end Refine.Frazil.Honest.Commit

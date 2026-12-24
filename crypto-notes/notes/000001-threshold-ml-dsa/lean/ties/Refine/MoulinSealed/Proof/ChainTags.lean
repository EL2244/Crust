import Refine.MoulinSealed.Proof.ChainLacks
import Refine.MoulinSealed.Proof.Close
/-! # Tags for a place, their sum, and the tags that miss their hashes -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le span_loop slice_eq array_eq
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {R : Reading G} {g : group.Group} {olds news : List (Party G)} {ms : Heard} {w : Party G → Option Bytes}
variable {L A : List (Party G)} {among : Slice Usize}

theorem piece_slice (v : List U8) (n k a b : ℕ) (ha : a = n * k) (hb : b = n * k + n) : bytes (v.slice a b) = piece n k (bytes v) := by
  subst a b; rw [List.slice, bytes_take, bytes_drop, piece]; congr 1; omega
theorem piece_length {n k : ℕ} {y : Bytes} (h : n * k + n ≤ y.length) : (piece n k y).length = n := by simp [piece]; omega
theorem piece_flatten {n : ℕ} : ∀ (T : List Bytes) (k : ℕ), (∀ t ∈ T, t.length = n) → k < T.length → piece n k T.flatten = T.getD k []
  | t :: T, 0, h, _ => by simp [piece, h t (by simp)]
  | t :: T, k + 1, h, hk => by
    have := piece_flatten T k (fun x hx => h x (by simp [hx])) (by simpa using hk)
    rw [piece, List.flatten_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (h t (by simp))]; simpa [piece] using this
theorem flatten_length {n : ℕ} : ∀ (T : List Bytes), (∀ t ∈ T, t.length = n) → T.flatten.length = n * T.length
  | [], _ => rfl
  | t :: T, h => by rw [List.flatten_cons, List.length_append, h t (by simp), flatten_length T fun x hx => h x (by simp [hx]), List.length_cons]; ring
theorem others_count {n r : ℕ} (h : r < n) : ((List.range n).filter (· ≠ r)).length = n - 1 := by
  rw [show (fun x => decide (x ≠ r)) = (· != r) from funext fun x => by simp [bne, Bool.beq_eq_decide_eq], ← List.nodup_range.erase_eq_filter,
    List.length_erase_of_mem (List.mem_range.2 h), List.length_range]
/-- Each party of A has sent a message that holds a tag for each other one. -/
def Full (A : List (Party G)) (w : Party G → Option Bytes) : Prop := ∀ j ∈ A, ∃ m, w j = some m ∧ 48 * (A.length - 1) ≤ m.length
theorem Full.tags (f : Full A w) {j} (hj : j ∈ A) : (tagsFor A w j).length = A.length - 1 ∧ ∀ t ∈ tagsFor A w j, t.length = 48 := by
  have hr := List.idxOf_lt_length_of_mem hj
  refine ⟨by rw [tagsFor, List.length_map, others_count hr], fun t ht => ?_⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hs
  have h1 := List.mem_range.1 h1; have h2 : s ≠ A.idxOf j := by simpa using h2
  obtain ⟨m, e, l⟩ := f _ (List.getElem_mem h1)
  rw [List.getElem?_eq_getElem h1, Option.bind_some, e]
  exact piece_length (by rw [Option.getD_some]; split <;> omega)
theorem Hears.at (hw : Hears L ms w) {p : Usize} {j m} (e : L[p.val]? = some j) (em : w j = some m) :
    ∃ (h : p.val < ms.val.length) (v : Octets), ms.val[p.val] = some v ∧ bytes v.val = m := by
  have := (hw _ _ e).1
  rw [em] at this
  rcases u : ms.val[p.val]? with _ | _ | v <;> rw [u] at this <;> simp at this
  obtain ⟨h, u⟩ := List.getElem?_eq_some_iff.1 u
  exact ⟨h, v, u, this.symm⟩
theorem tags_for_spec (hw : Hears L ms w) (ha : At L among.val A) (nd : A.Nodup) (few : A.length ≤ 256) (f : Full A w) {r : Usize} (hr : r.val < A.length) :
    sealed.chain.tags_for among ms r ⦃ t => bytes t.val = (tagsFor A w A[r.val]).flatten ⦄ := by
  have la := ha.length; have big := usize_big; have mv := mark_val
  unfold sealed.chain.tags_for sealed.chain.tags_for_loop
  step as ⟨c, hc⟩
  rw [tagsFor, nd.idxOf_getElem]
  refine index_loop _ (fun k (t : Octets) => bytes t.val = (((List.range k).filter (· ≠ r.val)).map fun s =>
    piece 48 (if r.val < s then r.val else r.val - 1) ((A[s]?.bind w).getD [])).flatten ∧ t.val.length ≤ 48 * k) _ 0#usize among.len _ (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro s it it' t hs u ⟨h1, h2⟩
    have hs' : s.val < among.val.length := by simpa using hs
    simp only [sealed.chain.tags_for_loop.body, u, bind_tc_ok]
    step as ⟨p, ep⟩
    have at' := ha.get hs'
    rw [← ep] at at'
    obtain ⟨m, em, lm⟩ := f _ (List.getElem_mem (la ▸ hs'))
    obtain ⟨hp, v, ev, rfl⟩ := hw.at at' em
    step as ⟨o, eo⟩
    rw [eo, ev, List.range_succ, List.filter_append, List.map_append, List.flatten_append, ← h1]
    rw [bytes_length] at lm
    dsimp only
    split
    · have ne : s.val ≠ r.val := fun c => by simp_all [UScalar.eq_of_val_eq c]
      have pos : (if r < s then ok r else r - 1#usize : Result Usize) ⦃ x => x.val = if r.val < s.val then r.val else r.val - 1 ⦄ := by
        split
        · rw [spec_ok, if_pos (by scalar_tac)]
        · step as ⟨x, ex⟩; rw [if_neg (by scalar_tac)]; exact ex
      refine spec_bind pos fun x ex => ?_
      have : x.val + 2 ≤ A.length := by rw [ex]; split <;> omega
      step as ⟨a, ea⟩
      step as ⟨b, eb⟩
      rw [mv] at ea eb
      have : b.val ≤ v.val.length := by omega
      step as ⟨z, ez, lz⟩
      have : z.val.length = 48 := by scalar_tac
      step as ⟨t', et⟩
      refine ⟨_, rfl, ?_, by rw [et]; simp; omega⟩
      rw [et, bytes_append, ez, piece_slice _ 48 x.val _ _ (by omega) (by omega), ex]
      simp [ne, List.getElem?_eq_getElem (la ▸ hs'), em]
    · have : s = r := UScalar.eq_of_val_eq (by rename_i c; simpa using c)
      exact (spec_ok _).2 ⟨_, rfl, by simp [this], by omega⟩
  · intro it it' t u h
    simp only [sealed.chain.tags_for_loop.body, u, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [la] using h.1⟩
theorem summed_spec (T : List Bytes) (hT : ∀ t ∈ T, t.length = 48) (few : T.length ≤ 256) (tags : Slice U8) (e : bytes tags.val = T.flatten) :
    sealed.chain.summed tags ⦃ r => bytes r.val = List.ofFn (total (T.map (fix 48))) ⦄ := by
  have big := usize_big; have mv := mark_val
  have lt : tags.val.length = 48 * T.length := by rw [← bytes_length, e, flatten_length T hT]
  unfold sealed.chain.summed sealed.chain.summed_loop
  step as ⟨n, hn⟩
  have hn : n.val = T.length := by rw [hn, mv]; simp [lt]
  refine index_loop _ (fun k (x : Array U8 48#usize) => bytes x.val = List.ofFn (total ((T.take k).map (fix 48)))) _ 0#usize n _ (by simp) ?_ ?_ ?_
  · simp [total, bytes, List.ofFn_const]; rfl
  · intro k it it' x hk u h
    simp only [sealed.chain.summed_loop.body, u, bind_tc_ok, Std.lift, Array.to_slice_mut, uncurry_apply_pair]
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    step as ⟨c, ec⟩
    rw [mv] at ea ec
    step as ⟨z, ez, lz⟩
    have bz : bytes z.val = T[k.val] := by
      rw [ez, piece_slice _ 48 k.val _ _ (by omega) (by omega), e, piece_flatten T _ hT (by omega), List.getD_eq_getElem _ _ (by omega)]
    refine spec_bind (add_spec _ z (by simp; scalar_tac)) fun s es => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have ls : s.val.length = 48 := by have := congrArg List.length es; simpa using this
    rw [Array.from_slice_val _ _ (by simpa using ls), es, List.take_succ_eq_append_getElem (by omega), List.map_append, List.map_singleton, total_snoc, bz]
    rw [Array.val_to_slice, h]
    exact List.ext_getElem (by simp) fun i h1 h2 => by simp [fix]
  · intro it it' x u h
    simp only [sealed.chain.summed_loop.body, u, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at h⟩
theorem mark_hash_eq (v a b) (y : Bytes) (hy : y.length = 48) : List.ofFn (R.point (.markHash v a b (fix 48 y))) =
    List.ofFn (first 64 (R.X.gOf "sealed tag hash" [List.ofFn v, R.num a, R.num b, y])) := by
  simp only [Reading.point, Reading.input, Reading.bytesAt, ofFn_fix _ _ hy]; rfl
theorem piece_take {n k m : ℕ} (y : Bytes) (h : n * k + n ≤ m) : piece n k (y.take m) = piece n k y := by
  rw [piece, piece, List.drop_take, List.take_take, min_eq_left (by omega)]
theorem misses_spec (h : Lists R g olds news) (ha : At (olds ++ news) among.val A) (nd : A.Nodup) (few : A.length ≤ 256) (f : Full A w) {r : Usize} (hr : r.val < A.length)
    (on) {tags hs : Slice U8} (et : bytes tags.val = (tagsFor A w A[r.val]).flatten) (lh : hs.val.length = 64 * (A.length - 1))
    (eh : bytes hs.val = (((w A[r.val]).getD []).drop (48 * (A.length - 1))).take (64 * (A.length - 1))) (found : select.Findings)
    (r1 : found.disputes.val.length ≤ 2 ^ 20) (r2 : found.cheaters.val.length ≤ 2 ^ 20) :
    sealed.chain.misses (X := R.X.ext) g among r on tags hs found ⦃ f' => let x := missed R (digest on) A w A[r.val]
      f'.disputes.val.map (fun p => (p.1.val, p.2.val)) = found.disputes.val.map (fun p => (p.1.val, p.2.val)) ++ x.map (fun a => (G.point A[r.val], G.point a)) ∧
      nats f'.cheaters.val = nats found.cheaters.val ++ (if x = [] then [G.point A[r.val]] else []) ∧ f'.silent = found.silent ∧ f'.misfit = found.misfit ⦄ := by
  have la := ha.length; have big := usize_big; have mv := mark_val; have hv := hash_val
  obtain ⟨t1, t2⟩ := f.tags (List.getElem_mem hr)
  have lt : tags.val.length = 48 * (A.length - 1) := by rw [← bytes_length, et, flatten_length _ t2, t1]
  have er : A.erase A[r.val] = A.eraseIdx r.val := nd.erase_getElem _ hr
  unfold sealed.chain.misses sealed.chain.misses_loop
  step as ⟨p, ep⟩
  have atp := ha.get (la ▸ hr : r.val < among.val.length)
  rw [← ep] at atp
  step as ⟨n, hn⟩
  have hn : n.val = A.length - 1 := by rw [hn]; simp [la]
  let P (x : Party G × ℕ) : Bool := decide (List.ofFn (R.point (.markHash (digest on) x.1 A[r.val] (fix 48 ((tagsFor A w A[r.val]).getD x.2 [])))) ≠
    piece 64 x.2 (((w A[r.val]).getD []).drop (48 * (A.length - 1))))
  have lE : (A.eraseIdx r.val).zipIdx.length = A.length - 1 := by simp [List.length_eraseIdx_of_lt hr]
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec (U8 × U8)) => v.val.map (fun p => (p.1.val, p.2.val)) = found.disputes.val.map (fun p => (p.1.val, p.2.val)) ++
      (((A.eraseIdx r.val).zipIdx.take k).filter P).map (fun x => (G.point A[r.val], G.point x.1))) (fun v => v.val.map (fun p => (p.1.val, p.2.val)) =
      found.disputes.val.map (fun p => (p.1.val, p.2.val)) ++ (missed R (digest on) A w A[r.val]).map (fun a => (G.point A[r.val], G.point a)))
      0#usize n _ (by simp) (by simp) ?_ ?_) fun v ev => ?_
  · intro k it it' v hk u hv'
    have lv : v.val.length ≤ 2 ^ 20 + 256 := by
      have a := congrArg List.length hv'; have b := List.length_filter_le P ((A.eraseIdx r.val).zipIdx.take k.val)
      simp only [List.length_map, List.length_append, List.length_take] at a b; omega
    simp only [sealed.chain.misses_loop.body, u, bind_tc_ok]
    have pos : (if k < r then ok k else k + 1#usize : Result Usize) ⦃ x => x.val = if k.val < r.val then k.val else k.val + 1 ⦄ := by
      split
      · rw [spec_ok, if_pos (by scalar_tac)]
      · step as ⟨x, ex⟩; rw [if_neg (by scalar_tac)]; exact ex
    refine spec_bind pos fun x ex => ?_
    have hx : x.val < A.length := by rw [ex]; split <;> omega
    step as ⟨q, eq⟩
    have atq := ha.get (la ▸ hx : x.val < among.val.length)
    rw [← eq] at atq
    have zk : (A.eraseIdx r.val).zipIdx[k.val]'(by omega) = (A[x.val], k.val) := by
      rw [List.getElem_zipIdx, List.getElem_eraseIdx]; simp only [ex]; split <;> simp
    refine spec_bind (h.grouped.number_spec atq) fun a ea => spec_bind (h.grouped.number_spec atp) fun a1 ea1 => ?_
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    rw [mv] at e1 e3
    step as ⟨z, ez, lz⟩
    refine spec_bind (tag_hash_spec R.X on a a1 z) fun hh eh' => ?_
    refine spec_bind (full_index hh) fun hs' ehs => ?_
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    rw [hv] at e4 e6
    step as ⟨y, ey, ly⟩
    have bz : bytes z.val = (tagsFor A w A[r.val]).getD k.val [] := by
      rw [ez, piece_slice _ 48 k.val _ _ (by omega) (by omega), et, piece_flatten _ _ t2 (by omega)]
    have by' : bytes y.val = piece 64 k.val (((w A[r.val]).getD []).drop (48 * (A.length - 1))) := by
      rw [ey, piece_slice _ 64 k.val _ _ (by omega) (by omega), eh, piece_take _ (by omega)]
    have pk : P (A[x.val], k.val) = decide (bytes hs'.val ≠ bytes y.val) := by
      simp only [P]
      rw [mark_hash_eq _ _ _ _ (t2 _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)), by', ehs, eh', ea, ea1, bz, digest_bytes]
    rw [Code.slice_ne, ← pk, bind_tc_ok, List.take_succ_eq_append_getElem (by omega), zk, List.filter_append, List.filter_singleton]
    split
    · refine spec_bind (h.grouped.point_spec atp) fun b1 eb1 => spec_bind (h.grouped.point_spec atq) fun b2 eb2 => ?_
      step as ⟨v1, ev1⟩
      exact ⟨_, rfl, by simp [ev1, hv', eb1, eb2, ‹P _ = true›]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp [hv', show P _ = false from Bool.eq_false_iff.2 ‹_›]⟩
  · intro it it' v u hv'
    simp only [sealed.chain.misses_loop.body, u, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hv', List.take_of_length_le (by omega), missed, er, List.map_map]; rfl⟩
  · have ln := congrArg List.length ev
    simp only [List.length_map, List.length_append] at ln
    split
    · have : missed R (digest on) A w A[r.val] = [] := List.length_eq_zero_iff.1 (by have : v.val.length = found.disputes.val.length := (alloc.vec.Vec.len_val v).symm.trans ((congrArg UScalar.val ‹v.len = _›).trans (alloc.vec.Vec.len_val _))
                                                                                     omega)
      refine spec_bind (h.grouped.point_spec atp) fun b eb => ?_
      step as ⟨v1, ev1⟩
      exact ⟨ev, by simp [ev1, this, nats, eb]⟩
    · have : missed R (digest on) A w A[r.val] ≠ [] := fun c => by rw [c] at ln; exact ‹¬ v.len = _› (UScalar.eq_of_val_eq (by simpa using ln))
      exact (spec_ok _).2 ⟨ev, by simp [this], rfl, rfl⟩
end Refine.MoulinSealed

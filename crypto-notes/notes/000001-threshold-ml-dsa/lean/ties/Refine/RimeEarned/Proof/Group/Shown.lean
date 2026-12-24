import Refine.RimeEarned.Statement.Shown
import Refine.RimeEarned.Proof.Signed
import Refine.RimeEarned.Proof.Lists
/-! # The sum shown -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned Signed Basics
theorem fold_spec (s w : U64) : group.fold s w ⦃ (·.val = addWord s.val w.val) ⦄ := by
  unfold group.fold
  simp only [lift, bind_tc_ok]
  refine (spec_ok _).2 ?_
  rw [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, addWord]
  have s64 : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
  rw [s64, Nat.mod_add_mod]; rfl
attribute [local irreducible] addWord
theorem fold_list {ty : UScalarTy} (v : List (UScalar ty)) (s : ℕ) :
    (List.range' 0 v.length).foldl (fun a p => addWord a (v[p]!).val) s = (nats v).foldl addWord s := by
  have e : (List.range v.length).map (fun p => (v[p]!).val) = nats v := List.ext_getElem (by simp [nats]) fun i h1 h2 => by
    have : i < v.length := by simpa using h1
    simp [nats, this]
  rw [← List.range_eq_range', ← e, List.foldl_map]
theorem fold_bytes_spec (s : U64) (v : Slice U8) : group.fold_bytes s v ⦃ (·.val = (nats v.val).foldl addWord s.val) ⦄ := by
  unfold group.fold_bytes group.fold_bytes_loop
  refine spec_mono (fold_loop _ (·.val) (fun a p => addWord a (v.val[p]!).val) (fun _ _ => True) _ _ s (by simp) trivial ?_ ?_) fun r h => ?_
  · rintro p it it' y - hp e -
    unfold nextOf at e
    simp only [group.fold_bytes_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (slice_read v p (by simpa using hp)) fun c hc => spec_bind (fold_spec _ _) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_, trivial⟩
    rw [hz, hc]; simp
  · rintro it it' y e
    unfold nextOf at e
    simp only [group.fold_bytes_loop.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
  · rw [h.1]; exact fold_list _ _
theorem fold_moves_spec (s : U64) (v : Slice U16) : group.fold_moves s v ⦃ (·.val = (nats v.val).foldl addWord s.val) ⦄ := by
  unfold group.fold_moves group.fold_moves_loop
  refine spec_mono (fold_loop _ (·.val) (fun a p => addWord a (v.val[p]!).val) (fun _ _ => True) _ _ s (by simp) trivial ?_ ?_) fun r h => ?_
  · rintro p it it' y - hp e -
    unfold nextOf at e
    simp only [group.fold_moves_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (slice_read v p (by simpa using hp)) fun c hc => spec_bind (fold_spec _ _) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_, trivial⟩
    rw [hz, hc]; simp
  · rintro it it' y e
    unfold nextOf at e
    simp only [group.fold_moves_loop.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
  · rw [h.1]; exact fold_list _ _
theorem fold_polys_spec (s : U64) (v : Slice (Array U32 256#usize)) (hv : v.length ≤ 2 ^ 10) :
    group.fold_polys s v ⦃ (·.val = (cells (·.val) v.val).foldl addWord s.val) ⦄ := by
  have big := @usize_big
  unfold group.fold_polys group.fold_polys_loop
  step as ⟨m, hm⟩
  have hm : m.val = 256 * v.val.length := by simpa using hm
  refine spec_mono (fold_loop _ (·.val) (fun a p => addWord a ((·.val) ((v.val[p / 256]!).val[p % 256]!))) (fun _ _ => True) _ _ s (by simp) trivial ?_ ?_) fun r h => ?_
  · rintro p it it' y - hp e -
    unfold nextOf at e
    simp only [group.fold_polys_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    refine spec_bind (slice_read v a (by omega)) fun u hu => spec_bind (array_index u b (by show _ < 256; omega)) fun c hc => ?_
    refine spec_bind (fold_spec _ _) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hz, ← ha, ← hb, ← hu, ← hc]; simp
  · rintro it it' y e
    unfold nextOf at e
    simp only [group.fold_polys_loop.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
  · rw [h.1, cells, List.foldl_map, hm, List.range_eq_range']; simp
theorem fold_signed_spec (s : U64) (v : Slice (Array I32 256#usize)) (hv : v.length ≤ 2 ^ 10) :
    group.fold_signed s v ⦃ (·.val = (cells (fun c : I32 => (c.val % 2 ^ 32).toNat) v.val).foldl addWord s.val) ⦄ := by
  have big := @usize_big
  unfold group.fold_signed group.fold_signed_loop
  step as ⟨m, hm⟩
  have hm : m.val = 256 * v.val.length := by simpa using hm
  refine spec_mono (fold_loop _ (·.val) (fun a p => addWord a ((fun c : I32 => (c.val % 2 ^ 32).toNat) ((v.val[p / 256]!).val[p % 256]!))) (fun _ _ => True) _ _ s (by simp) trivial ?_ ?_) fun r h => ?_
  · rintro p it it' y - hp e -
    unfold nextOf at e
    simp only [group.fold_signed_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    refine spec_bind (slice_read v a (by omega)) fun u hu => spec_bind (array_index u b (by show _ < 256; omega)) fun c hc => ?_
    refine spec_bind (fold_spec _ _) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hz, ← ha, ← hb, ← hu, ← hc]; simp only [core.convert.num.FromU64U32.from_val_eq, IScalar.hcast_val_eq]; rfl
  · rintro it it' y e
    unfold nextOf at e
    simp only [group.fold_signed_loop.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
  · rw [h.1, cells, List.foldl_map, hm, List.range_eq_range']; simp
theorem fold_matrix_spec (a : mldsa.ring.Matrix) (hk : a.k.val ≤ 8) (hl : a.l.val ≤ 7) (v : Slice (Array U32 256#usize)) (hv : v.length ≤ 2 ^ 10) :
    group.fold_matrix a v ⦃ (·.val = ([a.k.val, a.l.val] ++ (List.range a.k.val).flatMap (fun r => cells (·.val) ((a.rows.val[r]!).val.take a.l.val)) ++
      cells (·.val) v.val).foldl addWord 1) ⦄ := by
  unfold group.fold_matrix group.fold_matrix_loop
  simp only [lift, bind_tc_ok]
  refine spec_bind (fold_spec _ _) fun s1 h1 => spec_bind (fold_spec _ _) fun s2 h2 => ?_
  have c8 {x : Usize} (h : x.val ≤ 8) : (UScalar.cast .U64 x).val = x.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
  rw [h1, c8 hk, c8 (x := a.l) (by omega)] at h2
  refine spec_bind (fold_loop _ (·.val) (fun s r => (cells (·.val) ((a.rows.val[r]!).val.take a.l.val)).foldl addWord s) (fun _ _ => True)
    _ _ s2 (by simp) trivial ?_ ?_) fun s3 h3 => spec_mono (fold_polys_spec _ _ hv) fun r h => ?_
  · rintro p it it' y - hp e -
    unfold nextOf at e
    simp only [group.fold_matrix_loop.body, e, bind_tc_ok]
    refine spec_bind (array_index a.rows p (by show _ < 8; omega)) fun u hu => ?_
    step as ⟨t, et, lt⟩
    refine spec_bind (fold_polys_spec _ t (by omega)) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hz, et, hu]; simp [List.slice]
  · rintro it it' y e
    unfold nextOf at e
    simp only [group.fold_matrix_loop.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
  · have h4 : s3.val = (List.range a.k.val).foldl (fun s r => (cells (·.val) ((a.rows.val[r]!).val.take a.l.val)).foldl addWord s) s2.val := by
      have := h3.1; rw [List.range_eq_range']; exact this
    have one : (1#u64).val = 1 := by simp
    rw [List.foldl_append, List.foldl_append, List.foldl_flatMap, List.foldl_cons, List.foldl_cons, List.foldl_nil, ← one, ← h2, ← h4]
    exact h
theorem shown_spec (g : group.Group) (hk : g.a.k.val ≤ 8) (hl : g.a.l.val ≤ 7) (h1 : g.a1.length ≤ 2 ^ 10) (h0 : g.low.length ≤ 2 ^ 10) :
    g.shown ⦃ (·.val = (shownWords g).foldl addWord 1) ⦄ := by
  unfold group.Group.shown group.fold_names
  simp only [lift, bind_tc_ok]
  refine spec_bind (fold_matrix_spec _ hk hl _ (by simpa only [Slice.length, deref_val] using h1)) fun s0 e0 => spec_bind (fold_bytes_spec _ _) fun s1 e1 =>
    spec_bind (fold_bytes_spec _ _) fun s2 e2 => spec_bind (fold_bytes_spec _ _) fun s3 e3 =>
    spec_bind (fold_signed_spec _ _ (by simpa only [Slice.length, deref_val] using h0)) fun s4 e4 => spec_mono (fold_moves_spec _ _) fun s5 e5 => ?_
  rw [e5, e4, e3, e2, e1, e0, shownWords]
  simp only [List.foldl_append, deref_val, Array.val_to_slice]
theorem shown_reads : ShownReads := fun g h1 h0 => by
  unfold group.Group.sound
  split
  swap; · next c => exact (spec_ok _).2 ⟨nofun, fun h => absurd (show g.a.k ≤ 8#usize from h.1) c⟩
  next hk =>
  split
  swap; · next c => exact (spec_ok _).2 ⟨nofun, fun h => absurd (show g.a.l ≤ 7#usize from h.2.1) c⟩
  next hl =>
  refine spec_bind (shown_spec g hk hl h1 h0) fun s e => (spec_ok _).2 ?_
  rw [decide_eq_true_iff, UScalar.eq_equiv, e]
  exact ⟨fun h => ⟨hk, hl, h⟩, fun h => h.2.2⟩
/-- Under the seal that the sum gives, the test passes. -/
theorem sound_of {g : group.Group} (hk : g.a.k.val ≤ 8) (hl : g.a.l.val ≤ 7) (e : g.shown = ok g.seal) : g.sound = ok true := by
  unfold group.Group.sound
  rw [if_pos (show g.a.k ≤ 8#usize from hk), if_pos (show g.a.l ≤ 7#usize from hl), e, bind_tc_ok]; simp
theorem seal_exists (g : group.Group) (hk : g.a.k.val ≤ 8) (hl : g.a.l.val ≤ 7) (h1 : g.a1.length ≤ 2 ^ 10) (h0 : g.low.length ≤ 2 ^ 10) :
    ∃ s, group.Group.sound { g with «seal» := s } = ok true :=
  let ⟨s, e, _⟩ := spec_imp_exists (shown_spec g hk hl h1 h0); ⟨s, sound_of hk hl e⟩
end Refine.RimeEarned

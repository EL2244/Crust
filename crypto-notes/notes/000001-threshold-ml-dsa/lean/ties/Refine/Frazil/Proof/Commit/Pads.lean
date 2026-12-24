import Refine.Frazil.Proof.Commit.Terms
/-! # The pads of Commit, and the terms of a part -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.SeedEngine.Proof
open Refine.Mldsa (Gives)

namespace Commit
/-- A fold that may stop, cut at an item. -/
theorem foldlM_concat {σ α : Type} (f : σ → α → Option σ) (s : σ) (l : List α) (a : α) :
    (l ++ [a]).foldlM f s = (l.foldlM f s).bind (f · a) := by
  rw [List.foldlM_append]; cases l.foldlM f s <;> simp
theorem foldlM_prefix {σ α : Type} {f : σ → α → Option σ} {s r : σ} {l l' : List α} (h : l <+: l') (e : l'.foldlM f s = some r) :
    ∃ u, l.foldlM f s = some u := by
  obtain ⟨m, rfl⟩ := h
  rw [List.foldlM_append] at e
  cases h : l.foldlM f s with
  | none => simp [h] at e
  | some u => exact ⟨u, rfl⟩
theorem filter_prefix (P : ℕ → Bool) {k n : ℕ} (h : k ≤ n) : (List.range k).filter P <+: (List.range n).filter P := by
  rw [show n = k + (n - k) by omega, List.range_add]
  exact (List.prefix_append ..).filter P

theorem moved_facts {plus x l} (h : l.length = x.length) : (moved q plus x l).length = x.length ∧ ∀ y ∈ moved q plus x l, y < q := by
  refine ⟨by simp [moved, h], fun y hy => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  simp only [moved, List.getElem_zipWith]
  exact Nat.mod_lt _ q_pos
theorem cover_spec {t i l j} (st : mldsa.keccak.Stream) (plus : Bool) (pad x : Slice U32) (hs : Gives st t i) (lp : pad.val.length = x.val.length)
    (e : manyBelowQ t x.val.length i = some (l, j)) (hx : ∀ y ∈ nats x.val, y < q) : commit.cover st plus pad x ⦃ st' pad' x' =>
      Gives st' t j ∧ pad'.val.length = x.val.length ∧ nats x'.val = moved q plus (nats x.val) l ⦄ := by
  obtain ⟨ll, lt, -⟩ := manyBelowQ_facts e
  unfold commit.cover
  refine spec_bind (residues_spec st pad hs (lp ▸ e)) fun ⟨st', d⟩ ⟨hd, hs'⟩ => ?_
  have ld : d.val.length = x.val.length := by rw [← nats_length, hd, ll]
  have low := low_of hx
  have low' : Low d.val := low_of (hd ▸ lt)
  show (commit.cover_loop ⟨0#usize, x.len⟩ plus d x >>= fun x1 => ok (st', d, x1)) ⦃ _ ⦄
  unfold commit.cover_loop
  refine spec_bind (Gr.each_loop _ (fun i (y : U32) => y.val = (if plus then (x.val[i]!).val + (d.val[i]!).val
    else (x.val[i]!).val + (q - (d.val[i]!).val)) % q) _ _ (by simp) ?_ ?_) fun r ⟨lr, er, _⟩ => (spec_ok _).2 ⟨hs', ld, ?_⟩
  · intro i it it' y hi nx ly ey
    have hi : i.val < x.val.length := by simpa using hi
    cases plus
    all_goals
      simp only [commit.cover_loop.body, nx, bind_tc_ok, Bool.false_eq_true, if_false, if_true, bind_assoc]
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      obtain rfl : u = x.val[i.val]! := by rw [hu, ← ey, getElem!_pos]
      obtain rfl : v = d.val[i.val]! := by rw [hv, getElem!_pos]
    · refine spec_bind (Refine.Mldsa.sub_spec _ _ (low _) (low' _)) fun c ⟨c1, c2⟩ => ?_
      step as ⟨z, hz⟩
      refine ⟨c, val_of c1 (c2.trans ?_), by rw [hz]⟩
      rw [Nat.cast_add, Nat.cast_sub (low' i.val).le, show ((q : ℕ) : Fq) = 0 from ZMod.natCast_self _]; ring
    · refine spec_bind (add_val _ _ (low _) (low' _)) fun c hc => ?_
      step as ⟨z, hz⟩
      exact ⟨c, hc, by rw [hz]⟩
  · intro it it' y nx
    simp [commit.cover_loop.body, nx]
  · refine List.ext_getElem (by simp [moved, lr, ll]) fun i h1 h2 => ?_
    have hi : i < x.val.length := by simpa [lr] using h1
    have := er i (by simpa using hi)
    rw [getElem!_pos r.val i (by omega), getElem!_pos x.val i hi, getElem!_pos d.val i (by omega)] at this
    simp only [moved, List.getElem_zipWith, ← hd, nats, List.getElem_map]
    exact this

/-- Stream l of n gives t l from the place h l on. -/
def Pads (s : List mldsa.keccak.Stream) (n : ℕ) (t : ℕ → Tape) (h : Heads) : Prop :=
  s.length = n ∧ ∀ l (hl : l < s.length), Gives s[l] (t l) (h l)
theorem others_eq {U n j : ℕ} (hU : U < 2 ^ n) (hn : n ≤ 32) : (rising U).erase j = (List.range n).filter fun l => l != j && U.testBit l := by
  rw [(rising_nodup U).erase_eq_filter, rising, List.filter_filter, show 32 = n + (32 - n) by omega, List.range_add, List.filter_append,
    List.filter_eq_nil_iff (l := List.map _ _) |>.2, List.append_nil]
  intro a ha
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
  simp [Nat.testBit_lt_two_pow (hU.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_add_right n b)))]
theorem cover_all_spec {n t h y} (U : U32) (j : Usize) (pads : Slice mldsa.keccak.Stream) (pad x : Slice U32) (hs : Pads pads.val n t h)
    (hn : n ≤ 32) (hU : U.val < 2 ^ n) (lp : pad.val.length = x.val.length) (hx : ∀ y ∈ nats x.val, y < q)
    (e : covered t j.val U.val (nats x.val) h = some y) : commit.cover_all U j pads pad x ⦃ pads' pad' x' =>
      Pads pads'.val n t y.2 ∧ pad'.val.length = x.val.length ∧ nats x'.val = y.1 ∧ x'.val.length = x.val.length ∧ ∀ z ∈ y.1, z < q ⦄ := by
  rw [covered, others_eq hU hn, nats_length] at e
  set f := fun (s : List ℕ × Heads) (l : ℕ) => (manyBelowQ (t l) x.val.length (s.2 l)).map fun d =>
    (moved q (decide (j.val < l)) s.1 d.1, Function.update s.2 l d.2) with hf
  have len : pads.len.val = n := hs.1
  unfold commit.cover_all commit.cover_all_loop
  refine index_loop _ (fun k (s : Slice mldsa.keccak.Stream × Slice U32 × Slice U32) => ∃ u,
    ((List.range k).filter fun l => l != j.val && U.val.testBit l).foldlM f (nats x.val, h) = some u ∧ Pads s.1.val n t u.2 ∧
    s.2.1.val.length = x.val.length ∧ nats s.2.2.val = u.1 ∧ s.2.2.val.length = x.val.length ∧ ∀ z ∈ u.1, z < q) _ _ _ _ (by simp)
    ⟨_, rfl, hs, lp, rfl, rfl, hx⟩ ?_ ?_
  · rintro l it it' ⟨s, d, z⟩ hl nx ⟨u, hu, h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4
    rw [len] at hl
    simp only [commit.cover_all_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    rw [List.range_succ, List.filter_append, List.filter_singleton]
    split
    · rename_i ne
      have ne : (l.val != j.val) = true := by simpa [UScalar.eq_equiv] using ne
      step as ⟨b, hb⟩
      simp only [lift, bind_tc_ok, bit_test hb]
      split
      · rename_i bit
        obtain ⟨u', hu'⟩ := foldlM_prefix (filter_prefix _ (show l.val + 1 ≤ n by omega)) e
        rw [List.range_succ, List.filter_append, List.filter_singleton, ne, bit] at hu'
        rw [Bool.and_self, cond_true, foldlM_concat, hu, Option.bind_some] at hu'
        obtain ⟨⟨v, i⟩, hv, rfl⟩ := Option.map_eq_some_iff.1 hu'
        have ls := h1.1
        step as ⟨st, back, hst, hback⟩
        refine spec_bind (cover_spec st _ d z (hst ▸ h1.2 l.val (by omega)) (by omega) (h4 ▸ hv) (h3 ▸ h5)) fun ⟨st', d', z'⟩ ⟨g, ld, ez⟩ => ?_
        have m := moved_facts (plus := decide (j.val < l.val)) (x := u.1) (l := v) (by rw [(manyBelowQ_facts hv).1, ← h3, nats_length, h4])
        have ez : nats z'.val = moved q (decide (j.val < l.val)) u.1 v := by rw [ez, h3]; congr 1
        refine (spec_ok _).2 ⟨_, rfl, _, by rw [ne, bit, Bool.and_self, cond_true, foldlM_concat, hu, Option.bind_some]; simp only [hf, hv, Option.map_some]; rfl,
          ⟨by simp [hback, ls], fun k hk => ?_⟩, ld.trans h4, ez, by rw [← nats_length, ez, m.1, ← h3, nats_length, h4], m.2⟩
        simp only [hback, Slice.set_val_eq, List.getElem_set]
        split
        · rename_i c; subst c; simpa using g
        · rename_i c; rw [Function.update_of_ne (Ne.symm c)]; exact h1.2 k _
      · rename_i bit
        exact (spec_ok _).2 ⟨_, rfl, u, by simpa [bit] using hu, h1, h2, h3, h4, h5⟩
    · rename_i eq
      have eq : (l.val != j.val) = false := by simpa [UScalar.eq_equiv] using eq
      exact (spec_ok _).2 ⟨_, rfl, u, by simpa [eq] using hu, h1, h2, h3, h4, h5⟩
  · rintro it it' ⟨s, d, z⟩ nx ⟨u, hu, h⟩
    rw [len, e] at hu
    obtain rfl := Option.some.inj hu
    simp only [commit.cover_all_loop.body, nx, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩

/-- The step of partTerms on piece k. -/
def onPiece (sh : Share) (t : ℕ → Tape) (x : items.Nonce) (a attempt : ℕ) (v : List ℕ) (N : ℕ → ℤ) (s : List ℕ × Heads) (k : ℕ) :
    Option (List ℕ × Heads) :=
  (covered t sh.me.val (panel sh.group.profile a attempt k) (pieceTerms sh x a attempt v N k s.1.length) s.2).map fun r => (s.1 ++ r.1, r.2)
theorem padded_spec {N t h u} (sh : Share) (x : items.Nonce) (attempt a k : Usize) (wire : Slice U32) (drawn : Slice I64)
    (pads : Slice mldsa.keccak.Stream) (pad : Slice U32) (out : alloc.vec.Vec U32) (hI : Inputs sh x a.val wire.val drawn.val N)
    (hx : attempt.val < 2 ^ 32) (hk : k.val < sh.group.profile.n.val) (hs : Pads pads.val sh.group.profile.n.val t h) (lp : pad.val.length = 1536)
    (low : ∀ z ∈ nats out.val, z < q) (lo : out.val.length = (placesTo sh.group.profile a.val attempt.val sh.me.val k.val).length)
    (ld : drawn.val.length = (sentPlaces sh.group.profile a.val attempt.val sh.me.val).length)
    (e : (if (panel sh.group.profile a.val attempt.val k.val).testBit sh.me.val then
      onPiece sh t x a.val attempt.val (nats wire.val) N (nats out.val, h) k.val else some (nats out.val, h)) = some u) :
    commit.padded sh (x, attempt, a, k) (wire, drawn) pads pad out ⦃ pads' pad' out' => Pads pads'.val sh.group.profile.n.val t u.2 ∧
      pad'.val.length = 1536 ∧ nats out'.val = u.1 ∧ (∀ z ∈ u.1, z < q) ∧
      out'.val.length = (placesTo sh.group.profile a.val attempt.val sh.me.val (k.val + 1)).length ⦄ := by
  have hp := hI.row
  have big := View.most hI.words
  have sz := hp.sizes
  have me := hI.me
  have m := placesTo_mono (p := sh.group.profile) (a := a.val) (x := attempt.val) (j := sh.me.val) (show k.val + 1 ≤ sh.group.profile.n.val by omega)
  have t' := cut_top hp (places a.val) (show k.val + 1 ≤ sh.group.profile.n.val by omega)
  have := Commit.places_le a.val
  unfold commit.padded
  step with panel_all hI.words a attempt k hp hI.part (by omega) (by omega) as ⟨U, hU⟩
  step as ⟨b, hb⟩
  simp only [lift, bind_tc_ok, bit_test hb, hU]
  rw [placesTo_succ] at m ⊢
  split
  · rename_i bit
    rw [if_pos bit] at e m
    rw [List.length_append, ← sent_eq, ← ld, ← lo] at m
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
    refine spec_bind (piece_spec sh x attempt a k wire drawn out hI hx hk m) fun o ho => ?_
    have l1 : o.val.length = out.val.length + (placesOf sh.group.profile a.val k.val).length := by
      simpa [pieceTerms_length] using congrArg List.length ho
    have l2 := placesOf_length (p := sh.group.profile) (a := a.val) (k := k.val)
    step as ⟨len, hlen⟩
    have hlen : len.val = (placesOf sh.group.profile a.val k.val).length := by scalar_tac
    have room : len.val ≤ pad.val.length := by omega
    step as ⟨d, back, d1, d2, d3⟩
    have room' : out.len.val ≤ o.val.length := by rw [vec_len_val]; omega
    step as ⟨z, back', z1, z2, z3⟩
    have ez : nats z.val = pieceTerms sh x a.val attempt.val (nats wire.val) N k.val (nats out.val).length := by
      rw [z1, nats, List.map_drop, ← nats, ho, vec_len_val, nats_length, ← nats_length out.val, List.drop_left]
    have lz : z.val.length = len.val := by rw [← nats_length, ez, pieceTerms_length, hlen]
    refine spec_bind (cover_all_spec (y := y) U sh.me pads d z hs (by omega) (hU ▸ panel_under hp ..) (by rw [lz]; exact d2) (ez ▸ pieceTerms_lt)
      (by rw [hU, ez]; exact hy)) fun ⟨pads', d', z'⟩ ⟨g1, g2, g3, g4, g5⟩ => ?_
    have eo : nats (back' z').val = nats out.val ++ y.1 := by
      have : (back' z').val = o.val.take out.val.length ++ z'.val := by
        rw [z3, vec_len_val, List.setSlice!, List.take_of_length_le (l := z'.val) (by omega), List.drop_of_length_le (by omega), List.append_nil]
      rw [this, nats_append, g3, nats, List.map_take, ← nats, ho, ← nats_length out.val, List.take_left]
    refine (spec_ok _).2 ⟨g1, by simp [d3, lp], eo, fun c hc => (List.mem_append.1 hc).elim (low c) (g5 c), ?_⟩
    rw [← nats_length, eo, List.length_append, List.length_append, nats_length, lo, ← g3, nats_length, g4, lz, hlen]
  · rename_i bit
    rw [if_neg bit] at e
    obtain rfl := Option.some.inj e
    exact (spec_ok _).2 ⟨hs, lp, rfl, low, by rw [List.append_nil, lo]⟩

variable [X : Ext]
theorem terms_spec {aes t h u} (hX : Real X aes) (sh : Share) (x : items.Nonce) (attempt a : Usize) (wire : Slice U32) (seed : Digest)
    (pads : Slice mldsa.keccak.Stream) (hI : Inputs sh x a.val wire.val [] (noiseOf sh (bytes seed.val) a.val))
    (hx : attempt.val < 2 ^ 32) (hs : Pads pads.val sh.group.profile.n.val t h)
    (e : partTerms sh t x attempt.val (bytes seed.val) a.val (nats wire.val) h = some u) :
    commit.terms sh (x, attempt, a) wire seed pads ⦃ out pads' => nats out.val.val = u.1 ∧ Pads pads'.val sh.group.profile.n.val t u.2 ∧
      (∀ z ∈ u.1, z < q) ∧ u.1.length = (sentPlaces sh.group.profile a.val attempt.val sh.me.val).length ⦄ := by
  have hp := hI.row
  have sz := hp.sizes
  have me := hI.me
  unfold commit.terms
  refine spec_bind (Commit.places_spec _ a attempt sh.me hI.words hp hI.part hx (by omega)) fun c hc => ?_
  rw [guarded_eq, bind_tc_ok]
  refine spec_bind (drawn_spec hX sh a c seed hp hI.part) fun v hv => ?_
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  step with Proof.places_spec 1#usize (by simp) as ⟨n1, h1⟩
  step as ⟨pad, hpad⟩
  simp only [moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok,
    alloc.vec.Vec.deref_mut, uncurry_apply_pair, commit.pieces, commit.pieces_loop]
  set N := noiseOf sh (bytes seed.val) a.val
  have lv : (alloc.vec.Vec.deref (T := I64) v).val.length = c.val := by rw [deref_val, ← ints_length, hv]; simp
  have hI' : Inputs sh x a.val wire.val (alloc.vec.Vec.deref (T := I64) v).val N := { hI with
    noise := ⟨fun i hi => by
      have := congrArg (·[i]?) hv
      rw [deref_val] at hi lv ⊢
      simp only [ints, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_range (lv ▸ hi), Option.map_some, Option.some.injEq] at this
      rw [getElem!_pos _ i hi, this], hI.noise.2⟩ }
  have len : pads.len.val = sh.group.profile.n.val := hs.1
  have e : (piecesTo sh.group.profile a.val attempt.val sh.me.val sh.group.profile.n.val).foldlM
    (onPiece sh t x a.val attempt.val (nats wire.val) N) ([], h) = some u := e
  let I (k : ℕ) (s : Slice mldsa.keccak.Stream × Slice U32 × alloc.vec.Vec U32) : Prop := ∃ y,
    (piecesTo sh.group.profile a.val attempt.val sh.me.val k).foldlM (onPiece sh t x a.val attempt.val (nats wire.val) N) ([], h) = some y ∧
    Pads s.1.val sh.group.profile.n.val t y.2 ∧ s.2.1.val.length = 1536 ∧ nats s.2.2.val = y.1 ∧ (∀ z ∈ y.1, z < q) ∧
    s.2.2.val.length = (placesTo sh.group.profile a.val attempt.val sh.me.val k).length
  refine spec_bind (index_loop _ I (I sh.group.profile.n.val) _ _ _ (by simp)
    ⟨_, rfl, hs, by show pad.val.length = _; rw [hpad, List.length_replicate]; exact h1, rfl, by simp, rfl⟩ ?_ ?_) ?_
  · rintro k it it' ⟨s, d, o⟩ hk nx ⟨y, hy, h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h5
    rw [len] at hk
    obtain ⟨y', hy'⟩ := foldlM_prefix (filter_prefix _ (show k.val + 1 ≤ sh.group.profile.n.val by omega)) e
    have hy' : (piecesTo sh.group.profile a.val attempt.val sh.me.val (k.val + 1)).foldlM _ _ = some y' := hy'
    simp only [commit.pieces_loop.body, nx, bind_tc_ok]
    refine spec_bind (padded_spec (u := y') sh x attempt a k wire _ s d o hI' hx hk h1 h2 (h3 ▸ h4) h5 (lv.trans hc) ?_)
      fun ⟨s', d', o'⟩ g => (spec_ok _).2 ⟨_, rfl, y', hy', g⟩
    rw [piecesTo_succ] at hy'
    rw [h3]
    split
    · rwa [if_pos ‹_›, foldlM_concat, hy] at hy'
    · rwa [if_neg ‹_›, List.append_nil, hy] at hy'
  · rintro it it' ⟨s, d, o⟩ nx hI
    simp only [commit.pieces_loop.body, nx, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, len ▸ hI⟩
  · rintro ⟨s, d, o⟩ ⟨y, hy, h1, -, h3, h4, h5⟩
    rw [e] at hy
    obtain rfl := Option.some.inj hy
    exact (spec_ok _).2 ⟨h3, h1, h4, by rw [← h3, nats_length]; exact h5⟩
end Commit

end Refine.Frazil.Proof

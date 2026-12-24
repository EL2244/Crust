import Refine.FrazilLarge.Proof.Commit.Terms
import Refine.Frazil.Proof.Commit.Pads
/-! # The pads of Commit, and the terms of a part -/
noncomputable section
namespace Refine.FrazilLarge.Commit
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group Share)
open frazil_large.items (Order Nonces)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.SeedEngine.Proof Refine.LargeEngine.Proof
open Refine.Frazil (Heads)
open Refine.Frazil.Proof.Commit (Pads foldlM_concat foldlM_prefix filter_prefix moved_facts cover_spec)
open Refine.Mldsa (Gives)

variable [W : Fact Words64]
theorem cover_all_spec {t h y} (p : Profile) (j a s : Usize) (pads : Slice mldsa.keccak.Stream) (pad x : Slice U32) (hp : Seated p) (ha : a.val < 2)
    (hs : Pads pads.val p.terms.n.val t h) (lp : pad.val.length = x.val.length) (hx : ∀ y ∈ nats x.val, y < q)
    (e : covered p.terms.n.val t j.val (panel p a.val s.val) (nats x.val) h = some y) : commit.cover_all (p, j) (a, s) pads pad x ⦃ pads' pad' x' =>
      Pads pads'.val p.terms.n.val t y.2 ∧ pad'.val.length = x.val.length ∧ nats x'.val = y.1 ∧ x'.val.length = x.val.length ∧ ∀ z ∈ y.1, z < q ⦄ := by
  rw [covered, nats_length] at e
  set f := fun (s : List ℕ × Heads) (l : ℕ) => (manyBelowQ (t l) x.val.length (s.2 l)).map fun d =>
    (moved q (decide (j.val < l)) s.1 d.1, Function.update s.2 l d.2) with hf
  unfold commit.cover_all commit.cover_all_loop
  refine index_loop _ (fun k (z : Slice mldsa.keccak.Stream × Slice U32 × Slice U32) => ∃ u,
    ((List.range k).filter fun l => l ≠ j.val ∧ l ∈ panel p a.val s.val).foldlM f (nats x.val, h) = some u ∧ Pads z.1.val p.terms.n.val t u.2 ∧
    z.2.1.val.length = x.val.length ∧ nats z.2.2.val = u.1 ∧ z.2.2.val.length = x.val.length ∧ ∀ z ∈ u.1, z < q) _ _ _ _ (by simp)
    ⟨_, rfl, hs, lp, rfl, rfl, hx⟩ ?_ ?_
  · rintro l it it' ⟨o, d, z⟩ hl nx ⟨u, hu, h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4
    simp only [commit.cover_all_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    rw [List.range_succ, List.filter_append, List.filter_singleton]
    split
    · rename_i ne
      have ne : l.val ≠ j.val := by simpa [UScalar.eq_equiv] using ne
      refine spec_bind (sends_spec p a s l hp ha hl) fun b hb => ?_
      simp only [hb, decide_eq_true_eq]
      split
      · rename_i bit
        obtain ⟨u', hu'⟩ := foldlM_prefix (filter_prefix _ (show l.val + 1 ≤ p.terms.n.val by omega)) e
        rw [List.range_succ, List.filter_append, List.filter_singleton, decide_eq_true (And.intro ne bit)] at hu'
        rw [cond_true, foldlM_concat, hu, Option.bind_some] at hu'
        obtain ⟨⟨v, i⟩, hv, rfl⟩ := Option.map_eq_some_iff.1 hu'
        have ls := h1.1
        step as ⟨st, back, hst, hback⟩
        refine spec_bind (cover_spec st _ d z (hst ▸ h1.2 l.val (by omega)) (by omega) (h4 ▸ hv) (h3 ▸ h5)) fun ⟨st', d', z'⟩ ⟨g, ld, ez⟩ => ?_
        have m := moved_facts (plus := decide (j.val < l.val)) (x := u.1) (l := v) (by rw [(manyBelowQ_facts hv).1, ← h3, nats_length, h4])
        have ez : nats z'.val = moved q (decide (j.val < l.val)) u.1 v := by rw [ez, h3]; congr 1
        refine (spec_ok _).2 ⟨_, rfl, _, by
          rw [decide_eq_true (And.intro ne bit), cond_true, foldlM_concat, hu, Option.bind_some]; simp only [hf, hv, Option.map_some]; rfl,
          ⟨by simp [hback, ls], fun k hk => ?_⟩, ld.trans h4, ez, by rw [← nats_length, ez, m.1, ← h3, nats_length, h4], m.2⟩
        simp only [hback, Slice.set_val_eq, List.getElem_set]
        split
        · rename_i c; subst c; simpa using g
        · rename_i c; rw [Function.update_of_ne (Ne.symm c)]; exact h1.2 k _
      · rename_i bit
        exact (spec_ok _).2 ⟨_, rfl, u, by simpa [bit] using hu, h1, h2, h3, h4, h5⟩
    · rename_i eq
      have eq : l.val = j.val := by simpa [UScalar.eq_equiv] using eq
      exact (spec_ok _).2 ⟨_, rfl, u, by rw [decide_eq_false fun c => c.1 eq, cond_false, List.append_nil]; exact hu, h1, h2, h3, h4, h5⟩
  · rintro it it' ⟨o, d, z⟩ nx ⟨u, hu, h⟩
    rw [e] at hu
    obtain rfl := Option.some.inj hu
    simp only [commit.cover_all_loop.body, nx, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩

omit W in
/-- The step of partTerms on piece k. -/
def onPiece (g : Group) (p : Profile) (j : ℕ) (t : ℕ → Tape) (x : Nonces) (attempt a : ℕ) (N : ℕ → ℤ) (s : List ℕ × Heads) (k : ℕ) :
    Option (List ℕ × Heads) :=
  (covered p.terms.n.val t j (panel p a (attempt + k)) (pieceTerms g p j x attempt a N k s.1.length) s.2).map fun r => (s.1 ++ r.1, r.2)
theorem padded_spec {g N t h u} (p : Profile) (j : Usize) (x : Nonces) (attempt a k : Usize) (w : commit.Weights) (wire : Slice U32) (drawn : Slice I64)
    (pads : Slice mldsa.keccak.Stream) (pad : Slice U32) (out : alloc.vec.Vec U32) (hI : Inputs g p j.val x attempt.val a.val w wire.val)
    (hN : Drawn drawn.val N) (hk : k.val < p.terms.n.val) (hs : Pads pads.val p.terms.n.val t h) (lp : pad.val.length = 1536)
    (low : ∀ z ∈ nats out.val, z < q) (lo : out.val.length = (placesTo p a.val attempt.val j.val k.val).length)
    (ld : drawn.val.length = (sentPlaces p a.val attempt.val j.val).length)
    (e : (if j.val ∈ panel p a.val (attempt.val + k.val) then onPiece g p j.val t x attempt.val a.val N (nats out.val, h) k.val
      else some (nats out.val, h)) = some u) :
    commit.padded (p, j) (x, attempt, a, k) (w, wire, drawn) pads pad out ⦃ pads' pad' out' => Pads pads'.val p.terms.n.val t u.2 ∧
      pad'.val.length = 1536 ∧ nats out'.val = u.1 ∧ (∀ z ∈ u.1, z < q) ∧
      out'.val.length = (placesTo p a.val attempt.val j.val (k.val + 1)).length ⦄ := by
  have hp := hI.row
  have big := Calls.wide
  have := (sizes hp).n
  have := hI.small
  have m := placesTo_mono (p := p) (a := a.val) (x := attempt.val) (j := j.val) (show k.val + 1 ≤ p.terms.n.val by omega)
  have t' := cut_top a.val (show k.val + 1 ≤ p.terms.n.val by omega)
  have := places_le a.val
  unfold commit.padded
  step as ⟨i, hi⟩
  step as ⟨s, es⟩
  rw [hi] at es
  have eP : panel p a.val s.val = panel p a.val (attempt.val + k.val) := by rw [es, panel_mod]
  refine spec_bind (sends_spec p a s j hp hI.part hI.me) fun b hb => ?_
  simp only [hb, decide_eq_true_eq, eP]
  rw [placesTo_succ] at m ⊢
  split
  · rename_i bit
    rw [if_pos bit] at e m
    rw [List.length_append, ← sent_eq, ← ld, ← lo] at m
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
    refine spec_bind (piece_spec p x attempt a k s w wire drawn out hI hN hk es bit m) fun o ho => ?_
    have l1 : o.val.length = out.val.length + (placesOf p a.val k.val).length := by
      simpa [pieceTerms_length] using congrArg List.length ho
    have l2 := placesOf_length (p := p) (a := a.val) (k := k.val)
    step as ⟨len, hlen⟩
    have hlen : len.val = (placesOf p a.val k.val).length := by scalar_tac
    have room : len.val ≤ pad.val.length := by omega
    step as ⟨d, back, d1, d2, d3⟩
    have room' : out.len.val ≤ o.val.length := by rw [vec_len_val]; omega
    step as ⟨z, back', z1, z2, z3⟩
    have ez : nats z.val = pieceTerms g p j.val x attempt.val a.val N k.val (nats out.val).length := by
      rw [z1, nats, List.map_drop, ← nats, ho, vec_len_val, nats_length, ← nats_length out.val, List.drop_left]
    have lz : z.val.length = len.val := by rw [← nats_length, ez, pieceTerms_length, hlen]
    refine spec_bind (cover_all_spec (y := y) p j a s pads d z hp hI.part hs (by rw [lz]; exact d2) (ez ▸ pieceTerms_lt)
      (by rw [eP, ez]; exact hy)) fun ⟨pads', d', z'⟩ ⟨g1, g2, g3, g4, g5⟩ => ?_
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

theorem pieces_spec {g N t h u} (p : Profile) (j : Usize) (x : Nonces) (attempt a : Usize) (w : commit.Weights) (wire : Slice U32) (drawn : Slice I64)
    (pads : Slice mldsa.keccak.Stream) (pad : Slice U32) (out : alloc.vec.Vec U32) (hI : Inputs g p j.val x attempt.val a.val w wire.val)
    (hN : Drawn drawn.val N) (hs : Pads pads.val p.terms.n.val t h) (lp : pad.val.length = 1536) (lo : out.val = [])
    (ld : drawn.val.length = (sentPlaces p a.val attempt.val j.val).length)
    (e : (sentPieces p a.val attempt.val j.val).foldlM (onPiece g p j.val t x attempt.val a.val N) ([], h) = some u) :
    commit.pieces (p, j) (x, attempt, a) (w, wire, drawn) pads pad out ⦃ pads' _ out' => nats out'.val = u.1 ∧ Pads pads'.val p.terms.n.val t u.2 ∧
      (∀ z ∈ u.1, z < q) ∧ u.1.length = (sentPlaces p a.val attempt.val j.val).length ⦄ := by
  let I (k : ℕ) (s : Slice mldsa.keccak.Stream × Slice U32 × alloc.vec.Vec U32) : Prop := ∃ y,
    (piecesTo p a.val attempt.val j.val k).foldlM (onPiece g p j.val t x attempt.val a.val N) ([], h) = some y ∧
    Pads s.1.val p.terms.n.val t y.2 ∧ s.2.1.val.length = 1536 ∧ nats s.2.2.val = y.1 ∧ (∀ z ∈ y.1, z < q) ∧
    s.2.2.val.length = (placesTo p a.val attempt.val j.val k).length
  unfold commit.pieces commit.pieces_loop
  refine index_loop _ I _ _ _ _ (by simp) ⟨_, rfl, hs, lp, by rw [lo]; rfl, by simp, by rw [lo]; rfl⟩ ?_ ?_
  · rintro k it it' ⟨s, d, o⟩ hk nx ⟨y, hy, h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h5
    obtain ⟨y', hy'⟩ := foldlM_prefix (filter_prefix _ (show k.val + 1 ≤ p.terms.n.val by omega)) e
    have hy' : (piecesTo p a.val attempt.val j.val (k.val + 1)).foldlM _ _ = some y' := hy'
    simp only [commit.pieces_loop.body, nx, bind_tc_ok]
    refine spec_bind (padded_spec (u := y') p j x attempt a k w wire drawn s d o hI hN hk h1 h2 (h3 ▸ h4) h5 ld ?_)
      fun ⟨s', d', o'⟩ g => (spec_ok _).2 ⟨_, rfl, y', hy', g⟩
    rw [piecesTo_succ] at hy'
    rw [h3]
    split
    · rwa [if_pos ‹_›, foldlM_concat, hy] at hy'
    · rwa [if_neg ‹_›, List.append_nil, hy] at hy'
  · rintro it it' ⟨s, d, o⟩ nx ⟨y, hy, h1, -, h3, h4, h5⟩
    obtain rfl := Option.some.inj (hy.symm.trans e)
    simp only [commit.pieces_loop.body, nx, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h3, h1, h4, by rw [← h3, nats_length]; exact h5⟩

omit W
variable [X : frazil.Ext]
theorem terms_spec {g t h u} (hX : Real X) (p : Profile) (j : Usize) (x : Nonces) (attempt a : Usize) (w : commit.Weights) (wire : Slice U32)
    (seed : Digest) (pads : Slice mldsa.keccak.Stream) (hI : Inputs g p j.val x attempt.val a.val w wire.val) (hs : Pads pads.val p.terms.n.val t h)
    (e : partTerms g p j.val t x attempt.val (bytes seed.val) a.val h = some u) :
    commit.terms (p, j) (x, attempt, a) (w, wire) seed pads ⦃ out pads' => nats out.val.val = u.1 ∧ Pads pads'.val p.terms.n.val t u.2 ∧
      (∀ z ∈ u.1, z < q) ∧ u.1.length = (sentPlaces p a.val attempt.val j.val).length ⦄ := by
  have : Fact Words64 := ⟨hX.words⟩
  have hp := hI.row
  have ha := hI.part
  have := hI.small
  have := (sizes hp).n
  have pn := (sizes hp).panels _ ha
  have small := chain_small (a := a.val) (h := panelSize p a.val - p.terms.f.val) (by omega) (by omega)
  have label : moulin_core.hash.labelled (Rust.toStr "core/seed") = text "moulin-core/seed" := by
    have : bytes (Rust.toStr "core/seed").val = text "core/seed" := toStr_text ⟨by decide +kernel, by decide +kernel⟩
    rw [moulin_core.hash.labelled, moulin_core.hash.spelled, this]
    decide +kernel
  have enc (l : List Bytes) : moulin_core.encoded l = l.flatMap Fips204.Keccak.encodeString := by
    rw [show Fips204.Keccak.encodeString = fun s => moulin_core.encoded [s] from funext Refine.MoulinCore.Keccak.encodeString_eq]
    simp only [moulin_core.encoded_form, List.flatMap_singleton]
  unfold commit.terms
  simp only [lift, bind_tc_ok, moulin_core.hash.seeded, label, enc, uncurry_apply_pair]
  have e0 := usize_cast_u64 a
  step as ⟨f, hf⟩
  refine spec_bind (places_spec p a attempt j hp ha (by omega) hI.me) fun c hc => ?_
  step as ⟨f1, hf1⟩
  step as ⟨f2, hf2⟩
  step as ⟨f3, hf3⟩
  step as ⟨n, hn⟩
  have en : n.val = panelSize p a.val := by rw [panelSize, nats_getD!, hn, getElem!_pos]
  step as ⟨m, hm⟩
  rw [en] at hm
  refine spec_bind (noise_spec a m ha (by omega) (by omega)) fun law hl => ?_
  rw [hm] at hl
  have ew : Refine.Moulin.Draw.weightsOf law = _root_.Moulin.Sampler.weights (noiseChain a.val (panelSize p a.val - p.terms.f.val)).1
    (noiseChain a.val (panelSize p a.val - p.terms.f.val)).2 := by rw [← hl]; rfl
  have d : law.draws.val = (noiseChain a.val (panelSize p a.val - p.terms.f.val)).1 := by rw [← hl]
  refine spec_bind (Refine.Moulin.Draw.sample_spec _ law c (t := fun l => oracle "moulin-core/seed"
    ([bytes seed.val, [], le 8 (4 * a.val + l)].flatMap Fips204.Keccak.encodeString)) (fun j hj => ?_) (by omega) (by rw [ew]; omega)) fun v hv => ?_
  · have hj : j < 4 := by simpa using hj
    rw [e0] at hf
    interval_cases j <;> simp [Array.make, moulin_core.hash.opened, oracle, hf, hf1, hf2, hf3, Std.Array.empty] <;>
      exact congrArg (fun Y : moulin_core.Ext => Y.g _ _) hX.hashes
  replace hv : ints (show alloc.vec.Vec I64 from v).val = (List.range c.val).map (noiseAt p (bytes seed.val) a.val) := by rw [hv, ew]; rfl
  simp only [zeroize.Zeroizing.new, bind_tc_ok, show Array.index_usize profile.PLACES 1#usize = ok 1536#usize by unfold profile.PLACES; rfl]
  step as ⟨pad, hpad⟩
  simp only [moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok,
    alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  have lv : (alloc.vec.Vec.deref (T := I64) v).val.length = c.val := by rw [deref_val, ← ints_length, hv]; simp
  have hN : Drawn (alloc.vec.Vec.deref (T := I64) v).val (noiseAt p (bytes seed.val) a.val) := ⟨fun i hi => by
    have := congrArg (·[i]?) hv
    rw [deref_val] at hi lv ⊢
    simp only [ints, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_range (lv ▸ hi), Option.map_some, Option.some.injEq] at this
    rw [getElem!_pos _ i hi, this], fun i => (Refine.Moulin.Draw.gaOf_le ..).trans_lt (by exact_mod_cast small.2)⟩
  exact spec_bind (pieces_spec (u := u) p j x attempt a w wire _ pads _ _ hI hN hs
    (by show pad.val.length = _; rw [hpad, List.length_replicate]) rfl (lv.trans hc) e) fun ⟨_, _, _⟩ r => (spec_ok _).2 r

end Refine.FrazilLarge.Commit

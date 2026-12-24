import Refine.Seed.Proof.Session.Named
import Refine.Seed.Proof.Session.Posts
import Refine.Seed.Proof.Session.Reads
import Refine.Seed.Proof.Parse

/-! # The proof of a table's root, the end of a session, and what a member says of itself -/

namespace Refine.Seed.Session.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Session (Member Point Pairs dom members dealers missing nodes runOf)
attribute [local irreducible] rising

namespace Ends

theorem sig_val : wire.SIGNATURE.val = 3309 := by unfold wire.SIGNATURE; rfl

theorem chain_iff (f : ℕ → ℕ) (t : ℕ) :
    (0 :: (List.range t).map f).IsChain (· < ·) ↔ ∀ k < t, (if k = 0 then 0 else f (k - 1)) < f k := by
  rw [List.isChain_iff_getElem]
  simp only [List.length_cons, List.length_map, List.length_range, Nat.add_lt_add_iff_right, List.getElem_cons_succ,
    List.getElem_map, List.getElem_range]
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  rcases k with _ | k <;> simp

theorem ten : (1#isize + 9#isize : Result Isize) ⦃ i => (IScalar.hcast .U8 i).val = 10 ⦄ := by
  step as ⟨i, hi⟩
  have : i = 10#isize := by scalar_tac
  subst this
  simp [IScalar.hcast_val_eq]

variable [varve.Ext] {H : Calls} {st : setup.Setup}

theorem proved_spec (hH : CallsAre H) (hs : SetupOk st) (hk : Log.KeysOk st.keys) (step : U8)
    (root : Std.Array U8 48#usize) (b : Slice U8) :
    session.proved st step root b ⦃ y => y = true ↔ Proves H st step.val (dig root) (nats b.val) ⦄ := by
  have big := usize_big
  have ht : st.t.val ≤ 128 := by obtain ⟨-, a, -, c, -⟩ := hs; omega
  have sv := sig_val
  unfold session.proved
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  split
  · rename_i c
    refine ret ⟨by simp, fun h => ?_⟩
    have := h.1
    rw [Rust.nats_length] at this
    exact absurd (by scalar_tac) (bne_iff_ne.1 c)
  rename_i c
  have hl : b.val.length = st.t.val * 3310 := by
    have : b.val.length = i2.val := by simpa using c
    scalar_tac
  unfold Proves session.proved_loop
  rw [chain_iff, Rust.nats_length]
  set f : ℕ → ℕ := fun k => (nats b.val).getD (3310 * k) 0 with hf
  set S : ℕ → Prop := fun k => Log.signedBy H.toCalls st.keys (f k) Log.context
    (Log.bytesOf (Log.idOf H.toCalls (dig st.sid) (f k) step.val (Log.bytesOf (dig root)) []))
    (((nats b.val).drop (3310 * k + 1)).take 3309) with hS
  refine span_loop stepsSize _ (fun k (l : U16) => l.val = (if k = 0 then 0 else f (k - 1)) ∧
    ∀ i < k, (if i = 0 then 0 else f (i - 1)) < f i ∧ S i) _ _ _ _ (by simp) ?_ ?_
  · rintro k it it' l - hk' e ⟨hl1, hl2⟩
    unfold session.proved_loop.body
    simp only [e, bind_tc_ok]
    have hb : 3310 * k.val + 3310 ≤ b.val.length := by rw [hl]; nlinarith
    step as ⟨j1, hj1⟩
    step as ⟨a, ha⟩
    have ea : a.val = 3310 * k.val := by rw [ha, hj1, sv]; ring
    step as ⟨x, hx⟩
    have ex : x.val = f k.val := by
      rw [hx]; simp only [hf, ← ea]; exact (Log.Proof.nats_getD _ _ (by omega)).symm
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    have ej : (UScalar.cast .U16 x).val = f k.val := by rw [← ex]; simp
    split
    · rename_i c
      refine ret (.inr ⟨_, rfl, by simp, fun h => ?_⟩)
      have := h.2.1 k.val hk'
      scalar_tac
    rename_i c
    step as ⟨a1, ha1⟩
    step as ⟨a2, ha2⟩
    step as ⟨a3, ha3⟩
    step as ⟨s, hs1, hs2⟩
    (try dsimp only); refine spec_bind (Log.Proof.log_signed_spec H.toCalls (CallsAre.log_is hH) st.keys hk st.sid step _ _ s (by simp; omega)) ?_; rintro y hy
    have ey : y = true ↔ S k.val := by
      rw [hy, ej, to_slice_val, ← bytesOf_dig, hs1, nats_slice, hS, ha1, ha3, ha2, ea, sv]
      simp only [show 3310 * k.val + 1 + 3309 - (3310 * k.val + 1) = 3309 by omega]
    split
    · rename_i d
      refine ret (.inl ⟨_, rfl, by simpa using ej, fun i hi => ?_⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c' | rfl
      · exact hl2 i c'
      · exact ⟨by scalar_tac, ey.1 d⟩
    · rename_i d
      exact ret (.inr ⟨_, rfl, by simp, fun h => absurd (ey.2 (h.2.2 k.val hk')) d⟩)
  · rintro it it' l e ⟨-, h⟩
    unfold session.proved_loop.body
    simp only [e, bind_tc_ok]
    have m : max (0#usize).val st.t.val = st.t.val := by simp
    rw [m] at h
    exact ret ⟨_, rfl, fun _ => ⟨hl, fun k hk => (h k hk).1, fun k hk => (h k hk).2⟩, fun _ => rfl⟩

theorem certified_spec (hH : CallsAre H) (hs : SetupOk st) (hk : Log.KeysOk st.keys)
    (root : Std.Array U8 48#usize) (b : Slice U8) :
    session.certified st root b ⦃ y => y = true ↔ Proves H st 10 (dig root) (nats b.val) ⦄ := by
  unfold session.certified
  (try dsimp only); refine spec_bind ten ?_; rintro i hi
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  exact spec_mono (proved_spec hH hs hk _ root b) fun y h => by rwa [hi] at h

omit [varve.Ext] in
theorem erased_spec {π : Process} {m : Member (model st) (types st)} {r : session.Member} (h1 : 1 ≤ π.me)
    (hp : (phaseKeys H st π).isSome) (hh : Holds H st π m r) :
    session.Member.erased r ⦃ y => y = true ↔ 9 ≤ number m.last ⦄ := by
  obtain ⟨-, -, -, h4, h5, -, -, h8, -, -, h11, h12, h13, -⟩ := hh
  have s1 : r.seed.owner.val = if number m.last ≤ 7 then π.me else 0 := by
    have := congrArg (·.2.1) h4; split_ifs at this ⊢ <;> exact this
  have s2 : r.bound.owner.val = if 2 ≤ number m.last ∧ number m.last ≤ 7 then π.me else 0 := by
    have := congrArg (·.2.1) h5; split_ifs at this ⊢ <;> exact this
  have z : ∀ x : U16, x = 0#u16 ↔ x.val = 0 := fun x => ⟨fun e => e ▸ rfl, fun e => UScalar.eq_of_val_eq e⟩
  unfold session.Member.erased source.Source.is_spent
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  by_cases n : 9 ≤ number m.last
  · rw [if_neg (by omega)] at h8 h11 h12 h13 s1 s2
    have a := Option.map_eq_none_iff.1 h11
    have b := List.map_eq_nil_iff.1 h12
    have c := List.map_eq_nil_iff.1 h13
    simp [a, b, c, h8, z, s1, s2, n]
  · by_cases k : number m.last ≤ 7
    · rw [if_pos k] at s1
      have : ¬ r.seed.owner = 0#u16 := by rw [z]; omega
      simp only [this, n, decide_false]
      split_ifs <;> simp_all
    · rw [if_pos (by omega)] at h8
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hp
      simp only [h8, hy, n]
      split_ifs <;> simp_all

/-- A post that shows the root: no parts, a signature of 3,309 bytes and the root as its body. -/
def Good (b root : List ℕ) (p : Log.Posted) : Prop :=
  p.parts = [] ∧ p.sig.2 - p.sig.1 = 3309 ∧ Log.within b p.body = root
/-- The signer, then the signature. -/
def piece (b : List ℕ) (p : Log.Posted) : List ℕ := p.sender :: Log.within b p.sig

omit [varve.Ext] in
theorem shows_spec (p : log.Post) (b : Slice U8) (root : Std.Array U8 48#usize) (w1 : Within b.val p.body)
    (w2 : Within b.val p.signature) :
    session.shows p b root ⦃ y => y = true ↔ Good (nats b.val) (nats root.val) (Log.posted p) ⦄ := by
  have sv := sig_val
  have ep : (Log.posted p).parts = [] ↔ p.parts.val = [] := List.map_eq_nil_iff
  have es : (Log.posted p).sig.2 - (Log.posted p).sig.1 = p.signature.«to».val - p.signature.«from».val := rfl
  have eb : Log.within (nats b.val) (Log.posted p).body = spanOf b.val p.body := span_eq _ _
  unfold session.shows Good
  rw [ep, es, eb]
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  have := w2.1
  by_cases c : p.parts.val = []
  · rw [if_pos (by simpa using c)]
    simp only [bind_assoc]
    step as ⟨i, hi⟩
    split
    · rename_i d
      (try dsimp only); refine spec_bind (cut_span b p.body w1) ?_; rintro s hs
      refine spec_mono (Log.Proof.same_spec _ _) fun y hy => ?_
      rw [hy, ← hs, to_slice_val]
      have : i.val = 3309 := by rw [← sv]; simpa using congrArg UScalar.val (of_decide_eq_true d)
      exact ⟨fun e => ⟨c, by omega, by rw [e]⟩, fun e => nats_injective e.2.2⟩
    · rename_i d
      refine ret ⟨by simp, fun h => absurd (decide_eq_true (UScalar.eq_of_val_eq (by omega))) d⟩
  · rw [if_neg (by simpa using c)]
    simp [c]

omit [varve.Ext] in
theorem piece_length {b : List U8} {root : List ℕ} {p : log.Post} (w : Within b p.signature)
    (g : Good (nats b) root (Log.posted p)) : (piece (nats b) (Log.posted p)).length = 3310 := by
  have := span_length w
  have e : Log.within (nats b) (Log.posted p).sig = spanOf b p.signature := span_eq _ _
  have g2 : p.signature.«to».val - p.signature.«from».val = 3309 := g.2.1
  rw [piece, List.length_cons, e]; omega

omit [varve.Ext] in
theorem blocks_length {α : Type} (g : α → List ℕ) (l : List α) (h : ∀ p ∈ l, (g p).length = 3310) :
    (l.flatMap g).length = 3310 * l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.flatMap_cons, List.length_append, h p List.mem_cons_self, ih fun q hq => h q (List.mem_cons_of_mem _ hq),
      List.length_cons]; ring

omit [varve.Ext] in
theorem blocks_drop {α : Type} (g : α → List ℕ) (l : List α) (h : ∀ p ∈ l, (g p).length = 3310) (k : ℕ) (hk : k < l.length) :
    ∃ R, (l.flatMap g).drop (3310 * k) = g l[k] ++ R := by
  induction l generalizing k with
  | nil => cases hk
  | cons p l ih =>
    rcases k with _ | k
    · exact ⟨_, rfl⟩
    · obtain ⟨R, e⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) k (by simpa using hk)
      refine ⟨R, ?_⟩
      rw [List.flatMap_cons, show 3310 * (k + 1) = (g p).length + 3310 * k by rw [h p List.mem_cons_self]; ring,
        ← List.drop_drop, List.drop_left, e]
      rfl

omit [varve.Ext] in
theorem collect_spec (hs : SetupOk st) (root : Std.Array U8 48#usize) (ps : Slice log.Post) (b : Slice U8)
    (hw : ∀ p ∈ ps.val, p.sender.val < 256 ∧ Within b.val p.body ∧ Within b.val p.signature) :
    session.collect st root ps b ⦃ o =>
      let good := (ps.val.map Log.posted).filter fun p => decide (Good (nats b.val) (nats root.val) p)
      if good.length < st.t.val then o = .Err .TooFew else
        ∃ v, o = .Ok v ∧ nats v.val = (good.take st.t.val).flatMap (piece (nats b.val)) ⦄ := by
  have big := usize_big
  have ht : st.t.val ≤ 128 := by obtain ⟨-, a, -, c, -⟩ := hs; omega
  have sv := sig_val
  set G : Log.Posted → Bool := fun p => decide (Good (nats b.val) (nats root.val) p) with hG
  have len : ∀ k, (((((ps.val.take k).map Log.posted).filter G).take st.t.val).flatMap (piece (nats b.val))).length =
      3310 * min st.t.val (((ps.val.take k).map Log.posted).filter G).length := fun k => by
    rw [blocks_length, List.length_take]
    intro q hq
    obtain ⟨h1, h2⟩ := List.mem_filter.1 (List.mem_of_mem_take hq)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h1
    exact piece_length (hw p (List.mem_of_mem_take hp)).2.2 (of_decide_eq_true h2)
  unfold session.collect session.collect_loop
  refine spec_bind (Pₘ := fun x => x.1 = st ∧
    nats x.2.val = (((ps.val.map Log.posted).filter G).take st.t.val).flatMap (piece (nats b.val))) ?_ ?_
  · refine index_loop _ (fun k (v : alloc.vec.Vec U8) =>
      nats v.val = ((((ps.val.take k).map Log.posted).filter G).take st.t.val).flatMap (piece (nats b.val)))
      _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
    · intro i it it' v hi e hv
      unfold session.collect_loop.body
      simp only [e, bind_tc_ok]
      have hi' : i.val < ps.val.length := by simpa using hi
      have lv := (Rust.nats_length _).symm.trans ((congrArg List.length hv).trans (len i.val))
      obtain ⟨w0, w1, w2⟩ := hw _ (List.getElem_mem hi')
      step as ⟨p, hp⟩
      rw [← hp] at w0 w1 w2
      (try dsimp only); refine spec_bind (shows_spec p b root w1 w2) ?_; rintro y hy
      rw [List.take_add_one, List.getElem?_eq_getElem hi', ← hp, Option.toList_some, List.map_append, List.filter_append]
      split
      · rename_i c
        have g := hy.1 c
        rw [List.map_singleton, List.filter_cons_of_pos (by simpa [hG] using g), List.filter_nil]
        step as ⟨j1, hj1⟩
        step as ⟨j2, hj2⟩
        split
        · rename_i d
          have lt : (((ps.val.take i.val).map Log.posted).filter G).length < st.t.val := by
            have : v.val.length < j2.val := by scalar_tac
            rw [lv, hj2, hj1, sv] at this
            omega
          step as ⟨p1, hp1⟩
          simp only [wraps, bind_tc_ok, uncurry_apply_pair]
          step as ⟨v1, hv1⟩
          step as ⟨p2, hp2⟩
          step as ⟨p3, hp3⟩
          obtain rfl : p1 = p := hp1.trans hp.symm
          obtain rfl : p2 = p1 := hp2.trans hp.symm
          obtain rfl : p3 = p2 := hp3.trans hp.symm
          (try dsimp only); refine spec_bind (cut_span b p3.signature w2) ?_; rintro s hs'
          have ls : s.val.length = 3309 := by
            rw [← Rust.nats_length, hs', span_length w2]; exact g.2.1
          (try dsimp only); refine spec_bind (extend_spec v1 s (by simp [hv1]; omega)) ?_; rintro v2 hv2
          refine ret ⟨_, rfl, ?_⟩
          rw [List.take_of_length_le (by rw [List.length_append, List.length_singleton]; omega), List.flatMap_append, ← List.take_of_length_le lt.le, ← hv, hv2, hv1,
            nats_append, nats_append, hs', List.append_assoc, List.flatMap_singleton, piece, ← span_eq]
          simp only [nats, List.map_cons, List.map_nil, cast8' _ w0]
          rfl
        · rename_i d
          have ge : st.t.val ≤ (((ps.val.take i.val).map Log.posted).filter G).length := by
            have : ¬ v.val.length < j2.val := by scalar_tac
            rw [lv, hj2, hj1, sv] at this
            omega
          exact ret ⟨_, rfl, by rw [List.take_append_of_le_length ge, hv]⟩
      · rename_i c
        rw [List.map_singleton, List.filter_cons_of_neg (by simpa [hG] using mt hy.2 c), List.filter_nil, List.append_nil]
        exact ret ⟨_, rfl, hv⟩
    · intro it it' v e hv
      unfold session.collect_loop.body
      simp only [e, bind_tc_ok]
      exact ret ⟨_, rfl, rfl, by rw [hv, List.take_of_length_le (l := ps.val) (by simp)]⟩
  rintro ⟨s1, v⟩ ⟨e1, hv⟩
  dsimp only at e1 hv ⊢
  have lv := len ps.val.length
  rw [List.take_length, ← hv, Rust.nats_length] at lv
  rw [e1]
  step as ⟨j1, hj1⟩
  step as ⟨j2, hj2⟩
  split
  · rename_i d
    have : v.val.length = j2.val := by scalar_tac
    rw [lv, hj2, hj1, sv] at this
    exact ret (by rw [if_neg (by omega)]; exact ⟨_, rfl, hv⟩)
  · rename_i d
    have : ¬ v.val.length = j2.val := by scalar_tac
    rw [lv, hj2, hj1, sv] at this
    exact ret (by rw [if_pos (by omega)])

theorem root_is (hH : CallsAre H) (hs : SetupOk st) {t : _root_.Seed.Session.Table (model st) (Dig × Finset F) (List ℕ)}
    (hm : TableRead.Made t) {x : table.Table} (hx : TableIs H t x) (nd : ℕ) :
    table.Table.root x ⦃ d => dig d = (plan H st nd).root t ⦄ := by
  have hn := TableRead.names_of hx
  obtain ⟨-, d, -, -, h, -, -, c, cr⟩ := TableRead.head_ok hs hm hn
  have n := hs.2.1
  obtain ⟨v, e, hv⟩ := spec_imp_exists (Refine.Seed.Proof.heads.1 x.head (fun j hj => by have := d j hj; omega)
    (fun j hj => by have := h j hj; omega) hn.coin.small (by omega))
  have w : 1 ≤ widthOf (leaves H t).length := Nat.one_le_two_pow
  have lt : x.tree.val.length = 2 * widthOf (leaves H t).length := by
    simpa [nodesOf] using congrArg List.length hx.2.2.2
  refine spec_mono ((tables H.toDigests (CallsAre.digests_is hH)).2.1 x v (by show 2 ≤ x.tree.val.length; omega) e)
    fun d hd => ?_
  have e1 := hx.1
  simp only [headOf, Prod.mk.injEq] at e1
  rw [hd, hv, hx.2.2.2, nodesOf, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  refine congrArg (H.root · _) ?_
  rw [Refine.Seed.headBytes, headBytes, ← bytesOf_dig, ← bytesOf_dig x.head.run, ← bytesOf_dig x.head.capsules, e1.1,
    bytesOf_dig, hn.run, hn.dealers, hn.helpers, show nats x.head.coin.val = _ from hn.coin, e1.2.2.2.2.2.2]
  rfl

omit [varve.Ext] in
/-- The first T posts that show the root prove it. -/
theorem proves_of (hs : SetupOk st) {b : Slice U8} {ps : List log.Post} {x} {root : Dig}
    (h : Reads H st (dig st.sid) 10 st.keys b ps x)
    (hl : st.t.val ≤ ((ps.map Log.posted).filter fun p => decide (Good (nats b.val) (Log.bytesOf root) p)).length) :
    Proves H st 10 root ((((ps.map Log.posted).filter fun p => decide (Good (nats b.val) (Log.bytesOf root) p)).take
      st.t.val).flatMap (piece (nats b.val))) := by
  set L := ((ps.map Log.posted).filter fun p => decide (Good (nats b.val) (Log.bytesOf root) p)).take st.t.val with hL
  have n := hs.2.1
  have len : L.length = st.t.val := by rw [hL, List.length_take]; omega
  have mem : ∀ q ∈ L, ∃ p ∈ ps, q = Log.posted p ∧ Good (nats b.val) (Log.bytesOf root) q := fun q hq => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 (List.mem_of_mem_take hq)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h1
    exact ⟨p, hp, rfl, of_decide_eq_true h2⟩
  have each : ∀ q ∈ L, (piece (nats b.val) q).length = 3310 := fun q hq => by
    obtain ⟨p, hp, rfl, g⟩ := mem q hq
    exact piece_length (h.within p hp).2.1 g
  have rise : L.Pairwise (·.sender < ·.sender) :=
    ((List.pairwise_map.2 h.rise : (ps.map Log.posted).Pairwise (·.sender < ·.sender)).sublist List.filter_sublist).sublist
      (List.take_sublist ..)
  have one : ∀ k (hk : k < L.length), (L.flatMap (piece (nats b.val))).getD (3310 * k) 0 = L[k].sender ∧
      ((L.flatMap (piece (nats b.val))).drop (3310 * k + 1)).take 3309 = Log.within (nats b.val) L[k].sig := fun k hk => by
    obtain ⟨R, e⟩ := blocks_drop _ L each k hk
    have l := each _ (List.getElem_mem hk)
    refine ⟨?_, ?_⟩
    · rw [List.getD_eq_getElem?_getD, ← Nat.add_zero (3310 * k), ← List.getElem?_drop, e]; rfl
    · rw [← List.drop_drop, e]
      exact List.take_left' (by simpa [piece] using l)
  refine ⟨by rw [blocks_length _ _ each, len, mul_comm], (chain_iff _ _).2 fun k hk => ?_, fun k hk => ?_⟩
  · rw [(one k (by omega)).1]
    split_ifs with c
    · obtain ⟨p, hp, e, -⟩ := mem _ (List.getElem_mem (show k < L.length by omega))
      rw [e]; exact (h.range p hp).1
    · rw [(one (k - 1) (by omega)).1]
      exact List.pairwise_iff_getElem.1 rise _ _ _ _ (by omega)
  · obtain ⟨e1, e2⟩ := one k (by omega)
    obtain ⟨p, hp, e, g⟩ := mem _ (List.getElem_mem (show k < L.length by omega))
    rw [e] at g
    rw [e1, e2, e]
    have g1 : (msgOf b.val p).parts = [] := g.1
    have g3 : (msgOf b.val p).body = Log.bytesOf root := (span_eq _ _).symm.trans g.2.2
    have r := h.range p hp
    rcases h.shape p hp with ⟨s, -⟩ | ⟨s, -⟩
    · rw [g1, g3] at s
      have := h.signed p hp
      rw [show dig p.id = _ from s, ← span_eq] at this
      rw [Log.idOf, show (Log.posted p).sender % 256 = p.sender.val from Nat.mod_eq_of_lt (by show p.sender.val < _; omega)]
      exact this
    · rw [g1] at s; cases s

end Ends

open Ends

theorem tells [varve.Ext] : Tells := fun H st hH hs hk =>
  ⟨proved_spec hH hs hk, certified_spec hH hs hk, fun _ => ⟨ret rfl, ret rfl⟩, fun _ _ _ h1 hp _ hh => erased_spec h1 hp hh⟩

theorem finish [varve.Ext] : Finish := by
  intro H st π id m r b hH hr hm hh
  obtain ⟨-, hs, hk, -, -, m1, m2, -⟩ := hr
  have n := hs.2.1
  have me := hh.1
  have ht := hh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have md := TableRead.made hm
  unfold session.Member.finish
  rw [name_test, if_pos (decide_eq_true hh.2.2.2.2.2.1.2.1)]
  rcases e : m.table with _ | t <;> rw [e] at ht md <;> dsimp only at ht ⊢
  · rw [ht]; exact ret rfl
  obtain ⟨x, ex, hx⟩ := ht
  rw [Option.mem_def] at ex
  split
  · simp_all
  rename_i x' ex'
  obtain rfl : x' = x := Option.some.inj (ex'.symm.trans ex)
  (try dsimp only); refine spec_bind (root_is hH hs (md t rfl) hx (dealers (env H st π) m).card) ?_; rintro root hroot
  (try dsimp only); refine spec_bind ten ?_; rintro i hi
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind ((Log.Proof.reading.1 H.toCalls st.n st.keys st.sid _ r.me b (CallsAre.log_is hH) hk).2 (by omega)) ?_; rintro o ⟨h1, h2⟩
  rw [if_pos (by omega), hi, me] at h1
  have er : Log.bytesOf ((planOf H st π m).root t) = nats root.val := by rw [← bytesOf_dig, hroot]; rfl
  rcases ep : Log.posts H.toCalls st.n.val st.keys (dig st.sid) 10 π.me (nats b.val) with _ | ps <;> rw [ep] at h1 <;>
    rcases o with y | a <;> simp only [Log.outcome, Option.elim, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h1
  · subst h1
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    exact ret rfl
  subst h1
  have rd := (reads_of ep n (h2 y rfl)).1
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (collect_spec hs root y.slice b fun p hp => ⟨by have := rd.range p hp; omega, (h2 y rfl p hp).1, (h2 y rfl p hp).2.1⟩)
    ?_; rintro o ho
  rw [er]
  dsimp only at ho
  change (if (List.filter (fun p => decide (Good (nats b.val) (nats root.val) p)) (y.val.map Log.posted)).length < _ then _
    else _) at ho
  have eq : (y.val.map Log.posted).filter (fun p => decide (p.parts = [] ∧ p.sig.2 - p.sig.1 = 3309 ∧
      Log.within (nats b.val) p.body = nats root.val)) =
      (y.val.map Log.posted).filter fun p => decide (Good (nats b.val) (nats root.val) p) :=
    List.filter_congr fun _ _ => decide_eq_decide.2 Iff.rfl
  split_ifs at ho with c
  · subst ho
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    exact ret (by rw [eq, if_pos c])
  · obtain ⟨v, rfl, hv⟩ := ho
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    rw [ex]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    refine ret ?_
    rw [eq, if_neg c]
    refine ⟨_, rfl, rfl, rfl, hv, ?_⟩
    have := proves_of (root := (planOf H st π m).root t) hs rd (by rw [er]; omega)
    rw [er] at this
    exact (show octets v = _ from hv) ▸ this

end Refine.Seed.Session.Proof

import Refine.ChainDesk.Proof.ChangesPieces
import Refine.ChainDesk.Proof.EnsuredShelf
/-! # A final block -/
noncomputable section
namespace Refine.ChainDesk
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_prepared Classical
open Refine.ChainStreams Refine.ChainStreams.Spec Refine.ChainDesk.Spec
open Refine.ChainBoard (parties post places entry roots session Formed CallsAre)
open Refine.ChainBoard.Spec (Calls maxPart partOf)
open Refine.ChainBoard.Proof (deref ret)
open Refine.Seed (dig SetupOk)
open alloc.collections.btree.map
open Rust (bytes)
set_option linter.unusedSectionVars false

variable [Ext] {H : Calls} {P : Type} [LinearOrder P] {c : core.clone.Clone P} {o : core.cmp.Ord P} {B : ℕ}
  {s : desk.shelf.Shelf P}

/-- A loop over the places of a round that changes the shelf by g and keeps I. -/
theorem place_loop (body : Rust.Span × desk.shelf.Shelf P → Result (ControlFlow (Rust.Span × desk.shelf.Shelf P) (desk.shelf.Shelf P)))
    (l : Slice (Option board.Place)) (hl : l.val.length ≤ 128) (g : Spec.Shelf P → ℕ × ChainBoard.Spec.Place → Spec.Shelf P)
    (I : Spec.Shelf P → Prop) (hI : ∀ t x, I t → I (g t x)) (h0 : I (toShelf s))
    (hs : ∀ (i : Usize) it it' x (hi : i.val < l.val.length), Rust.nextOf it = ok (some i, it') → I (toShelf x) →
      body (it, x) ⦃ r => ∃ x', r = .cont (it', x') ∧
        toShelf x' = (l.val[i.val].map fun a => g (toShelf x) (i.val + 1, ChainBoard.place a)).getD (toShelf x) ⦄)
    (hd : ∀ it it' x, Rust.nextOf it = ok (none, it') → body (it, x) = ok (.done x)) :
    loop body (⟨0#usize, l.len⟩, s) ⦃ r => toShelf r = (placed (places l.val)).foldl g (toShelf s) ⦄ := by
  rw [foldl_placed _ hl]
  refine index_fold body toShelf (fun s y => (y.1.map fun a => g s (y.2 + 1, ChainBoard.place a)).getD s)
    (fun _ x => I (toShelf x)) _ l.val _ (by simp) s h0 ?_ ?_
  · intro i it it' x hi e hx
    refine spec_mono (hs i it it' x hi e hx) ?_
    rintro _ ⟨x', rfl, h⟩
    refine ⟨x', rfl, h, ?_⟩
    rw [h]
    cases l.val[i.val]
    exacts [hx, hI _ _ hx]
  · intro it it' x e hx _
    rw [hd it it' x e]
    exact ret ⟨_, rfl, hx⟩

theorem wide16 (x : U16) : (core.convert.num.FromU64U16.from x).val = x.val := by simp
theorem head_name (d : Digest) : toName (streams.HEAD, d) = named 0 (dig d) := by rw [toName_named, kinds.1]
theorem part_name (d : Digest) : toName (streams.PART, d) = named 1 (dig d) := by rw [toName_named, kinds.2.1]

theorem count_eq (w : Words64) (g : Rises (toShelf s).pieces) {st} (hs : SetupOk st) (a : board.Place) (me : U16)
    (hm : 1 ≤ me.val) (round : U64) (j : ℕ) : desk.shelf.Shelf.count c o s st a.post me round ⦃ r =>
      toShelf r = (toShelf s).count st me.val round.val (j, ChainBoard.place a) ⦄ := by
  unfold desk.shelf.Shelf.count Spec.Shelf.count
  refine spec_bind (renew_eq g _ _) ?_
  rintro ⟨_, t⟩ ⟨ht, -⟩
  rw [head_name] at ht
  have gt : Rises (toShelf t).pieces := ht ▸ Shelf.rises_renew g _ _
  simp only [uncurry_apply_pair]
  refine spec_bind (head_spec w gt hs a.post) fun r hr => ?_
  have e : (toShelf s).head st (ChainBoard.place a).post = r.map (bytes ·.val) := by
    rw [hr, ht]; exact (Shelf.head_congr st _ (Shelf.bytes_renew ..)).symm
  have ht : (toShelf s).renew (named 0 (ChainBoard.place a).post.digest) round.val = toShelf t := ht.symm
  simp only [e, ht]
  cases r with
  | none => exact ret rfl
  | some b =>
    simp only [bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok, Option.map_some, Option.bind_some, nums_bytes]
    refine spec_bind (ChainBoard.Proof.Posts.part_spec b me hm) fun d hd => ?_
    rw [← hd]
    cases d with
    | none => exact ret rfl
    | some d =>
      refine spec_bind (renew_eq gt _ _) ?_
      rintro ⟨_, u⟩ ⟨hu, -⟩
      exact ret (by rw [hu, part_name]; rfl)

theorem rises_count {t : Spec.Shelf P} (h : Rises t.pieces) (st me r x) : Rises (t.count st me r x).pieces :=
  (Shelf.count_fold st me r [x] t h).1

theorem count_all_eq (w : Words64) (g : Rises (toShelf s).pieces) {st} (hs : SetupOk st) (l : Slice (Option board.Place))
    (hl : l.val.length ≤ 128) (me : U16) (hm : 1 ≤ me.val) (round : U16) : desk.shelf.Shelf.count_all c o s st l me round ⦃ r =>
      toShelf r = (placed (places l.val)).foldl (fun s => s.count st me.val round.val) (toShelf s) ⦄ := by
  unfold desk.shelf.Shelf.count_all desk.shelf.Shelf.count_all_loop
  refine place_loop _ l hl _ (fun t => Rises t.pieces) (fun _ _ h => rises_count h ..) g ?_ ?_
  · intro i it it' x hi e hx
    simp only [desk.shelf.Shelf.count_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨y, hy⟩
    rw [← hy]
    cases y with
    | none => exact ret ⟨_, rfl, rfl⟩
    | some a => exact spec_bind (count_eq w hx hs a me hm _ (i.val + 1)) fun r hr => ret ⟨_, rfl, by rw [hr, wide16]; rfl⟩
  · intro it it' x e; simp [desk.shelf.Shelf.count_all_loop.body, e]

/-- What a grant needs. -/
def Fit (B : ℕ) (t : Spec.Shelf P) : Prop := t.Good B ∧ t.streams.entries < 2 ^ 60
theorem Fit.keeps {t u : Spec.Shelf P} (h : Fit B t) (k : Shelf.Keeps B 0 t u) : Fit B u :=
  ⟨k.good, lt_of_le_of_lt k.entries h.2⟩

theorem grant_head_eq (w : Words64) (hP : Peers c o) (g : Fit B (toShelf s)) (a : board.Place) (S : U128) (round : U16) (j : ℕ) :
    desk.shelf.Shelf.grant c o s (streams.HEAD ||| streams.SHARD, a.post.digest) (S &&& ~~~a.heads) round ⦃ r =>
      toShelf r = (toShelf s).grantHead (parties S) round.val (j, ChainBoard.place a) ⦄ := by
  refine spec_mono (grant_eq w hP g.1 g.2 _ _ _) fun r hr => ?_
  rw [hr, toName_named, shard_or, kinds.1, ChainBoard.Proof.parties_and, ChainBoard.Proof.parties_not,
    ← Finset.inter_sdiff_assoc, Finset.inter_eq_left.2 (ChainBoard.Proof.parties_sub S)]
  rfl

theorem grant_heads_eq (w : Words64) (hP : Peers c o) (g : Fit B (toShelf s)) (l : Slice (Option board.Place))
    (hl : l.val.length ≤ 128) (S : U128) (round : U16) : desk.shelf.Shelf.grant_heads c o s l S round ⦃ r =>
      toShelf r = (placed (places l.val)).foldl (fun s => s.grantHead (parties S) round.val) (toShelf s) ⦄ := by
  unfold desk.shelf.Shelf.grant_heads desk.shelf.Shelf.grant_heads_loop
  refine place_loop _ l hl _ (Fit B) (fun _ _ h => h.keeps (Shelf.grantHead_keeps h.1 ..)) g ?_ ?_
  · intro i it it' x hi e hx
    simp only [desk.shelf.Shelf.grant_heads_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨y, hy⟩
    rw [← hy]
    cases y with
    | none => exact ret ⟨_, rfl, rfl⟩
    | some a => exact spec_bind (grant_head_eq w hP hx a S round (i.val + 1)) fun r hr => ret ⟨_, rfl, hr⟩
  · intro it it' x e; simp [desk.shelf.Shelf.grant_heads_loop.body, e]

theorem last_party {β : Type} (f : U16 → Result β) (Q : β → Prop) (h : ∀ b : U16, b.val = 129 → f b ⦃ Q ⦄) :
    (do let i ← lift (UScalar.cast .U16 varve.setup.MAX_PARTIES); let b ← i + 1#u16; f b) ⦃ Q ⦄ := by
  have c128 : (UScalar.cast .U16 varve.setup.MAX_PARTIES).val = 128 := by
    unfold varve.setup.MAX_PARTIES; simp
  simp only [lift, bind_tc_ok]
  step as ⟨b, hb⟩
  exact h b (by omega)

theorem grant_parts_eq (w : Words64) (hP : Peers c o) (g : Fit B (toShelf s)) (signed : Slice U8) (owed : U128) (round : U16) :
    desk.shelf.Shelf.grant_parts c o s signed owed round ⦃ r => toShelf r =
      ((members (parties owed)).filterMap fun j => (partOf (Rust.nats signed.val) j).map (j, ·)).foldl
        (fun s y => s.grant (named 9 y.2) {y.1} round.val) (toShelf s) ⦄ := by
  unfold desk.shelf.Shelf.grant_parts desk.shelf.Shelf.grant_parts_loop
  refine last_party _ _ fun b hb => ?_
  refine party_fold _ toShelf (fun t j => if j ∈ parties owed then
      ((partOf (Rust.nats signed.val) j).map fun d => t.grant (named 9 d) {j} round.val).getD t else t)
    (fun _ x => Fit B (toShelf x)) _ b hb s g ?_ fun it it' x e hx _ => ?_
  on_goal 2 =>
    simp only [desk.shelf.Shelf.grant_parts_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine ret ⟨_, rfl, ?_⟩
    rw [hx, List.foldl_filterMap, members, List.foldl_filter]
    congr 1; funext t j
    cases partOf (Rust.nats signed.val) j <;> simp
  intro j it it' x hj e hx
  simp only [desk.shelf.Shelf.grant_parts_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift, desk.shelf.Shelf.grant_part]
  refine spec_bind (ChainBoard.Proof.only_parties j hj.1 hj.2) fun y hy => ?_
  simp only [meets _ _ hy, decide_eq_true_eq]
  split_ifs with q
  on_goal 2 => exact ret ⟨_, rfl, rfl, hx⟩
  refine spec_bind (Pₘ := fun r => toShelf r = _ ∧ Fit B (toShelf r)) ?_ fun r hr => ret ⟨_, rfl, hr⟩
  refine spec_bind (ChainBoard.Proof.Posts.part_spec signed j hj.1) fun d hd => ?_
  rw [← hd]
  cases d with
  | none => exact ret ⟨rfl, hx⟩
  | some d =>
    refine spec_bind (ChainBoard.Proof.only_parties j hj.1 hj.2) fun z hz => ?_
    refine spec_mono (grant_eq w hP hx.1 hx.2 _ _ _) fun r hr => ⟨?_, hr ▸ hx.keeps (Shelf.grant_keeps hx.1 ..)⟩
    rw [hr, toName_named, shard_or, kinds.2.1, hz]; rfl

theorem grant_all_eq (w : Words64) (hP : Peers c o) (g : Fit B (toShelf s)) {st} (hs : SetupOk st)
    (l : Slice (Option board.Place)) (hl : l.val.length ≤ 128) (S : U128) (round : U16) :
    desk.shelf.Shelf.grant_all c o s st l S round ⦃ r =>
      toShelf r = (placed (places l.val)).foldl (fun s => s.grantCounted st (parties S) round.val) (toShelf s) ⦄ := by
  unfold desk.shelf.Shelf.grant_all desk.shelf.Shelf.grant_all_loop
  refine place_loop _ l hl _ (Fit B) (fun _ _ h => h.keeps (Shelf.grantCounted_keeps st h.1 ..)) g ?_ ?_
  on_goal 2 => intro it it' x e; simp [desk.shelf.Shelf.grant_all_loop.body, e]
  intro i it it' x hi e hx
  simp only [desk.shelf.Shelf.grant_all_loop.body, e, bind_tc_ok, uncurry_apply_pair]
  step as ⟨y, hy⟩
  rw [← hy]
  cases y with
  | none => exact ret ⟨_, rfl, rfl⟩
  | some a =>
    refine spec_bind (Pₘ := fun r => toShelf r = _) ?_ fun r hr => ret ⟨_, rfl, hr⟩
    unfold desk.shelf.Shelf.grant_counted
    simp only [lift, bind_tc_ok, Option.map_some, Option.getD_some, Spec.Shelf.grantCounted]
    refine spec_bind (grant_head_eq w hP hx a S round (i.val + 1)) fun t ht => ?_
    have gt : Fit B (toShelf t) := ht ▸ hx.keeps (Shelf.grantHead_keeps hx.1 ..)
    refine spec_bind (head_spec w gt.1.maps.1 hs a.post) fun r hr => ?_
    have e : (toShelf x).head st (ChainBoard.place a).post = r.map (bytes ·.val) := by rw [hr, ht]; rfl
    rw [e, ← ht]
    cases r with
    | none => exact ret rfl
    | some b =>
      simp only [bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok, Option.map_some, Option.getD_some, nums_bytes]
      exact grant_parts_eq w hP gt b a.owed round

theorem length_change {t : Spec.Shelf P} (h : Rises t.pieces) (n f) : (t.change n f).pieces.length = t.pieces.length := by
  unfold Spec.Shelf.change
  cases e : look t.pieces n with
  | none => rfl
  | some x => simpa using congrArg List.length (keys_put h e (f x))
theorem length_count (st me r) (l : List (ℕ × ChainBoard.Spec.Place)) {t : Spec.Shelf P} (h : Rises t.pieces) :
    (l.foldl (fun s => s.count st me r) t).pieces.length = t.pieces.length := by
  induction l generalizing t with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, ih (rises_count h ..), Spec.Shelf.count]
    cases (t.head st x.2.post).bind fun b => partOf (nums b) me with
    | none => exact length_change h ..
    | some d => exact (length_change (Shelf.rises_renew h ..) ..).trans (length_change h ..)

theorem turn_over_spec (h : s.turn.val < 2 ^ 63) : desk.shelf.Shelf.turn_over c o s ⦃ r =>
    toShelf r = { toShelf s with bundles := [], turn := (toShelf s).turn + 1 } ⦄ := by
  unfold desk.shelf.Shelf.turn_over
  simp only [BTreeMap.clear, bind_tc_ok]
  step as ⟨k, hk⟩
  simp [toShelf, hk]

theorem close_spec (w : Words64) (hP : Peers c o) (g : (toShelf s).Good B) (hm : (toShelf s).Small) (epoch : U64) :
    desk.shelf.Shelf.close c o s epoch ⦃ r => Is B r ((toShelf s).close epoch.val) ⦄ := by
  unfold desk.shelf.Shelf.close
  refine spec_bind (forget_eq w hP g (by have := hm.1; omega) hm.2.1 none epoch) fun u hu => ?_
  have tu : u.turn.val = (toShelf s).turn := congrArg (·.turn) hu
  refine spec_mono (turn_over_spec (tu ▸ hm.2.2.2)) fun z e => ⟨by rw [e, hu]; rfl, ?_⟩
  exact (Shelf.clear_keeps (Shelf.forget_keeps g none epoch.val).good _).good

theorem finalized_spec (w : Words64) (hP : Peers c o) (g : (toShelf s).Good B) (hm : (toShelf s).Small) (x : board.Session)
    (hx : Formed x) (height : U64) (me : U16) (working : Option U16) (hj : Party me) (hr : x.closed.isSome → 1 ≤ x.round.val) :
    desk.shelf.Shelf.finalized c o s x height me working ⦃ r =>
      Is B r ((toShelf s).finalized x.setup.val (session H x) height.val me.val (working.map (·.val))) ⦄ := by
  refine spec_mono (P₀ := fun r => toShelf r = _) ?_ fun _ h => ⟨h, (Shelf.finalized_keeps _ g ..).good⟩
  have hs : SetupOk x.setup.val := hx.1.1
  have n128 := ChainBoard.Proof.Formed.n128 hx
  unfold desk.shelf.Shelf.finalized Spec.Shelf.finalized
  simp only [deref, bind_tc_ok]
  generalize hc : ((session H x).closed.map placed).getD [] = counted
  -- what counts is kept
  refine spec_bind (Pₘ := fun t => toShelf t = counted.foldl (fun s => s.count x.setup.val me.val ((session H x).round - 1))
    (toShelf s)) ?_ fun t ht => ?_
  · rw [← hc]
    cases e : x.closed with
    | none => exact ret (by simp [session, e])
    | some v =>
      have := hr (by simp [e])
      dsimp only
      step as ⟨i, hi⟩
      refine spec_mono (count_all_eq w g.maps.1 hs _ (by simpa using (hx.2.2.2 v e).trans_le n128) me hj.1 i) fun r hr => ?_
      simp [hr, session, e, hi]
  have kt : Shelf.Keeps B 0 (toShelf s) (toShelf t) :=
    ht ▸ Shelf.Keeps.fold _ _ g fun _ h _ _ => Shelf.count_keeps _ h ..
  have gt : Fit B (toShelf t) := Fit.keeps ⟨g, hm.2.1⟩ kt
  have lt : (toShelf t).pieces.length + (toShelf t).readers.length < 2 ^ 60 := by
    rw [ht, length_count _ _ _ _ g.maps.1, (Shelf.count_fold _ _ _ _ _ g.maps.1).2.1]
    have := hm.1; omega
  rw [← ht]
  -- a new round
  refine spec_bind (Pₘ := fun u => toShelf u = (if (session H x).since = height.val ∧ (session H x).stage = .posts then
      { (toShelf t).forget (some (min ((session H x).round - 2) ((working.map (·.val)).getD (session H x).round))) 0 with
        bundles := [], turn := (toShelf t).turn + 1 } else toShelf t) ∧ Fit B (toShelf u)) ?_ ?_
  · have e1 : x.since = height ↔ (session H x).since = height.val := UScalar.eq_equiv ..
    simp only [e1, ChainBoard.Proof.stage_eq, bind_tc_ok, decide_eq_true_eq, lift]
    by_cases q1 : (session H x).since = height.val
    on_goal 2 => simpa [q1] using gt
    by_cases q2 : ChainBoard.stage x.stage = ChainBoard.stage .Posts
    on_goal 2 =>
      have : ¬ (session H x).stage = .posts := q2
      simpa [q1, q2, this] using gt
    have q3 : (session H x).stage = .posts := q2
    rw [if_pos q1, if_pos q2, if_pos ⟨q1, q3⟩]
    have sat : (core.num.U16.saturating_sub x.round 2#u16).val = x.round.val - 2 := sat_sub _ _
    refine spec_bind (Pₘ := fun n : U16 => n.val = min ((session H x).round - 2) ((working.map (·.val)).getD (session H x).round))
      ?_ fun n hn => ?_
    · cases working with
      | none => exact ret (by simp [session, sat])
      | some k =>
        refine spec_mono (core.cmp.Ord.min.trait_default_U16.spec _ _) fun m hm => ?_
        simp only [session, Option.map_some, Option.getD_some, ← sat]; scalar_tac
    refine spec_bind (forget_eq w hP gt.1 lt gt.2 _ _) fun u hu => ?_
    simp only [Option.map_some, wide16, hn] at hu
    have tu : u.turn.val = (toShelf t).turn := congrArg (·.turn) hu
    have ts : (toShelf t).turn = (toShelf s).turn := by
      rw [ht]
      refine foldl_ind (fun z : Spec.Shelf P => z.turn = (toShelf s).turn) _ _ _ rfl fun z hz a _ => ?_
      rw [← hz, Spec.Shelf.count]
      cases (z.head _ _).bind _ <;> rfl
    have := hm.2.2.2
    refine spec_mono (turn_over_spec (by omega)) fun z e => ?_
    rw [show (toShelf u).turn = (toShelf t).turn from tu] at e
    refine ⟨by rw [e, hu]; rfl, ?_⟩
    have gu : Fit B (toShelf u) := hu ▸ gt.keeps (Shelf.forget_keeps gt.1 ..)
    exact e ▸ gu.keeps (Shelf.clear_keeps gu.1 _)
  rintro u ⟨hu, gu⟩
  rw [← hu]
  refine spec_bind (stand_spec x.stage) fun b hb => ?_
  have hb : b = true ↔ 2 ≤ ChainBoard.Spec.rank (session H x).stage := hb
  refine spec_bind (Pₘ := fun v => toShelf v = (if 2 ≤ ChainBoard.Spec.rank (session H x).stage then
      (placed (session H x).posts).foldl (fun s => s.grantHead (session H x).participants (session H x).round) (toShelf u)
      else toShelf u) ∧ Fit B (toShelf v)) ?_ ?_
  · simp only [hb]
    split_ifs
    · refine spec_mono (grant_heads_eq w hP gu _ (by simpa using hx.2.2.1.trans_le n128) _ _) fun v hv => ⟨?_, ?_⟩
      · simpa [session] using hv
      · exact hv ▸ gu.keeps (Shelf.Keeps.fold _ _ gu.1 fun _ h _ _ => Shelf.grantHead_keeps h ..)
    · exact ret ⟨rfl, gu⟩
  rintro v ⟨hv, gv⟩
  rw [← hv, ← hc]
  cases e : x.closed with
  | none => exact ret (by simp [session, e])
  | some l =>
    have := hr (by simp [e])
    dsimp only
    step as ⟨i, hi⟩
    refine spec_mono (grant_all_eq w hP gv hs _ (by simpa using (hx.2.2.2 l e).trans_le n128) _ i) fun r hr => ?_
    simp [hr, session, e, hi]
end Refine.ChainDesk

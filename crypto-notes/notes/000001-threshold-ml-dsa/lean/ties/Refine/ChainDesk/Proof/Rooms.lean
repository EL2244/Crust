import Refine.ChainDesk.Proof.RoomsBase
import Refine.ChainDesk.Proof.ChangesPieces
/-! # Requests -/
noncomputable section
namespace Refine.ChainDesk
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_prepared Classical
open Refine.ChainStreams Refine.ChainStreams.Spec Refine.ChainDesk.Spec
open Refine.ChainBoard.Spec (Calls)
open Refine.ChainBoard.Proof (deref ret)
open alloc.collections.btree.map
open Rust (bytes)
set_option linter.unusedSectionVars false

variable [Ext] {H : Calls} {P : Type} [LinearOrder P] {c : core.clone.Clone P} {o : core.cmp.Ord P} {B : ℕ}
  {r : desk.room.Room P} {s : desk.shelf.Shelf P} {ch : desk.Chain P} {out : desk.room.Out P} {d : Desk P}

/-- The ticks of waiting requests leave room. -/
def Early (r : Room P) : Prop := ∀ x ∈ r.parked, ∀ y ∈ x.2, y.2.2 < 2 ^ 63
theorem Early.leave {r : Room P} (h : Early r) (p n) : Early (r.leave p n) := by
  unfold Room.leave
  cases e : look r.parked p with
  | none => exact h
  | some m =>
    intro x hx y hy
    rcases mem_put.1 hx with rfl | hx
    exacts [h _ (mem_of_look e) y (mem_erase.1 hy).1, h x hx.1 y hy]
theorem Early.park {r : Room P} (h : Early r) (p n a) {since : ℕ} (hs : since < 2 ^ 63) (f : Prop) :
    Early (r.park p n a since f) := by
  have old : ∀ y ∈ (look r.parked p).getD [], y.2.2 < 2 ^ 63 := by
    cases e : look r.parked p with
    | none => simp
    | some m => exact h _ (mem_of_look e)
  intro x hx y hy
  rcases mem_put.1 hx with rfl | hx
  · dsimp only at hy
    split_ifs at hy
    · rcases mem_put.1 hy with rfl | hy
      exacts [hs, old y hy.1]
    · exact old y hy
  · exact h x hx.1 y hy
theorem Early.wait (h : Early d.room) (k : Chain P) (p n a) {since : ℕ} (hs : since < 2 ^ 63) (now) (f : Prop) :
    Early (d.wait k p n a since now f).room := by
  rcases Desk.wait_cases k d p n a since now f with e | ⟨f, e⟩ <;> rw [e]
  exacts [h, h.park p n a hs f]
theorem Early.want (h : Early d.room) (k : Chain P) (p n a) {since : ℕ} (hs : since < 2 ^ 63) (now) :
    Early (d.want k p n a since now).room := by
  rcases Desk.want_cases k d p n a since now with e | e | e | ⟨a, e⟩ | ⟨-, b, a, -, e | e | ⟨a', e⟩⟩ | ⟨-, -, b, a, -, e⟩ <;>
    rw [e]
  · exact h
  · exact h
  · exact h.leave p n
  · exact h.wait k p n a hs now _
  · exact h
  · exact h.leave p n
  · exact Early.wait (by exact h) k p n a' hs now _
  · refine Early.wait ?_ k p n a hs now _
    rcases Desk.code_cases k d p n.piece b with e | ⟨x, -, j, -, -, e⟩ <;> rw [e] <;> exact h
theorem Early.waiting {r : Room P} (h : Early r) {p n x} (e : r.waiting p n = some x) : x.2 < 2 ^ 63 := by
  obtain ⟨m, hm, e⟩ := Option.bind_eq_some_iff.1 e
  exact h _ (mem_of_look hm) _ (mem_of_look e)
theorem Early.again (h : Early d.room) (k : Chain P) (p n now) : Early (d.again k p n now).room := by
  unfold Desk.again
  split
  · rename_i e
    exact Early.want (d := { d with room := d.room.leave p n }) (h.leave p n) k p n _ (h.waiting e) now
  · exact h

/-- What a request needs of the state, with room for k more requests. -/
structure Fine (B k : ℕ) (d : Desk P) : Prop where
  room : d.room.Good
  shelf : d.shelf.Good B
  ticks : d.shelf.streams.ticks < 2 ^ 40
  early : Early d.room
  sends : d.sends.length + 16 * k < 2 ^ 63
  jobs : d.jobs.length + k < 2 ^ 63
theorem Fine.keeps {j k : ℕ} {d' : Desk P} (h : Fine B (j + k) d) (s : Desk.Keeps B j d d') (e : Early d'.room) : Fine B k d' :=
  ⟨s.room, s.shelf.good, s.shelf.ticks ▸ h.ticks, e, by have := h.sends; have := s.sends; omega,
    by have := h.jobs; have := s.jobs; omega⟩
theorem Fine.mono {j k : ℕ} (h : Fine B k d) (hj : j ≤ k) : Fine B j d :=
  ⟨h.room, h.shelf, h.ticks, h.early, by have := h.sends; omega, by have := h.jobs; omega⟩
theorem Fine.want {k : ℕ} (h : Fine B (1 + k) d) (x : Chain P) (p n a) {since : ℕ} (hs : since < 2 ^ 63) (now) :
    Fine B k (d.want x p n a since now) := h.keeps (Desk.want_keeps x h.room h.shelf ..) (h.early.want x p n a hs now)
theorem Fine.again {k : ℕ} (h : Fine B (1 + k) d) (x : Chain P) (p n now) : Fine B k (d.again x p n now) :=
  h.keeps (Desk.again_keeps x h.room h.shelf ..) (h.early.again x p n now)

theorem serve_room (w : Words64) (hP : Peers c o) (g : (toRoom r).Good) (gs : (toShelf s).Good B)
    (ht : s.streams.ticks.val < 2 ^ 40) (p : P) (n : RName) (waiting : Option RAsked) (a : RAsked) (b : Slice U8) (hb : Short b)
    {sends} (hs : SaysTo out.sends sends) (hl : sends.length + 16 < 2 ^ 63) :
    let y := (toShelf s).streams.serve p (toName n) (bytes b.val) (toAsked a)
    desk.room.Room.serve c o r s (p, n) (waiting, a) b out ⦃ x => toShelf x.2.2.1 = { toShelf s with streams := y.1 } ∧
      SaysTo x.2.2.2.sends (sends ++ y.2.map (p, ·)) ∧ x.2.2.2.jobs = out.jobs ∧ (x.1 = false ↔ y.2 = []) ∧
      toRoom x.2.1 = if y.2 ≠ [] ∧ waits (waiting.map toAsked) (toAsked a) true = none then (toRoom r).leave p (toName n)
        else toRoom r ⦄ := by
  intro y
  have w' : Usize.max = 2 ^ 64 - 1 := w
  unfold desk.room.Room.serve
  simp only [uncurry_apply_pair]
  refine spec_bind (serve_spec hP.toLawful w s.streams gs.streams ht p n b hb a) ?_
  rintro ⟨v, t⟩ ⟨h1, h2⟩
  have h2 : Says v y.2 := h2
  have es : toShelf { s with streams := t } = { toShelf s with streams := y.1 } := by
    have : toStreams t = y.1 := h1
    rw [← this]; rfl
  have len : y.2.length ≤ 16 := le_trans (Streams.draw_true ..).1 (min_le_left ..)
  have emp : v.val.isEmpty = true ↔ y.2 = [] := by
    rw [List.isEmpty_iff, ← List.length_eq_zero_iff, h2.length, List.length_eq_zero_iff]
  simp only [uncurry_apply_pair, alloc.vec.Vec.is_empty, bind_tc_ok]
  by_cases q : y.2 = []
  · rw [if_pos (emp.2 q)]
    exact ret ⟨es, by simpa [q] using hs, rfl, by simp [q], by simp [q]⟩
  · rw [if_neg fun z => q (emp.1 z)]
    refine spec_bind (send_all_spec hP out p v (by rw [saysTo_length hs, h2.length]; omega)) fun u hu => ?_
    refine spec_bind (waits_spec w waiting a true) fun z hz => ?_
    have say := saysTo_append hs h2 hu.1
    rw [← hz]
    cases z with
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, if_true]
      refine spec_bind (leave_spec hP g p n) ?_
      rintro ⟨_, r'⟩ ⟨hr, -⟩
      exact ret ⟨es, say, hu.2, by simp [q], by simpa [q] using hr⟩
    | some z => exact ret ⟨es, say, hu.2, by simp [q], by simp⟩

theorem answer_spec (w : Words64) (hP : Peers c o) (hk : Known ch) (R : Reads r s out d) (F : Fine B 1 d) (p : P) (n : RName)
    (a : RAsked) (since now : U64) (hs : since.val < 2 ^ 63) (h1 : ¬ 5 < (toName n).piece.kind)
    (h2 : ¬ ((toName n).piece.kind = 5 ∧ 0 < (toAsked a).count ∧ ¬ d.shelf.Holds (toName n).piece)) (h3 : (toAsked a).count ≠ 0) :
    desk.room.Room.answer c o r s ch (p, n) (a, since, now) out ⦃ x =>
      Reads x.1 x.2.1 x.2.2 (d.want (toChain H ch) p (toName n) (toAsked a) since.val now.val) ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  obtain ⟨rm, sh, sends, jobs⟩ := d
  obtain ⟨rfl, rfl, say, rfl⟩ := R
  have g : (toRoom r).Good := F.room
  have gs : (toShelf s).Good B := F.shelf
  unfold desk.room.Room.answer Desk.want
  rw [if_neg h1, if_neg h2, if_neg h3]
  simp only [uncurry_apply_pair]
  refine spec_bind (waiting_spec hP g p n) fun wt hw => ?_
  refine spec_bind (due_spec hP.toLawful w s.streams gs.streams.maps.1 p n wt a) fun u hu => ?_
  refine spec_bind (waits_spec w wt u false) fun j hj => ?_
  rw [← hw, show (toShelf s).streams.due p (toName n) (wt.map toAsked) (toAsked a) = toAsked u from hu.symm]
  obtain ⟨j, rfl, ej⟩ := Option.map_eq_some_iff.1 (show j.map toAsked = some (join (wt.map toAsked) (toAsked u)) from hj)
  rw [← ej]
  have pk : desk.room.PARKED.val = 256 := by simp [desk.room.PARKED]
  step as ⟨i, hi⟩
  have fr : decide (now < i) = true ↔ False ∨ now.val < since.val + 256 := by simp [hi, pk]
  have rest : ∀ x : desk.room.Room P, Desk.wait ⟨toRoom r, toShelf s, sends, out.jobs.val.map toCode⟩ (toChain H ch) p (toName n)
      (toAsked j) since.val now.val False = ⟨toRoom x, toShelf s, sends, out.jobs.val.map toCode⟩ →
      Reads x s out (Desk.wait ⟨toRoom r, toShelf s, sends, out.jobs.val.map toCode⟩ (toChain H ch) p (toName n)
        (toAsked j) since.val now.val False) := fun x hx => by rw [hx]; exact ⟨rfl, rfl, say, rfl⟩
  unfold desk.room.offer
  rw [bind_assoc_eq]
  refine spec_bind (allowed_spec (H := H) hP gs.maps.2.1 ch hk.lists.1 p n) fun al ha => ?_
  cases al
  · rw [if_pos fun z => Bool.false_ne_true (ha.2 z)]
    simp only [Bool.false_eq_true, if_false, bind_tc_ok, uncurry_apply_pair]
    exact spec_bind (wait_room w hP hk g gs p n j since _ now.val False fr sends _) fun x hx => ret (rest x hx)
  rw [if_neg (not_not.2 (ha.1 rfl)), if_pos rfl]
  refine spec_bind (offer_spec gs.maps.1 n) ?_
  rintro ⟨held, ready⟩ ⟨e1, e2⟩
  dsimp only at e1 e2
  simp only [uncurry_apply_pair, ← e1, ← e2]
  cases ready with
  | some b =>
    have hb : Short b := by simpa [Short] using Shelf.ready_short gs e2.symm
    simp only [Option.map_some]
    refine spec_bind (serve_room w hP g gs F.ticks p n wt u b hb say F.sends) ?_
    rintro ⟨drew, r', s', out'⟩ ⟨k1, k2, k3, k4, k5⟩
    dsimp only at k1 k2 k3 k4 k5
    simp only [uncurry_apply_pair]
    cases drew
    · have q := k4.1 rfl
      rw [if_neg fun z => z.1 q] at k5
      rw [if_neg Bool.false_ne_true, if_pos q, ← k1, ← k5]
      have gs' : (toShelf s').Good B := k1 ▸ (gs.stream (.serve p (toName n) (bytes b.val) (toAsked u)) (by simpa [Call.Fits, Short] using hb) rfl).good
      exact spec_bind (wait_room (H := H) w hP hk (k5 ▸ g) gs' p n j since _ now.val False fr _ _) fun x hx =>
        ret (hx ▸ ⟨rfl, rfl, k2, by rw [k3]⟩)
    · have q : ¬ _ := fun z => Bool.noConfusion (k4.2 z)
      rw [if_pos rfl, if_neg q]
      refine ret ?_
      split_ifs with z
      · exact ⟨by rw [k5, if_pos ⟨q, z⟩], k1, k2, by rw [k3]⟩
      · exact ⟨by rw [k5, if_neg fun y => z y.2], k1, k2, by rw [k3]⟩
  | none =>
    cases held with
    | none => exact spec_bind (wait_room w hP hk g gs p n j since _ now.val False fr sends _) fun x hx => ret (rest x hx)
    | some b =>
      obtain ⟨k, dg⟩ := n
      simp only [Option.map_some, Option.map_none, uncurry_apply_pair, lift, bind_tc_ok]
      have jl : out.jobs.val.length < Usize.max := by have := F.jobs; simp at this; omega
      refine spec_bind (room_code (H := H) hP hk g gs p _ b out jl sends) ?_
      rintro ⟨r', out'⟩ ⟨k1, k2⟩
      dsimp only at k1 k2
      rw [piece_toName] at k2
      have g' : (toRoom r').Good := by
        rcases Desk.code_cases (toChain H ch) ⟨toRoom r, toShelf s, sends, out.jobs.val.map toCode⟩ p (toName (k, dg)).piece
          (bytes b.val) with e | ⟨x, -, y, -, nc, e⟩ <;> rw [k2] at e
        all_goals have er := congrArg Desk.room e
        all_goals dsimp only at er
        all_goals rw [er]
        exacts [g, Room.begun_good g _ nc]
      simp only [uncurry_apply_pair, k2]
      refine spec_bind (wait_room (H := H) w hP hk g' gs p (k, dg) j since true now.val True (by simp) sends
        (out'.jobs.val.map toCode)) fun x hx => ret ?_
      rw [hx]; exact ⟨rfl, rfl, k1 ▸ say, rfl⟩

theorem room_want (w : Words64) (hP : Peers c o) (hk : Known ch) (R : Reads r s out d) (F : Fine B 1 d) (p : P) (n : RName)
    (a : RAsked) (since now : U64) (hs : since.val < 2 ^ 63) : desk.room.Room.want c o r s ch (p, n) (a, since, now) out ⦃ x =>
      Reads x.1 x.2.1 x.2.2 (d.want (toChain H ch) p (toName n) (toAsked a) since.val now.val) ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have ans := answer_spec (H := H) w hP hk R F p n a since now hs
  have sl : out.sends.val.length < Usize.max := by have := F.sends; rw [saysTo_length R.2.2.1]; omega
  obtain ⟨k, dg⟩ := n
  obtain ⟨pl, ct, ag⟩ := a
  have e5 : k &&& ~~~streams.SHARD > streams.BLOCK ↔ 5 < (toName (k, dg)).piece.kind := by
    rw [← piece_toName, kind_toName, gt_iff_lt, UScalar.lt_equiv, kinds.2.2.2.2.2.1]
  have e6 : k &&& ~~~streams.SHARD = streams.BLOCK ↔ (toName (k, dg)).piece.kind = 5 := by
    rw [← piece_toName, kind_toName, UScalar.eq_equiv, kinds.2.2.2.2.2.1]
  have e0 : ct = 0#u8 ↔ (toAsked (pl, ct, ag)).count = 0 := by rw [UScalar.eq_equiv]; rfl
  unfold desk.room.Room.want
  simp only [uncurry_apply_pair, lift, bind_tc_ok, e5, e6, e0, hP.clone, bytes.bytes.Bytes.new]
  split_ifs with h1 h3 h5
  · exact ret (by rw [Desk.want, if_pos h1]; exact R)
  · refine spec_bind (leave_spec hP (R.1 ▸ F.room) p _) ?_
    rintro ⟨_, r'⟩ ⟨hr, -⟩
    refine spec_bind (alloc.vec.Vec.push_spec _ _ sl) fun v hv => ret ?_
    rw [Desk.want, if_neg h1, if_neg fun z => absurd z.2.1 (by omega), if_pos h3]
    exact ⟨R.1 ▸ hr, R.2.1, saysTo_push R.2.2.1 rfl hv, R.2.2.2⟩
  · refine spec_bind (holds_spec (R.2.1 ▸ F.shelf.maps.1) _) fun b hb => ?_
    rw [piece_toName, R.2.1] at hb
    cases b
    · have nh : ¬ _ := fun z => Bool.false_ne_true (hb.2 z)
      rw [if_neg Bool.false_ne_true]
      refine spec_bind (alloc.vec.Vec.push_spec _ _ sl) fun v hv => ret ?_
      rw [Desk.want, if_neg h1, if_pos ⟨h5, Nat.pos_of_ne_zero h3, nh⟩]
      exact ⟨R.1, R.2.1, saysTo_push R.2.2.1 rfl hv, R.2.2.2⟩
    · rw [if_pos rfl]
      exact ans h1 (fun z => z.2.2 (hb.1 rfl)) h3
  · exact ans h1 (fun z => h5 z.1) h3

theorem again_spec (w : Words64) (hP : Peers c o) (hk : Known ch) (R : Reads r s out d) (F : Fine B 1 d) (p : P) (n : RName)
    (now : U64) : desk.room.Room.again c o r s ch (p, n) now out ⦃ x =>
      Reads x.1 x.2.1 x.2.2 (d.again (toChain H ch) p (toName n) now.val) ⦄ := by
  unfold desk.room.Room.again Desk.again
  simp only [uncurry_apply_pair]
  refine spec_bind (leave_spec hP (R.1 ▸ F.room) p n) ?_
  rintro ⟨x, r'⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  rw [R.1] at h1 h2
  rw [← h2]
  rcases x with _ | ⟨a, since⟩
  · refine ret ⟨h1.trans (show _ = d.room from ?_), R.2⟩
    unfold Room.leave
    cases e : look d.room.parked p with
    | none => rfl
    | some m =>
      have : look m (toName n) = none := by simpa [Room.waiting, e] using h2.symm
      simp only [Option.map_some, Option.getD_some, erase_of_none this, put_same F.room.maps.1 e]
  · exact room_want (d := { d with room := d.room.leave p (toName n) }) w hP hk ⟨h1, R.2⟩
      ⟨Room.leave_good F.room .., F.shelf, F.ticks, F.early.leave _ _, F.sends, F.jobs⟩ p n a since now (F.early.waiting h2.symm)

theorem room_free (hP : Peers c o) (hk : Known ch) (gs : (toShelf s).Good B) (p : P) (dn n : RName) :
    desk.room.Room.free c o r (s, ch) p dn n ⦃ b => b = true ↔ (toName n).IsShard ∧ (toName n).piece.lane = (toName dn).lane ∧
      (toName n).piece ≠ toName dn ∧ ¬ (toRoom r).Codes (toName n).piece ∧ (toShelf s).Uncoded (toName n).piece ∧
        (toShelf s).Allowed (toChain H ch) p (toName n) ⦄ := by
  obtain ⟨k, dg⟩ := n
  unfold desk.room.Room.free
  simp only [uncurry_apply_pair, lift, bind_tc_ok, bne_iff_ne, ← isShard_iff k dg, name_ne, piece_toName, decide_eq_true_eq]
  by_cases h1 : (toName (k, dg)).IsShard <;> simp only [h1, if_true, if_false]
  · refine spec_bind (lane_spec _) fun l hl => spec_bind (lane_spec dn) fun l' hl' => ?_
    rw [piece_toName] at hl
    simp only [UScalar.eq_equiv, hl, hl']
    by_cases h2 : (toName (k, dg)).piece.lane = (toName dn).lane <;> simp only [h2, if_true, if_false]
    on_goal 1 => by_cases h3 : (toName (k, dg)).piece ≠ toName dn <;> [rw [if_pos h3]; rw [if_neg h3]]
    · refine spec_bind (codes_spec r _) fun b hb => ?_
      rw [piece_toName] at hb
      cases b
      · rw [if_neg Bool.false_ne_true]
        refine spec_bind (uncoded_spec gs.maps.1 _) fun u hu => ?_
        rw [piece_toName] at hu
        cases u
        · exact ret (by simp [← hu])
        · rw [if_pos rfl]
          exact spec_mono (allowed_spec (H := H) hP gs.maps.2.1 ch hk.lists.1 p _) fun y hy => by
            simp [hy, h3, ← hb, ← hu]
      · exact ret (by simp [← hb])
    · exact ret (by simp [h3])
    · exact ret (by simp)
  · exact ret (by simp)

theorem room_next (hP : Peers c o) (hk : Known ch) (R : Reads r s out d) (F : Fine B 0 d) (p : P) (dn : RName) :
    desk.room.Room.next c o r (s, ch) p dn ⦃ x => x.map toName = d.next (toChain H ch) p (toName dn) ⦄ := by
  have big := Rust.usize_big
  have g : (toRoom r).Good := R.1 ▸ F.room
  unfold desk.room.Room.next desk.room.Room.next_loop Desk.next
  simp only [uncurry_apply_pair, ← R.1, ← R.2.1]
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec RName => v.val.map toName = ((look (toRoom r).parked p).getD []).map (·.1)) ?_
    fun v hv => ?_
  · unfold desk.room.Room.names
    rw [get_eq _ _ hP.peer (r_parked g), bind_tc_ok, look_parked]
    cases hf : found id r.parked p with
    | none => exact ret rfl
    | some m =>
      exact spec_mono (keys_spec _ (fun _ => rfl) m (by have := (room_of g hf).2; omega)) fun v hv => by
        simp [hv, toWaiting, ChainStreams.read]
  rw [← hv]
  refine index_fold _ (Option.map toName) (fun a y => first (fun n : Name => decide (n.IsShard ∧ n.piece.lane = (toName dn).lane ∧
      n.piece ≠ toName dn ∧ ¬ (toRoom r).Codes n.piece ∧ (toShelf s).Uncoded n.piece ∧ (toShelf s).Allowed (toChain H ch) p n))
      id a (toName y.1)) (fun _ _ => True) _ v.val _ (by simp) _ trivial ?_ ?_
  · intro i it it' x hi e _
    simp only [desk.room.Room.next_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    cases x with
    | some z => exact ret ⟨_, rfl, by simp [first], trivial⟩
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, if_true]
      have ix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice RName) v i = ok v.val[i.val] := by
        obtain ⟨y, ey, hy⟩ := spec_imp_exists (show alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice RName) v i
          ⦃ y => y = v.val[i.val] ⦄ by step as ⟨y, hy⟩; exact hy)
        rw [ey, hy]
      simp only [ix, bind_tc_ok]
      refine spec_bind (room_free (H := H) (r := r) hP hk (R.2.1 ▸ F.shelf) p dn _) fun b hb => ?_
      simp only [first, decide_eq_true_eq, id]
      cases b
      · rw [if_neg Bool.false_ne_true, if_neg fun z => Bool.false_ne_true (hb.2 z.2)]; exact ret ⟨_, rfl, rfl, trivial⟩
      · rw [if_pos rfl, if_pos ⟨rfl, hb.1 rfl⟩]; exact ret ⟨_, rfl, rfl, trivial⟩
  · intro it it' x e hx _
    simp only [desk.room.Room.next_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine ret ⟨_, rfl, ?_⟩
    rw [hx, foldl_zipIdx (fun a y => first _ id a (toName y)), ← List.foldl_map, foldl_find]
    simp only [Option.map_none, Option.none_or, Option.map_id_fun, id]

theorem go_on_spec (w : Words64) (hP : Peers c o) (hk : Known ch) (R : Reads r s out d) (F : Fine B 2 d) (p : P) (dn : RName)
    (now : U64) : desk.room.Room.go_on c o r s ch (p, dn) now out ⦃ x => Reads x.1 x.2.1 x.2.2
      ((d.next (toChain H ch) p (toName dn)).elim id (fun n d => d.again (toChain H ch) p n now.val)
        (d.again (toChain H ch) p (toName dn).shard now.val)) ⦄ := by
  unfold desk.room.Room.go_on
  simp only [uncurry_apply_pair]
  refine spec_bind (room_next (H := H) hP hk R (F.mono (by omega)) p dn) fun x hx => ?_
  obtain ⟨k, dg⟩ := dn
  simp only [uncurry_apply_pair, lift, bind_tc_ok, ← hx, ← shard_toName]
  refine spec_bind (again_spec (H := H) w hP hk R (F.mono (by omega)) p _ now) ?_
  rintro ⟨r', s', out'⟩ R'
  cases x with
  | none => exact ret R'
  | some n => exact again_spec w hP hk R' (F.again (k := 1) ..) p n now

theorem waiters_spec (w : Words64) (hP : Peers c o) (g : (toRoom r).Good) (hl : r.parked.items.length < 2 ^ 40) (p : P) (n : RName) :
    desk.room.Room.waiters c o r p n ⦃ v =>
      v.val = ((toRoom r).parked.filter fun x => x.1 = p ∨ (look x.2 (toName n)).isSome).map (·.1) ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  unfold desk.room.Room.waiters desk.room.Room.waiters_loop
  simp only [BTreeMap.iter, bind_tc_ok]
  refine iter_loop _ (fun l (v : alloc.vec.Vec P) => (∀ x ∈ l, x ∈ r.parked.items) ∧ v.val.length + l.length < 2 ^ 40 ∧
      v.val ++ ((l.map fun x => (x.1, toWaiting x.2)).filter fun x => x.1 = p ∨ (look x.2 (toName n)).isSome).map (·.1) =
        ((toRoom r).parked.filter fun x => x.1 = p ∨ (look x.2 (toName n)).isSome).map (·.1)) _ _ _
    ⟨fun _ => id, by simpa using hl, rfl⟩ ?_ ?_
  · rintro ⟨q, m⟩ l v ⟨h0, h1, h2⟩
    simp only [List.length_cons] at h1
    have h0' : ∀ x ∈ l, x ∈ r.parked.items := fun x hx => h0 x (by simp [hx])
    simp only [desk.room.Room.waiters_loop.body, next_cons, bind_tc_ok, uncurry_apply_pair, hP.eq, hP.clone, decide_eq_true_eq,
      contains_eq _ _ reads_name (room_mem g (h0 (q, m) (by simp))).1]
    have yes : (q = p ∨ (look (toWaiting m) (toName n)).isSome) →
        (do let out1 ← alloc.vec.Vec.push v q; ok (ControlFlow.cont ((⟨l⟩ : Iter P Waiting), out1))) ⦃
          (z : ControlFlow (Iter P Waiting × alloc.vec.Vec P) (alloc.vec.Vec P)) => ∃ x', z = .cont (⟨l⟩, x') ∧
          (∀ x ∈ l, x ∈ r.parked.items) ∧ x'.val.length + l.length < 2 ^ 40 ∧
          x'.val ++ ((l.map fun x => (x.1, toWaiting x.2)).filter fun x => x.1 = p ∨ (look x.2 (toName n)).isSome).map (·.1) =
            ((toRoom r).parked.filter fun x => x.1 = p ∨ (look x.2 (toName n)).isSome).map (·.1) ⦄ := fun y => by
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun u hu => ret ⟨_, rfl, h0', by simp [hu]; omega, ?_⟩
      rw [← h2, List.map_cons, List.filter_cons_of_pos (by simpa using y), hu]; simp
    split_ifs with a b
    · exact yes (.inl a)
    · exact yes (.inr b)
    · refine ret ⟨_, rfl, h0', by omega, ?_⟩
      rw [← h2, List.map_cons, List.filter_cons_of_neg (by simpa using ⟨a, by simpa [toWaiting] using b⟩)]
  · rintro v ⟨-, -, h2⟩
    simp only [desk.room.Room.waiters_loop.body, next_nil, bind_tc_ok, uncurry_apply_pair]
    exact ret ⟨_, rfl, by simpa using h2⟩

theorem room_coded (w : Words64) (hP : Peers c o) (hk : Known ch) (g : (toRoom r).Good) (sm : (toRoom r).Small)
    (gs : (toShelf s).Good B) (ss : (toShelf s).Small) (p : P) (n : RName) (b : Slice U8) (now : U64) (hb : Short b) :
    desk.room.Room.coded c o r s ch (p, n, b) now ⦃ x => Reads x.2.1 x.2.2 x.1
      (Desk.coded { room := toRoom r, shelf := toShelf s } (toChain H ch) p (toName n) (bytes b.val) now.val) ⦄ := by
  have len : r.parked.items.length < 2 ^ 40 := by simpa [toRoom] using sm.1
  unfold desk.room.Room.coded desk.room.Room.coded_loop Desk.coded
  simp only [uncurry_apply_pair, hP.clone, bind_tc_ok]
  refine spec_bind (lane_spec n) fun l hl => ?_
  obtain ⟨m, e, hm⟩ := remove_eq core.core.clone.CloneGlobal _ hP.toLawful.byLane (r_coding g) (p, l)
  rw [show byLane (p, l) = toLex (p, (toName n).lane) by rw [← hl]; rfl] at hm
  erw [e]
  simp only [bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (fragment_spec gs n b hb) fun s' hs' => ?_
  obtain ⟨k, dg⟩ := n
  have er : toRoom { r with coding := m } = { toRoom r with coding := erase (toRoom r).coding (toLex (p, (toName (k, dg)).lane)) } := by
    rw [with_coding (r := r) m, hm]; rfl
  simp only [uncurry_apply_pair, lift, bind_tc_ok, desk.room.Out.new]
  refine spec_bind (waiters_spec (r := { r with coding := m }) w hP (er ▸ Room.done_good g _) len p _) fun v hv => ?_
  rw [shard_toName, er] at hv
  dsimp only at hv
  rw [← hv]
  have vl : v.val.length < 2 ^ 40 := by
    rw [hv, List.length_map]; exact lt_of_le_of_lt (List.length_filter_le ..) sm.1
  generalize hd : ({ room := { toRoom r with coding := erase (toRoom r).coding (toLex (p, (toName (k, dg)).lane)) }
                     shelf := (toShelf s).fragment (toName (k, dg)) (bytes b.val) } : Desk P) = d0
  generalize hf : (fun (d : Desk P) q => (d.next (toChain H ch) q (toName (k, dg))).elim id
    (fun n d => d.again (toChain H ch) q n now.val) (d.again (toChain H ch) q (toName (k, dg)).shard now.val)) = f
  refine Rust.index_loop _ (fun i (x : desk.room.Room P × desk.shelf.Shelf P × desk.room.Out P) =>
      Reads x.1 x.2.1 x.2.2 ((v.val.take i).foldl f d0) ∧ Fine B (2 * (v.val.length - i)) ((v.val.take i).foldl f d0)) _ _ _ _
    (by simp) ?_ ?_ ?_
  · subst hd
    exact ⟨⟨er, hs'.1, rfl, rfl⟩, Room.done_good g _, hs'.2,
      (Shelf.fragment_keeps gs _ (b := bytes b.val) (by simpa [Short] using hb)).ticks.trans_lt ss.2.2.1, sm.2, by simp; omega, by simp; omega⟩
  · rintro i it it' ⟨r', s'', out'⟩ hi e ⟨R, F⟩
    have hi : i.val < v.val.length := by simpa using hi
    simp only [desk.room.Room.coded_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (show alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice P) v i ⦃ y => y = v.val[i.val] ⦄ by
      step as ⟨y, hy⟩; exact hy) fun t ht => ?_
    refine spec_bind (go_on_spec (H := H) w hP hk R (F.mono (by omega)) t (k, dg) now) ?_
    rintro ⟨r2, s2, out2⟩ R2
    refine ret ⟨_, rfl, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hi, ← ht, Option.toList_some, List.foldl_concat]
    subst hf
    refine ⟨R2, Fine.keeps (j := 2) (F.mono (by omega)) (Desk.goOn_keeps _ F.room F.shelf ..) ?_⟩
    dsimp only
    cases Desk.next _ (toChain H ch) t (toName (k, dg)) with
    | none => exact F.early.again _ _ _ _
    | some y => exact (F.early.again _ _ _ _).again _ _ _ _
  · rintro it it' ⟨r', s'', out'⟩ e ⟨R, -⟩
    simp only [desk.room.Room.coded_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact ret ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at R⟩

theorem retry_all_spec (w : Words64) (hP : Peers c o) (hk : Known ch) (R : Reads r s out d) (p : P) (m : Waiting) {k : ℕ}
    (F : Fine B (m.items.length + k) d) (hm : ∀ y ∈ m.items, y.2.2.val < 2 ^ 63) (now : U64) :
    let e := ((toWaiting m).map (p, ·)).foldl (fun d y => d.want (toChain H ch) y.1 y.2.1 y.2.2.1 y.2.2.2 now.val) d
    desk.room.Room.retry_all c o r s ch (p, m) now out ⦃ x => Reads x.1 x.2.1 x.2.2 e ∧ Fine B k e ⦄ := by
  intro e
  unfold desk.room.Room.retry_all desk.room.Room.retry_all_loop
  simp only [uncurry_apply_pair, BTreeMap.iter, bind_tc_ok]
  refine iter_loop _ (fun l (x : desk.room.Room P × desk.shelf.Shelf P × desk.room.Out P) => (∀ y ∈ l, y.2.2.val < 2 ^ 63) ∧
      ∃ t, Reads x.1 x.2.1 x.2.2 t ∧ Fine B (l.length + k) t ∧
        l.foldl (fun d y => d.want (toChain H ch) p (toName y.1) (toAsked y.2.1) y.2.2.val now.val) t = e) _ _ _
    ⟨hm, d, R, F, by simp only [e, toWaiting, ChainStreams.read, List.foldl_map]; rfl⟩ ?_ ?_
  · rintro ⟨n, a, since⟩ l ⟨r', s', out'⟩ ⟨h0, t, Rt, Ft, et⟩
    simp only [desk.room.Room.retry_all_loop.body, next_cons, bind_tc_ok, uncurry_apply_pair]
    have hs := h0 (n, a, since) (by simp)
    refine spec_bind (room_want (H := H) w hP hk Rt (Ft.mono (by simp; omega)) p n a since now hs) ?_
    rintro ⟨r2, s2, out2⟩ R2
    exact ret ⟨_, rfl, fun y hy => h0 y (by simp [hy]), _, R2, Fine.want (Ft.mono (by simp; omega)) _ _ _ _ hs _, et⟩
  · rintro ⟨r', s', out'⟩ ⟨-, t, Rt, Ft, et⟩
    simp only [desk.room.Room.retry_all_loop.body, next_nil, bind_tc_ok, uncurry_apply_pair]
    rw [show t = e from et] at Rt Ft
    exact ret ⟨_, rfl, Rt, by simpa using Ft⟩

theorem retry_spec (w : Words64) (hP : Peers c o) (hk : Known ch) (g : (toRoom r).Good) (sm : (toRoom r).Small)
    (gs : (toShelf s).Good B) (ss : (toShelf s).Small) (now : U64) : desk.room.Room.retry c o r s ch now ⦃ x =>
      Reads x.2.1 x.2.2 x.1 (Desk.retry { room := toRoom r, shelf := toShelf s } (toChain H ch) now.val) ⦄ := by
  have len : r.parked.items.length < 2 ^ 40 := by simpa [toRoom] using sm.1
  unfold desk.room.Room.retry desk.room.Room.retry_loop Desk.retry
  simp only [core.mem.take, BTreeMapKVGlobal.Insts.CoreDefaultDefault.default, BTreeMap.iter, bind_tc_ok, uncurry_apply_pair,
    desk.room.Out.new, List.foldl_flatMap]
  refine iter_loop _ (fun l (x : desk.room.Room P × desk.shelf.Shelf P × desk.room.Out P) => (∀ y ∈ l, y ∈ r.parked.items) ∧
      ∃ t, Reads x.1 x.2.1 x.2.2 t ∧ Fine B (260 * l.length) t ∧
        l.foldl (fun d y => ((toWaiting y.2).map (y.1, ·)).foldl
          (fun d y => d.want (toChain H ch) y.1 y.2.1 y.2.2.1 y.2.2.2 now.val) d) t =
        (toRoom r).parked.foldl (fun d y => (y.2.map (y.1, ·)).foldl
          (fun d y => d.want (toChain H ch) y.1 y.2.1 y.2.2.1 y.2.2.2 now.val) d)
          { room := { toRoom r with parked := [] }, shelf := toShelf s }) _ _ _
    ⟨fun _ => id, { room := { toRoom r with parked := [] }, shelf := toShelf s }, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨Room.emptied_good g, gs, ss.2.2.1, by simp [Early], by simp; omega, by simp; omega⟩,
      by simp only [toRoom, toWaiting, ChainStreams.read, List.foldl_map]; rfl⟩ ?_ ?_
  · rintro ⟨p, m⟩ l ⟨r', s', out'⟩ ⟨h0, t, Rt, Ft, et⟩
    simp only [desk.room.Room.retry_loop.body, next_cons, bind_tc_ok, uncurry_apply_pair]
    have hm := h0 (p, m) (by simp)
    have ml : m.items.length ≤ 260 := (room_mem g hm).2
    refine spec_bind (retry_all_spec (H := H) (k := 260 * l.length) w hP hk Rt p m (Ft.mono (by simp; omega))
      (fun y hy => sm.2 (p, toWaiting m) (List.mem_map.2 ⟨_, hm, rfl⟩) _ (List.mem_map.2 ⟨y, hy, rfl⟩)) now) ?_
    rintro ⟨r2, s2, out2⟩ ⟨R2, F2⟩
    exact ret ⟨_, rfl, fun y hy => h0 y (by simp [hy]), _, R2, F2, et⟩
  · rintro ⟨r', s', out'⟩ ⟨-, t, Rt, -, et⟩
    simp only [desk.room.Room.retry_loop.body, next_nil, bind_tc_ok, uncurry_apply_pair]
    exact ret ⟨_, rfl, et ▸ Rt⟩

theorem rooms (w : Words64) (hP : Peers c o) : Rooms H c o := by
  refine ⟨fun me => by simp [desk.room.Room.new, BTreeMapKVGlobal.new, toRoom], by simp [desk.room.Out.new],
    fun B r s ch hk g sm gs ss => ⟨fun p n a since now out sends jobs hs R hl => ?_, fun p n b turn now hb => ?_, fun now => ?_,
      room_close w hP g sm.1⟩⟩
  · have k := Desk.want_keeps (d := ⟨toRoom r, toShelf s, sends, jobs⟩) (toChain H ch) g gs p (toName n) (toAsked a) since.val now.val
    exact spec_mono (room_want w hP hk R ⟨g, gs, ss.2.2.1, sm.2, by dsimp only; omega, by dsimp only; omega⟩ p n a since now hs)
      fun x hx => ⟨hx, k.room, k.shelf.good⟩
  · have k := Desk.coded_keeps (d := { room := toRoom r, shelf := toShelf s }) (toChain H ch) g gs p (toName n)
      (b := bytes b.val) (by simpa [Short] using hb) now.val
    obtain ⟨i, dg⟩ := n
    have e3 : i < streams.TABLE ↔ i.val < 3 := by rw [UScalar.lt_equiv, kinds.2.2.2.1]
    have et : (turn != r.turn) = true ↔ turn.val ≠ (toRoom r).turn := by rw [bne_iff_ne, ne_eq, UScalar.eq_equiv]; rfl
    unfold desk.room.Room.made desk.room.Room.ended
    simp only [uncurry_apply_pair, e3]
    by_cases q : i.val < 3 ∧ turn.val ≠ (toRoom r).turn
    · rw [show Desk.made { room := toRoom r, shelf := toShelf s } (toChain H ch) p (toName (i, dg)) (bytes b.val) turn.val now.val = _
        from if_pos q, if_pos q.1, bind_tc_ok, if_pos (et.2 q.2)]
      simp only [desk.room.Out.new, bind_tc_ok]
      exact ret ⟨⟨rfl, rfl, by simp [SaysTo], by simp⟩, g, gs⟩
    · rw [show Desk.made { room := toRoom r, shelf := toShelf s } (toChain H ch) p (toName (i, dg)) (bytes b.val) turn.val now.val = _
        from if_neg q]
      refine spec_bind (Pₘ := fun y => y = false) ?_ ?_
      · split_ifs with q3
        · exact ret (Bool.eq_false_iff.2 fun z => q ⟨q3, et.1 z⟩)
        · exact ret rfl
      rintro _ rfl
      simp only [Bool.false_eq_true, if_false]
      exact spec_mono (room_coded w hP hk g sm gs ss p (i, dg) b now hb) fun x hx => ⟨hx, k.room, k.shelf.good⟩
  · have k := Desk.retry_keeps (d := { room := toRoom r, shelf := toShelf s }) (toChain H ch) g gs now.val
    exact spec_mono (retry_spec w hP hk g sm gs ss now) fun x hx => ⟨hx, k.room, k.shelf.good⟩
end Refine.ChainDesk

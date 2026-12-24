import Refine.MoulinHelped.Proof.Channel.Split
import Refine.MoulinHelped.Proof.Reshare.Parts
import Refine.MoulinHelped.Proof.Task.Start
open Common Refine.Moulin MoulinMajority MoulinHelped
/-! # The messages of rounds 2 to 5 -/
set_option maxRecDepth 4000
noncomputable section
namespace Refine.Helped.Reshare
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open moulin_helped.reshare (Reshare)
variable {G : Setup} {X : Tables} {role : Role} {p : Fixed G} {s : Reshare} {H : Here G}

def Shares (p : Fixed G) (s : Reshare) (H : Here G) : Prop := H.l.party ∈ H.l.task.parties → HoldsBoth s.held (5912, 2608) p.share
/-- A new party holds its points of the deal, which keep reads as masks and as values of the test. -/
def Masks (role : Role) (s : Reshare) (keep : OutputShares) : Prop := role = .live → ∃ y, HoldsBoth s.held (5976, 2736) y ∧
  keep .keyMask = cut (5912, 2608) y ∧ keep .tagTest = skip (5912, 2608) y
abbrev formA : Form := [(false, 5912), (true, 2608)]
abbrev formB : Form := [(false, 16), (true, 32)]
theorem slimA : Slim formA := ⟨by simp, by simp⟩
theorem slimB : Slim formB := ⟨by simp, by simp⟩
theorem cut_side (b : Bool) (m z k) : half b (cut m z k) = if k < side b m then half b (z k) else 0 := half_cut b m z k
theorem cat_side (b : Bool) (m x y k) : half b (cat m x y k) = if k < side b m then half b (x k) else half b (y (k - side b m)) := half_cat b m x y k
theorem skip_side (b : Bool) (m z k) : half b (skip m z k) = half b (z (side b m + k)) := half_skip b m z k
theorem plain_other : ∀ y, Step.other ≠ .testValue y := nofun
theorem plain_lock : ∀ y, Step.commit ≠ .testValue y := nofun

/-- The state after the first reply, with the pair keys. -/
theorem Base.opened (h : Base X role p false s H) (h0 : H.l.n = 0) {x : Cut G} {common pv : Bytes} (hx : H.l.cut common pv = some x) (o : Host)
    {s' : Reshare} (hc : ChannelIs role true 0 s'.ch (H.afterAt X o x common)) (ht : s'.task = s.task) (hn : s'.next = s.next) :
    Base X role p true s' (H.afterAt X o x common) := by
  have k := took_afterAt X H o x common
  have kf (j) := keys_first X h.sound h.ch.member h0 h.plain.2 hx o j
  generalize H.afterAt X o x common = H1 at *
  have e : H1.l.parts = H.l.parts ∧ H1.l.start = H.l.start ∧ H1.l.attempts = H.l.attempts := by rw [k.link]; exact ⟨rfl, rfl, rfl⟩
  refine ⟨k.t.trans h.t, hc, by rw [k.t, e.1, ht]; exact h.task, by rw [e.2.1, e.2.2]; exact h.plain, hn ▸ h.next, by rw [k.t, k.party]; exact h.who,
    fun a j hj ne _ => ?_, fun a b => ?_, by rw [k.link]; exact h.long⟩
  · rw [k.t] at hj; rw [k.party] at ne
    have := kf j
    split_ifs at this with u
    exacts [this, this ▸ h.keys a j hj ne (.inr u)]
  · rw [k.t, k.party] at b
    have := kf H.l.party
    rw [if_neg (by
      have n : H.l.party ∉ H.l.task.parties := fun u => h.apart u b
      have nd := h.sound.nodup
      rw [h.t] at n nd ⊢
      simp only [greeted, if_neg n]; exact nd.not_mem_erase)] at this
    rw [k.party, this]; exact h.own a b
/-- Round 2: the deal. -/
theorem deal_ok (b : Base X role p true s H) (n1 : H.l.n = 1) (N : role = .live → H.Named X) {β : Type} {go : _ → _ → Result β} {Q : β → Prop}
    (k : ∀ own m, OwnIs role H true own → MessageIs X role (H.sent' (dealing H.l.task H.l.party)) ((dealing H.l.task H.l.party).body H.own) m → go own m ⦃ Q ⦄) :
    (do let (own, sent) ← deal.Deal.send (X := X.ext) theDeal s.ch; let f ← deal.Deal.field theDeal s.ch.group
        let m ← channel.single f sent; go own m) ⦃ Q ⦄ := by
  refine spec_bind (deal_send_spec b.ch (fun _ => rfl) (fun a => N (b.live a)) (b.deal (d := theDeal) rfl rfl)) fun ⟨own, e⟩ ⟨o1, m1⟩ => ?_
  refine spec_bind (deal_field_spec (b.deal (d := theDeal) rfl rfl) (l := (H.sent' (dealing H.l.task H.l.party)).l) rfl b.ch.group) fun f g => ?_
  exact spec_bind (message_one X (H := H.sent' (dealing H.l.task H.l.party)) (b := (dealing H.l.task H.l.party).body H.own) (show H.l.fields = _ by rw [fields_eq b.t b.plain.2, n1]; rfl) g fun r u => m1 _ _ rfl rfl rfl r u) fun m hm => k own m o1 hm
/-- Round 3: a new party's points of the deal. -/
theorem taken_ok (h : Base X role p true s H) (N : role = .live → H.Named X) (ho : OwnIs role H true s.own)
    {l : Link G} {d x common} (hd : LandedIs role l d x common) (ht : l.task = H.l.task) (hi : l.party = H.l.party) (hf : l.fields = [.deal true])
    (hh : H.handed = l.received x) (old : Bool) (e : old = decide (role ≠ .follower ∧ H.l.party ∈ H.l.task.partyList)) :
    (if old then ok s.held else deal.Deal.take (X := X.ext) theDeal s.ch s.own d 0#usize) ⦃ r =>
      if H.l.party ∈ H.l.task.parties then r = s.held else Masks role { s with held := r } (keepAt H p.share) ⦄ := by
  by_cases o : H.l.party ∈ H.l.task.parties
  · rw [if_pos (by simp [e, h.live_of_old o, mem_olds, o])]; exact (spec_ok _).2 ((if_pos o).mpr rfl)
  rw [if_neg (by simp [e, mem_olds, o])]
  refine spec_mono (deal_take_spec h.ch (fun _ => rfl) (fun a => N (h.live a)) (h.deal (d := theDeal) rfl rfl) ho hd ht hi 0#usize (by rw [hf]; rfl)
    fun j _ => by rw [hh]) fun r hr => ?_
  rw [if_neg o]
  intro lv
  rw [if_pos ⟨by simp [lv], by rw [h.parties, if_pos rfl]; exact mem_news.2 (h.side.resolve_left o)⟩,
    show H.l.task.plan.count H.l.task true = (5976, 2736) by rw [h.t]; rfl] at hr
  exact ⟨_, hr, by simp [keepAt, kept, o], by simp [keepAt, kept, o]⟩
theorem dealt_ok (h : Base X role p false s H) (h2 : H.l.n = 2) {β : Type} {go : _ → Result β} {Q : β → Prop}
    (k : ∀ m, MessageIs X role (H.sent' (locking H.l.task)) ((locking H.l.task).body H.own) m → go m ⦃ Q ⦄) :
    (do let i ← group.Group.size s.ch.group; let all ← group.span 0#usize i
        let f ← wire.Field.new s.ch.group .Echo (Array.make 5#usize [100#u8, 101#u8, 97#u8, 108#u8, 116#u8]).to_slice all.deref all.deref
          (Std.Array.empty pack.Vector).to_slice
        let m ← channel.single f (alloc.vec.Vec.new U8); go m) ⦃ Q ⦄ := by
  refine spec_bind h.ch.group.size_spec fun i ei => spec_bind (all_spec h.ch.group ei) fun all ea => ?_
  refine spec_bind (new_echo (l := (H.sent' (locking H.l.task)).l) (w := "dealt") h.ch.group (by decide +kernel : _ = text "dealt" ++ []) (by rwa [deref_val])
    (fun _ u => u) h.sound.nodup (by rwa [deref_val]) no_forms) fun f hf => ?_
  exact spec_bind (message_one X (H := H.sent' (locking H.l.task)) (b := (locking H.l.task).body H.own) (show H.l.fields = _ by rw [fields_eq h.t h.plain.2, h2]; rfl) hf fun _ _ => by
    show _ = MoulinHelped.pack (Field.entry _ _ _) _; rw [echo_entry]; rfl) k
/-- Round 4: the two sums. -/
theorem sums_ok (h : Base X role p false s H) (N : role = .live → H.Named X) (h3 : H.l.n = 3) (ho : OwnIs role H true s.own) (hs : Shares p s H)
    (hm : H.l.party ∉ H.l.task.parties → Masks role s (keepAt H p.share)) {l : Link G} (hl : l.task = H.l.task) :
    Reshare.sums (X := X.ext) s ⦃ m => ∃ c₀ c₁, ∃ e₀ e₁ : alloc.vec.Vec U8, m.1.val = [c₀, c₁] ∧ m.2.val = [e₀, e₁] ∧
      List.Forall₂ (FieldIs l) m.1.val (twoSums l.task formA formB) ∧ (role = .live → let y := sumOf H.l.task H.l.party p.ρ (keepAt H p.share)
        if H.l.party ∈ H.l.task.parties then bytes e₀.val = MoulinHelped.pack formA y else bytes e₁.val = MoulinHelped.pack formB (skip (5912, 2608) y)) ⦄ := by
  have g := h.ch.group
  unfold Reshare.sums
  refine spec_bind g.olds_spec fun o eo => spec_bind g.news_spec fun nw en => ?_
  simp only [empty_eq, bind_tc_ok]
  refine spec_bind (h.ch.among (ls := H.l.task.partyList) (fun _ u => List.mem_append_left _ u) (ps := o.deref) (by rwa [deref_val])) fun u hu => ?_
  refine spec_bind (Pₘ := fun e : alloc.vec.Vec U8 × alloc.vec.Vec U8 => role = .live → let y := sumOf H.l.task H.l.party p.ρ (keepAt H p.share)
    if H.l.party ∈ H.l.task.parties then bytes e.1.val = MoulinHelped.pack formA y else bytes e.2.val = MoulinHelped.pack formB (skip (5912, 2608) y)) ?_ fun ⟨e₀, e₁⟩ he => ?_
  · rcases hh : s.held with ⟨g1, g2⟩
    by_cases c : H.l.party ∈ H.l.task.parties
    · have lv := h.live_of_old c
      rw [if_pos (by simp [hu, mem_olds, c, lv])]
      rw [OwnIs, if_pos ⟨by simp [lv], by rw [h.dealers]; exact mem_olds.2 c⟩] at ho
      have hk := hh ▸ hs c
      rcases hw : s.own with ⟨b1, b2⟩
      rw [hw] at ho
      simp only [uncurry_apply_pair, secret_deref, bind_tc_ok]
      refine spec_bind (old_term_spec (h := false) side_p h (N lv) c (by omega) g1.deref b1.deref (by rw [deref_val]; exact holdsIn_p.2 hk.1)
        (by rw [deref_val]; exact holdsIn_p.2 ho.1)) fun t1 u1 => ?_
      refine spec_bind (old_term_spec (h := true) side_q h (N lv) c (by omega) g2.deref b2.deref (by rw [deref_val]; exact holdsIn_q.2 hk.2)
        (by rw [deref_val]; exact holdsIn_q.2 ho.2)) fun t2 u2 => ?_
      refine spec_bind (join_spec (by simp [side]) (by simp [side]) u1 u2) fun r er => (spec_ok _).2 fun _ => ?_
      simp only [if_pos c, sumOf]
      refine er.trans ?_
      have n : H.l.party ∉ H.l.task.dealtTo true := by rw [h.parties, if_pos rfl, mem_news]; exact h.apart c
      have sd : H.l.task.padSet H.l.party = H.l.task.parties := by rw [Task.padSet, if_neg (h.apart c), h.t]; rfl
      refine (Byte.pack_cut (f := formA) _).symm.trans (congrArg (MoulinHelped.pack formA) (funext fun k => twin_ext fun b => ?_))
      show half b (cut (5912, 2608) _ k) = _
      rw [cut_side, cut_side]
      split
      · simp only [keepAt, kept, c, decide_true, if_true, ownRow, n, if_false, sd, Pi.add_apply, Pi.sub_apply, map_add, map_sub, cut_side, Pi.single_eq_same,
          Pi.single_eq_of_ne (show Output.part ≠ .pad from nofun), Pi.zero_apply, map_zero, if_pos ‹_›]
        ring
      · rfl
    rw [if_neg (by simp [hu, mem_olds, c])]
    refine spec_bind h.ch.is_party fun b hb => spec_bind (Pₘ := fun e : alloc.vec.Vec U8 => role = .live →
      bytes e.val = MoulinHelped.pack formB (skip (5912, 2608) (sumOf H.l.task H.l.party p.ρ (keepAt H p.share)))) ?_ fun e he => (spec_ok _).2 fun lv => by
        simp only [if_neg c]; exact he lv
    split
    swap
    · exact (spec_ok _).2 fun lv => by simp_all
    obtain rfl : role = .live := h.live (by simp_all)
    obtain ⟨y, ⟨y1, y2⟩, -, e2⟩ := hm c rfl
    rw [hh] at y1 y2
    have nw' := h.side.resolve_left c
    have l1 := (holdsIn_p.2 y1).length; have l2 := (holdsIn_q.2 y2).length
    have x1 := (skip_holds (h := false) (m := (5912, 2608)) (n := 64) (holdsIn_p.2 y1)).2
    have x2 := (skip_holds (h := true) (m := (5912, 2608)) (n := 128) (holdsIn_q.2 y2)).2
    rw [← e2] at x1 x2
    simp only [uncurry_apply_pair, secret_deref, bind_tc_ok, held_eq, held0, held1]
    step as ⟨s4, e4⟩
    refine spec_bind (new_term_spec (h := false) side_p h (N rfl) nw' (by omega) _ s4 (z := triples (keepAt H p.share)) (n := 16)
      (spec_mono (Tags.triples_p h.sound.wide (k := 8) (holdsIn_p.1 (e4 ▸ x1)) (by omega)) fun _ => holdsIn_p.2) (by omega)) fun t1 u1 => ?_
    step as ⟨s5, e5⟩
    refine spec_bind (new_term_spec (h := true) side_q h (N rfl) nw' (by omega) _ s5 (z := triples (keepAt H p.share)) (n := 32)
      (spec_mono (Tags.triples_q h.sound.wide (k := 8) (holdsIn_q.1 (e5 ▸ x2)) (by omega)) fun _ => holdsIn_q.2) (by omega)) fun t2 u2 => ?_
    refine spec_mono (join_spec (by simp) (by simp) u1 u2) fun r er => ?_
    refine er.trans ?_
    have sd : H.l.task.padSet H.l.party = H.l.task.receivers := if_pos nw'
    have sc (z : Vals) : skip (5912, 2608) (cat (5912, 2608) 0 z) = z := funext fun k => twin_ext fun b => by
      rw [skip_side, cat_side, if_neg (by omega), Nat.add_sub_cancel_left]
    rw [sumOf, if_neg c, sc, show ((16, 32) : ℕ × ℕ) = Form.span formB from rfl, Byte.pack_cut]
    simp [keepAt, kept, c, sd]
  simp only [held_eq, held0, held1, d_eq, dq_eq, bind_tc_ok, Std.lift, uncurry_apply_pair, show 2#usize * 8#usize = ok 16#usize from word_eq (by step*),
    show 2#usize * 16#usize = ok 32#usize from word_eq (by step*)]
  refine spec_bind (values_spec _) fun v hv => spec_bind (values_q_spec _) fun v1 hv1 => ?_
  refine spec_bind (plain_spec (l := l) (f := .sum l.task.partyList formA) (hl ▸ g) rfl rfl (by rw [deref_val, hl]; exact eo)
    fun _ _ => by simpa [ShapesAre, entryShape, ShapeIs] using ⟨hv, hv1⟩) fun c₀ h₀ => spec_bind (single_spec c₀ e₀) fun ⟨fs, es⟩ ⟨u1, u2⟩ => ?_
  simp only [uncurry_apply_pair]
  refine spec_bind (values_spec _) fun v2 hv2 => spec_bind (values_q_spec _) fun v3 hv3 => ?_
  refine spec_bind (plain_spec (l := l) (f := .sum l.task.receiverList formB) (hl ▸ g) rfl rfl (by rw [deref_val, hl]; exact en)
    fun _ _ => by simpa [ShapesAre, entryShape, ShapeIs] using ⟨hv2, hv3⟩) fun c₁ h₁ => ?_
  dsimp only at u1 u2
  step as ⟨fs', w1⟩
  step as ⟨es', w2⟩
  exact ⟨c₀, c₁, e₀, e₁, by simp [w1, u1], by simp [w2, u2], by rw [w1, u1]; exact .cons h₀ (.cons h₁ .nil), he⟩
theorem more_short {t : MoulinHelped.Task G} (h : t.receivers ≠ ∅) (keep : OutputShares) : Tags.Short t (moreOf · keep) := fun r => by
  simp only [Tags.countOf, if_true, if_neg h]; exact Tags.narrow_cut _
/-- Round 5: the test takes the new share and sends its first list. -/
theorem tested_ok (h : Base X role p false s H) {keep : OutputShares} (hm : Masks role s keep) {l : Link G} {d x common pv A} (D : SplitIs l d formA formB common)
    (hf : l.fields = [.sum A (formA ++ formB)]) (hc : l.cut common pv = some x) (l' : Link G) (w a c) (hi : H.l.party ∈ H.l.task.receivers) (h4 : H.l.n = 4) :
    Reshare.start_test s d ⦃ r => let ds := (l'.common x w a c).sum
      ∃ tt, r.2 = { s with held := r.2.held, test := some tt } ∧
        Tags.Listed X role keep H (Tags.listAt H.l.task H.l.party p.key.keyNo 7 (heldOf ds) (skip (5912, 2608) ds) moreOf 1 []) r.1 ∧
        Tags.TagIs H.l.task (role ≠ .follower) tt 7 (heldOf ds keep) (keep .tagTest) (skip (5912, 2608) ds) (moreOf · keep) 1 [] ⦄ := by
  unfold Reshare.start_test
  simp only [deal_none, bind_tc_ok]
  refine spec_bind (D.values side_p hf hc (n := 1#usize) (v := 0#usize) (cnt := 16) (by simp) rfl l' w a c) fun v hv =>
    spec_bind (D.values side_q hf hc (n := 1#usize) (v := 1#usize) (cnt := 32) (by simp) rfl l' w a c) fun v1 hv1 => spec_bind h.ch.is_party fun u hu => ?_
  generalize eds : (l'.common x w a c).sum = ds at *
  have S : Tags.PairIs (v, v1) (16, 32) (skip (5912, 2608) ds) := ⟨holdsIn_p.1 (hv.congr fun k _ => by simp [half_skip, Form.span, span]),
    holdsIn_q.1 (hv1.congr fun k _ => by simp [half_skip, Form.span, span])⟩
  refine spec_bind (Pₘ := fun tt => Tags.TagIs H.l.task (role ≠ .follower) tt 7 (heldOf ds keep) (keep .tagTest) (skip (5912, 2608) ds) (moreOf · keep) 0 []) ?_
    fun tt ht => spec_bind (Tags.test_start (of := p.key.keyNo) (x := heldOf ds) (more := moreOf) h.ch (h.inTest hi (by omega)) h4 (more_short h.new_ne keep) ht)
      fun ⟨m, tt'⟩ q => (spec_ok _).2 ⟨tt', rfl, q.1, q.2.1⟩
  split
  swap
  · exact spec_mono (Tags.new_spec fun r => by simp_all) fun tt ht => ht.1
  obtain ⟨y, ⟨y1, y2⟩, e1, e2⟩ := hm (h.live (by simp_all))
  rcases hh : s.held with ⟨g1, g2⟩
  rw [hh] at y1 y2
  simp only [uncurry_apply_pair, secret_deref, bind_tc_ok, LawfulMonad.bind_assoc, d_eq, dq_eq]
  refine spec_bind (D.values side_p hf hc (n := 0#usize) (v := 0#usize) (cnt := 5912) (by simp) rfl l' w a c) fun v3 hv3 =>
    spec_bind (parts_spec (h := false) (L := fpLaws) g1.deref v3.deref 8#usize (m := (5912, 2608)) (k := 56) (a := y) (b := ds)
      (by rw [deref_val]; exact holdsIn_p.2 y1) (by rw [deref_val]; exact hv3.congr fun k _ => by simp [half_skip, Form.span, eds])) fun ⟨a1, a2, a3⟩ ⟨p1, p2, p3⟩ => ?_
  simp only [uncurry_apply_pair]
  refine spec_bind (D.values side_q hf hc (n := 0#usize) (v := 1#usize) (cnt := 2608) (by simp) rfl l' w a c) fun v5 hv5 =>
    spec_bind (parts_spec (h := true) (L := fqLaws) g2.deref v5.deref 16#usize (m := (5912, 2608)) (k := 112) (a := y) (b := ds)
      (by rw [deref_val]; exact holdsIn_q.2 y2) (by rw [deref_val]; exact hv5.congr fun k _ => by simp [half_skip, Form.span, span, eds])) fun ⟨b1, b2, b3⟩ ⟨q1, q2, q3⟩ => ?_
  simp only [uncurry_apply_pair]
  have held (b : Bool) (k) (hk : k < side b (5912, 2608)) : half b ((y + ds) k) = half b (heldOf ds keep k) := by
    rw [heldOf, cut_side, if_pos hk, e1]; simp only [Pi.add_apply, map_add, cut_side]; rw [if_pos hk]
  have whole : cat (5912, 2608) (keep .keyMask) (keep .tagTest) = y := funext fun k => twin_ext fun b => by
    rw [e1, e2, cat_side, cut_side, skip_side]; split
    · rfl
    · congr 2; omega
  refine spec_mono (Tags.new_spec fun _ => ⟨⟨holdsIn_p.1 (p1.congr (held false)), holdsIn_q.1 (q1.congr (held true))⟩,
    ⟨holdsIn_p.1 (e2 ▸ p2), holdsIn_q.1 (e2 ▸ q2)⟩, S, ?_, by omega⟩) fun tt ht => ht.1
  rw [Tags.Dealt, if_neg h.new_ne]
  exact ⟨(5960, 2704), y, ⟨holdsIn_p.1 p3, holdsIn_q.1 q3⟩, fun r => by rw [moreOf, whole]⟩
end Refine.Helped.Reshare

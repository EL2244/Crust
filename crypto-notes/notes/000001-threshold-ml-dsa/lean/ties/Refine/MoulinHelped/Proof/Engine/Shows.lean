import Refine.MoulinHelped.Core.Proof.Field.RootsCode
import Refine.MoulinHelped.Proof.Deal.Spec
import Refine.MoulinHelped.Proof.Engine.At
import Refine.MoulinHelped.Proof.Engine.FoldSpec
import Refine.MoulinHelped.Proof.Prepare.Program
open Refine.Moulin Moulin MoulinMajority MoulinMajority.Check MoulinHelped
/-! # The engine's rounds: the deal, the squares, the signs, and a round of shows -/
noncomputable section
namespace Refine.Helped
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Eng Refine.Helped.Pts
variable {G : Setup} {X : Tables} {role : Role} {skew : ℕ} {ch : channel.Channel} {H : Here G} {e : engine.Engine}

/-- The sizes for which the engine's counts fit. -/
structure Plan.Small (P : Plan) (t : MoulinHelped.Task G) : Prop where
  (plain : t.slots = 0 ∧ t.receivers = ∅) (signs : 0 < P.signs ∧ P.signs ≤ 2 ^ 21) (products : 0 < P.products ∧ P.products ≤ 2 ^ 24)
  (kind : ∀ S key ρ, t ≠ .reshare S key ρ)
  (count : (P.count t false).1 ≤ 2 ^ 22 ∧ (P.count t true).1 ≤ 2 ^ 22 ∧ (P.count t true).2 ≤ 2 ^ 22)
/-- The engine before the deal's points come. -/
structure Undealt (e : engine.Engine) (P : Plan) : Prop where
  (sizes : SizesAre e.sizes P) (next : e.next_kept.val = P.firstKeptMask) (claim : e.claim = none)
  (waiting : (show alloc.vec.Vec U64 from e.work.relations.waiting).val = [])
theorem engine_new (s : engine.Sizes) {P : Plan} (h : SizesAre s P) : engine.Engine.new s ⦃ e => Undealt e P ⦄ := by
  unfold engine.Engine.new coins.Work.Insts.CoreDefaultDefault.default
  simp only [deal_none, secret_new, bind_tc_ok, empty_eq, bind_assoc_eq]
  refine spec_bind (Pₘ := fun _ => True) (by simp [secret.Secret.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]) fun _ _ => ?_
  refine spec_bind default_spec fun r hr => ?_
  obtain ⟨z, hz⟩ : ∃ z, extension.Ext.ZERO 8#usize field.Fp.Insts.Moulin_coreFieldScalar = ok z := by
    simp [extension.Ext.ZERO, extension.Ext.of, field.Fp.Insts.Moulin_coreFieldScalar, Array.update, Array.set]
  simp only [hz, bind_tc_ok]
  exact (spec_ok _).2 ⟨h, h.first, rfl, List.eq_nil_of_length_eq_zero (hr 0).waiting.length⟩
theorem dealers_eq {t : MoulinHelped.Task G} (h : ∀ S key ρ, t ≠ .reshare S key ρ) : t.dealers = (t.holders.sort (· ≤ ·)).take (2 * t.f + 1) := by
  cases t <;> first | rfl | exact absurd rfl (h _ _ _)
theorem new_eq {t : MoulinHelped.Task G} (h : ∀ S key ρ, t ≠ .reshare S key ρ) : t.receivers = ∅ := by
  cases t <;> first | rfl | exact absurd rfl (h _ _ _)
theorem entry_sum {H : Here G} (h : H.l.task.receivers = ∅) (b : Message G) (s f) : H.entryAt X b (.sum s f) = MoulinHelped.pack f b.sum := if_pos h
theorem count_eq (P : Plan) {t : MoulinHelped.Task G} (h : ∀ S key ρ, t ≠ .reshare S key ρ) : P.count t false = (P.signs + P.masks + 32 + 16 * P.k1 + 16 * P.k2, 16) ∧
    P.count t true = (P.kept + 8, P.keptModQ + 16) := by
  cases t <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl (h _ _ _)
theorem dealings_small {t : MoulinHelped.Task G} (s : Sound t) (hs : Plan.Small t.plan t) (b h : Bool) : side h (dealings t b) ≤ 2 ^ 21 := by
  have w : 2 ≤ t.width := by
    have := s.olds_pos; have := s.holders_ge hs.plain.2
    rw [Task.width, dealers_eq hs.kind, List.length_take, length_sort]; omega
  have p : ∀ n ≤ 2 ^ 22, ceilDiv n t.width ≤ 2 ^ 21 := fun n hn => by
    unfold ceilDiv
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 (by
      have : (2 ^ 21 + 1) * t.width = 2 ^ 21 * t.width + t.width := by ring
      have : 2 ^ 21 * 2 ≤ 2 ^ 21 * t.width := Nat.mul_le_mul_left _ w
      simp only [Nat.succ_eq_add_one]; omega))
  have := hs.count; have e := (count_eq t.plan hs.kind).1
  cases b <;> cases h <;> refine p _ ?_ <;> first | omega | (rw [e]; norm_num)
theorem engine_deals {t : MoulinHelped.Task G} (s : Sound t) (hs : Plan.Small t.plan t) (h : SizesAre e.sizes t.plan) : engine.Engine.deals e ⦃ a =>
    ∃ p q, a.val = [p, q] ∧ DealIs p t false ∧ DealIs q t true ⦄ := by
  obtain ⟨c0, c1⟩ := count_eq t.plan hs.kind
  have cn := hs.count; rw [c0, c1] at cn; dsimp only at cn
  have d : suite.D.val = 8 := by unfold suite.D; rfl
  have dq : suite.DQ.val = 16 := by unfold suite.DQ; rfl
  have h1 := h.signs; have h2 := h.masks
  have hk := h.kept
  obtain ⟨⟨x, y, exy⟩⟩ : Nonempty (∃ x y, e.sizes.kept.val = [x, y]) := ⟨List.length_eq_two.1 e.sizes.kept.property⟩
  rw [exy] at hk
  obtain ⟨hx, hy⟩ : x.val = t.plan.kept ∧ y.val = t.plan.keptModQ := by simpa [nats] using hk
  unfold engine.Engine.deals
  refine spec_bind (Eng.pieces_spec _ hs.products _ h.products) fun a ha => ?_
  obtain ⟨⟨u, v, euv⟩⟩ : Nonempty (∃ x y, a.val = [x, y]) := ⟨List.length_eq_two.1 a.property⟩
  rw [euv] at ha
  obtain ⟨hu, hv⟩ : u.val = t.plan.k1 ∧ v.val = t.plan.k2 := by simpa using ha
  step as ⟨k1, e1⟩; step as ⟨k2, e2⟩
  simp only [euv, List.getElem_cons_zero, List.getElem_cons_succ] at e1 e2
  subst e1 e2
  step as ⟨i, hi⟩; step as ⟨i1, g1⟩; step as ⟨i2, g2⟩; step as ⟨i3, g3⟩; step as ⟨i4, g4⟩; step as ⟨i5, g5⟩; step as ⟨i6, g6⟩
  step as ⟨i7, g7⟩
  simp only [exy, List.getElem_cons_zero] at g7
  subst g7
  step as ⟨i8, g8⟩; step as ⟨i9, g9⟩
  simp only [exy, List.getElem_cons_zero, List.getElem_cons_succ] at g9
  subst g9
  step as ⟨i10, g10⟩
  refine ⟨_, _, rfl, ⟨rfl, ?_, dealings_small s hs false, hs.plain.1, .inr hs.plain.2⟩, rfl, ?_, dealings_small s hs true, hs.plain.1, .inl rfl⟩
  · rw [c0]; show [i6.val, suite.DQ.val] = _; rw [d] at g5; simp only [List.cons.injEq, and_true]; omega
  · rw [c1]; show [i8.val, i10.val] = _; simp only [List.cons.injEq, and_true]; omega
theorem try_ok {T E : Type} (x : T) : core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result T E) = ok (.Continue x) := rfl
theorem try_err {T E : Type} (a : E) : core.result.Result.Insts.CoreOpsTry.branch (.Err a : core.result.Result T E) = ok (.Break (.Err a)) := rfl
theorem residual_eq (T : Type) (a : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame Abort) (.Err a) = ok (.Err a) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem two_index {T : Type} {a : Array T 2#usize} {p q : T} (h : a.val = [p, q]) :
    Array.index_usize a 0#usize = ok p ∧ Array.index_usize a 1#usize = ok q := by
  constructor <;> simp [Array.index_usize, h]
theorem push_eq {T : Type} (v : alloc.vec.Vec T) (x : T) (h : v.val.length < 2 ^ 31) : alloc.vec.Vec.push v x ⦃ r => r.val = v.val ++ [x] ⦄ := by
  have := usize_big
  step as ⟨r, e⟩; exact e
theorem PartIs.push {b : Message G} {fs m} (h : PartIs X role H b fs m) {c : wire.Field} {f : MoulinHelped.Field G} {y : alloc.vec.Vec U8}
    (hc : FieldIs H.l c f) (he : role ≠ .follower → H.l.party ∈ f.senders H.l.task → bytes y.val = H.entryAt X b f)
    {m' : alloc.vec.Vec wire.Field × alloc.vec.Vec (alloc.vec.Vec U8)} (h1 : m'.1.val = m.1.val ++ [c]) (h2 : m'.2.val = m.2.val ++ [y]) :
    PartIs X role H b (fs ++ [f]) m' :=
  ⟨h1 ▸ List.rel_append h.fields (.cons hc .nil), h2 ▸ List.rel_append h.entries (.cons he .nil)⟩
theorem PartIs.lengths {b : Message G} {fs m} (h : PartIs X role H b fs m) : m.1.val.length = fs.length ∧ m.2.val.length = fs.length :=
  ⟨h.fields.length_eq, h.entries.length_eq⟩
/-- The party's own rows of both deals. -/
def OwnsAt (role : Role) (e : engine.Engine) (H : Here G) : Prop :=
  ∃ p q, e.own.val = [p, q] ∧ OwnIs role H false p ∧ OwnIs role H true q
/-- The two fields of the deal. -/
theorem engine_deal (hc : ChannelIs role true skew ch H) (hN : role ≠ .follower → H.Named X) (hs : Plan.Small H.l.task.plan H.l.task)
    (h : Undealt e H.l.task.plan) : engine.Engine.deal (X := X.ext) e ch ⦃ z => Undealt z.2 H.l.task.plan ∧ OwnsAt role z.2 H ∧
      ∀ (H' : Here G) (b : Message G), H'.l.task = H.l.task → H'.l.party = H.l.party → H'.l.picks = [] →
        (b.deal = fun d => H.l.task.plan.entry H.l.task H.l.party H.own d) → PartIs X role H' b [.deal false, .deal true] z.1 ⦄ := by
  unfold engine.Engine.deal
  refine spec_bind (engine_deals hc.group.sound hs h.sizes) fun a ⟨p, q, ea, hp, hq⟩ => ?_
  simp only [(two_index ea).1, (two_index ea).2, bind_tc_ok]
  refine spec_bind (deal_send_spec hc (fun _ => rfl) hN hp) fun ⟨o1, e1⟩ ⟨a1, b1⟩ => spec_bind (deal_send_spec hc (fun _ => rfl) hN hq)
    fun ⟨o2, e2⟩ ⟨a2, b2⟩ => ?_
  obtain ⟨f1, ef1, hf1⟩ := spec_imp_exists (deal_field_spec hp (l := H.l) rfl hc.group)
  obtain ⟨f2, ef2, hf2⟩ := spec_imp_exists (deal_field_spec hq (l := H.l) rfl hc.group)
  simp only [ef1, ef2, bind_tc_ok]
  refine spec_bind (push_eq _ _ (by simp)) fun v1 g1 => spec_bind (push_eq _ _ (by simp [g1])) fun v2 g2 =>
    spec_bind (push_eq _ _ (by simp)) fun w1 k1 => spec_bind (push_eq _ _ (by simp [k1])) fun w2 k2 => (spec_ok _).2
      ⟨⟨h.sizes, h.next, h.claim, h.waiting⟩, ⟨_, _, rfl, a1, a2⟩, fun H' b ht hi _ hb => ⟨?_, ?_⟩⟩
  · have c (x : Bool) {f} (hf : FieldIs H.l f (.deal x)) : FieldIs H'.l f (.deal x) :=
      ⟨hf.route, trivial, ht ▸ hf.senders, ht ▸ hf.entry, ht ▸ hf.targets, ht ▸ hf.given⟩
    rw [g2, g1]; exact .cons (c _ hf1) (.cons (c _ hf2) .nil)
  · rw [k2, k1]
    exact .cons (fun r m => b1 H' b ht hi (by rw [hb]) r (by rw [← hi, ← ht]; exact m))
      (.cons (fun r m => b2 H' b ht hi (by rw [hb]) r (by rw [← hi, ← ht]; exact m)) .nil)
/-- A dealer's term of a sum. x holds its values, and the round's number is that of the channel. -/
theorem engine_summed (hc : ChannelIs role true skew ch H) (hN : role ≠ .follower → H.Named X) (hk : ∀ S key ρ, H.l.task ≠ .reshare S key ρ)
    (hr : ch.round.val < 32) (v : alloc.vec.Vec U64) (count : Usize) (hn : count.val ≤ 2 ^ 21) {x : ℕ → Fp}
    (hv : if Deals role H.l.task H.l.party then Fps v.val count.val x else v.val = []) :
    engine.Engine.summed (X := X.ext) ch v count ⦃ m => ∀ (H' : Here G) (b : Message G), H'.l.task = H.l.task → H'.l.party = H.l.party →
      (∀ j < count.val, (b.sum j).1 = (H.own.padded H.l.task H.l.party ch.round.val count.val x j).1) →
      PartIs X role H' b [.sum H.l.task.dealers [(false, count.val)]] m ⦄ := by
  have s := hc.group.sound
  have de := dealers_eq hk
  have ds : H.l.task.dealers.toFinset.sort (· ≤ ·) = H.l.task.dealers := by rw [de]; exact take_sort _ _
  have nd : H.l.task.dealers.Nodup := ds ▸ sort_nodup _ _
  have sub : H.l.task.dealers ⊆ H.l.task.partyList := de ▸ List.Subset.trans (List.take_subset _ _) (holders_olds _)
  unfold engine.Engine.summed engine.Engine.summed_loop engine.pad
  refine spec_bind hc.group.dealers_spec fun dealers hd => ?_
  have hd' : nats (alloc.vec.Vec.deref dealers).val = placesOf H.l.task H.l.task.dealers := by rwa [deref_val]
  have field : ∀ (v2 : pack.Vector), FormIs v2 (false, count.val) → wire.Field.plain ch.group .Sum (alloc.vec.Vec.deref dealers)
      (Array.make 1#usize [v2]).to_slice ⦃ f => FieldIs H.l f (.sum H.l.task.dealers [(false, count.val)]) ⦄ := fun v2 h2 =>
    plain_spec hc.group rfl rfl hd' fun j _ => by rw [one_slice]; exact .cons h2 .nil
  have fin : ∀ {f} {y : alloc.vec.Vec U8}, FieldIs H.l f (.sum H.l.task.dealers [(false, count.val)]) → (Deals role H.l.task H.l.party →
      bytes y.val = MoulinHelped.pack [(false, count.val)] (H.own.padded H.l.task H.l.party ch.round.val count.val x)) →
      channel.single f y ⦃ m => ∀ (H' : Here G) (b : Message G), H'.l.task = H.l.task → H'.l.party = H.l.party →
      (∀ j < count.val, (b.sum j).1 = (H.own.padded H.l.task H.l.party ch.round.val count.val x j).1) →
      PartIs X role H' b [.sum H.l.task.dealers [(false, count.val)]] m ⦄ := fun hf hy =>
    spec_mono (single_spec _ _) fun m ⟨m1, m2⟩ H' b ht hi hb => ⟨by
      rw [m1]; exact .cons ⟨hf.route, trivial, ht ▸ hf.senders, ht ▸ hf.entry, ht ▸ hf.targets, ht ▸ hf.given⟩ .nil, by
      rw [m2]; refine .cons (fun r m => ?_) .nil
      rw [hy ⟨r, hi ▸ m⟩, entry_sum (ht ▸ new_eq hk)]
      exact Byte.pack_congr _ _ _ (fun j hj => (hb j (by simpa [Form.span, span] using hj)).symm) fun j hj => by simp [Form.span, span] at hj⟩
  by_cases d : Deals role H.l.task H.l.party
  · rw [if_pos d] at hv
    refine spec_bind (hc.group.weight_spec (b := false) fpLaws nd (.inl sub) hd' hc.member (hc.me_eq d.1)) fun w ⟨w1, w2⟩ => ?_
    have hw : Fp1 w (weightIn H.l.task.dealers.toFinset H.l.party).1 := ⟨w1, w2⟩
    simp only [secret_deref, secret_deref_mut, bind_tc_ok, Std.lift]
    refine spec_bind (span_loop _ (fun k (u : alloc.vec.Vec U64) => Fps u.val count.val fun j =>
        if j < k then x j * (weightIn H.l.task.dealers.toFinset H.l.party).1 else x j)
      (fun u : alloc.vec.Vec U64 => Fps u.val count.val fun j => x j * (weightIn H.l.task.dealers.toFinset H.l.party).1) _ _ _ (by simp)
      (hv.congr fun _ _ => by simp) (fun k it it' u _ hk e I => ?_) fun it it' u e I => ?_) fun u hu => ?_
    · have hk : k.val < count.val := by simpa [hv.1] using hk
      have := I.1
      unfold engine.Engine.summed_loop.body
      simp only [e, bind_tc_ok, secret_deref, secret_deref_mut]
      refine spec_bind (fps_vec I k hk) fun f hf => spec_bind (mul_spec _ _ _ _ hf hw) fun g hg => ?_
      step as ⟨_, back, _, hback⟩
      refine ⟨_, rfl, ?_⟩
      rw [hback, alloc.vec.Vec.set_val_eq]
      exact I.put (by simpa using hg) fun j _ c => by simp only [show j < k.val + 1 ↔ j < k.val by omega]
    · unfold engine.Engine.summed_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, I.congr fun j hj => if_pos (by simpa [hv.1] using hj)⟩
    simp only [alloc.vec.Vec.deref_mut, bind_assoc_eq]
    refine spec_bind (hc.among dealers_sub hd') fun am ha => ?_
    rw [ha, if_pos (by simpa [Deals] using d)]
    refine spec_bind (hc.pad_holds d.1 (hN d.1) side_p (.opening label_open_pad hr) (s := H.l.task.dealers.toFinset)
      (fun j hj => mem_olds.1 (sub (List.mem_toFinset.1 hj))) (List.mem_toFinset.2 d.2)
      (by rw [if_neg (by simp)]; exact ⟨rfl, fun j hj => by
        have := mem_erase.1 hj
        simp only [Task.partners, d.2, true_or, if_true]
        exact (List.mem_erase_of_ne this.1).2 (List.mem_append_left _ (sub (List.mem_toFinset.1 this.2)))⟩)
      (by rw [ds]; exact hd') (z := weightIn H.l.task.dealers.toFinset H.l.party • ofP x)
      (holdsIn_p.2 (Fps.holds (hu.congr fun j _ => mul_comm _ _))) hn) fun s3 h3 => ?_
    step as ⟨v2, h2⟩
    refine spec_bind (field v2 h2) fun f hf => spec_bind (entry_spec (b := false) side_p (by rw [deref_val]; exact h3) (by have := usize_big; omega))
      fun y hy => fin hf fun _ => hy.trans ?_
    exact Byte.pack_congr _ _ _ (fun j hj => by simp [PartyState.padded, cut, show j < count.val by simpa [Form.span, span] using hj])
      fun j hj => by simp [Form.span, span] at hj
  · rw [if_neg d] at hv
    refine spec_bind (Pₘ := fun _ => True) ?_ fun w _ => ?_
    · by_cases r : role = .follower
      · exact spec_mono (GroupIs.weight_out fpLaws (by rw [hd', hc.me, if_pos r]; exact size_not_mem dealers_sub)) fun _ _ => trivial
      · exact spec_mono (hc.group.weight_spec (b := false) fpLaws nd (.inl sub) hd' hc.member (hc.me_eq r)) fun _ _ => trivial
    simp only [secret_deref, secret_deref_mut, bind_tc_ok, Std.lift]
    refine spec_bind (span_loop _ (fun _ u => u = v) (· = v) _ _ _ (by simp) rfl (fun k _ _ _ _ hk => absurd hk (by simp [hv]))
      fun it it' u e I => ?_) fun u hu => ?_
    · unfold engine.Engine.summed_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, I⟩
    subst hu
    simp only [alloc.vec.Vec.deref_mut, bind_assoc_eq]
    refine spec_bind (hc.among dealers_sub hd') fun am ha => ?_
    rw [ha, if_neg (by simpa [Deals] using d)]
    simp only [bind_tc_ok]
    step as ⟨v2, h2⟩
    refine spec_bind (field v2 h2) fun f hf => spec_bind (entry_spec (b := false) side_p (n := 0) (z := 0)
      (by rw [deref_val]; exact holdsIn_p.2 (Fps.holds (show Fps u.val 0 _ from hv ▸ Fps.nil _))) (by simp)) fun y hy => fin hf fun c => absurd c d
/-- The sum of a round, on the claims l. -/
theorem EngineAt.open_spec (hc : ChannelIs role true skew ch H) (hN : role ≠ .follower → H.Named X) (hk : ∀ S key ρ, H.l.task ≠ .reshare S key ρ)
    (hr : ch.round.val < 32) {seen a l μ} (h : EngineAt role e H.l.task H.l.party H.own seen a l μ [] false) (count : Usize)
    (hn : count.val = l.length) (hl : l.length ≤ 2 ^ 21) :
    engine.Engine.open (X := X.ext) e ch count ⦃ z => EngineAt role z.2 H.l.task H.l.party H.own seen a l μ [] true ∧
      ∀ (H' : Here G) (b : Message G), H'.l.task = H.l.task → H'.l.party = H.l.party → b.sum = showSum H.l.task.plan H.l.task H.l.party ch.round.val l a H.own →
        PartIs X role H' b [.sum H.l.task.dealers [(false, l.length)]] z.1 ⦄ := by
  let x (j : ℕ) : Fp := (lessMasks l a)[j]?.elim 0 (onPoints (H.l.task.plan.eval H.l.task H.l.party H.own))
  unfold engine.Engine.open
  refine spec_bind (Pₘ := fun z => (if Deals role H.l.task H.l.party then Fps (show alloc.vec.Vec U64 from z.1).val count.val x
      else (show alloc.vec.Vec U64 from z.1).val = []) ∧
      EngineAt role { e with work := { e.work with relations := z.2 } } H.l.task H.l.party H.own seen a l μ [] true) ?_ fun ⟨s, r⟩ ⟨h1, h2⟩ =>
    spec_bind (engine_summed hc hN hk hr s count (by omega) h1) fun m hm => (spec_ok _).2 ⟨h2, fun H' b ht hi hb => hn ▸ hm H' b ht hi fun j _ => by
      rw [hb, showSum, hn]⟩
  by_cases d : Deals role H.l.task H.l.party
  · obtain ⟨w, n1, n2⟩ := h.writing d
    refine spec_mono (waiting_spec w) fun z ⟨p1, p2⟩ => ⟨?_, ⟨h.sizes, h.some, h.plain, h.kept, h.claim⟩, h.few, fun _ => ⟨p2, n1, n2⟩, fun c => absurd d c⟩
    rw [if_pos d, hn]
    refine psAre_iff.1 ?_
    convert p1 using 1
    refine List.ext_getElem (by simp [pendOf]) fun j h1 h2 => ?_
    have hj : j < l.length := by simpa using h1
    have hj' : j < (assign l a).1.length := by rw [assign_length]; exact hj
    simp only [x, List.getElem_map, List.getElem_range, pendOf, lessMasks, List.getElem?_zipWith, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem hj', List.getD_eq_getElem _ _ hj, maskAt, List.getD_eq_getElem _ _ hj', Option.elim, onPoints, held_eq]
    simp only [AffineMap.coe_sub, AffineMap.coe_add, Pi.sub_apply, Pi.add_apply]
    ring
  · unfold relations.Relations.impl.waiting
    simp only [take_secret, bind_tc_ok]
    exact (spec_ok _).2 ⟨by rw [if_neg d]; exact h.idle d, ⟨h.sizes, h.some, h.plain, h.kept, h.claim⟩, h.few, fun c => absurd c d, fun _ => rfl⟩
/-- The claims of the squares, and where the masks start. -/
def squareClaims (P : Plan) : List (Relation MoulinHelped.Affine) := claimList none P.signs [(cell false, cell false)] 0
def startAt (P : Plan) (b : Bool) : ℕ := if b then P.firstKeptMask else P.signs
/-- Round 3: the points of the deal, the squares and the echo. H0 is the state that dealt, and H the one after the reply. -/
theorem engine_squares (hc : ChannelIs role true skew ch H) (hN : role ≠ .follower → H.Named X) (hs : Plan.Small H.l.task.plan H.l.task)
    (hr : ch.round.val = 3) (h : Undealt e H.l.task.plan) (ho : OwnsAt role e H) {l : Link G} {d x common} (hl : LandedIs role l d x common)
    (ht : l.task = H.l.task) (hi : l.party = H.l.party) (hf : l.fields[0]? = some (.deal false) ∧ l.fields[1]? = some (.deal true))
    (hh : ∀ b, ∀ j ≠ l.party, H.handed b j = l.received x b j) :
    engine.Engine.squares (X := X.ext) e ch d ⦃ z =>
      EngineAt role z.2 H.l.task H.l.party H.own [] (startAt H.l.task.plan) (squareClaims H.l.task.plan) 0 [] true ∧
      ∀ (H' : Here G) (b : Message G), H'.l.task = H.l.task → H'.l.party = H.l.party → H'.l.picks = [] →
        (b.sum = H.own.padded H.l.task H.l.party 3 H.l.task.plan.signs fun n => H.l.task.plan.eval H.l.task H.l.party H.own (cell false n) ^ 2) →
        PartIs X role H' b [.sum H.l.task.dealers [(false, H.l.task.plan.signs)], .echo "dealt" H.l.task.partyList H.l.task.partyList [] []] z.1 ⦄ := by
  have s := hc.group.sound
  obtain ⟨p0, p1, eo, ho0, ho1⟩ := ho
  obtain ⟨c0, c1⟩ := count_eq H.l.task.plan hs.kind
  have cn := hs.count; have sg := hs.signs; have hsz := h.sizes.signs
  have seat1 : H.l.party ∈ H.l.task.dealtTo true := by
    have := mem_partiesOf.1 hc.member
    rw [hs.plain.2] at this
    simpa [Task.dealtTo, hs.plain.2] using this
  unfold engine.Engine.squares
  refine spec_bind (engine_deals s hs h.sizes) fun a ⟨p, q, ea, hp, hq⟩ => ?_
  simp only [(two_index ea).1, (two_index ea).2, (two_index eo).1, (two_index eo).2, bind_tc_ok, deal_none]
  refine spec_bind (deal_take_spec hc (fun _ => rfl) hN hp ho0 hl ht hi 0#usize hf.1 (hh false)) fun ⟨u, u'⟩ hu => ?_
  refine spec_bind (deal_take_spec hc (fun _ => rfl) hN hq ho1 hl ht hi 1#usize hf.2 (hh true)) fun k hk => ?_
  have D : ∀ r own, Dealt role { e with own := own, work := ⟨u, e.sizes.signs, r⟩, plain_q := u', kept := k } H.l.task H.l.party H.own := fun r own =>
    ⟨h.sizes, by rw [c0, c1] at cn ⊢; dsimp only at cn ⊢; omega, by
      by_cases d : Deals role H.l.task H.l.party
      · rw [if_pos d]; rwa [if_pos (show _ ∧ _ ∈ H.l.task.dealtTo false from d)] at hu
      · rw [if_neg d]; rwa [if_neg (show ¬ (_ ∧ _ ∈ H.l.task.dealtTo false) from d)] at hu, by
      by_cases d : role ≠ .follower
      · rw [if_pos d]; rwa [if_pos ⟨d, seat1⟩] at hk
      · rw [if_neg d]; rwa [if_neg fun c => d c.1] at hk, h.claim⟩
  refine spec_bind (D _ _).deals_in fun b hb => ?_
  let none' : alloc.vec.Vec U64 × alloc.vec.Vec U32 := (alloc.vec.Vec.new U64, alloc.vec.Vec.new U32)
  let E (r : relations.Relations) (n : ℕ) := EngineAt role
    { e with own := Array.make 2#usize [none', none'], work := ⟨u, e.sizes.signs, r⟩, plain_q := u', kept := k } H.l.task H.l.party H.own []
    (startAt H.l.task.plan) (claimList none n [(cell false, cell false)] 0) 0 [] false
  refine spec_bind (Pₘ := fun r => E r 0) ?_ fun r hr0 => spec_bind (D _ _).deals_in fun b1 hb1 =>
    spec_bind (Pₘ := fun i : Usize => i.val = if Deals role H.l.task H.l.party then H.l.task.plan.signs else 0) ?_ fun i hi' =>
    spec_bind (Pₘ := fun r => E r H.l.task.plan.signs) ?_ fun r1 hr1 => ?_
  · rw [hb]
    by_cases d : Deals role H.l.task H.l.party
    · rw [if_pos (by simpa using d)]
      exact spec_mono (with_room_spec _) fun r hr => ⟨D _ _, by simp, fun _ => ⟨hr _, hsz, h.next⟩, fun c => absurd d c⟩
    · rw [if_neg (by simpa using d)]
      exact (spec_ok _).2 ⟨D _ _, by simp, fun c => absurd c d, fun _ => h.waiting⟩
  · rw [hb1]; by_cases d : Deals role H.l.task H.l.party <;> simp [d, hsz]
  · unfold engine.Engine.squares_loop
    by_cases d : Deals role H.l.task H.l.party
    · rw [if_pos d] at hi'
      have pl := (D r e.own).plainP d
      refine span_loop _ (fun n r => E r n) _ _ _ _ (by simp) hr0 (fun n it it' r' _ hn en I => ?_) fun it it' r' en I => ?_
      · unfold engine.Engine.squares_loop.body
        simp only [en, bind_tc_ok, secret_deref]
        have lt : n.val < (H.l.task.plan.count H.l.task false).1 := by rw [c0]; dsimp only; omega
        refine spec_bind (fps_vec pl n lt) fun f hf => spec_bind (fps_vec pl n lt) fun g hg => ?_
        refine spec_bind (EngineAt.product d I (by simp; omega) (X := cell false n.val) (Y := cell false n.val) (by simp) hf hg) fun r2 h2 => ?_
        refine spec_bind (EngineAt.close d h2 (by simp; omega) (V := 0) (by simpa using zero_fp) zero_fp) fun r3 h3 => (spec_ok _).2 ⟨_, rfl, ?_⟩
        simp only [E, claimList_succ]; exact h3
      · unfold engine.Engine.squares_loop.body
        simp only [en, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, hi' ▸ I⟩
    · rw [if_neg d] at hi'
      refine span_loop _ (fun _ r' => r' = r) _ _ _ _ (by simp) rfl (fun n _ _ _ _ hn => absurd hn (by omega)) fun it it' r' en I => ?_
      unfold engine.Engine.squares_loop.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, I ▸ EngineAt.idly hr0 d _ _ _ _⟩
  refine spec_bind (EngineAt.open_spec hc hN hs.kind (by omega) hr1 e.sizes.signs (by simpa using hsz) (by simp; omega))
    fun ⟨⟨fields, entries⟩, e1⟩ ⟨h1, h2⟩ => ?_
  simp only [Std.lift, bind_tc_ok, empty_eq]
  have ln := (h2 H { sum := showSum H.l.task.plan H.l.task H.l.party ch.round.val _ _ H.own } rfl rfl rfl).lengths
  obtain ⟨f, ef, hf'⟩ := spec_imp_exists (echo_spec (l := { H.l with picks := [] }) hc.group (w := "dealt") (F := [])
    (called := (Array.make 5#usize [100#u8, 101#u8, 97#u8, 108#u8, 116#u8]).to_slice) (form := (Std.Array.empty pack.Vector).to_slice)
    (show _ = text "dealt" ++ [] by decide +kernel) .nil)
  rw [ef]
  simp only [bind_tc_ok]
  refine spec_bind (push_eq _ _ (by simp [ln.1])) fun v1 g1 => spec_bind (push_eq _ _ (by simp [ln.2])) fun w1 k1 =>
    (spec_ok _).2 ⟨h1, fun H' b ht' hi' hp' hb' => ?_⟩
  have := (h2 H' b ht' hi' ?_).push (f := .echo "dealt" H.l.task.partyList H.l.task.partyList [] []) (c := f) (y := alloc.vec.Vec.new U8) ?_ (fun _ _ => ?_)
    (m' := (v1, w1)) g1 k1
  · simpa using this
  · rw [hb', hr, showSum, claimList_length]
    refine funext fun j => ?_
    by_cases c : j < H.l.task.plan.signs
    · have : (lessMasks (claimList none H.l.task.plan.signs [(cell false, cell false)] 0) (startAt H.l.task.plan))[j]? =
          some ([(cell false j, cell false j)], 0) := by
        have hj : j < (claimList none H.l.task.plan.signs [(cell false, cell false)] (0 : ℕ → MoulinHelped.Affine)).length := by simpa using c
        have := maskAt_eq _ (startAt H.l.task.plan) hj
        rw [maskAt, List.getD_eq_getElem _ _ (by rw [assign_length]; exact hj)] at this
        rw [List.getElem?_eq_getElem (by rw [lessMasks_length]; exact hj)]
        simp only [lessMasks, List.getElem_zipWith, this]
        simp [claimList]
      simp only [PartyState.padded, cut, if_pos c, Pi.add_apply, Pi.smul_apply, ofP, this, Option.elim, onPoints, held_eq, sq]
      simp
    · simp [PartyState.padded, cut, c]
  · rw [keepers_plain hs.plain.1] at hf'
    exact hf'.congr ht' hp' (.inr fun _ => by simp)
  · simp [Here.entryAt, echo_entry, MoulinHelped.pack]
/-- The signs from the opened squares of the reply r. -/
def signOf (r : Broadcast G) (n : ℕ) : MoulinHelped.Affine := (sqrtLow (r.sum n).1)⁻¹ • cell false n
theorem engine_signs {t : MoulinHelped.Task G} {i o} (hs : Plan.Small t.plan t) (h : EngineAt role e t i o [] (startAt t.plan) (squareClaims t.plan) 0 [] true)
    {l : Link G} {d x common} (hl : LandedIs role l d x common) {by'} (hf : l.fields[0]? = some (.sum by' [(false, t.plan.signs)]))
    (l' : Link G) (s a c) : let r := l'.common x s a c
    engine.Engine.signs e d ⦃ z => if ∀ n < t.plan.signs, (r.sum n).1 ≠ 0 ∧ IsSquare (r.sum n).1 then
      ∃ v : alloc.vec.Vec U64, z.1 = .Ok v ∧ (if Deals role t i then Fps v.val t.plan.signs fun n => signOf r n (ptsOf t i o) else v.val = []) ∧
        EngineAt role z.2 t i o ((List.range t.plan.signs).map fun n => (([(cell false n, cell false n)], 0), (r.sum n).1))
          (startAt t.plan) [] 0 [] false
      else z.1 = .Err .NoSquare ⦄ := by
  intro r
  have sg := hs.signs; have sm := h.some
  obtain ⟨c0, -⟩ := count_eq t.plan hs.kind
  unfold engine.Engine.signs engine.Engine.signs_loop0
  refine spec_bind (hl.values_sum side_p (n := 0#usize) (v := 0#usize) hf rfl l' s a c) fun sq hsq => ?_
  have hq : Fps sq.val t.plan.signs fun n => (r.sum n).1 := (holdsIn_p.1 hsq).fps.congr fun n _ => by simp [skip, Form.span, r]
  refine spec_bind (inverse_roots_spec _ (by rw [deref_val]; exact hsq.1)) fun roots ⟨r1, r2⟩ => ?_
  rw [deref_val] at r1
  have hr : Fps roots.val t.plan.signs fun n => (invRootOf (r.sum n).1).getD 0 := by
    have lr : roots.val.length = sq.val.length := by simpa using congrArg List.length r1
    refine Fps.of (lr.trans hq.1) fun j hj => ⟨r2 _ (List.getElem_mem hj), ?_⟩
    have := congrArg (·[j]?) r1
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (lr ▸ hj), Option.map_some, Option.some.injEq] at this
    rw [← (hq.at (lr ▸ hj)).2]; exact this
  have nz : ∀ y : Fp, (invRootOf y).getD 0 ≠ 0 ↔ y ≠ 0 ∧ IsSquare y := fun y => by
    unfold invRootOf
    split
    · next c =>
      refine ⟨fun _ => c, fun _ z => c.1 ?_⟩
      obtain ⟨w, hw⟩ := c.2
      have ex : ∃ s : Fp, 2 * s.val < Moulin.P ∧ s * s = y := by
        by_cases lt : 2 * w.val < Moulin.P
        · exact ⟨w, lt, hw.symm⟩
        · refine ⟨-w, ?_, by rw [hw]; ring⟩
          have := ZMod.val_lt w
          have nz : w ≠ 0 := fun e => lt (by rw [e]; decide)
          have odd : Moulin.P % 2 = 1 := by decide
          rw [ZMod.neg_val, if_neg nz]; omega
      have := (Classical.epsilon_spec ex).2
      have z' : sqrtLow y = 0 := inv_eq_zero.1 z
      rw [← this]; exact mul_eq_zero_of_left z' _
    · next c => simpa using c
  refine spec_bind (span_loop _ (fun k (b : Bool) => b = true ↔ ∀ n < k, (r.sum n).1 ≠ 0 ∧ IsSquare (r.sum n).1)
    (fun b : Bool => b = true ↔ ∀ n < t.plan.signs, (r.sum n).1 ≠ 0 ∧ IsSquare (r.sum n).1) _ _ _ (by simp) (by simp)
    (fun k it it' b _ hk en I => ?_) fun it it' b en I => ?_) fun b hb => ?_
  · have hk : k.val < t.plan.signs := by simpa [hr.1] using hk
    unfold engine.Engine.signs_loop0.body
    simp only [en, bind_tc_ok]
    split
    · next c =>
      refine spec_bind (fps_vec hr k hk) fun f hf => ?_
      obtain ⟨q, eq, hq⟩ := spec_imp_exists (eq_p f _ hf zero_fp)
      rw [ne_of_eq _ eq, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [Nat.forall_lt_succ_right, ← nz, ← I, c]; cases q <;> simp_all
    · next c => exact (spec_ok _).2 ⟨_, rfl, by rw [Nat.forall_lt_succ_right, ← I]; simp [c]⟩
  · unfold engine.Engine.signs_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hr.1] using I⟩
  rw [require_eq]
  cases b
  · have no : ¬ ∀ n < t.plan.signs, (r.sum n).1 ≠ 0 ∧ IsSquare (r.sum n).1 := fun c => by simpa using hb.2 c
    simp only [if_neg no, Bool.false_eq_true, if_false, bind_tc_ok, try_err, residual_eq]; exact (spec_ok _).2 rfl
  have all := hb.1 rfl
  simp only [if_pos all, if_true, bind_tc_ok, try_ok]
  have ls : (squareClaims t.plan).length = t.plan.signs := claimList_length ..
  refine spec_bind (h.land _ r (by rw [deref_val, ls]; exact hq) (by simp [ls]; omega)) fun ⟨v, e1⟩ ⟨h1, h2⟩ => ?_
  have h3 : EngineAt role e1 t i o ((List.range t.plan.signs).map fun n => (([(cell false n, cell false n)], 0), (r.sum n).1))
      (startAt t.plan) [] 0 [] false := by
    convert h2 using 1
    · refine List.ext_getElem (by simp [lessMasks_length, ls, shownBySum]) fun j a1 a2 => ?_
      have hj : j < (squareClaims t.plan).length := by simpa [ls] using a1
      have := maskAt_eq _ (startAt t.plan) hj
      rw [maskAt, List.getD_eq_getElem _ _ (by rw [assign_length]; exact hj)] at this
      simp only [List.nil_append, List.getElem_zip, lessMasks, List.getElem_zipWith, this, shownBySum, List.getElem_map, List.getElem_range]
      simp [squareClaims, claimList]
    · funext b; rw [assign_snd, squareClaims, masksIn_claimList]; simp
  simp only [secret_deref, bind_tc_ok]
  unfold engine.Engine.signs_loop1
  by_cases d : Deals role t i
  · rw [if_pos d, ls] at h1
    have pl := h3.plainP d
    refine spec_bind (span_loop _ (fun k (u : alloc.vec.Vec U64) => u.val.length = t.plan.signs ∧ Fps (u.val.take k) k fun n => signOf r n (ptsOf t i o))
      (fun z => z.1 = e1 ∧ Fps (show alloc.vec.Vec U64 from z.2).val t.plan.signs fun n => signOf r n (ptsOf t i o)) _ _ _ (by simp)
      ⟨h1.1, by simpa using Fps.nil _⟩ (fun k it it' u _ hk en I => ?_) fun it it' u en I => ?_) fun ⟨e2, u⟩ ⟨g1, g2⟩ => ?_
    · have hk : k.val < t.plan.signs := by simpa [h1.1] using hk
      have := I.1
      unfold engine.Engine.signs_loop1.body
      simp only [en, bind_tc_ok, secret_deref, secret_deref_mut]
      refine spec_bind (fps_vec pl k (by rw [c0]; dsimp only; omega)) fun f hf => spec_bind (fps_vec hr k hk) fun g hg =>
        spec_bind (mul_spec _ _ _ _ hf hg) fun w hw => ?_
      step as ⟨_, back, _, hback⟩
      refine ⟨_, rfl, by rw [hback]; simpa using I.1, ?_⟩
      rw [hback, alloc.vec.Vec.set_val_eq, List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le le_rfl, List.getElem_set_self]
      refine I.2.push (fp1_congr hw ?_)
      rw [invRootOf, if_pos (all _ hk), mul_comm]; rfl
    · unfold engine.Engine.signs_loop1.body
      simp only [en, bind_tc_ok]
      have hn : (alloc.vec.Vec.len v).val = t.plan.signs := by simp [h1.1]
      exact (spec_ok _).2 ⟨_, rfl, rfl, by have := I.2; rwa [hn, List.take_of_length_le I.1.le] at this⟩
    · obtain rfl : e2 = e1 := g1
      exact (spec_ok _).2 ⟨u, rfl, by rw [if_pos d]; exact g2, h3⟩
  · rw [if_neg d] at h1
    refine spec_bind (span_loop _ (fun _ u => u = v) (fun z => z = (e1, v)) _ _ _ (by simp) rfl
      (fun k _ _ _ _ hk => absurd hk (by simp [h1])) fun it it' u en I => ?_) fun z hz => ?_
    · unfold engine.Engine.signs_loop1.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [I]⟩
    · subst hz; exact (spec_ok _).2 ⟨v, rfl, by rw [if_neg d]; exact h1, h3⟩
end Refine.Helped

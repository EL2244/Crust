import Refine.MoulinHelped.Proof.Deal.Points
open Common Refine.Moulin MoulinMajority MoulinHelped
/-! # What deal.rs gives -/
noncomputable section
namespace Refine.Helped
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} {t : MoulinHelped.Task G} {g : group.Group} {d : deal.Deal} {b : Bool} {X : Tables} {role : Role} {skew : ℕ}
  {ch : channel.Channel} {H : Here G}

instance : Fact (modulus false).Prime := inferInstanceAs (Fact Moulin.P.Prime)
instance : Fact (modulus true).Prime := inferInstanceAs (Fact q.Prime)
theorem deal_none : deal.none = ok (alloc.vec.Vec.new U64, alloc.vec.Vec.new U32) := by simp only [deal.none, secret_new, bind_tc_ok]
theorem deal_field_spec (hd : DealIs d t b) {l : Link G} (ht : l.task = t) (hg : GroupIs g t) :
    deal.Deal.field d g ⦃ c => FieldIs l c (.deal b) ⦄ := by
  subst ht
  have so := hg.sound
  unfold deal.Deal.field
  refine spec_bind (dealings_spec (h := false) side_p hd hg) fun a ha => spec_bind (values_spec a) fun v hv => ?_
  refine spec_bind (dealings_spec (h := true) side_q hd hg) fun c hc => spec_bind (values_q_spec c) fun v1 hv1 => spec_bind hg.dealers_spec fun dl hdl => ?_
  have dll : dl.val.length = l.task.dealers.length := by simpa [placesOf] using congrArg List.length hdl
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (plain_fresh hg _ _ _) fun f hf => ?_
  have tl : f.to.val.length = (partyList l.task).length := by simpa using congrArg List.length hf.targets
  unfold deal.Deal.field_loop
  refine index_loop _ (fun k (c : wire.Field) => c = { f with «to» := c.to } ∧ c.to.val.map (nats ·.val) =
    (partyList l.task).map fun j => if j ∈ l.task.dealers.take k then placesOf l.task ((Field.deal b).targets l.task j) else []) _ _ _ _ (by simp)
    ⟨rfl, by rw [hf.targets]; simp [nats]⟩ ?_ ?_
  · intro k it it' c hk en ⟨I0, I1⟩
    have hk : k.val < dl.val.length := by simpa using hk
    have hk' : k.val < l.task.dealers.length := dll ▸ hk
    have at' : dl.val[k.val].val = placeOf l.task l.task.dealers[k.val] := by
      have := congrArg (·[k.val]?) hdl
      simpa only [nats, placesOf, List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk', Option.map_some,
        Option.some.injEq] using this
    have mj := dealers_sub (List.getElem_mem hk')
    have cl : c.to.val.length = (partyList l.task).length := by simpa using congrArg List.length I1
    have pl := placeOf_lt mj
    simp only [deal.Deal.field_loop.body, en, bind_tc_ok]
    step as ⟨y, ey⟩
    refine spec_bind (unseeded_spec hd hg (List.getElem_mem hk') (by rw [ey, at'])) fun u hu => ?_
    step as ⟨y1, ey1⟩
    step as ⟨w, back, ew, eb⟩
    refine ⟨_, rfl, by rw [I0], ?_⟩
    rw [eb]
    refine List.ext_getElem (by simp [cl]) fun p h1 h2 => ?_
    have hp : p < (partyList l.task).length := by simpa using h2
    have J := congrArg (·[p]?) I1
    simp only [List.getElem?_map, List.getElem?_eq_getElem (cl ▸ hp), List.getElem?_eq_getElem hp, Option.map_some, Option.some.injEq] at J
    simp only [List.take_succ_eq_append_getElem hk']
    by_cases e : y1.val = p
    · have : (partyList l.task)[p] = l.task.dealers[k.val] := by
        have := party_at mj; rw [← at', ← ey1, e, List.getElem?_eq_getElem hp] at this; exact Option.some.inj this
      simp only [alloc.vec.Vec.set_val_eq, List.getElem_map, e, List.getElem_set_self, hu, this, List.mem_append, List.mem_singleton, or_true, if_true]
    · have : (partyList l.task)[p] ≠ l.task.dealers[k.val] := fun a => e (by rw [ey1, at', ← a, so.placeOf_at hp])
      simp only [alloc.vec.Vec.set_val_eq, List.getElem_map, List.getElem_set_ne e, J, List.mem_append, List.mem_singleton, this, or_false]
  · intro it it' c en ⟨I0, I1⟩
    simp only [deal.Deal.field_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp [dll])] at I1
    have rep {α β γ : Type} {R : α → β → Prop} {φ : α → γ} {x : γ} {la : List α} {lb : List β} (e : la.map φ = List.replicate lb.length x)
        (h : ∀ a j, φ a = x → R a j) : List.Forall₂ R la lb := by
      refine List.forall₂_iff_get.2 ⟨by simpa using congrArg List.length e, fun i h1 h2 => h _ _ ?_⟩
      simpa [List.getElem?_eq_getElem h1, List.getElem?_replicate, h2] using congrArg (·[i]?) e
    rw [I0]
    refine ⟨hf.route, trivial, by rw [hf.senders, deref_val]; exact hdl, rep hf.entry fun e j he => ?_, ?_, rep hf.given fun e j he => by rw [he]; exact .nil⟩
    · rw [he]; simp only [Array.to_slice, Array.make]
      exact .cons (show FormIs _ _ by rw [ha] at hv; exact hv) (.cons (show FormIs _ _ by rw [hc] at hv1; exact hv1) .nil)
    · refine List.forall₂_iff_get.2 ⟨by simpa using congrArg List.length I1, fun i h1 h2 => ?_⟩
      have J := congrArg (·[i]?) I1
      simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.map_some, Option.some.injEq] at J
      refine J.trans ?_
      split_ifs with a
      · rfl
      · simp [Field.targets, Task.Unseeded, a, placesOf]
theorem holds_block {F : Type} {I : field.Scalar F} {h : Bool} {L : Laws I (modulus h)} {l : List F} (hg : Goods L l) {a k : ℕ} {z : Vals}
    (hl : a * k + a ≤ l.length) (hv : ∀ e < a, (l.map L.val).getD (a * k + e) 0 = half h (z e)) : HoldsIn L h ((l.drop (a * k)).take a) a z := by
  refine holdsIn_iff.2 ⟨fun x hx => hg x (List.mem_of_mem_drop (List.mem_of_mem_take hx)), List.ext_getElem (by simp; omega) fun e h1 h2 => ?_⟩
  have he : e < a := by simpa using h2
  have := hv e he
  rw [List.getD_eq_getElem _ _ (by simp; omega)] at this
  simpa using this
theorem flatMap_range {α β : Type} (l : List α) (f : α → List β) : (List.range l.length).flatMap (fun k => l[k]?.elim [] f) = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]; simpa using ih
theorem pack_pair (a c : ℕ) (z : Vals) : MoulinHelped.pack [(false, a), (true, c)] z = MoulinHelped.pack [(false, a)] z ++ MoulinHelped.pack [(true, c)] z := by
  simp only [MoulinHelped.pack, List.append_nil, span, skip, Bool.false_eq_true, if_false, if_true, Nat.zero_add]
/-- A dealer's own row and its entry. -/
theorem deal_send_spec {early} (hc : ChannelIs role early skew ch H) (he : role ≠ .follower → early) (hN : role ≠ .follower → H.Named X)
    (hd : DealIs d H.l.task b) : deal.Deal.send (X := X.ext) d ch ⦃ r => OwnIs role H b r.1 ∧ ∀ (H' : Here G) (y : Message G), H'.l.task = H.l.task →
      H'.l.party = H.l.party → y.deal b = H.l.task.plan.entry H.l.task H.l.party H.own b → role ≠ .follower → H.l.party ∈ H.l.task.dealers →
      bytes (show alloc.vec.Vec U8 from r.2).val = H'.entryAt X y (.deal b) ⦄ := by
  have hg := hc.group; have so := hg.sound; have mx := so.max
  unfold deal.Deal.send
  simp only [secret_new, bind_tc_ok]
  refine spec_bind hg.dealers_spec fun dl hdl => spec_bind (hc.among dealers_sub (ps := dl.deref) (by rwa [deref_val])) fun u hu => ?_
  by_cases a : role ≠ .follower ∧ H.l.party ∈ H.l.task.dealers
  swap
  · rw [if_neg (by simpa [hu] using a), deal_none, bind_tc_ok]
    exact (spec_ok _).2 ⟨by rw [OwnIs, if_neg a]; exact ⟨rfl, rfl⟩, fun _ _ _ _ _ r s => absurd ⟨r, s⟩ a⟩
  obtain ⟨hr, hi⟩ := id a
  obtain rfl : early = true := he hr
  obtain ⟨t1, t2, t3⟩ := targets_facts (b := b) (i := H.l.party) so
  rw [if_pos (by simpa [hu] using a)]
  refine spec_bind (deal_rows_spec (h := false) side_p hc hr (hN hr) hd hi) fun p ⟨p1, p2, p3⟩ => ?_
  refine spec_bind (deal_rows_spec (h := true) side_q hc hr (hN hr) hd hi) fun w ⟨q1, q2, q3⟩ => ?_
  refine spec_bind (dealings_spec (h := false) side_p hd hg) fun m hm => spec_bind (dealings_spec (h := true) side_q hd hg) fun n hn => ?_
  refine spec_bind (unseeded_spec hd hg hi (hc.me_eq hr)) fun st hst => ?_
  have s1 := hd.small false; have s2 := hd.small true
  rw [← hm] at p1 p3 s1; rw [← hn] at q1 q3 s2
  generalize hsent : (Field.deal b).targets H.l.task H.l.party = sent at *
  have sl : st.val.length = sent.length := by simpa [placesOf] using congrArg List.length hst
  step as ⟨i1, e1⟩
  refine spec_bind (Pₘ := fun e : alloc.vec.Vec U8 => bytes e.val = (List.range sent.length).flatMap fun k => MoulinHelped.pack [(false, m.val), (true, n.val)] (rowAt H b (k + 1))) ?_
    fun e he => ?_
  · unfold deal.Deal.send_loop
    refine index_loop _ (fun k (e : alloc.vec.Vec U8) => 1 ≤ k ∧ e.val.length ≤ k * 2 ^ 25 ∧
      bytes e.val = (List.range (k - 1)).flatMap fun k => MoulinHelped.pack [(false, m.val), (true, n.val)] (rowAt H b (k + 1))) _ _ _ _ (by scalar_tac)
      ⟨le_rfl, by simp, rfl⟩ ?_ ?_
    · intro k it it' e hk en ⟨I0, I1, I2⟩
      have hk : k.val < sent.length + 1 := by scalar_tac
      have b1 := Nat.mul_le_mul_left m.val (show k.val + 1 ≤ sent.length + 1 from hk)
      have b2 := Nat.mul_le_mul_left n.val (show k.val + 1 ≤ sent.length + 1 from hk)
      have b3 : m.val * (sent.length + 1) ≤ 2 ^ 21 * 257 := Nat.mul_le_mul s1 (by omega)
      have b4 : n.val * (sent.length + 1) ≤ 2 ^ 21 * 257 := Nat.mul_le_mul s2 (by omega)
      have c1 := Nat.mul_succ m.val k.val; have c2 := Nat.mul_succ n.val k.val
      simp only [deal.Deal.send_loop.body, en, bind_tc_ok, secret_deref, secret_deref_mut, uncurry_apply_pair]
      refine spec_bind (values_spec m) fun v hv => ?_
      step as ⟨x, ex⟩
      step as ⟨x1, ex1⟩
      step as ⟨x2, ex2⟩
      step as ⟨s, es, ls⟩
      have hs : HoldsIn fpLaws false s.val m.val (rowAt H b k.val) := by
        rw [es, List.slice, ex2, ex1, ex, Nat.mul_succ, Nat.add_sub_cancel_left]; exact holds_block (h := false) p2 (by rw [p1, ← Nat.mul_succ]; exact b1) (p3 _ hk)
      have z1 : Form.size [(false, m.val)] ≤ 2 ^ 24 := by simp [Form.size, width]; omega
      have z2 : Form.size [(true, n.val)] ≤ 2 ^ 24 := by simp [Form.size, width]; omega
      refine spec_bind (Side.append_spec hv e hs (by omega) (by omega)) fun e1 he1 => spec_bind (values_q_spec n) fun v' hv' => ?_
      have l1 : e1.val.length = e.val.length + Form.size [(false, m.val)] := by simpa [Byte.pack_length _ _] using congrArg List.length he1
      step as ⟨y, ey⟩
      step as ⟨y1, ey1⟩
      step as ⟨y2, ey2⟩
      step as ⟨s', es', ls'⟩
      have hs' : HoldsIn fqLaws true s'.val n.val (rowAt H b k.val) := by
        rw [es', List.slice, ey2, ey1, ey, Nat.mul_succ, Nat.add_sub_cancel_left]; exact holds_block (h := true) q2 (by rw [q1, ← Nat.mul_succ]; exact b2) (q3 _ hk)
      refine spec_bind (Side.append_spec hv' e1 hs' (by omega) (by omega)) fun e2 he2 => (spec_ok _).2 ⟨_, rfl, by omega, ?_, ?_⟩
      · have : e2.val.length = e1.val.length + Form.size [(true, n.val)] := by simpa [Byte.pack_length _ _] using congrArg List.length he2
        omega
      · rw [he2, he1, I2, show k.val + 1 - 1 = k.val - 1 + 1 by omega, List.range_succ, List.flatMap_append, List.append_assoc, ← pack_pair]
        simp [Nat.sub_add_cancel I0]
    · intro it it' e en I0
      simp only [deal.Deal.send_loop.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [I0.2.2]; congr 2; scalar_tac⟩
  simp only [secret_deref, bind_tc_ok]
  have b1 : m.val ≤ p.val.length := by rw [show p.val.length = _ from p1, Nat.mul_succ]; omega
  have b2 : n.val ≤ w.val.length := by rw [show w.val.length = _ from q1, Nat.mul_succ]; omega
  step as ⟨s1, es1⟩
  refine spec_bind (to_vec_any _ fpLaws.clone s1) fun v3 e3 => ?_
  step as ⟨s3, es3⟩
  refine spec_bind (to_vec_any _ fqLaws.clone s3) fun v5 e5 => (spec_ok _).2 ⟨?_, fun H' y ht hs hy _ _ => ?_⟩
  · rw [OwnIs, if_pos a]
    have u1 := holds_block (h := false) (k := 0) p2 (by simpa using b1) (p3 0 (by omega))
    have u2 := holds_block (h := true) (k := 0) q2 (by simpa using b2) (q3 0 (by omega))
    rw [hm] at u1; rw [hn] at u2
    rw [Nat.mul_zero, List.drop_zero] at u1 u2
    exact ⟨holdsIn_p.1 (by rw [e3, es1, hm]; exact u1), holdsIn_q.1 (by rw [e5, es3, hn]; exact u2)⟩
  · show bytes e.val = ((Field.deal b).targets H'.l.task H'.l.party).flatMap fun j => MoulinHelped.pack (dealForm H'.l.task b) (y.deal b j)
    rw [he, ht, hs, hsent, hy, hm, hn]
    refine (List.flatMap_congr fun k hk => ?_).trans (flatMap_range sent _)
    have hk := List.mem_range.1 hk
    have u : H.l.task.Unseeded b H.l.party sent[k] := of_decide_eq_true (List.mem_filter.1 (show sent[k] ∈ (Field.deal b).targets H.l.task H.l.party by rw [hsent]; exact List.getElem_mem hk)).2
    simp only [rowAt, hsent, List.getElem?_eq_getElem hk, Option.elim_some, Plan.entry, if_pos u]
    exact (Byte.pack_cut (dealForm H.l.task b) _).symm.trans (by congr 2; simp [dealForm, Form.span, span])
/-- A receiver's points, where the state H holds the entries that the reply hands on in field n. -/
theorem deal_take_spec {early} (hc : ChannelIs role early skew ch H) (he : role ≠ .follower → early) (hN : role ≠ .follower → H.Named X)
    (hd : DealIs d H.l.task b) {own} (ho : OwnIs role H b own) {l : Link G} {e x common} (hl : LandedIs role l e x common)
    (ht : l.task = H.l.task) (hs : l.party = H.l.party) (n : Usize) (hf : l.fields[n.val]? = some (.deal b))
    (hh : ∀ j ≠ l.party, H.handed b j = l.received x b j) :
    deal.Deal.take (X := X.ext) d ch own e n ⦃ r => if role ≠ .follower ∧ H.l.party ∈ H.l.task.dealtTo b then
      HoldsBoth r (H.l.task.plan.count H.l.task b) (H.l.task.plan.points H.l.task H.l.party H.own b) else Bare r ⦄ := by
  have hg := hc.group; have so := hg.sound; have mx := so.max
  unfold deal.Deal.take
  refine spec_bind (receivers_spec hd hg) fun v hv => spec_bind (hc.among (parties_sub b) (ps := v.deref) (by rwa [deref_val])) fun u hu => ?_
  by_cases a : role ≠ .follower ∧ H.l.party ∈ H.l.task.dealtTo b
  swap
  · rw [if_neg (by simpa [hu] using a), deal_none]
    exact (spec_ok _).2 (by rw [if_neg a]; exact ⟨rfl, rfl⟩)
  obtain ⟨hr, hi⟩ := id a
  obtain rfl : early = true := he hr
  rw [if_pos (by simpa [hu] using a)]
  have s1 := hd.small false; have s2 := hd.small true
  refine spec_bind (dealings_spec (h := false) side_p hd hg) fun m hm => spec_bind (values_spec m) fun v1 hv1 => ?_
  have z1 : Form.size [(false, m.val)] ≤ 2 ^ 24 := by simp [Form.size, width]; omega
  refine spec_bind (Bits.form_len_spec hv1 (by omega)) fun p hp => ?_
  refine spec_bind (dealings_spec (h := true) side_q hd hg) fun k hk => spec_bind (values_q_spec k) fun v2 hv2 => ?_
  have z2 : Form.size [(true, k.val)] ≤ 2 ^ 24 := by simp [Form.size, width]; omega
  refine spec_bind (Bits.form_len_spec hv2 (by omega)) fun p2 hp2 => ?_
  step as ⟨piece, e1⟩
  replace e1 : piece.val = (dealForm H.l.task b).size := by rw [e1, hp, hp2, hm, hk]; simp [Form.size, dealForm, dealings, side]
  obtain ⟨o1, o2⟩ := own
  simp only [uncurry_apply_pair, secret_deref, bind_tc_ok]
  have ho' (hi : H.l.party ∈ H.l.task.dealers) : HoldsBoth (o1, o2) (dealings H.l.task b) (ownRow H b) := by rwa [OwnIs, if_pos ⟨hr, hi⟩] at ho
  refine spec_bind (deal_points_spec (h := false) side_p copies_p hc hr (hN hr) hd hi _ (fun hi => by rw [deref_val]; exact holdsIn_p.2 (ho' hi).1) hl ht hs n hf hh
    _ _ rfl e1) fun r1 h1 => ?_
  refine spec_bind (deal_points_spec (h := true) side_q copies_q hc hr (hN hr) hd hi _ (fun hi => by rw [deref_val]; exact holdsIn_q.2 (ho' hi).2) hl ht hs n hf hh
    _ _ (by rw [hp, hm]; rfl) e1) fun r2 h2 => (spec_ok _).2 ?_
  rw [if_pos a]; exact ⟨holdsIn_p.1 h1, holdsIn_q.1 h2⟩
/-- The part that a dealer's row v has in the dealt values. -/
theorem deal_part_spec {early} (hc : ChannelIs role early skew ch H) (hr : role ≠ .follower) (hd : DealIs d H.l.task b)
    {F : Type} {I : field.Scalar F} {h : Bool} [Fact (modulus h).Prime] {L : Laws I (modulus h)} (S : Side L h) (own : Slice F) {v : Vals}
    (ho : HoldsIn L h own.val (side h (dealings H.l.task b)) v) :
    deal.Deal.part I d ch own ⦃ r => HoldsIn L h (show alloc.vec.Vec F from r).val (side h (H.l.task.plan.count H.l.task b))
      (H.l.task.plan.outputs H.l.task b [H.l.party] fun _ => v) ⦄ := by
  have hg := hc.group; have w := width_facts hg.sound; have f := hg.f
  obtain ⟨o1, o2⟩ := holdsIn_iff.1 ho
  unfold deal.Deal.part
  refine spec_bind hg.dealers_spec fun dl hdl => ?_
  have dll : dl.val.length = H.l.task.dealers.length := by simpa [placesOf] using congrArg List.length hdl
  step as ⟨width, ew⟩
  replace ew : width.val = H.l.task.width := by scalar_tac
  refine spec_bind (hg.point_party hc.member (hc.me_eq hr)) fun y ey => ?_
  simp only [Std.lift, bind_tc_ok, secret_new]
  refine spec_bind (small_u8 L y) fun x ⟨gx, ex⟩ => spec_bind (points_powers_spec L x gx width) fun pw ⟨c1, c2⟩ => ?_
  have cl : pw.val.length = width.val := by rw [← List.length_map L.val, c2, powL_length]
  refine spec_bind (deal_count_spec S hd) fun total ht => ?_
  rw [← ht]
  unfold deal.Deal.part_loop
  refine index_loop _ (fun k (out : alloc.vec.Vec F) => HoldsIn L h out.val k (H.l.task.plan.outputs H.l.task b [H.l.party] fun _ => v)) _ _ _ _ (by simp)
    ⟨by simp, rfl⟩ ?_ ?_
  · intro k it it' out hk en I0
    have hq : k.val / H.l.task.width < own.val.length := by
      rw [ho.length, side_dealings, ← ht, Check.ceilDiv, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le w.2.1, Nat.succ_mul]
      have := Nat.div_mul_le_self k.val H.l.task.width; omega
    have ol := I0.length
    simp only [deal.Deal.part_loop.body, en, bind_tc_ok]
    step as ⟨m, em⟩
    have ml : m.val < pw.val.length := by rw [em, cl]; exact Nat.mod_lt _ (by omega)
    step as ⟨a, ea⟩
    step as ⟨n, en'⟩
    rw [ew] at en' em
    step as ⟨c, ec⟩
    refine spec_bind (L.mul a c (ea ▸ c1 _ (List.getElem_mem _)) (ec ▸ o1 _ (List.getElem_mem _))) fun z ⟨gz, ez⟩ => ?_
    refine spec_bind (PointsSym.secret_push' _ out z (by scalar_tac)) fun r er => (spec_ok _).2 ⟨_, rfl, ?_⟩
    obtain ⟨i1, i2⟩ := holdsIn_iff.1 I0
    refine holdsIn_iff.2 ⟨fun u hu => ?_, ?_⟩
    · rw [er] at hu; exact (List.mem_append.1 hu).elim (i1 u) fun e => by rw [List.mem_singleton.1 e]; exact gz
    · have a1 : L.val a = (G.point H.l.party : ZMod (modulus h)) ^ m.val := by
        rw [ea, ← List.getElem_map L.val (h := by simpa using ml)]; simp only [c2, powL_get, ex, ey]
      have a2 : L.val c = half h (v n.val) := by
        rw [ec, ← List.getElem_map L.val (h := by simpa [en'] using hq)]; simp only [o2, List.getElem_map, List.getElem_range]
      rw [er, List.map_append, i2, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, ez, a1, a2,
        outputs_half _ _ _ _ (by rw [ht] at hk; exact hk), em, en']
      simp
  · intro it it' out en I0
    simp only [deal.Deal.part_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I0⟩
end Refine.Helped

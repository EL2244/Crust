import Refine.GraupelKeygen.Proof.LateOwn
import Refine.GraupelKeygen.Proof.Shares
/-! # src/late.rs: rounds 26, 28 and 29 leave -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}

variable {s : late.Late} {st : Late} {ch : Chan} {L : moulin_mpc.channel.Landed} {l : Landed}
/-- The values in the first field of a reply. -/
theorem first_values (w : Wide) {c N n rest} (hc : ChannelIs c ch) (hp : ch.party) (hN : ch.parties = first N)
    (hl : Heard ch (.values n :: rest) L l) (hn : n ≤ 2 ^ 24) :
    moulin_mpc.channel.Landed.values moulin_core.field.Fp.Insts.Moulin_coreFieldScalar L 0#usize ⦃ x =>
      Holding x.val (l.values Moulin.P 0) ∧ (l.values Moulin.P 0).length = n ⦄ := by
  refine values_of w hl (i := 0#usize) (dst := .signers) rfl (fun _ => .inl ?_) hn
  have := (hc.keys hp).1
  rw [hN] at this ⊢
  simpa [Parties.places, Parties.IsNew, first] using this
omit X in
theorem both_upTo {α β : Type} {R : α → β → Prop} {n f g} (h : ∀ i < n, R (f i) (g i)) : List.Forall₂ R (upTo n f) (upTo n g) :=
  List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun i hi => h i (List.mem_range.1 hi)))
omit X in
theorem rel_imp {α β : Type} {R Q : α → β → Prop} {a b} (h : Option.Rel R a b) (i : ∀ x y, R x y → Q x y) : Option.Rel Q a b := by
  cases h
  · exact .some (i _ _ ‹_›)
  · exact .none
omit X in
theorem padded_length (O) (st : Late) (x : List Fp) : (st.padded O x).length = (x.length * 44 + 7) / 8 := by
  simp [Late.padded, packMod, Chan.pad, bitsOf_P]

theorem project_spec (hU : Lawful U) (h : Moved U s st ch L l) (hr : st.round = 25) :
    late.Late.project s L ⦃ r => Stepped U r (Late.project calls U { st with ch, round := 26 } l) ⦄ := by
  obtain ⟨s₀, h0, es, er, hc, ech, hl⟩ := h
  obtain ⟨c, n, rfl⟩ : ∃ c n, s = { s₀ with channel := c, round := n } := ⟨_, _, es⟩
  obtain ⟨d, rfl⟩ : ∃ d, ch = { st.ch with dg := d } := ⟨_, ech⟩
  clear es ech
  have w := hU.1
  have big : Usize.max = 2 ^ 64 - 1 := w
  rw [hr] at er hl
  dsimp only at er hc
  obtain ⟨sid, sid', om, oml⟩ := h0.coins
  rw [hr] at oml
  have lo := om.length
  obtain ⟨y, hy, keeps⟩ := h0.rows (by omega)
  obtain ⟨op1, op2, op3⟩ := (if_neg (by omega : ¬ st.round = 23)).mp h0.opened
  set st' : Late := Late.takeCoin { st with ch := { st.ch with dg := d }, round := 26 } l with hst
  have p : draws.places.PROJECTION.val = 512 := by simp [draws.places.PROJECTION]
  unfold late.Late.project
  refine spec_bind (first_values w hc h0.channel.2.1 h0.channel.2.2.1 hl (by norm_num)) fun x ⟨hx, lx⟩ => ?_
  have lx' := hx.length
  refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by simp only [deref_val]; omega)) fun v1 hv1 => ?_
  have om' : Holding v1.val st'.pub.omega := by rw [hv1, deref_val]; exact holding_append om hx
  have oml' : st'.pub.omega.length = 24 := by show (st.pub.omega ++ _).length = 24; rw [List.length_append]; omega
  refine spec_bind (coin_spec _ st'.pub 1#usize om' (by rw [oml']; rfl)) fun co ⟨hco, lco⟩ => ?_
  refine spec_bind (projection_new_spec hU.2.2.1 _ co _ hco lco) fun m hm => ?_
  rw [sid] at hm
  replace hm : MatrixIs m (U.projection st'.pub.sid (st'.pub.coin 1)) := hm
  have next : LateIs U { s₀ with channel := c, round := n, own := none, «public» := { s₀.public with omega := v1 }, projection := some m }
      { st' with masks := none } :=
    { channel := ⟨hc, h0.channel.2⟩, held := h0.held, round := ⟨er, show 23 ≤ 26 by decide, show 26 ≤ 31 by decide⟩, waits := fun _ h => absurd rfl h
      rows := fun _ => ⟨y, hy, keeps⟩, own := .none, coins := ⟨sid, sid', om', show _ = 12 * ((26 - 22) / 2) from oml'⟩
      uploads := ⟨nofun, fun h => absurd h.1 (show ¬ 26 < 26 by decide)⟩
      forms := ⟨h0.forms.1, by have := h0.forms.2; rw [hr] at this; exact this⟩, points := h0.points
      opened := (if_neg (show ¬ 26 = 23 by decide)).mpr ⟨op1, op2, op3.trans (rho_more _ _ (by omega)).symm⟩
      table := ⟨fun h => absurd h (show ¬ 26 = 24 by decide), fun _ =>
        have := h0.table.2 (by omega); ⟨this.1.trans (table_more _ _ (by omega)).symm, this.2⟩⟩
      matrix := fun _ _ => ⟨m, rfl, hm⟩
      shown := (if_pos (show 26 < 27 by decide)).mpr ((if_pos (by omega : st.round < 27)).mp h0.shown)
      totals := ⟨fun _ => h0.totals.1 (by omega), fun h => absurd h (show ¬ 26 = 28 by decide)⟩
      check := ⟨fun h => absurd h (show ¬ 26 = 30 by decide), fun h => absurd h (show ¬ 30 ≤ 26 by decide),
        fun h => absurd h (show ¬ 26 = 31 by decide)⟩ }
  simp only [asks, plumb]
  have own := h0.own
  generalize eo : s₀.own = o at own
  generalize em : st.masks = ms at own
  cases own
  case' none =>
    have spec : Late.project calls U { st with ch := { st.ch with dg := d }, round := 26, masks := none } l = .ok (.send ([] ++
        st'.padded calls (upTo 1024 fun i => st'.share U (2 + i))), some { st' with masks := none }) := rfl
    have hf : bytes (alloc.vec.Vec.new U8).val = [] ∧ (alloc.vec.Vec.new U8).val.length < 2 ^ 29 := by simp
    rw [spec]
    generalize alloc.vec.Vec.new U8 = front at hf ⊢
    generalize ([] : Bytes) = Y at hf ⊢
    dsimp only
  case' some o f ho =>
    refine spec_bind (projected_spec hU o m st' f ho.1 (ho.2 (by omega)) hm) fun r hr => ?_
    have spec : Late.project calls U { st with ch := { st.ch with dg := d }, round := 26, masks := some f } l =
      (test .OwnWidth (∀ b < 55, ∀ r, 0 ≤ st'.projected U f b r + 2 ^ (width b - 1) ∧ st'.projected U f b r + 2 ^ (width b - 1) < 2 ^ width b) >>=
        fun _ => .ok (.send (write (ofUploaders 26) (upTo 55 fun b => List.ofFn fun r => (st'.projected U f b r + 2 ^ (width b - 1)).toNat) ++
          st'.padded calls (upTo 1024 fun i => st'.share U (2 + i))), some { st' with masks := none })) := rfl
    rw [spec, test]
    dsimp only at hr
    split at hr
    swap
    · rw [if_neg ‹_›, hr]; simp only [asks, plumb]; exact (spec_ok _).2 rfl
    obtain ⟨front, rfl, e⟩ := hr
    have hf : bytes front.val = _ ∧ front.val.length < 2 ^ 29 := ⟨e, by
      rw [← bytes_length, e, write_length]
      · exact (uploads_sane 26).2.1
      · exact both_upTo fun _ _ => List.length_ofFn⟩
    rw [if_pos ‹_›, ok_bind, project_loops]
    generalize write _ _ = Y at hf ⊢
    simp only [asks, plumb]
  all_goals
    refine spec_bind (values_spec (st := st') hy keeps hc.place op2) ?_
    rintro _ ⟨val, rfl, hval⟩
    have lval := holding_len hval
    simp only [At.long] at lval
    simp only [asks, plumb]
    step as ⟨r1, r1a, r1b⟩
    step as ⟨a1, ha1⟩
    step as ⟨i1, hi1⟩
    step as ⟨r2, r2a, r2b⟩
    step as ⟨a2, ha2⟩
    step as ⟨i2, hi2⟩
    step as ⟨s2, hs2, _⟩
    have e2 := holding_slice hval (a := i1.val) (b := i2.val) (by simp only [At.long]; omega)
    rw [← hs2, show i2.val - i1.val = 28672 by omega, show i1.val = At.m by simp only [At.m]; omega] at e2
    refine spec_bind (of_values_spec hm s2 28672 le_rfl _ e2) fun v3 hv3 => ?_
    refine spec_bind (distance_spec _ st' hc.place _ (by simpa using hval)) fun u hu => ?_
    refine spec_bind (of_values_spec hm _ 128 (by norm_num) _ (by simpa using hu)) fun v6 hv6 => ?_
    have l3 := holding_len hv3; have l6 := holding_len hv6
    refine spec_bind (secret_extend _ (fun _ => rfl) v3 _ (by simp only [deref_val]; omega)) fun v7 hv7 => ?_
    step as ⟨b, hb⟩
    have e7 := holding_append hv3 hv6
    rw [← deref_val v6, ← hv7] at e7
    obtain ⟨F, e8, e9⟩ : ∃ F : ℕ → Fp, Holding v7.val (upTo 1024 F) ∧ ∀ k < 1024,
        F k + (st'.carried (At.m2 + k) + st'.one * st'.pub.shift (At.m2 + k)) = st'.share U (2 + k) := by
      refine ⟨fun k => st'.share U (2 + k) - (st'.carried (At.m2 + k) + st'.one * st'.pub.shift (At.m2 + k)), ?_, fun k _ => sub_add_cancel ..⟩
      rw [show 1024 = 512 + 512 from rfl, upTo_add]
      convert e7 using 2 <;> refine upTo_congr fun k hk => ?_
      · rw [Late.share, form_masks _ _ _ hk, add_sub_cancel_right]
        exact Finset.sum_congr rfl fun i hi => by rw [entry_eq _ hk ((Finset.mem_range.1 hi).trans (by norm_num))]
      · rw [Late.share, show 2 + (512 + k) = 514 + k by omega, form_distance _ _ _ hk,
          show At.m2 + (512 + k) = At.m3 + k by simp only [At.m2, At.m3]; omega, add_sub_cancel_right]
        exact Finset.sum_congr rfl fun i hi => by rw [entry_eq _ hk ((Finset.mem_range.1 hi).trans (by norm_num))]
    refine spec_bind (project_loop_spec val v7 b (by omega) hval e8) fun sh hsh => ?_
    refine spec_bind (padded_spec (st := st') w hc h0.channel.2.1 n ⟨er, by omega⟩ rfl sh _ (holding_congr hsh e9) (by simp)) fun v8 hv8 => ?_
    have l8 : v8.val.length = 5632 := by rw [← bytes_length, hv8, padded_length, upTo_length]
    refine spec_bind (extend_spec front _ (by simp only [deref_val]; omega)) fun msg hmsg => ?_
    step
    exact ⟨by simp only [MoveIs, hmsg, bytes_append, deref_val, hf.1, hv8], _, rfl, next⟩

theorem sum_digits_spec (hU : Lawful U) (h : Moved U s st ch L l) (hr : st.round = 27) :
    late.Late.sum_digits s L ⦃ r => let st' := Late.takeCoin { st with ch, round := 28 } l
      Stepped U r (.ok (st'.sendValues calls (upTo 4364 fun d => st'.share U (1026 + d)) [])) ⦄ := by
  obtain ⟨s₀, h0, es, er, hc, ech, hl⟩ := h
  obtain ⟨c, n, rfl⟩ : ∃ c n, s = { s₀ with channel := c, round := n } := ⟨_, _, es⟩
  obtain ⟨d, rfl⟩ : ∃ d, ch = { st.ch with dg := d } := ⟨_, ech⟩
  clear es ech
  have w := hU.1
  have big : Usize.max = 2 ^ 64 - 1 := w
  rw [hr] at er hl
  dsimp only at er hc
  obtain ⟨sid, sid', om, oml⟩ := h0.coins
  rw [hr] at oml
  have lo := om.length
  obtain ⟨y, hy, keeps⟩ := h0.rows (by omega)
  obtain ⟨m, em, hm⟩ := h0.matrix (by omega) (by omega)
  obtain ⟨op1, op2, op3⟩ := (if_neg (by omega : ¬ st.round = 23)).mp h0.opened
  obtain ⟨sh1, sh2⟩ := (if_neg (by omega : ¬ st.round < 27)).mp h0.shown
  obtain ⟨t1, t2, t3, t4⟩ := h0.table.2 (by omega)
  set st' : Late := Late.takeCoin { st with ch := { st.ch with dg := d }, round := 28 } l with hst
  unfold late.Late.sum_digits
  refine spec_bind (first_values w hc h0.channel.2.1 h0.channel.2.2.1 hl (by norm_num)) fun x ⟨hx, lx⟩ => ?_
  have lx' := hx.length
  refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by simp only [deref_val]; omega)) fun v1 hv1 => ?_
  have om' : Holding v1.val st'.pub.omega := by rw [hv1, deref_val]; exact holding_append om hx
  have oml' : st'.pub.omega.length = 36 := by show (st.pub.omega ++ _).length = 36; rw [List.length_append]; omega
  have rho' : fixed 32 s₀.public.rho.val = st'.pub.rho := op3.trans (rho_more _ _ (by omega)).symm
  have table' : bytes s₀.public.table.val = st'.pub.table := t1.trans (table_more _ _ (by omega)).symm
  replace hm : MatrixIs m (U.projection st'.pub.sid (st'.pub.coin 1)) := by
    rw [show st'.pub.coin 1 = st.pub.coin 1 from coin_more st.pub _ (by omega)]; exact hm
  refine spec_bind (values_spec (st := st') hy keeps hc.place op2) ?_
  rintro _ ⟨val, rfl, hval⟩
  have lval := holding_len hval
  simp only [At.long] at lval
  simp only [asks, plumb]
  step as ⟨r1, r1a, r1b⟩
  step as ⟨a1, ha1⟩
  step as ⟨i1, hi1⟩
  step as ⟨r2, r2a, r2b⟩
  step as ⟨a2, ha2⟩
  step as ⟨i2, hi2⟩
  step as ⟨s2, hs2, _⟩
  have e2 := holding_slice hval (a := i1.val) (b := i2.val) (by simp only [At.long]; omega)
  rw [← hs2, show i2.val - i1.val = 4364 by omega, show i1.val = At.n by simp only [At.n]; omega] at e2
  refine spec_bind (alloc.slice.Slice.to_vec_spec _ s2 fun _ _ => rfl) fun v3 hv3 => ?_
  have e3 : v3.val = s2.val := by rw [hv3]; rfl
  simp only [late.Late.matrix, Option.mem_def.1 em, core.option.Option.as_ref, asks, plumb]
  refine spec_bind (all_sums_spec hU (p := { s₀.public with omega := v1 }) (v := st'.pub)
    ⟨sid, om', oml'.ge, rho', table', t2, t3, sh1, sh2⟩ hm val.deref _ ((deref_val val).symm ▸ hval)) fun parts hp => ?_
  obtain ⟨-, hp1, hp2⟩ := hp
  refine spec_bind (sum_digits_loop_spec parts _ v3 (h0.totals.1 (by omega)) (e3 ▸ e2) hp1
    (by rw [← nats_length, hp2]; simp)) ?_
  rintro ⟨tot, sh⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  simp only [plumb]
  refine send_values_spec (st := st') w ⟨hc, h0.channel.2.1, h0.channel.2.2.1, h0.held.2.2.1, er, fun c' r hc' aw hf => ?_⟩ sh _ _
    (holding_congr h2 fun k hk => by rw [Late.share, form_digit _ _ _ hk]) ⟨_, by rw [upTo_length]; rfl⟩ (by simp)
    (show 28 < 64 by decide) (.inl ⟨rfl, show 28 ≠ 29 by decide⟩)
  exact
    { channel := ⟨hc', h0.channel.2⟩, held := h0.held, round := ⟨er, show 23 ≤ 28 by decide, show 28 ≤ 31 by decide⟩
      waits := fun _ _ => ⟨aw, hf⟩, rows := fun _ => ⟨y, hy, keeps⟩
      own := rel_imp h0.own fun _ _ h => ⟨h.1, fun _ => h.2 (by omega)⟩
      uploads := up_keep h0.uploads (show st.round < 26 ↔ 28 < 26 by omega)
      coins := ⟨sid, sid', om', show _ = 12 * ((28 - 22) / 2) from oml'⟩
      forms := ⟨h0.forms.1, by have := h0.forms.2; rw [hr] at this; exact this⟩, points := h0.points
      opened := (if_neg (show ¬ 28 = 23 by decide)).mpr ⟨op1, op2, rho'⟩
      table := ⟨fun h => absurd h (show ¬ 28 = 24 by decide), fun _ => ⟨table', t2, t3, t4⟩⟩
      matrix := fun _ _ => ⟨m, rfl, hm⟩
      shown := (if_neg (show ¬ 28 < 27 by decide)).mpr ⟨sh1, sh2⟩
      totals := ⟨fun h => absurd h (show ¬ 28 < 28 by decide), fun _ => h1 ▸ hp2⟩
      check := ⟨fun h => absurd h (show ¬ 28 = 30 by decide), fun h => absurd h (show ¬ 30 ≤ 28 by decide),
        fun h => absurd h (show ¬ 28 = 31 by decide)⟩ }

omit X in
theorem list_loop_spec (w : Wide) (x : alloc.vec.Vec U64) (fields : alloc.vec.Vec moulin_mpc.wire.Field) (each b : Usize) (he : each.val = 10)
    (hb : b.val = 6) (hf : fields.val.map fieldOf = ofAll 29) (y : (l : Fin 6) → ℕ → ZMod (primeQ l))
    (hx : nats x.val = (List.ofFn fun l : Fin 6 => upTo 10 fun k => (y l k).val).flatten) :
    late.Late.list_loop ⟨0#usize, b⟩ x fields each (alloc.vec.Vec.new U8) ⦃ r =>
      bytes r.val = write (formsQ 10) (List.ofFn fun l : Fin 6 => upTo 10 fun k => (y l k).val) ∧ r.val.length = 210 ⦄ := by
  set vs := List.ofFn fun l : Fin 6 => upTo 10 fun k => (y l k).val with hvs
  have lv : vs.length = 6 := List.length_ofFn
  have lq : (formsQ 10).length = 6 := List.length_ofFn
  have l10 : ∀ v ∈ vs, v.length = 10 := fun v hv => by obtain ⟨l, rfl⟩ := (List.mem_ofFn' _ _).1 hv; exact upTo_length _ _
  have lx : x.val.length = 60 := by
    rw [← nats_length, hx, List.length_flatten, List.map_congr_left (g := fun _ => 10) l10]; simp [lv]
  have l2 : fields.val.length = 2 := by simpa [ofAll] using congrArg List.length hf
  have e1 : formsOf (fields.val[1]'(by omega)).entry.val = formsQ 10 := by
    have := congrArg (·[1]?) hf
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show 1 < fields.val.length by omega), Option.map_some] at this
    exact congrArg Field.entry (Option.some.inj this)
  have le : (fields.val[1]'(by omega)).entry.val.length = 6 := by simpa [formsOf, lq] using congrArg List.length e1
  have short : len (formsQ 10) = 210 ∧ ∀ f ∈ formsQ 10, f.Sane ∧ f.bits ≤ 38 := by unfold Form.Sane; decide +kernel
  have all : List.Forall₂ (fun (f : Form) (v : List ℕ) => v.length = f.count ∧ ∀ x ∈ v, x < 2 ^ f.bits) (formsQ 10) vs := by
    refine List.forall₂_iff_get.2 ⟨by rw [lq, lv], fun k h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, formsQ, hvs, List.getElem_ofFn, upTo_length, Form.mod, true_and]
    intro a ha
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 ha
    exact val_lt_bits _
  unfold late.Late.list_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = write ((formsQ 10).take k) (vs.take k)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' o hi e ho
    unfold late.Late.list_loop.body
    simp only [e, plumb, vec_get fields (i := 1#usize) (by simp [l2])]
    rw [vec_get _ (i := i) (by exact lt_of_lt_of_eq (by omega) le.symm), bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨j, hj⟩
    step as ⟨c, hc⟩
    rw [he] at ha hc
    step as ⟨s, hs, _⟩
    refine spec_bind (write_turn w (k := i.val) (by omega) (by omega) (by simp only [← e1, formsOf, List.getElem_map]; rfl)
      (short.2 _ (List.getElem_mem _)) (by rw [short.1]; norm_num) all o ho s ?_) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
    have cut : vs.flatten = (vs.take i.val).flatten ++ vs[i.val]'(by omega) ++ (vs.drop (i.val + 1)).flatten := by
      conv_lhs => rw [← List.take_append_drop i.val vs, List.drop_eq_getElem_cons (show i.val < vs.length by omega)]
      rw [List.flatten_append, List.flatten_cons, List.append_assoc]
    have lt : (vs.take i.val).flatten.length = a.val := by
      rw [List.length_flatten, List.map_congr_left (g := fun _ => 10) fun v hv => l10 v (List.mem_of_mem_take hv)]
      rw [List.map_const', List.sum_replicate, List.length_take, smul_eq_mul]; omega
    rw [hs, List.slice, nats, List.map_take, List.map_drop]
    change ((nats x.val).drop _).take _ = _
    rw [hx, cut, List.append_assoc, List.drop_left' lt, List.take_left' (by rw [l10 _ (List.getElem_mem _)]; omega)]
  · intro it it' o e ho
    unfold late.Late.list_loop.body
    simp only [e, plumb]
    rw [hb, List.take_of_length_le lq.le, List.take_of_length_le lv.le] at ho
    refine (spec_ok _).2 ⟨_, rfl, ho, ?_⟩
    rw [← bytes_length, ho, write_length (all.imp fun _ _ h => h.1), short.1]

theorem list_spec (hU : Lawful U) (h : Moved U s st ch L l) (hr : st.round = 28) :
    late.Late.list s L ⦃ r => Stepped U r (Late.list calls U { st with ch, round := 29 } l) ⦄ := by
  obtain ⟨s₀, h0, es, er, hc, ech, hl⟩ := h
  obtain ⟨c, n, rfl⟩ : ∃ c n, s = { s₀ with channel := c, round := n } := ⟨_, _, es⟩
  obtain ⟨d, rfl⟩ : ∃ d, ch = { st.ch with dg := d } := ⟨_, ech⟩
  clear es ech
  have w := hU.1
  have big : Usize.max = 2 ^ 64 - 1 := w
  rw [hr] at er hl
  dsimp only at er hc
  obtain ⟨sid, sid', om, oml⟩ := h0.coins
  rw [hr] at oml
  obtain ⟨f1, f2⟩ := h0.forms
  rw [hr] at f2
  replace f2 : st.forms.length = 1026 := f2
  have lf := f1.length
  obtain ⟨y, hy, keeps⟩ := h0.rows (by omega)
  obtain ⟨-, com, valid, -⟩ := h0.held
  unfold late.Late.list
  refine spec_bind (first_values w hc h0.channel.2.1 h0.channel.2.2.1 hl (by norm_num)) fun x ⟨hx, lx⟩ => ?_
  have lx' := hx.length
  simp only [late.Late.sizes, plumb]
  have et : (UScalar.cast .Usize s₀.committee.threshold).val = st.com.T := by rw [← com.1]; scalar_tac
  refine spec_bind (digit_sums_hold_spec (v := st.pub) hU.2.2.2.2 _ _ _ _ (by simpa using hx) lx
    (by rw [et]; exact valid.2.1.trans valid.2.2.1) (by simpa using h0.totals.2 hr)) fun b hb => ?_
  rw [et] at hb
  refine spec_bind (check_spec _ _) ?_
  rintro _ rfl
  unfold Late.list test
  dsimp only
  cases b
  · rw [if_neg (c := st.pub.K4 U _ _) (fun h => by simpa using hb.2 h)]
    simp only [asks, plumb, if_false]
    exact (spec_ok _).2 rfl
  rw [if_pos (hb.1 rfl)]
  simp only [asks, plumb, if_true, ok_bind]
  refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by simp only [deref_val]; omega)) fun v hv => ?_
  have f' : Holding v.val (st.forms ++ l.values Moulin.P 0) := by rw [hv, deref_val]; exact holding_append f1 hx
  refine spec_bind (coin_spec _ st.pub 2#usize om (by rw [oml]; rfl)) fun co ⟨hco, lco⟩ => ?_
  simp only [zz_own, plumb]
  refine spec_bind (listed_spec (v := st.pub) hU _ co _ st.points sid hco lco (by simpa using h0.points)) fun li hli => ?_
  refine spec_bind (of_all_spec _ st.ch.parties) fun fields hfields => ?_
  step as ⟨a, ha⟩
  have six : graupel_fhe.opening.LIMBS.val = 6 := by simp [graupel_fhe.opening.LIMBS]
  step as ⟨each, heach⟩
  refine spec_bind (list_loop_spec w li fields each _ (by rw [heach, ha, six]) six
    (by rw [hfields.eq, show rounds.LIST.val = 29 by simp [rounds.LIST]]) _ hli) fun list ⟨hlist, llist⟩ => ?_
  set st' : Late := { st with ch := { st.ch with dg := d }, round := 29, forms := st.forms ++ l.values Moulin.P 0 } with hst
  refine spec_bind (coin_share_spec (st := st') hy keeps 3#usize (by decide)) ?_
  rintro _ ⟨val, rfl, hval⟩
  simp only [asks, plumb]
  have more : owned (alloc.slice.Slice.into_vec (Array.make 1#usize [list]).to_slice).val = [bytes list.val] := by
    simp [owned, alloc.slice.Slice.into_vec]
  refine spec_mono (send_values_spec (st := st') w ⟨hc, h0.channel.2.1, h0.channel.2.2.1, valid, er, fun c' r hc' aw hf => ?_⟩ val _ _
    hval ⟨_, by rw [Late.coinShare, upTo_length]; rfl⟩ (by simp [Late.coinShare]) (show 29 < 64 by decide)
    (.inr ⟨rfl, by rw [more]; simp [llist]⟩)) fun r hr => by rw [more, hlist] at hr; exact hr
  exact
    { channel := ⟨hc', h0.channel.2⟩, held := h0.held, round := ⟨er, show 23 ≤ 29 by decide, show 29 ≤ 31 by decide⟩
      waits := fun _ _ => ⟨aw, hf⟩, rows := fun _ => ⟨y, hy, keeps⟩
      own := rel_imp h0.own fun _ _ h => ⟨h.1, fun _ => h.2 (by omega)⟩
      uploads := up_keep h0.uploads (show st.round < 26 ↔ 29 < 26 by omega)
      coins := ⟨sid, sid', om, show _ = 12 * ((29 - 22) / 2) from oml⟩
      forms := ⟨f', show (st.forms ++ _).length = 5390 by rw [List.length_append]; omega⟩, points := h0.points
      opened := (if_neg (show ¬ 29 = 23 by decide)).mpr ((if_neg (by omega : ¬ st.round = 23)).mp h0.opened)
      table := ⟨fun h => absurd h (show ¬ 29 = 24 by decide), fun _ => h0.table.2 (by omega)⟩
      matrix := fun _ _ => h0.matrix (by omega) (by omega)
      shown := (if_neg (show ¬ 29 < 27 by decide)).mpr ((if_neg (by omega : ¬ st.round < 27)).mp h0.shown)
      totals := ⟨fun h => absurd h (show ¬ 29 < 28 by decide), fun h => absurd h (show ¬ 29 = 28 by decide)⟩
      check := ⟨fun h => absurd h (show ¬ 29 = 30 by decide), fun h => absurd h (show ¬ 30 ≤ 29 by decide),
        fun h => absurd h (show ¬ 29 = 31 by decide)⟩ }
end Refine.GraupelKeygen

import Refine.Seed.Statement.Bridge
import Refine.Seed.Proof.Session.Reads
import Refine.Seed.Proof.Votes
import Refine.Seed.Proof.Parse

/-! # The calls on a well-formed table -/

namespace Refine.Seed.Bridge.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Refine.Seed.Bridge Classical
open Finset Refine.Seed.Proof Refine.Seed.Session.Proof Rust Result ControlFlow
open _root_.Seed.Session (Table tag dom)
attribute [local irreducible] rising

variable {st : setup.Setup} {t : Bridge.Made st} {x : table.Table}

theorem made_of (h : Formed t) : TableRead.Made t :=
  ⟨h.1, h.2.1, h.2.2.1, by rw [h.2.2.2.1]; simp only [card_eq_zero], fun v k hk c =>
    h.2.2.2.2.1 v _ (List.mem_toFinset.2 (List.mem_take_iff_getElem.2 ⟨k, by omega, rfl⟩))⟩

open _root_.Seed.Session in
theorem formed_of {H π m} (hr : Reached H st π m) (ht : m.table = some t) : Formed t := by
  have hm := TableRead.made hr t ht
  have i := Reached.inv hr
  obtain ⟨g, y, rfl⟩ := i.made t ht
  refine ⟨hm.dealers, hm.listed, hm.enough, by rw [hm.helpers]; simp only [card_eq_zero], fun v j hj => ?_,
    fun j hj h hh => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.1 (List.mem_toFinset.1 hj)
    exact hm.base v k _ (by omega)
  · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (mem_dom.1 hh).2
    obtain ⟨-, e, len⟩ := i.filed h a ha
    have hj' : j ∈ dom (p := model st) () a := by
      have o : ∀ t : Bridge.Made st, t.dealers = dealers (env H st π) m → others t = missing (env H st π) m := fun t e => by
        ext j; simp only [others, missing, e, mem_sdiff, env]
      rwa [e, ← o (_root_.Seed.Session.tableOf (planOf H st π m) (env H st π) m g y) rfl]
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (mem_dom.1 hj').2
    refine ⟨c.1, ?_, len j c hc⟩
    show ((m.files h).bind (· j)).map (·.1) = some c.1
    rw [ha, Option.bind_some, hc]; rfl

theorem whole (h : Formed t) {j} (hj : j ∈ rising (others t)) :
    ∀ a ∈ rising t.listed, ((t.capsule j a).getD []).length = 1568 := fun a ha => by
  obtain ⟨c, e, l⟩ := h.2.2.2.2.2 j (mem_rising.1 hj) a (mem_rising.1 ha)
  rw [Option.mem_def.1 e]; exact l

theorem accepted {H} (hs : SetupOk st) (h : Formed t) (hx : TableIs H t x) : Accepted st x := by
  have hn := TableRead.names_of hx
  refine ⟨TableRead.head_ok hs (made_of h) hn, ?_⟩
  show x.capsules.val.length = 1568 * x.head.missing.val.length * x.head.helpers.val.length
  rw [← Rust.nats_length, show nats x.capsules.val = Session.capsuleBytes t from hx.2.1.1, Session.capsuleBytes,
    Params.flat_len fun j hj => Params.flat_len (whole h hj), TableRead.count_of hn.missing, TableRead.count_of hn.helpers,
    rising_length, rising_length]
  ring

theorem ends : Ends := fun _ _ => ⟨fun _ _ _ => formed_of, fun _ _ => accepted⟩

theorem head_of_ok {b : List U8} {hd : table.Head} (h : headOf st b = some (headView hd)) : HeadOk st hd := by
  dsimp only [headOf] at h
  obtain ⟨⟨-, -, d, hp, c1, c2⟩, h⟩ := Parse.ite_some h
  obtain ⟨cv, hcv, e⟩ := Option.map_eq_some_iff.mp h
  simp only [headView, Prod.mk.injEq] at e
  obtain ⟨-, eD, eM, eH, eC, -⟩ := e
  obtain ⟨-, l, r⟩ := unpack12_lt hcv
  have rise : ∀ {a} {l : List U16}, setOf b a = nats l → l.Pairwise (·.val < ·.val) := fun {a l} e =>
    List.pairwise_map.1 (show (nats l).Pairwise (· < ·) from e ▸ (sets_match.1 b a).1)
  have range : ∀ {a} {l : List U16}, setOf b a = nats l → (∀ x ∈ setOf b a, x ≤ st.n.val) →
      ∀ j ∈ l, 1 ≤ j.val ∧ j.val ≤ st.n.val := fun {a l} e c j hj =>
    have m : j.val ∈ setOf b a := e ▸ List.mem_map_of_mem hj
    ⟨((sets_match.1 b a).2.1 _ m).1, c _ m⟩
  refine ⟨rise eD, range eD d, by rw [← eM, eD], rise eH, range eH hp, ?_, ?_, ?_, fun y hy => ?_⟩
  · rw [eD, Rust.nats_length] at c1; exact c1
  · rw [eH, eM, Rust.nats_length] at c2
    show hd.helpers.val.length = if hd.missing.val.length = 0 then _ else _
    rw [c2, ← Rust.nats_length hd.missing.val]
    simp only [List.length_eq_zero_iff]
  · rw [eC, Rust.nats_length] at l; exact l
  · exact r _ (eC ▸ List.mem_map_of_mem hy)

theorem accepted_bytes [varve.Ext] (H) (hH : DigestsAre H) (st root) (b : Slice U8) (hs : SetupOk st)
    (hb : 2 * b.length ≤ Usize.max) : table.Table.from_bytes st root b ⦃ r => ∀ x ∈ r, Accepted st x ⦄ := by
  refine spec_mono ((reading H hH).2 st root b hs hb) fun r ⟨e, _⟩ x hx => ?_
  rw [Option.mem_def.1 hx, Option.map_some, tableOf] at e
  obtain ⟨h, eh, e⟩ := Option.bind_eq_some_iff.1 e.symm
  obtain ⟨⟨len, -⟩, e⟩ := Parse.ite_some e
  obtain ⟨rs, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨-, e⟩ := Parse.ite_some e
  obtain ⟨rfl, e, -⟩ : h = headView x.head ∧ _ = nats x.capsules.val ∧ _ := by
    simpa only [Option.some.injEq, Prod.mk.injEq] using e
  refine ⟨head_of_ok eh, ?_⟩
  have := congrArg List.length e
  simp only [headView, Rust.nats_length, List.length_take, List.length_drop] at this len
  show x.capsules.val.length = 1568 * x.head.missing.val.length * x.head.helpers.val.length
  omega

theorem row_at {H} (hx : TableIs H t x) (v : Session.Rows st) :
    ∃ rw ∈ x.rows.val[v.val]?, rw.u.val = v.val + 1 ∧ Is rw.values.val (leafList t v) := by
  obtain ⟨lt, e⟩ := Params.rows_at v
  have a := congrArg (·[v.val]?) hx.2.2.1
  simp only [List.getElem?_map, List.getElem?_eq_getElem lt, e, Option.map_some] at a
  obtain ⟨rw, h1, h2⟩ := Option.map_eq_some_iff.1 a
  exact ⟨rw, h1, Prod.mk.inj h2⟩

theorem seed_spec [varve.Ext] {O} (hO : Bridge.CallsAre O) (r : Std.Array U8 48#usize) (view : U64) (s : Slice U16)
    {l : List F} (h : Is s.val l) (hl : 21 ≤ l.length) :
    table.seed r view s ⦃ a => key a = O.seed (dig r) view.val (packF (l.take 21)) ⦄ := by
  have hW : setup.WIDTH.val = 21 := by unfold setup.WIDTH; rfl
  have := usize_big
  have := h.len
  unfold table.seed
  step as ⟨v, hv, lv⟩
  have i : Is v.val (l.take 21) := by
    rw [hv, hW]; simpa [List.slice] using h.take 21
  apply spec_bind (packed_is v i (by rw [List.length_take_of_le hl]; unfold packedLen; omega))
  intro p hp
  refine spec_mono (hO.2.2 r view _) fun a ha => ?_
  rw [ha, Rust.deref_val]
  exact congrArg _ hp

theorem reads [varve.Ext] : Bridge.Reads := by
  intro O st t x hO hs ht hx v
  have hm := made_of ht
  have hn := TableRead.names_of hx
  obtain ⟨rw, h1, hu, hv⟩ := row_at hx v
  have hb := TableRead.bound hs hO.1.2.1 (TableRead.head_ok hs hm hn) hx (List.mem_of_getElem? h1)
  refine ⟨rw, h1, hu, fun view j b => hu ▸ TableRead.check_at hO.1 hs hm hn hu hv hb view j b, fun view voters fields => ?_⟩
  unfold table.Row.open_seed
  apply spec_bind (TableRead.open_at (π := nobody) hO.1 hs hm hn hu hv hb view voters fields)
  rintro o ⟨h1, h2⟩
  have e : o.map (fun y => fvs y.val) = if rowOfView st.plan view.val = some (v.val + 1) then
      (openedBy O t x.head v voters.val fields.val).map padList else none := by
    rw [h2, hu, openedBy]
    by_cases c : rowOfView st.plan view.val = some (v.val + 1)
    · rw [if_pos c]
      split
      · rename_i d
        rw [if_pos d.2]; rfl
      · rename_i d
        rw [if_neg fun a => d ⟨c, a⟩]; rfl
    · rw [if_neg c, if_neg fun a => c a.1]
  cases o with
  | none =>
    simp only [Rust.branch_none, bind_tc_ok, Rust.from_residual_eq, spec_ok]
    refine ⟨by simp, ?_⟩
    split_ifs at e ⊢
    · rw [Option.map_eq_none_iff.1 e.symm]; rfl
    · rfl
  | some y =>
    simp only [Rust.branch_some, bind_tc_ok]
    split_ifs at e with c
    swap
    · cases e
    obtain ⟨P, eP, e⟩ := Option.map_eq_some_iff.1 e.symm
    have i : Is (alloc.vec.Vec.deref y).val (padList P) := by rw [Rust.deref_val]; exact is_iff.2 ⟨h1 y rfl, e.symm⟩
    apply spec_bind (seed_spec hO x.head.run view _ i (by rw [Model.padList_length]; omega))
    intro a ha
    refine ret ⟨fun z hz => by cases hz; exact h1 y rfl, ?_⟩
    rw [if_pos c, eP, Option.map_some, Option.map_some, ha, hn.run, show fvs (a, y).2.val = padList P from e.symm, padList,
      List.take_left' List.length_ofFn]

theorem short_key_spec [varve.Ext] {H} (hH : Session.CallsAre H) (r : Std.Array U8 48#usize) (u : Usize) (j h : U16)
    (κ : Std.Array U8 32#usize) (hu : u.val < 2 ^ 32) (hj : j.val < 256) (hh : h.val < 256) :
    table.short_key r u j h κ ⦃ k => key k = H.key (dig r) u.val j.val h.val (key κ) ⦄ := by
  unfold table.short_key
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have e : i.val = u.val := by rw [hi]; scalar_tac
  have e1 : i1.val = j.val := by rw [hi1]; scalar_tac
  have e2 : i2.val = h.val := by rw [hi2]; scalar_tac
  refine spec_mono (hH.2.2.2.2.2.2.2.2.2.1 r i i1 i2 κ) fun k hk => ?_
  rw [hk, e, e1, e2]

theorem pt_val {j : U16} (h : j.val < 3329) : (pt j).val = j.val := val_cast h

/-- The ciphertext of helper number i to missing party number k. -/
theorem capsule_at (h : Formed t) (k : ℕ) (hk : k < (rising (others t)).length) (i : ℕ) (hi : i < (rising t.listed).length) :
    some (((Session.capsuleBytes t).drop (1568 * (k * #t.listed + i))).take 1568) =
      t.capsule (rising (others t))[k] (rising t.listed)[i] := by
  have w := whole h (List.getElem_mem hk)
  obtain ⟨c, e, l⟩ := h.2.2.2.2.2 _ (mem_rising.1 (List.getElem_mem hk)) _ (mem_rising.1 (List.getElem_mem hi))
  rw [Session.capsuleBytes, show 1568 * (k * #t.listed + i) = 1568 * (rising t.listed).length * k + 1568 * i by
      rw [rising_length]; ring, ← List.drop_drop, ← List.append_nil (List.flatMap _ (rising (others t))),
    Params.chunk_drop (fun j hj => Params.flat_len (whole h hj)) _ hk, Params.chunk_drop w _ hi, Option.mem_def.1 e]
  exact congrArg some (List.take_left' l)

section Field
variable [varve.Ext] {O : Bridge.Calls} (hO : Bridge.CallsAre O) (hs : SetupOk st) (ht : Formed t) {hd : table.Head}
  (hn : TableRead.Names t hd) {v : Session.Rows st} {rw : table.Row} (hu : rw.u.val = v.val + 1)
  (hv : Is rw.values.val (leafList t v))
include hO hs ht hn hu hv

theorem helped_fits {j : U16} (k i : Usize) (hk : hd.missing.val.idxOf? j = some k.val)
    (hi : i.val < hd.helpers.val.length) (κ : Std.Array U8 32#usize) :
    table.Row.helped rw st hd k i κ ⦃ o => o.isSome =
      decide (TableRead.Fit O.H nobody t v (pt j) (pt hd.helpers.val[i.val]) (key κ)) ⦄ := by
  have hh := TableRead.head_ok hs (made_of ht) hn
  obtain ⟨hk', ej, -⟩ := List.idxOf?_eq_some_iff.1 hk
  refine spec_mono (helped_spec (fine hs hh (TableRead.row_ok hs hn hu hv) (TableRead.pad_is hO.1 hd.run)) k i κ hk' hi)
    fun o ⟨_, h⟩ => ?_
  have idx : (nats hd.helpers.val).idxOf? hd.helpers.val[i.val].val = some i.val := by
    rw [nats_idx]
    refine List.idxOf?_eq_some_iff.2 ⟨hi, rfl, fun a ha e => ?_⟩
    have := List.pairwise_iff_getElem.1 hh.2.2.2.1 a i.val (by omega) hi ha
    rw [e] at this
    exact lt_irrefl _ this
  have m := TableRead.helper_eq (H := O.H) (π := nobody) hn v hk (x := hd.helpers.val[i.val].val)
    (List.mem_map_of_mem (List.getElem_mem hi)) (key κ)
  rw [idx, Option.bind_some] at m
  dsimp only at h
  rw [ej, hn.run, hu, hv.eq, show hd.dealers.length = #t.dealers from TableRead.count_of hn.dealers,
    show hd.helpers.length = #t.listed from TableRead.count_of hn.helpers, m] at h
  have := congrArg Option.isSome h
  rw [Option.isSome_map] at this
  rw [this]
  split_ifs with c
  · exact (decide_eq_true c).symm
  · exact (decide_eq_false c).symm

theorem field_spec (vt : table.Voter) (hj : vt.j.val < 3329) (ks : F → Key)
    (h0 : ks 0 = O.H.key t.run.1 (v.val + 1) vt.j.val 0 (key vt.secret.val))
    (hk : vt.j ∈ hd.missing.val → ∃ e : vt.keys.val.length = hd.helpers.val.length, ∀ i (hi : i < hd.helpers.val.length),
      ks (pt hd.helpers.val[i]) = O.H.key t.run.1 (v.val + 1) vt.j.val hd.helpers.val[i].val (key (vt.keys.val[i]'(e ▸ hi)).val))
    (own : st.sid = vt.sid ∧ hd.sid = vt.sid ∧ hd.run = vt.run) (hb : OfHead st hd rw) (view : U64) :
    table.Voter.field vt st hd rw view ⦃ o => o.map octets =
      if rowOfView st.plan view.val = some (v.val + 1) then fieldOf O t v (pt vt.j) ks else none ⦄ := by
  have := usize_big
  have hh := TableRead.head_ok hs (made_of ht) hn
  have H := fine hs hh (TableRead.row_ok hs hn hu hv) (TableRead.pad_is hO.1 hd.run)
  obtain ⟨sd, sm, sh⟩ := Model.small hs hh
  have n128 := hs.2.1
  have hf : st.f.val ≤ 128 := by have := hs.2.2.1; omega
  have md : pt vt.j ∈ t.dealers ↔ vt.j ∈ hd.dealers.val := by rw [← TableRead.pts_of hn.dealers, Model.pt_mem sd hj]
  have mm : pt vt.j ∈ others t ↔ vt.j ∈ hd.missing.val := by rw [← TableRead.pts_of hn.missing, Model.pt_mem sm hj]
  unfold table.Voter.field
  apply spec_bind (Pₘ := (· = st.sid.to_slice)) ((spec_ok _).2 rfl)
  rintro _ rfl
  apply spec_bind (Pₘ := (· = vt.sid.to_slice)) ((spec_ok _).2 rfl)
  rintro _ rfl
  rw [Vote.same_arr, bind_tc_ok]
  apply spec_bind (Pₘ := (· = (hd, true))) (by simp [lift, Vote.same_arr, own.1, own.2.1, own.2.2])
  rintro _ rfl
  simp only [uncurry_apply_pair, if_true]
  apply spec_bind (serves_spec rw st view hs.2.2.2.2 hb)
  rintro sv hsv
  rw [hu] at hsv
  split
  swap
  · rename_i c
    simp only [spec_ok]
    rw [if_neg fun w => c (hsv.2 w)]; rfl
  rename_i c
  rw [if_pos (hsv.1 c)]
  unfold fieldOf
  apply spec_bind (place_spec _ vt.j)
  intro o ho1
  rw [Rust.deref_val] at ho1
  cases o with
  | some k =>
    obtain ⟨hk, ej, -⟩ := List.idxOf?_eq_some_iff.1 ho1.symm
    have hj : vt.j ∈ hd.dealers.val := ej ▸ List.getElem_mem hk
    rw [if_pos (md.2 hj)]
    simp only [core.option.Option.is_some, Option.isSome_some, if_true]
    step as ⟨a, ha⟩
    apply spec_bind (short_key_spec hO.1 hd.run rw.u vt.j 0#u16 a H.row (H.dealers _ hj) (by simp))
    intro a1 h1
    step as ⟨a2, h2⟩
    step as ⟨s1, h3⟩
    step as ⟨y, h4⟩
    have : key a1 = ks 0 := by rw [h1, ha, h0, hn.run, hu]; rfl
    rw [Option.map_some, octets, h4, h3, h2, ← this, keyBytes_key]
    simp
  | none =>
    have hj' : vt.j ∉ hd.dealers.val := List.idxOf?_eq_none_iff.1 ho1.symm
    rw [if_neg (mt md.1 hj')]
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false]
    apply spec_bind (place_spec _ vt.j)
    intro o1 ho2
    rw [Rust.deref_val] at ho2
    cases o1 with
    | none =>
      rw [if_neg (mt mm.1 (List.idxOf?_eq_none_iff.1 ho2.symm))]
      simp only [Rust.branch_none, bind_tc_ok, Rust.from_residual_eq, spec_ok]
      rfl
    | some k =>
      replace ho2 : hd.missing.val.idxOf? vt.j = some k.val := ho2.symm
      obtain ⟨hk', ej, -⟩ := List.idxOf?_eq_some_iff.1 ho2
      have hm : vt.j ∈ hd.missing.val := ej ▸ List.getElem_mem hk'
      obtain ⟨lk, hkeys⟩ := hk hm
      rw [if_pos (mm.2 hm)]
      have er : rising t.listed = hd.helpers.val.map pt := (Is.of_numbers hn.helpers).eq.symm
      rw [er]
      rw [List.filter_map, List.length_map, ← List.map_take, List.map_map, List.flatMap_map]
      simp only [Rust.branch_some, bind_tc_ok]
      step as ⟨i0, h0⟩
      unfold wire.KEY
      step as ⟨room, hroom⟩
      apply spec_bind (Vote.field_loop_spec st hd rw vt.j k _ room vt.keys
        (fun h => decide (TableRead.Fit O.H nobody t v (pt vt.j) (pt h) (ks (pt h)))) (fun h => keyBytes (ks (pt h)))
        hf (by simpa using lk) lk ?_)
      · rintro ⟨nm, ky⟩ ⟨e1, e2, e3⟩
        dsimp only at e1 e2 e3 ⊢
        have sub : ∀ x ∈ nm.val, x ∈ hd.helpers.val := fun x hx =>
          List.mem_of_mem_filter (List.mem_of_mem_take (e1 ▸ hx))
        have ln : nm.val.length ≤ st.f.val + 1 := by rw [e1]; exact List.length_take_le ..
        step as ⟨kept, hkept⟩
        step as ⟨i2, h6⟩
        have len := (congrArg List.length e1).trans List.length_take
        have ef : hd.helpers.val.filter ((fun h => decide (tag t.coin (pads st O t.run v (pt vt.j) h (ks h)) =
            (t.entry v (pt vt.j) h).2)) ∘ pt) = hd.helpers.val.filter fun h =>
              decide (TableRead.Fit O.H nobody t v (pt vt.j) (pt h) (ks (pt h))) :=
          List.filter_congr fun h _ => decide_eq_decide.2 Iff.rfl
        rw [ef]
        split
        · simp only [spec_ok]
          rw [if_neg (by scalar_tac)]; rfl
        · apply spec_bind (Trees.set_bytes_spec _ fun x hx => by
            rw [Rust.deref_val] at hx
            have := hh.2.2.2.2.1 x (sub x hx); omega)
          intro a ha
          step as ⟨s3, h3⟩
          step as ⟨out, h4⟩
          have lo : out.val = a.val := by rw [h4, h3]; simp
          have la : a.val.length = 16 := by simp
          step as ⟨held, eh⟩
          obtain rfl : held = ky := eh.trans hkept
          apply spec_bind (extend_spec out _ (by rw [Rust.deref_val, lo, la]; omega))
          intro out1 h5
          simp only [ct.open_slice, bind_tc_ok, spec_ok]
          have en : nm.val.map (ZMod.val ∘ pt) = nats nm.val :=
            List.map_congr_left fun x hx => pt_val (sh x (sub x hx))
          rw [if_pos (by scalar_tac), ← e1, Option.map_some, octets, h5, Rust.deref_val, lo, ← e2, en,
            ← Rust.deref_val nm, ← ha]
          simp [nats]
      · intro i hi
        have hx := hh.2.2.2.2.1 _ (List.getElem_mem hi)
        refine spec_mono (short_key_spec hO.1 hd.run rw.u vt.j _ _ H.row (H.missing _ hm) (by omega)) fun κ hκ => ?_
        have : key κ = ks (pt hd.helpers.val[i.val]) := by rw [hκ, hkeys i.val hi, hn.run, hu]
        exact ⟨by rw [← this, keyBytes_key], this ▸ helped_fits hO hs ht hn hu hv k i ho2 hi κ⟩

end Field

theorem votes [varve.Ext] : Bridge.Votes := by
  intro O st t x hO hs ht hx id j c hj hc
  have hn := TableRead.names_of hx
  obtain ⟨hh, len⟩ := accepted hs ht hx
  obtain ⟨-, -, sh⟩ := Model.small hs hh
  have n128 := hs.2.1
  have few : ∀ {l : List U16} {M : Finset F}, nats l = numbers M → M ⊆ (model st).committee () → l.length ≤ 128 :=
    fun h c => by rw [TableRead.count_of h]; exact (card_le_card c).trans (by rw [card_committee n128]; exact n128)
  have eb : nats c.val = Session.capsuleBytes t := by rw [hc]; exact hx.2.1.1
  have ed : O.H.capsules (nats c.val) = dig x.head.capsules := by
    have e := hx.1
    simp only [Session.headOf, Prod.mk.injEq] at e
    rw [eb]; exact e.2.2.2.2.2.2.symm
  have sid : x.head.sid = st.sid := Log.Proof.dig_inj.1 (congrArg (·.1) hx.1)
  refine spec_mono (Parse.voter_new O.H.toDigests O.K hO.1.2.1 hO.2.1 id j x.head c (few hn.missing sdiff_subset)
    (few hn.helpers ht.2.1)) fun r ⟨hr, kept⟩ => ?_
  rw [if_pos ⟨by rw [← len]; exact congrArg List.length hc, ed⟩] at hr
  obtain ⟨vt, rfl, e⟩ := Option.map_eq_some_iff.1 hr
  obtain ⟨rfl, es, ek⟩ : vt.j = j ∧ key vt.secret.val = key id.own ∧ _ := by simpa only [Prod.mk.injEq] using e
  refine ⟨vt, rfl, fun v rw hrw view => ?_⟩
  obtain ⟨rw', h1, hu, hv⟩ := row_at hx v
  obtain rfl : rw' = rw := Option.some.inj (h1.symm.trans hrw)
  refine field_spec hO hs ht hn hu hv vt hj _ (by rw [keyOf, if_pos rfl, pt_val hj, es]; rfl) (fun hm => ?_)
    ⟨sid.symm.trans (kept vt rfl).1.symm, (kept vt rfl).1.symm, (kept vt rfl).2.symm⟩
    (TableRead.bound hs hO.1.2.1 hh hx (List.mem_of_getElem? h1)) view
  rcases ea : x.head.missing.val.idxOf? vt.j with _ | a
  · exact absurd hm (List.idxOf?_eq_none_iff.1 ea)
  rw [ea] at ek
  dsimp only at ek
  have lk : vt.keys.val.length = x.head.helpers.val.length := by simpa using congrArg List.length ek
  refine ⟨lk, fun i hi => ?_⟩
  obtain ⟨ha, ej, -⟩ := List.idxOf?_eq_some_iff.1 ea
  have ha' : a < (rising (others t)).length := by rw [rising_length, ← TableRead.count_of hn.missing]; exact ha
  have hi' : i < (rising t.listed).length := by rw [rising_length, ← TableRead.count_of hn.helpers]; exact hi
  have small := sh _ (List.getElem_mem hi)
  have ne : pt x.head.helpers.val[i] ≠ 0 := fun e => by
    have := congrArg ZMod.val e
    rw [pt_val small, ZMod.val_zero] at this
    have := hh.2.2.2.2.1 _ (List.getElem_mem hi)
    omega
  have ei := congrArg (·[i]?) ek
  simp only [List.getElem?_map, List.getElem?_eq_getElem (lk ▸ hi : i < vt.keys.val.length),
    List.getElem?_range (show i < x.head.helpers.length from hi), Option.map_some, Option.some.injEq] at ei
  rw [keyOf, if_neg ne, pt_val hj, pt_val small, ei, ← ej, TableRead.at_of hn.missing a ha ha',
    TableRead.at_of hn.helpers i hi hi', ← capsule_at ht a ha' i hi', Option.map_some, Option.getD_some, nats_take, nats_drop, eb,
    show x.head.helpers.length = #t.listed from TableRead.count_of hn.helpers]
  rfl

theorem keyBytes_length (κ : Key) : (keyBytes κ).length = 32 := List.length_ofFn

theorem keyAt_of {b : List U8} {a : ℕ} {κ : Key} {R : List ℕ} (h : (nats b).drop a = keyBytes κ ++ R) : keyAt b a = κ := by
  funext i
  have e := congrArg (·[i.val]?) h
  have hi : i.val < (keyBytes κ).length := by rw [keyBytes_length]; exact i.isLt
  simp only [List.getElem?_drop, List.getElem?_append_left hi, List.getElem?_eq_getElem hi, nats, List.getElem?_map] at e
  obtain ⟨y, ey, e⟩ := Option.map_eq_some_iff.1 e
  refine Fin.ext ?_
  rw [keyAt, List.getD_eq_getElem?_getD, ey]
  exact e.trans (List.getElem_ofFn _)

section Congr
variable {pad : Dig × Finset F → (v : Session.Rows st) → F → F → Key → (model st).Pair v} {v : Session.Rows st} {j : F}
  {J : Finset F} {ks ks' : F → Key} (h : ∀ a ∈ J, ks' a = ks a)
include h
theorem passes_iff : Table.Passes (τ := types st) t pad v j J ks' ↔ Table.Passes (τ := types st) t pad v j J ks :=
  and_congr_right' (and_congr_right' (forall₂_congr fun a ha => by rw [h a ha]))
theorem read_same : Table.read (τ := types st) t pad v j J ks' = Table.read (τ := types st) t pad v j J ks :=
  sum_congr rfl fun a ha => by simp only [h a ha]
end Congr

theorem decode_field {O : Bridge.Calls} {hd : table.Head} (hs : SetupOk st) (ht : Formed t) (hn : TableRead.Names t hd)
    {v} {j : U16} (hj : j.val < 3329) {ks} {b : List U8} (e : fieldOf O t v (pt j) ks = some (nats b)) :
    ∃ J ks', decodeField st hd j b = some (J, ks') ∧ (∀ a ∈ J, ks' a = ks a) ∧
      if pt j ∈ t.dealers then J = {0} else Table.Passes (τ := types st) t (pads st O) v (pt j) J ks := by
  obtain ⟨sd, sm, -⟩ := Model.small hs (TableRead.head_ok hs (made_of ht) hn)
  have n128 := hs.2.1
  have md : pt j ∈ t.dealers ↔ j ∈ hd.dealers.val := by rw [← TableRead.pts_of hn.dealers, Model.pt_mem sd hj]
  have mm : pt j ∈ others t ↔ j ∈ hd.missing.val := by rw [← TableRead.pts_of hn.missing, Model.pt_mem sm hj]
  unfold fieldOf at e
  unfold decodeField
  by_cases c : pt j ∈ t.dealers
  · rw [if_pos c, Option.some.injEq] at e
    rw [if_pos (md.1 c), if_pos (by rw [← Rust.nats_length, ← e, keyBytes_length])]
    refine ⟨_, _, rfl, fun a ha => ?_, by rw [if_pos c]⟩
    rw [mem_singleton.1 ha]
    exact keyAt_of (R := []) (by rw [List.drop_zero, List.append_nil, e])
  rw [if_neg c] at e
  obtain ⟨c', e⟩ := Parse.ite_some e
  obtain ⟨len, e⟩ := Parse.ite_some e
  rw [if_neg (mt md.2 c), if_pos (mm.1 c')]
  simp only [if_neg c]
  generalize hL : ((rising t.listed).filter fun h =>
    decide (tag t.coin (pads st O t.run v (pt j) h (ks h)) = (t.entry v (pt j) h).2)).take (st.f.val + 1) = L at e
  have lL : L.length = st.f.val + 1 := by rw [← hL]; exact List.length_take_of_le len
  have rL : Rises L := by rw [← hL]; exact ((rising_rises _).filter _).take
  have mL : ∀ a ∈ L, a ∈ t.listed ∧ tag t.coin (pads st O t.run v (pt j) a (ks a)) = (t.entry v (pt j) a).2 := fun a ha => by
    have := List.mem_filter.1 (List.mem_of_mem_take (hL ▸ ha))
    exact ⟨mem_rising.1 this.1, of_decide_eq_true this.2⟩
  have range : ∀ y ∈ L.map ZMod.val, 1 ≤ y ∧ y ≤ st.n.val := fun y hy => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    exact (mem_committee n128).1 (ht.2.1 (mL a ha).1)
  replace e := (Option.some.inj e).symm
  have es : setOf b 0 = L.map ZMod.val := sets_match.2 _ b 0 (List.pairwise_map.2 rL)
    (fun y hy => by have := range y hy; omega) (by rw [List.drop_zero, e]; exact List.take_left' (Trees.setBytes_length _))
  have ec : (L.map ZMod.val).map (Nat.cast : ℕ → F) = L := by
    rw [List.map_map]; exact (List.map_congr_left fun a _ => cast_val a).trans (List.map_id _)
  have lb : b.length = 16 + 32 * (st.f.val + 1) := by
    rw [← Rust.nats_length, e, List.length_append, Trees.setBytes_length, Params.flat_len fun a _ => keyBytes_length (ks a), lL]
  have listed : ∀ y ∈ L.map ZMod.val, y ∈ nats hd.helpers.val := fun y hy => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    rw [hn.helpers]
    exact List.mem_map_of_mem (mem_rising.2 (mL a ha).1)
  rw [es, Model.coe_map, ec, if_pos ⟨lb, fun y hy => (range y hy).2, by rw [List.length_map, lL], listed⟩]
  refine ⟨_, _, rfl, fun a ha => ?_, fun a ha => ?_, ?_, fun a ha => (mL a (List.mem_toFinset.1 ha)).2⟩
  · obtain ⟨n, hn', rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 ha)
    rw [rL.nodup.idxOf_getElem n hn']
    refine keyAt_of (R := _) (by
      rw [e, ← List.drop_drop, List.drop_left' (Trees.setBytes_length _), ← List.append_nil (List.flatMap _ L),
        Params.chunk_drop (fun a _ => keyBytes_length (ks a)) _ hn'])
  · rw [Table.places, if_neg c]; exact (mL a (List.mem_toFinset.1 ha)).1
  · rw [if_neg c, List.toFinset_card_of_nodup rL.nodup, lL]; rfl

theorem fields : Fields := by
  intro O st t x v j ks hs ht hx hj
  have hn := TableRead.names_of hx
  refine ⟨fun b e y hy => ?_, fun hc ⟨J, hJ⟩ => ?_⟩
  · obtain ⟨J, ks', d, ek, -⟩ := decode_field hs ht hn hj e
    rw [Option.mem_def, shows, d, Option.bind_some] at hy
    obtain ⟨p, hy⟩ := Parse.ite_some hy
    exact ⟨J, (passes_iff ek).1 p, by rw [← Option.some.inj hy]; exact congrArg padList (read_same ek)⟩
  · have some : (fieldOf O t v (pt j) ks).isSome := by
      unfold fieldOf
      by_cases c : pt j ∈ t.dealers
      · rw [if_pos c]; rfl
      rw [if_neg c, if_pos (by simp only [others, mem_sdiff]; exact ⟨hc, c⟩)]
      obtain ⟨h1, h2, h3⟩ := hJ
      rw [Table.places, if_neg c] at h1
      rw [if_neg c] at h2
      dsimp only
      rw [if_pos]
      · rfl
      refine le_trans (le_of_eq h2.symm) ((card_le_card fun a ha => ?_).trans (List.toFinset_card_le _))
      exact List.mem_toFinset.2 (List.mem_filter.2 ⟨mem_rising.2 (h1 ha), decide_eq_true (h3 a ha)⟩)
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 some
    refine ⟨l, hl, fun b e => ?_⟩
    obtain ⟨J', ks', d, ek, p⟩ := decode_field hs ht hn hj (hl.trans (congrArg _ e.symm))
    rw [shows, d, Option.bind_some, if_pos]
    · rfl
    refine (passes_iff ek).2 ?_
    split_ifs at p with c
    · have := hJ.1
      have h2 := hJ.2.1
      rw [Table.places, if_pos c] at this
      rw [if_pos c] at h2
      rwa [p, ← eq_of_subset_of_card_le this (by rw [h2, card_singleton])]
    · exact p

end Refine.Seed.Bridge.Proof

import Refine.Frazil.Proof.Coordinator.Finish
import Refine.Frazil.Proof.Coordinator.Open
import Refine.Frazil.Proof.Coordinator.Verifies
/-! # The start of a list -/
noncomputable section
namespace Refine.Frazil.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open Refine.SeedEngine hiding sixFrom sixBytes unpackP IsSix
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.key (Group)
open frazil.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open seed_engine.relay (Relay)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P unpackP sixFrom sixBytes IsSix)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec Proof.sent_bytes_spec Proof.lane_weight_spec Proof.term_bytes_spec Proof.body_bytes_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served
attribute [local step] Proof.modulus_served Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served
attribute [local step] Proof.in_slot_served Proof.order_fits_served Proof.sent_bytes_on Proof.lane_weight_on Proof.term_bytes_on Proof.body_bytes_on
variable [X : Ext]

omit X in
theorem _root_.Refine.Frazil.Desk.At.idle {c b} (h : At c b) : Moved c { c with run := none } { b with run := none } :=
  ⟨⟨h.fixed, h.plain, ⟨h.form.1, nofun⟩, h.batches, .none, { h.fit with run := nofun, index := ⟨h.fit.index.1, nofun⟩ }⟩, rfl, rfl, rfl, rfl, rfl⟩
omit X in
theorem _root_.Refine.Frazil.Desk.At.frees {c b} (h : At c b) (a : Std.Array (alloc.vec.Vec view.Name) 3#usize) {x y z}
    (e : [x, y, z] = a.val.map idents) : Moved c { c with free := a } { b with attempts := x, kits := y, coins := z } :=
  have ⟨p1, p2, _, p4⟩ := h.plain
  ⟨⟨h.fixed, ⟨p1, p2, e, p4⟩, h.form, h.batches, h.run, { h.fit with }⟩, rfl, rfl, rfl, rfl, rfl⟩
omit X in
/-- Takes the first name of the list with number i. -/
theorem first_spec (a : Std.Array (alloc.vec.Vec view.Name) 3#usize) (i : Usize) (w : alloc.vec.Vec view.Name) (hi : a.val[i.val]? = some w) {x l}
    (e : (a.val.map idents)[i.val]? = some (x :: l)) :
    alloc.vec.Vec.remove Global w 0#usize ⦃ n v => ident n = x ∧ (a.set i v).val.map idents = (a.val.map idents).set i.val l ⦄ := by
  rw [List.getElem?_map, hi, Option.map_some, Option.some.injEq, idents] at e
  obtain ⟨n, t, ev, rfl, rfl⟩ := List.map_eq_cons_iff.1 e
  simp [alloc.vec.Vec.remove, ev, List.map_set, idents]

theorem abandon_spec (W : Words64) {c b n} (h : At c b) (hn : Room n b) (e : n ≤ 2 ^ 48) :
    Coordinator.abandon c ⦃ c' => Moved c c' (b.abandon c.group) ⦄ := by
  have m0 := h.idle
  have hr := h.run
  have fm := h.form.2
  unfold Coordinator.abandon Board.abandon
  simp only [core.option.Option.take]
  rcases er : b.run with _ | f <;> rw [er] at hr <;> generalize c.run = o at hr fm ⊢ <;> cases hr
  · rw [show ({ b with run := none } : Board) = b by rw [← er]] at m0
    exact (spec_ok _).2 m0
  · rename_i r hr
    have k := fit_cases (h.fit.run f er).2
    exact spec_mono (close_spec W m0.1 hn e (hr.ends k.1 (fm r rfl)) fun z => ⟨hr.fields.2.2.2.2.2.2.2.2, k.2.2.1 z⟩) fun _ k => m0.trans k

/-- The board after the first k attempts and kits were taken. -/
def took (g : Group) (b : Board) (k : ℕ) : Board := { b with attempts := b.attempts.drop k, kits := if Three g.profile then b.kits.drop k else b.kits }
theorem position_spec {c b} (h : At c b) {x y : Ident} {l : List (Ident × Ident)}
    (e : b.attempts.zip (if Three c.group.profile then b.kits else b.attempts) = (x, y) :: l) (ps : alloc.vec.Vec (view.Name × view.Name))
    (ds : alloc.vec.Vec (Digest × view.Name)) (h1 : ps.val.length < 2 ^ 20) (h2 : ds.val.length < 2 ^ 20) :
    Coordinator.position c ps ds ⦃ held c' ps' ds' => Moved c c' (took c.group b 1) ∧ (held = true ↔ (b.kept x).isSome) ∧ ∀ k ∈ b.kept x,
      pairs ps'.val = pairs ps.val ++ [(x, y)] ∧
      ds'.val.map (fun z => (bytes z.1.val, ident z.2)) = ds.val.map (fun z => (bytes z.1.val, ident z.2)) ++ [(k.d, y)] ⦄ := by
  have fr := h.plain.2.2.1
  obtain ⟨A, K, ea, ek, -⟩ := List.zip_eq_cons_iff.1 e
  unfold Coordinator.position
  step as ⟨v, back, hv, hb⟩
  subst hb
  step with first_spec c.free 0#usize v (by rw [hv]; exact List.getElem?_eq_getElem _) (x := x) (l := A) (by rw [← fr, ea]; rfl) as ⟨n, v1, hn, h1'⟩
  rw [← fr] at h1'
  step with three_of as ⟨t, ht⟩
  refine spec_bind (?_ : _ ⦃ (fun z : Std.Array (alloc.vec.Vec view.Name) 3#usize × view.Name => ident z.2 = y ∧
    [b.attempts.drop 1, if Three c.group.profile then b.kits.drop 1 else b.kits, b.coins] = z.1.val.map idents) ⦄) ?_
  · split
    · rw [if_pos (ht.1 ‹_›)] at ek ⊢
      step as ⟨v2, back, hv2, hb⟩
      subst hb
      step with first_spec (c.free.set 0#usize v1) 1#usize v2 (by rw [hv2]; exact List.getElem?_eq_getElem _) (x := y) (l := K) (by rw [h1', ek]; rfl) as ⟨k, v3, hk, h3⟩
      exact ⟨hk, by rw [h3, h1', ea, ek]; rfl⟩
    · rw [if_neg (mt ht.2 ‹_›)] at ek ⊢
      rw [ea] at ek
      exact (spec_ok _).2 ⟨hn.trans (List.cons.inj ek).1, by rw [h1', ea]; rfl⟩
  rintro ⟨a1, kit⟩ ⟨hk, ha⟩
  have m1 := h.frees a1 ha
  step with held_at_spec m1.1 n as ⟨o, ho⟩
  rw [hn] at ho
  change Option.Rel _ _ (b.kept x) at ho
  rcases e' : b.kept x with _ | k <;> rw [e'] at ho <;> cases ho
  · exact (spec_ok _).2 ⟨m1, by simp, nofun⟩
  · rename_i w hw
    step as ⟨d1, hd⟩
    step as ⟨p1, hp⟩
    refine ⟨m1, by simp, ?_⟩
    rintro _ ⟨⟩
    dsimp only at hk
    exact ⟨by simp [hp, pairs, hn, hk], by simp [hd, hk, hw.2.2.1]⟩

omit X in
theorem zip_took (g : Group) (b : Board) (k : ℕ) : (took g b k).attempts.zip (if Three g.profile then (took g b k).kits else (took g b k).attempts) =
    (b.attempts.zip (if Three g.profile then b.kits else b.attempts)).drop k := by
  unfold took; split_ifs <;> simp only [List.zip, List.drop_zipWith]
omit X in
theorem took_took (g : Group) (b : Board) (k : ℕ) : took g (took g b k) 1 = took g b (k + 1) := by
  unfold took; split_ifs <;> simp

theorem positions_spec {c b} (h : At c b) (n : Usize) (L : List (Ident × Ident)) (hn : n.val = L.length) (h16 : n.val ≤ 16)
    (hL : L <+: b.attempts.zip (if Three c.group.profile then b.kits else b.attempts)) :
    Coordinator.resume_loop ⟨0#usize, n⟩ c (.new _) (.new _) true ⦃ c' ps ds held =>
      match L.mapM fun x => (b.kept x.1).map fun h => (h.d, x.2) with
      | none => held = false ∧ Moved c c' (took c.group b ((L.takeWhile fun x => (b.kept x.1).isSome).length + 1))
      | some D => held = true ∧ Moved c c' (took c.group b L.length) ∧ pairs ps.val = L ∧ ds.val.map (fun z => (bytes z.1.val, ident z.2)) = D ⦄ := by
  set F := fun x : Ident × Ident => (b.kept x.1).map fun h => (h.d, x.2) with hF
  unfold Coordinator.resume_loop
  refine index_loop _ (fun k (s : Coordinator × alloc.vec.Vec (view.Name × view.Name) × alloc.vec.Vec (Digest × view.Name) × Bool) =>
    (s.2.2.2 = true ∧ Moved c s.1 (took c.group b k) ∧ pairs s.2.1.val = L.take k ∧
      (s.2.2.1.val.map fun z => some (bytes z.1.val, ident z.2)) = (L.take k).map F) ∨
    (s.2.2.2 = false ∧ ∃ j, ∃ hj : j < L.length, Moved c s.1 (took c.group b (j + 1)) ∧ (∀ x ∈ L.take j, (b.kept x.1).isSome) ∧ b.kept L[j].1 = none))
    _ 0#usize _ (c, .new _, .new _, true) (by simp) ?_ ?_ ?_
  · refine .inl ⟨rfl, ?_, rfl, rfl⟩
    have : took c.group b 0 = b := by simp [took]
    exact this.symm ▸ .refl h
  · rintro k it it' ⟨c1, ps, ds, held⟩ hk e (⟨rfl, m1, h1, h2⟩ | ⟨rfl, rest⟩) <;> simp only [Coordinator.resume_loop.body, e, bind_tc_ok, if_true]
    swap
    · exact ⟨_, rfl, .inr ⟨rfl, rest⟩⟩
    dsimp only at m1 h1 h2
    have lt : k.val < L.length := by omega
    have l1 : ps.val.length ≤ 16 := by have := congrArg List.length h1; simp [pairs] at this; omega
    have l2 : ds.val.length ≤ 16 := by have := congrArg List.length h2; simp at this; omega
    obtain ⟨T, eT⟩ := hL
    step with position_spec m1.1 (x := L[k.val].1) (y := L[k.val].2) (l := L.drop (k.val + 1) ++ T) (by
      rw [m1.2.1, zip_took, ← eT, List.drop_append_of_le_length lt.le, List.drop_eq_getElem_cons lt]; rfl) ps ds (by omega) (by omega) as
      ⟨held, c2, ps', ds', m2, g1, g2⟩
    rw [m1.2.1, took_took] at m2
    change (_ ↔ (b.kept _).isSome) at g1
    change ∀ k' ∈ b.kept _, _ at g2
    refine ⟨_, rfl, ?_⟩
    rcases ek : b.kept L[k.val].1 with _ | w <;> rw [ek] at g1 g2
    · refine .inr ⟨by simpa using g1, k.val, lt, m1.trans m2, fun x hx => ?_, ek⟩
      obtain ⟨z, -, hz⟩ := List.mem_map.1 (h2 ▸ List.mem_map_of_mem (f := F) hx)
      rcases e' : b.kept x.1 with _ | _
      · simp [hF, e'] at hz
      · rfl
    · obtain ⟨g3, g4⟩ := g2 w rfl
      refine .inl ⟨g1.2 rfl, m1.trans m2, by rw [g3, h1, List.take_succ_eq_append_getElem lt], ?_⟩
      have := congrArg (List.map some) g4
      rw [List.map_map, List.map_append, List.map_map] at this
      rw [List.take_succ_eq_append_getElem lt, List.map_append, ← h2]
      exact this.trans (by simp only [hF, List.map_singleton, ek, Option.map_some]; rfl)
  · rintro it it' ⟨c1, ps, ds, held⟩ e hI
    simp only [Coordinator.resume_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rcases hI with ⟨rfl, m1, h1, h2⟩ | ⟨rfl, j, hj, m1, h1, h2⟩
    · rw [hn, List.take_length] at h1 h2
      rcases eD : L.mapM F with _ | D
      · have := (mapM_isSome F L).2 fun x hx => by
          obtain ⟨z, -, hz⟩ := List.mem_map.1 (h2 ▸ List.mem_map_of_mem (f := F) hx); rw [← hz]; rfl
        simp [eD] at this
      · refine ⟨rfl, hn ▸ m1, h1, List.map_injective_iff.2 (Option.some_injective _) ?_⟩
        rw [← mapM_eq eD, ← h2, List.map_map]; rfl
    · have : (L.takeWhile fun x => (b.kept x.1).isSome).length = j := by
        conv_lhs => rw [← List.take_append_drop j L, List.takeWhile_append_of_pos h1, List.drop_eq_getElem_cons hj, List.takeWhile_cons_of_neg (by simp [h2])]
        simp; omega
      rcases eD : L.mapM F with _ | D
      · exact ⟨rfl, this.symm ▸ m1⟩
      · have := (mapM_isSome F L).1 (by rw [eD]; rfl) _ (List.getElem_mem hj)
        simp [hF, h2] at this

omit X in
theorem rule_ok : (∃ i, rule.FORM = ok i) ∧ (∃ i, rule.TAGS = ok i) ∧ (∃ i, rule.ZEROS = ok i) ∧ (∃ i, rule.NAMED = ok i) ∧ ∃ i, rule.REST_CHAIN = ok i := by
  have one {r : Result U64} (h : r ⦃ _ => True ⦄) : ∃ i, r = ok i := (spec_imp_exists h).imp fun _ => And.left
  refine ⟨one ?_, one ?_, one ?_, one ?_, one ?_⟩
  · unfold rule.FORM; step*
  · unfold rule.TAGS; step*
  · unfold rule.ZEROS; step*
  · unfold rule.NAMED; step*
  · unfold rule.REST_CHAIN; step*
theorem formed_spec (W : Words64) (c : Coordinator) (d : Digest) :
    coordinator.levers.Coordinator.formed c d ⦃ r => bytes r.val = withForm c.group.profile (bytes d.val) c.index ⦄ := by
  obtain ⟨⟨i, e⟩, -⟩ := rule_ok
  simpa only [coordinator.levers.Coordinator.formed, e, holds_eq, bind_tc_ok, Bool.and_true] using
    ((digests_holds W).2.2.2.2.2 d d 0#usize 0#usize (.new _) (.new _)).2.2.2.2.2.2.1 c.group.profile c.index
theorem send_list_spec (W : Words64) {c b n} (h : At c b) (hn : Room n b) (e : n ≤ 2 ^ 50) (S : U32) (hS : S.val < 2 ^ c.group.profile.n.val)
    (coin : view.Name) (l : Slice (view.Name × view.Name)) (hl : l.val.length ≤ 16) :
    let x := b.send c.group S.val (formEntry b.index (listEntry c.group.profile S.val (ident coin) (pairs l.val)))
    coordinator.levers.Coordinator.send_list c S coin l ⦃ r c' => owned r.val = x.1 ∧ Moved c c' x.2 ⦄ := by
  intro x
  unfold coordinator.levers.Coordinator.send_list
  step with list_entry_spec W c.group.profile S coin l (by omega) as ⟨en, hen⟩
  have len := listEntry_length c.group.profile S.val (ident coin) (pairs l.val)
  obtain ⟨t, et⟩ : ∃ t, listEntry c.group.profile S.val (ident coin) (pairs l.val) = 0 :: t := ⟨_, by simp only [listEntry, List.append_assoc]; rfl⟩
  obtain ⟨a, u, eu, ea, eb⟩ := List.map_eq_cons_iff.1 (hen.trans et)
  have fin (k : U8) (hk : byte k :: t = formEntry b.index (0 :: t)) : (do
      let (_, back) ← en.index_mut_usize 0#usize
      Coordinator.send c S (back k).deref) ⦃ r c' => owned r.val = x.1 ∧ Moved c c' x.2 ⦄ := by
    have z : 0 < en.val.length := by simp [eu]
    step as ⟨y, back, hy, hb⟩
    have ev : bytes (back k).deref.val = formEntry b.index (listEntry c.group.profile S.val (ident coin) (pairs l.val)) := by
      rw [deref_val, hb, et, ← hk, ← eb]; simp [eu, bytes]
    have := send_spec W h hn e S hS (back k).deref (by
      have := congrArg List.length hen
      rw [deref_val, hb]; simp [pairs, bytes] at this len ⊢; omega)
    rwa [ev] at this
  have hi := h.form.1
  have same (x : Bool) (e : c.index = x) : ({ c with index := x } : Coordinator) = c := by rw [← e]
  cases ei : c.index <;> rw [ei] at hi <;> simp only [Bool.false_eq_true, if_true, if_false, bind_tc_ok, uncurry_apply_pair, same _ ei]
  · exact fin view.LIST (by simp [hi, formEntry, view.LIST]; rfl)
  · exact fin view.INDEX_LIST (by simp [hi, formEntry, view.INDEX_LIST, le]; rfl)
theorem resume_spec (W : Words64) {c b n} (h : At c b) (hn : Room n b) (e : n ≤ 2 ^ 48) :
    Coordinator.resume c ⦃ Gave next c (b.resume c.group) ⦄ := by
  have ht := h.plain.2.2.2.2.2.2
  have hr := h.run
  have hs := h.fit.schedule
  unfold Coordinator.resume Board.resume
  rcases et : c.task with _ | ⟨S, μ⟩ <;> rw [et] at ht <;> simp only [Option.map] at ht <;> rw [ht]
  · exact (spec_ok _).2 ⟨rfl, .refl h⟩
  rcases er : b.run with _ | f <;> rw [er] at hr <;> generalize ec : c.run = o at hr ⊢ <;> cases hr
  swap
  · exact (spec_ok _).2 ⟨rfl, .refl h⟩
  simp only [core.option.Option.is_none, Option.isNone_none, if_true]
  step with free_spec h as ⟨fr, hfr⟩
  have gt : ∀ (i : ℕ) (hi : i < fr.val.length), (fr.val[i]).val = [b.attempts.length, b.kits.length, b.coins.length][i]! := fun i hi => by
    rw [← hfr, getElem!_pos _ _ (by simpa [nats] using hi)]; simp [nats]
  step as ⟨i, hi⟩
  have ei : i.val = b.attempts.length := by rw [hi]; exact gt ..
  step as ⟨i1, hi1⟩
  step with three_of as ⟨t, ht3⟩
  set Z := b.attempts.zip (if Three c.group.profile then b.kits else b.attempts) with hZ
  refine spec_bind (?_ : _ ⦃ (fun x : Usize => min b.attempts.length x.val = Z.length) ⦄) ?_
  · rw [hZ, List.length_zip]
    split
    · step as ⟨u, hu⟩; rw [if_pos (ht3.1 ‹_›), hu]; exact congrArg _ (gt ..)
    · step as ⟨u, hu⟩; rw [if_neg (mt ht3.2 ‹_›), hu]; exact congrArg _ (gt ..)
  intro i2 hi2
  step as ⟨count, hc⟩
  rw [h.plain.1] at hs ⊢
  have ec' : count.val = (Z.take c.schedule.length.val).length := by rw [List.length_take]; scalar_tac
  split
  · rw [show b.coins.head?.filter _ = none by cases b.coins.head? <;> simp [Option.filter]; scalar_tac]
    exact (spec_ok _).2 ⟨rfl, .refl h⟩
  step as ⟨i3, hi3⟩
  have e3 : i3.val = b.coins.length := by rw [hi3]; exact gt ..
  split
  · rw [show b.coins = [] from List.eq_nil_of_length_eq_zero (by scalar_tac)]
    exact (spec_ok _).2 ⟨rfl, .refl h⟩
  obtain ⟨coin, C, eC⟩ := List.exists_cons_of_length_pos (show 0 < b.coins.length by scalar_tac)
  rw [show b.coins.head?.filter _ = some coin by rw [eC]; simp [Option.filter]; scalar_tac]
  have fe := h.plain.2.2.1
  step as ⟨v, back, hv, hb⟩
  subst hb
  step with first_spec c.free 2#usize v (by rw [hv]; exact List.getElem?_eq_getElem _) (x := coin) (l := C) (by rw [← fe, eC]; rfl) as ⟨cn, v1, hcn, h1⟩
  have m0 := h.frees (c.free.set 2#usize v1) (x := b.attempts) (y := b.kits) (z := b.coins.tail) (by rw [h1, ← fe, eC]; rfl)
  rw [et, ec] at m0
  have le : count.val ≤ 16 := by have := hs.2.2.2.1; rw [ec', List.length_take]; omega
  step with positions_spec m0.1 count (Z.take c.schedule.length.val) ec' le (List.take_prefix ..) as ⟨c1, ps, ds, held, k⟩
  change (match (Z.take c.schedule.length.val).mapM fun x => (b.kept x.1).map fun h => (h.d, x.2) with
    | none => held = false ∧ Moved _ c1 (b.taken c.group (((Z.take c.schedule.length.val).takeWhile fun x => (b.kept x.1).isSome).length + 1))
    | some D => held = true ∧ Moved _ c1 (b.taken c.group (Z.take c.schedule.length.val).length) ∧ pairs ps.val = Z.take c.schedule.length.val ∧
      ds.val.map (fun z => (bytes z.1.val, ident z.2)) = D) at k
  rcases eD : (Z.take c.schedule.length.val).mapM fun x => (b.kept x.1).map fun h => (h.d, x.2) with _ | D <;> rw [eD] at k <;> simp only [eD]
  · rw [k.1]
    exact (spec_ok _).2 ⟨rfl, m0.trans k.2⟩
  obtain ⟨rfl, m1, k1, k2⟩ := k
  have m2 := m0.trans m1
  have lp : ps.val.length ≤ 16 := by have := congrArg List.length k1; simp only [pairs, List.length_map] at this; omega
  have ld : ds.val.length ≤ 16 := by
    have := congrArg List.length (mapM_eq eD); rw [← k2] at this; simp only [List.length_map] at this; omega
  simp only [if_true]
  step with list_spec c1.group S μ cn ds.deref W (by rw [deref_val]; omega) as ⟨d, hd⟩
  rw [deref_val, m2.2.1, hcn, k2] at hd
  step with formed_spec W c1 d as ⟨d', hd'⟩
  rw [hd, m2.2.1, ← m2.1.form.1] at hd'
  have hS := h.fit.task _ ht
  have r1 : Room n (b.taken c.group (Z.take c.schedule.length.val).length) := by
    refine ⟨hn.1, fun l hl => ?_, hn.2.2⟩
    have := hn.2.1
    simp only [Board.taken, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at this hl
    rcases hl with rfl | rfl | rfl <;> [skip; split_ifs; skip] <;> (try simp only [List.length_drop, List.length_tail]) <;> omega
  step with send_list_spec W m2.1 r1 (by omega) S (m2.2.1 ▸ hS.1) cn ps.deref (by rw [deref_val]; omega) as ⟨out, c2, ho, m3⟩
  rw [deref_val, m2.2.1, hcn, k1] at ho m3
  obtain ⟨-, ⟨_, e1⟩, ⟨_, e2⟩, -⟩ := rule_ok
  obtain ⟨g, eg, hg⟩ := spec_imp_exists (options_holds W c2.group.profile).2.2.2.2.1
  obtain rfl : g = decide (Guarded c2.group.profile) := by rw [Bool.eq_iff_iff, hg, decide_eq_true_eq]
  have same (x : Bool) : (if x = true then ok true else ok false : Result Bool) = ok x := by cases x <;> rfl
  simp only [eg, e1, e2, holds_eq, bind_tc_ok, same, lift]
  step as ⟨z, hz⟩
  · simp [view.ZEROS]; scalar_tac
  have z8 : z.val = 8 := by simpa [view.ZEROS] using hz
  have cl : c2.counts.lists.val = b.counts.lists := (congrArg (·.lists) m3.1.plain.2.1).symm
  have : b.counts.lists < 2 ^ 63 + n := hn.1 _ (by simp)
  step as ⟨i4, hi4⟩
  have m4 := (m2.trans m3).trans (m3.1.counts { c2.counts with lists := i4 })
  have et' : tally { c2.counts with lists := i4 } = { b.counts with lists := b.counts.lists + 1 } := by
    have := m3.1.plain.2.1
    change b.counts = _ at this
    rw [this]; simp only [tally, hi4]
  rw [et'] at m4
  refine ⟨by simp only [Matches, next, ho]; rfl, ⟨m4.1.fixed, m4.1.plain, ⟨m4.1.form.1, by rintro _ ⟨⟩; exact ⟨rfl, z8⟩⟩, m4.1.batches, .some ⟨.nil, ?_⟩,
    { m4.1.fit with run := ?_, index := ⟨m4.1.fit.index.1, by rintro _ ⟨⟩; exact m4.1.fit.index.1⟩ }⟩, m4.2⟩
  · simp only [hd', hcn, k1, ← m3.1.form.1]; rfl
  · rintro _ ⟨⟩
    refine ⟨by simp [Board.send, Board.taken, ht], ?_⟩
    rw [if_pos rfl]
    exact ⟨⟨le_rfl, Nat.zero_le _, by dsimp only; omega, fun _ => rfl⟩, rfl, rfl, .inl ⟨rfl, rfl⟩⟩

omit X in
theorem inside_iff (S m : U32) (n : ℕ) (hn : n ≤ 32) (hm : m.val = 2 ^ n - 1) : S &&& ~~~m = 0#u32 ↔ S.val < 2 ^ n := by
  rw [UScalar.eq_equiv, UScalar.val_and]
  have e : (~~~m).val = 2 ^ 32 - 2 ^ n := by
    have : 2 ^ n ≤ 2 ^ 32 := Nat.pow_le_pow_right two_pos hn
    have := Nat.two_pow_pos n
    show (~~~m.bv).toNat = _
    rw [BitVec.toNat_not, show m.bv.toNat = m.val from rfl, hm]
    omega
  have hS : S.val < 2 ^ 32 := S.hBounds
  rw [e]
  constructor
  · intro h
    refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
    by_cases c : i < 32
    · have := congrArg (·.testBit i) h
      rw [show 2 ^ 32 - 2 ^ n = 2 ^ n * (2 ^ (32 - n) - 1) by rw [Nat.mul_sub_one, ← pow_add]; congr 2; omega] at this
      simpa [Nat.testBit_and, Nat.testBit_two_pow_mul, hi, show i - n < 32 - n by omega] using this
    · exact Nat.testBit_lt_two_pow (hS.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
  · intro h
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [show 2 ^ 32 - 2 ^ n = 2 ^ n * (2 ^ (32 - n) - 1) by rw [Nat.mul_sub_one, ← pow_add]; congr 2; omega]
    by_cases c : n ≤ i
    · simp [Nat.testBit_and, Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos c))]
    · simp [Nat.testBit_and, Nat.testBit_two_pow_mul, c]
theorem begin_spec (W : Words64) {c b} (h : At c b) (hn : Small b) (S : U32) (ctx M : Slice U8) :
    Coordinator.begin c S ctx M ⦃ Gave next c (b.begin c.group S.val (bytes ctx.val) (bytes M.val)) ⦄ := by
  have hp := h.fixed.1.row
  have := hp.sizes
  unfold Coordinator.begin Board.begin
  step with Mldsa.mu_spec c.group.tr ctx M as ⟨o, ho, ho'⟩
  rw [show (bytes ctx.val).length = ctx.val.length by simp [bytes]]
  rcases o with _ | μ
  · rw [if_pos (by by_contra k; simpa using ho.2 (by omega))]
    exact (spec_ok _).2 ⟨rfl, .refl h⟩
  rw [if_neg (by have := ho.1 rfl; omega)]
  have eμ : bytes μ.val = Board.muOf c.group (bytes ctx.val) (bytes M.val) := by
    rw [Board.muOf, show (bytes ctx.val).length = ctx.val.length by simp [bytes]]; exact ho' μ rfl
  step with fixed_spec c.group.profile as ⟨fx, hfx⟩
  have oth : (if fx then ok (c.group.profile, c.group.profile, S != c.group.profile.signers) else ok (c.group.profile, c.group.profile, false)) ⦃ r =>
      r.1 = c.group.profile ∧ r.2.1 = c.group.profile ∧ (r.2.2 = false ↔ (Fixed c.group.profile → S.val = c.group.profile.signers.val)) ⦄ := by
    split
    · have := hfx.1 ‹_›
      exact (spec_ok _).2 ⟨rfl, rfl, by simp [this, UScalar.eq_equiv]⟩
    · have := mt hfx.2 ‹_›
      exact (spec_ok _).2 ⟨rfl, rfl, by simp [this]⟩
  refine spec_bind oth ?_
  rintro ⟨p', p'', other⟩ ⟨e1, e2, hother⟩
  dsimp only at e1 e2 hother
  subst p' p''
  simp only [uncurry_apply_pair]
  step as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  have out := inside_iff S i c.group.profile.n.val (by omega) hi
  split
  · rw [if_neg fun k => by have := out.2 k.1; simp_all]
    exact (spec_ok _).2 ⟨rfl, .refl h⟩
  have lt := out.1 (by simp_all)
  step as ⟨j, hj⟩
  rw [← rising_length] at hj
  have : (UScalar.cast .Usize j).val = j.val := by have := rising_le S.val; scalar_tac
  split
  · rw [if_neg fun k => by have := k.2.1; scalar_tac]
    exact (spec_ok _).2 ⟨rfl, .refl h⟩
  have len : (rising S.val).length = c.group.profile.t.val := by scalar_tac
  split
  · rw [if_neg fun k => by have := hother.2 k.2.2.1; simp_all]
    exact (spec_ok _).2 ⟨rfl, .refl h⟩
  have fx' := hother.1 (by simp_all)
  obtain ⟨N, eN, hN⟩ := spec_imp_exists (options_holds W c.group.profile).2.2.2.2.2.1
  obtain ⟨-, -, -, ⟨_, eR⟩, -⟩ := rule_ok
  simp only [eN, eR, holds_eq, bind_tc_ok, if_true]
  suffices go : (do let s ← Coordinator.abandon c; Coordinator.resume { s with task := some (S, μ) }) ⦃
      Gave next c ({ b.abandon c.group with task := some (S.val, Board.muOf c.group (bytes ctx.val) (bytes M.val)) }.resume c.group) ⦄ by
    split
    swap
    · rw [if_pos ⟨lt, len, fx', .inl (by scalar_tac)⟩]; exact go
    split
    · rw [if_neg fun k => by have := k.2.2.2; scalar_tac]
      exact (spec_ok _).2 ⟨rfl, .refl h⟩
    · rw [if_pos ⟨lt, len, fx', .inr (by scalar_tac)⟩]; exact go
  step with abandon_spec W h (small_room hn) (by norm_num) as ⟨c1, m1⟩
  have idle : (b.abandon c.group).run = none ∧ Room (2 ^ 32 + 3000) (b.abandon c.group) := by
    unfold Board.abandon
    rcases er : b.run with _ | f
    · exact ⟨er, (small_room hn).mono (by omega)⟩
    · have k := fit_cases (h.fit.run f er).2
      exact ⟨(close_stays ..).2, room_close c.group (b := { b with run := none }) (small_room hn) k.1.2 fun y hy =>
        ((k.2.2.1 (List.ne_nil_of_mem hy)).due.2 y hy).trans_le (key_le _)⟩
  obtain ⟨p1, p2, p3, p4, p5, p6, -⟩ := m1.1.plain
  have m2 : Moved c { c1 with task := some (S, μ) } { b.abandon c.group with task := some (S.val, Board.muOf c.group (bytes ctx.val) (bytes M.val)) } :=
    ⟨⟨m1.1.fixed, ⟨p1, p2, p3, p4, p5, p6, by rw [← eμ]; rfl⟩, m1.1.form, m1.1.batches, m1.1.run, ⟨m1.1.fit.1, m1.1.fit.2, m1.1.fit.3, m1.1.fit.4,
      by rintro _ ⟨⟩; rw [m1.2.1]; exact ⟨lt, len⟩, fun f hf => by simp [idle.1] at hf, m1.1.fit.index⟩⟩, m1.2⟩
  refine spec_mono (resume_spec W m2.1 idle.2 (by norm_num)) fun _ k => Gave.after m2 ?_
  rw [← m1.2.1] at k ⊢
  exact k

end Refine.Frazil.Desk.Proof

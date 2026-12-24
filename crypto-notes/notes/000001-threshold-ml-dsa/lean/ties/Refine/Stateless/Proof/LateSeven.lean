import Refine.Stateless.Proof.LateClaim
/-! # Steps 6 and 7 -/
noncomputable section
namespace Refine.Stateless.Late
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust _root_.Stateless _root_.Stateless.Sessions Classical
open Refine.Nunatak (IsTag RustTag below_iff nats_iff)
open nunatak_stateless Refine.Stateless.Setting

theorem lows_slice : Std.lift (Std.Array.to_slice (Std.Array.make 6#usize
    [5#usize, 6#usize, 7#usize, 8#usize, 9#usize, 10#usize])) ⦃ l => nats l.val = lows.map place ⦄ :=
  (spec_ok _).2 (by rw [lows_places]; rfl)
theorem highs_slice : Std.lift (Std.Array.to_slice (Std.Array.make 5#usize
    [0#usize, 1#usize, 2#usize, 3#usize, 4#usize])) ⦃ l => nats l.val = highs.map place ⦄ :=
  (spec_ok _).2 (by rw [highs_places]; rfl)
theorem one_slice (p : Usize) {r : Poly} (h : p.val = place r) : Std.lift (Std.Array.to_slice (Std.Array.make 1#usize [p]))
    ⦃ l => nats l.val = [r].map place ⦄ := (spec_ok _).2 (by rw [List.map_singleton, ← h]; rfl)
theorem low_words {v : alloc.vec.Vec U32} {x : Polys} : nats v.deref.val = valuesOf lows x ↔ Below q v.val x.low := by
  rw [values_low, Rust.deref_val]; rfl
theorem high_words {v : alloc.vec.Vec U32} {x : Polys} : nats v.deref.val = valuesOf highs x ↔ Below q v.val x.resp := by
  rw [values_high, Rust.deref_val]; rfl
theorem one_words {v : alloc.vec.Vec U32} {x : Polys} {r : Poly} : nats v.deref.val = valuesOf [r] x ↔ Below q v.val (x r) := by
  rw [values_one, Rust.deref_val]; rfl
theorem push_byte (v : alloc.vec.Vec U8) (x : U8) (h : v.val.length < 2 ^ 31) : alloc.vec.Vec.push v x ⦃ w =>
    bytes w.val = bytes v.val ++ [Rust.byte x] ∧ w.val.length = v.val.length + 1 ⦄ := by
  have := usize_big
  step as ⟨w, e⟩
  simp [e]
theorem low_poly (v : Slice U32) (p : Usize) {x : Polys} (hv : Below q v.val x.low) (r : Fin 6) (hp : p.val = r.val) :
    party.poly v p ⦃ w => Below q w.val (x (.inr r)) ⦄ := by
  refine spec_mono (party_poly_spec v p hv (hp ▸ r.isLt)) fun w hw => ?_
  simpa only [Polys.low, div_pair, mod_pair, hp] using hw
theorem high_poly (v : Slice U32) (p : Usize) {x : Polys} (hv : Below q v.val x.resp) (r : Fin 5) (hp : p.val = r.val) :
    party.poly v p ⦃ w => Below q w.val (x (.inl r)) ⦄ := by
  refine spec_mono (party_poly_spec v p hv (hp ▸ r.isLt)) fun w hw => ?_
  simpa only [Polys.resp, div_pair, mod_pair, hp] using hw
theorem byte_cast (p : Usize) {n : ℕ} (r : Fin n) (hn : n ≤ 256) (hp : p.val = r.val) :
    Rust.byte (UScalar.cast .U8 p) = r.castLE hn := by
  have := r.isLt
  ext; simp only [byte_val, Fin.val_castLE]; scalar_tac
theorem byte0 : Rust.byte 0#u8 = 0 := Fin.ext rfl
theorem byte1 : Rust.byte 1#u8 = 1 := Fin.ext rfl
theorem byte2 : Rust.byte 2#u8 = 2 := Fin.ext rfl
theorem lift_eq {α : Type} (x : α) : Std.lift x ⦃ y => y = x ⦄ := (spec_ok _).2 rfl
theorem first_some {n : ℕ} {o : Option (Fin n)} {p : ℕ} (h : o.map (·.val) = some p) : ∃ r, o = some r ∧ p = r.val := by
  obtain ⟨r, e, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨r, e, rfl⟩
theorem seen_low (L : Setting) (i : Item) (cl : Claim) : cl.val.low + (L.own i).low = (L.seen i cl).low := by
  funext j; simp only [Setting.seen, Polys.low, Pi.add_apply, add_comm]
theorem seen_resp (L : Setting) (i : Item) (cl : Claim) : cl.val.resp + (L.own i).resp = (L.seen i cl).resp := by
  funext j; simp only [Setting.seen, Polys.resp, Pi.add_apply, add_comm]

variable [nunatak_stateless.Ext] {s : Listing} {L : Setting} {k : keys.Keys} {r r' : party.Run} {i : Usize} {it : Item}
  {R : Reading} {pre : List Entry}

theorem six_spec (K : Keyed s L k) (h : Fixed s L r) : party.Run.step_six r k ⦃ m => bytes m.val = L.step6 ⦄ := by
  obtain ⟨c, -, la, -⟩ := K.count h
  unfold party.Run.step_six party.Run.step_six_loop
  refine spec_bind low_entry fun c1 ec1 => room_mul (by simp [ec1, la]; omega) fun c2 _ => ?_
  refine index_loop _ (fun n (o : alloc.vec.Vec U8) => bytes o.val = (L.items.take n).flatMap (L.shows · lows) ∧
    o.val.length = 4443 * n) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro n it1 it2 o hn e ⟨ho, lo⟩
    have hn : n.val < L.items.length := by simpa [la] using hn
    have hi := List.getElem?_eq_getElem hn
    obtain ⟨a, ea, ha⟩ := forall₂_at h.attempts hi
    simp only [party.Run.step_six_loop.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair, get_eq ea]
    refine shows_spec K h hi _ _ (low_words.2 ha.2.2.2.2.2.2.2.1) (by rw [lows_length]; omega) (by omega) lows_slice
      fun y ey ly => (spec_ok _).2 ⟨_, rfl, ?_, by rw [ly, lows_length]; omega⟩
    rw [ey, ho, List.take_succ_eq_append_getElem hn, List.flatMap_append, List.flatMap_singleton]
  · rintro it1 it2 o e ⟨ho, -⟩
    simp only [party.Run.step_six_loop.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [la])] at ho⟩

omit [nunatak_stateless.Ext] in
theorem bad_none {cl : Claim} (h : L.Holds ⟨it, cl, .none⟩) : bad L ⟨it, cl, .none⟩ = none := by
  rw [bad, if_pos h]; rfl
omit [nunatak_stateless.Ext] in
theorem bad_tag {e : Entry} (h : ¬ L.Holds e) : bad L e = some .Tag := by rw [bad, if_neg h]

theorem check_six_spec (K : Keyed s L k) (h : Fixed s L r) (hi : L.items[i.val]? = some it) (x : Slice U8) (a : Usize)
    (ψ : alloc.vec.Vec (alloc.vec.Vec U32)) {l : List Item} (S : Splits L R pre (read6 (it :: l) (rest x a)))
    (ha : a.val ≤ x.val.length) (hψ : ψ.val.length < 2 ^ 20) : party.Run.check_six r k i x a ψ ⦃ z => match z.1 with
      | .Ok _ => ∃ cl v, Splits L R (pre ++ [⟨it, cl, .none⟩]) (read6 l (rest x z.2.1)) ∧ z.2.1.val ≤ x.val.length ∧
        z.2.2.val = ψ.val ++ [v] ∧ Below q v.val (L.seen it cl).low
      | .Err e => L.refusal R = some e ⦄ := by
  obtain ⟨y, ey, hy⟩ := forall₂_at h.attempts hi
  have := usize_big
  rw [read6] at S
  unfold party.Run.check_six
  rcases claim_cases K h hi x a params.COMMIT_LEN (ps := lows) (by rw [commit_len, lows_length]) lows_nodup
    (by rw [lows_length]; omega) ha with ⟨hc, ⟨a1, e1⟩ | ⟨v, a1, a2, e1, e2⟩⟩ | ⟨cl, v, t, a1, a2, hc, -, la, e1, e2, hv, ht⟩
  · simp only [e1, bind_tc_ok, Std.uncurry_apply_pair, halt, back]
    exact (spec_ok _).2 (entry_none hc ▸ S).stop
  · simp only [e1, e2, bind_tc_ok, Std.uncurry_apply_pair, go, halt, back]
    exact (spec_ok _).2 (entry_none hc ▸ S).stop
  rw [entry_some hc] at S
  simp only [e1, e2, bind_tc_ok, Std.uncurry_apply_pair, go]
  refine spec_bind lows_slice fun u hu => ?_
  rw [ht u .none hu]
  split
  · simp only [bind_tc_ok, go, get_eq ey]
    refine spec_bind (party_plus_spec _ _ (by simpa using low_words.1 (by simpa using hv))
      (by simpa using hy.2.2.2.2.2.2.2.2)) fun w hw => ?_
    step as ⟨ψ', e⟩
    exact ⟨cl, w, S.next (bad_none ‹_›), la, e, seen_low L it cl ▸ hw⟩
  · simp only [bind_tc_ok, halt, back]
    exact (spec_ok _).2 (S.fail (bad_tag ‹_›))

omit [nunatak_stateless.Ext] in
theorem Ready.report' {o t t'} (h : Ready s L o t r) (e : r' = { r with report := r'.report })
    (ht : List.Forall₂ IsTold r'.report.val t') : Rest r r' ∧ r'.signature = r.signature ∧ Ready s L o t' r' := by
  have R : Rest r r' := by rw [Rest, e]
  have F := h.fixed.rest R
  exact ⟨R, by rw [e], F.begun, F.attempts, by rw [e]; exact h.passes, ht⟩

theorem seven_item_spec (K : Keyed s L k) {o t} (h : Ready s L o t r) (hi : L.items[i.val]? = some it) (ψ : Slice U32)
    (out : alloc.vec.Vec U8) {cl : Claim} {test : Test} (l : List Entry) (hψ : Below q ψ.val (L.seen it cl).low)
    (ho : out.val.length < 2 ^ 29) (ht : t.length < 2 ^ 20) : party.Run.seven_item r k i ψ out ⦃ z => Rest r z.1 ∧
      z.1.signature = r.signature ∧ ∃ o' b t', Ready s L o' (t ++ t') z.1 ∧ bytes z.2.val = bytes out.val ++ b ∧
        z.2.val.length ≤ out.val.length + 8200 ∧ t'.length ≤ 2 ∧ L.answer7 (⟨it, cl, test⟩ :: l) o =
          (b ++ (L.answer7 l o').1, t' ++ (L.answer7 l o').2.1, (L.answer7 l o').2.2) ⦄ := by
  have F := h.fixed
  obtain ⟨y, ey, hy⟩ := forall₂_at h.attempts hi
  obtain ⟨p, ep, hp⟩ := passes_at h (nonce_at hi)
  rw [← hy.2.2.1] at ep
  have some : core.option.Option.is_some p = true ↔ it.1 ∈ o.map (·.1) := by
    have : (o.find? (·.1 = it.1)).isSome ↔ it.1 ∈ o.map (·.1) := by simp [List.find?_isSome]
    rw [← this]
    cases p <;> cases c : o.find? (·.1 = it.1) <;> simp_all [core.option.Option.is_some]
  have lf : (failed it).length ≤ 2 := by unfold failed; split <;> simp
  unfold party.Run.seven_item
  simp only [vec_wipe, array_wipe, bind_ok_id]
  simp only [get_eq ey, get_eq ep, bind_tc_ok]
  split
  · exact (spec_ok _).2 ⟨rfl, rfl, o, [], [], by simpa using h, by simp, by simp, by simp,
      by rw [answer7_skip L l (some.1 ‹_›)]; rfl⟩
  have hn : it.1 ∉ o.map (·.1) := fun c => ‹¬ _› (some.2 c)
  have failing (fail : ¬ PassesLow L.t (L.c it) (L.w1 it) (L.seen it cl).low) (z) (ez : firstLow (L.seen it cl).low = z) :
      L.answer7 (⟨it, cl, test⟩ :: l) o = (z.elim (1 :: L.shows it lows) (fun p => 0 :: p.castLE (by norm_num) ::
        L.shows it [.inr p]) ++ (L.answer7 l o).1, failed it ++ (L.answer7 l o).2.1, (L.answer7 l o).2.2) := by
    rw [← ez, ← firstOut_low]; exact answer7_fail L l hn fail
  refine spec_bind (Sign.low_test_spec ψ _ _ _ _ L.t _ hψ (by simpa using hy.2.2.2.1) hy.2.2.2.2.2.1.2
    (by simpa using hy.2.2.2.2.2.2.1)) fun v hv => ?_
  rcases v with _ | w | _
  · refine spec_bind (push_byte _ _ (by omega)) fun o1 ⟨e1, l1⟩ => ?_
    refine shows_spec K F hi _ _ (low_words.2 hy.2.2.2.2.2.2.2.1) (by rw [lows_length]; omega) (by omega) lows_slice
      fun o2 e2 l2 => ?_
    refine spec_bind (nonce_side_spec K F hi) ?_
    rintro ⟨-, sh⟩ ⟨-, hs⟩
    rw [lows_length] at l2
    refine shows_spec K F hi _ _ (high_words.2 hs) (by rw [highs_length]; omega) (by omega) highs_slice fun o3 e3 l3 => ?_
    rw [highs_length] at l3
    obtain ⟨lp, -⟩ := List.getElem?_eq_some_iff.1 ep
    rw [alloc.vec.Vec.index_mut_slice_index]
    refine spec_bind (Nunatak.vec_write _ _ lp) ?_
    rintro ⟨-, f⟩ ⟨-, hf⟩
    have F' := F.rest (r' := { r with passes := f (Option.some i) }) rfl
    refine (spec_ok _).2 ⟨rfl, rfl, it :: o, _, [], ⟨F'.begun, F'.attempts, ?_, by simpa using h.report⟩, ?_, by dsimp only; omega,
      by simp, answer7_pass L l hn hv⟩
    · obtain ⟨-, -, -, -, -, n1, n2⟩ := K.count F
      obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.1 hi
      obtain ⟨ln, en⟩ := List.getElem?_eq_some_iff.1 (nonce_at hi)
      show (f (Option.some i)).val.map _ = _
      rw [hf, List.map_set, h.passes, hy.2.2.1]
      refine List.ext_getElem (by simp) fun j h1 h2 => ?_
      have h2 : j < L.nonces.length := by simpa using h2
      rw [List.getElem_set, List.getElem_map, List.getElem_map, List.find?_cons]
      by_cases c : L.nonces.idxOf it.1 = j
      · subst c
        rw [if_pos rfl, en, decide_eq_true rfl, Option.map_some, Option.map_some, ← ei, n1.idxOf_getElem]
      · rw [if_neg c, decide_eq_false fun d => c (by rw [d, n2.idxOf_getElem])]
    · simp only [e3, e2, e1, byte2, List.append_assoc, List.cons_append, List.nil_append]
  · obtain ⟨w', ew, hw⟩ := first_some hv
    have fail : ¬ PassesLow L.t (L.c it) (L.w1 it) (L.seen it cl).low := fun c => by
      rw [Sign.firstLow_none.2 c.1] at ew; cases ew
    have := w'.isLt
    refine spec_bind (push_byte _ _ (by omega)) fun o1 ⟨e1, l1⟩ => ?_
    refine spec_bind (lift_eq _) ?_
    rintro _ rfl
    refine spec_bind (push_byte _ _ (by omega)) fun o2 ⟨e2, l2⟩ => ?_
    refine spec_bind (low_poly _ _ (by simpa using hy.2.2.2.2.2.2.2.1) w' hw) fun u hu => ?_
    obtain ⟨j, ej, hj⟩ := spec_imp_exists (show 5#usize + w ⦃ j => j.val = place (.inr w') ⦄ by
      step as ⟨j, e⟩; simp only [place]; scalar_tac)
    simp only [ej, bind_tc_ok]
    refine shows_spec K F hi _ _ (one_words.2 hu) (by simp) (by omega) (one_slice j hj) fun o3 e3 l3 => ?_
    refine spec_bind (fail_low_spec F hi h.report ht) fun r' ⟨er, hr⟩ => ?_
    obtain ⟨h1, h2, h3⟩ := Ready.report' h er hr
    refine (spec_ok _).2 ⟨h1, h2, o, 0 :: w'.castLE (by norm_num) :: L.shows it [.inr w'], _, h3, ?_,
      by simp at l3 ⊢; omega, lf, (failing fail _ ew).trans rfl⟩
    simp only [e3, e2, e1, byte_cast w w' (by norm_num) hw, byte0, List.append_assoc, List.cons_append, List.nil_append]
  · have fail : ¬ PassesLow L.t (L.c it) (L.w1 it) (L.seen it cl).low := fun c => hv.2 c.2
    refine spec_bind (push_byte _ _ (by omega)) fun o1 ⟨e1, l1⟩ => ?_
    refine shows_spec K F hi _ _ (low_words.2 hy.2.2.2.2.2.2.2.1) (by rw [lows_length]; omega) (by omega) lows_slice
      fun o2 e2 l2 => ?_
    rw [lows_length] at l2
    refine spec_bind (fail_low_spec F hi h.report ht) fun r' ⟨er, hr⟩ => ?_
    obtain ⟨h1, h2, h3⟩ := Ready.report' h er hr
    refine (spec_ok _).2 ⟨h1, h2, o, 1 :: L.shows it lows, _, h3, ?_, by dsimp only; omega, lf,
      (failing fail _ hv.1).trans rfl⟩
    simp only [e2, e1, byte1, List.append_assoc, List.cons_append, List.nil_append]

omit [nunatak_stateless.Ext] in
theorem rest_nil {x : Slice U8} {a : Usize} (h : a.val ≤ x.val.length) : rest x a = [] ↔ a = x.len := by
  rw [rest, List.drop_eq_nil_iff, bytes_length]; scalar_tac

theorem seven_spec (K : Keyed s L k) (h : Ready s L [] [] r) (x : Slice U8) : party.Run.step_seven r k x ⦃ y r' => Rest r r' ∧
    r'.signature = r.signature ∧ Gives y (L.step7 (bytes x.val)) fun m z => bytes m.val = z.1 ∧ Ready s L z.2.2 z.2.1 r' ⦄ := by
  have F := h.fixed
  obtain ⟨c, c', la, ln, -⟩ := K.count F
  unfold party.Run.step_seven Setting.step7
  simp only [vec_wipe, array_wipe, bind_ok_id]
  generalize eR : read6 L.items (bytes x.val) = R
  step
  let I (n : ℕ) (u : Usize × alloc.vec.Vec (alloc.vec.Vec U32) × Bool × Abort) : Prop := if u.2.2.1 then
    ∃ pre, Splits L R pre (read6 (L.items.drop n) (rest x u.1)) ∧ u.1.val ≤ x.val.length ∧ pre.map (·.i) = L.items.take n ∧
      List.Forall₂ (fun (v : alloc.vec.Vec U32) e => Below q v.val (L.seen e.i e.claim).low) u.2.1.val pre
    else L.refusal R = some u.2.2.2
  refine spec_bind (Pₘ := I L.items.length) ?_ ?_
  · unfold party.Run.step_seven_loop0
    refine index_loop _ I _ _ _ _ (by simp) ⟨[], eR ▸ Splits.start, by simp, by simp, by simp⟩ ?_ ?_
    · rintro n it1 it2 ⟨a, ψ, ok1, why⟩ hn e hI
      have hn : n.val < L.items.length := by simpa [la] using hn
      simp only [party.Run.step_seven_loop0.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
      cases ok1
      · exact (spec_ok _).2 ⟨_, rfl, hI⟩
      obtain ⟨pre, S, ha, hp, hψ⟩ := hI
      rw [List.drop_eq_getElem_cons hn] at S
      have lψ : ψ.val.length = n.val := by rw [hψ.length_eq, ← List.length_map (·.i), hp]; simp; omega
      rw [if_pos rfl]
      refine spec_bind (check_six_spec K F (List.getElem?_eq_getElem hn) x a ψ S ha (by omega)) ?_
      rintro ⟨_ | e', a', ψ'⟩ hz
      · obtain ⟨cl, v, S', ha', e', hv⟩ := hz
        refine (spec_ok _).2 ⟨_, rfl, _, S', ha', 
          by rw [List.map_append, hp, List.take_succ_eq_append_getElem hn]; rfl, ?_⟩
        exact e' ▸ List.rel_append hψ (by simpa using hv)
      · exact (spec_ok _).2 ⟨_, rfl, hz⟩
    · rintro it1 it2 ⟨a, ψ, ok1, why⟩ e hI
      simp only [party.Run.step_seven_loop0.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [la] using hI⟩
  rintro ⟨a, ψ, ok1, why⟩ hI
  cases ok1
  · refine pair_ok ⟨rfl, rfl, ?_⟩
    rw [show L.refusal R = some why from hI]; rfl
  obtain ⟨pre, S, ha, hp, hψ⟩ := hI
  rw [List.drop_length, read6] at S
  obtain ⟨e1, e2⟩ := S.close
  rw [List.take_length] at hp
  have lp : pre.length = L.items.length := by rw [← hp, List.length_map]
  simp only [Std.uncurry_apply_pair, if_true]
  split
  · refine pair_ok ⟨rfl, rfl, ?_⟩
    rw [e2, if_neg (mt (rest_nil ha).1 (bne_iff_ne.1 ‹_›))]; rfl
  rw [e2, if_pos ((rest_nil ha).2 (not_ne_iff.1 (mt bne_iff_ne.2 ‹_›))), e1]
  let J (n : ℕ) (u : party.Run × alloc.vec.Vec U8) : Prop := Rest r u.1 ∧ u.1.signature = r.signature ∧ ∃ o t,
    Ready s L o t u.1 ∧ u.2.val.length ≤ 8200 * n ∧ t.length ≤ 2 * n ∧ L.answer7 pre [] =
      (bytes u.2.val ++ (L.answer7 (pre.drop n) o).1, t ++ (L.answer7 (pre.drop n) o).2.1, (L.answer7 (pre.drop n) o).2.2)
  refine spec_bind low_entry fun c1 ec1 => room_mul (by simp [ec1, la]; omega) fun c2 ec2 =>
    room_mul (by simp [high_entry, ln]; omega) fun c3 ec3 => room_add (by simp [ec1, la, high_entry, ln] at ec2 ec3; omega) fun c4 _ => ?_
  refine spec_bind (Pₘ := J pre.length) ?_ ?_
  · unfold party.Run.step_seven_loop1
    refine index_loop _ J _ _ _ _ (by simp) ⟨rfl, rfl, [], [], h, by simp, by simp, by simp⟩ ?_ ?_
    · rintro n it1 it2 ⟨r1, out⟩ hn e ⟨h1, h2, o, t, h3, lo, lt, eq⟩
      have hn : n.val < pre.length := by simpa [la, lp] using hn
      obtain ⟨v, ev, hv⟩ := forall₂_at hψ (List.getElem?_eq_getElem hn)
      have hi : L.items[n.val]? = some pre[n.val].i := by rw [← hp]; simp [hn]
      simp only [party.Run.step_seven_loop1.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair, get_eq ev]
      refine spec_bind (seven_item_spec K h3 hi _ out (test := pre[n.val].test) (pre.drop (n.val + 1)) (by simpa using hv)
        (by dsimp only at lo; omega) (by omega)) ?_
      rintro ⟨r2, out'⟩ ⟨g1, g2, o', b, t', g3, eb, lb, lt', eq'⟩
      refine (spec_ok _).2 ⟨_, rfl, rest_trans h1 g1, g2.trans h2, o', _, g3, by dsimp only at *; omega,
        by rw [List.length_append]; omega, ?_⟩
      rw [eq, List.drop_eq_getElem_cons hn, eq', eb]; simp
    · rintro it1 it2 ⟨r1, out⟩ e hJ
      simp only [party.Run.step_seven_loop1.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [la, lp] using hJ⟩
  rintro ⟨r1, out⟩ ⟨h1, h2, o, t, h3, -, -, eq⟩
  refine pair_ok ⟨h1, h2, ?_⟩
  rw [List.drop_length, answer7_nil] at eq
  show _ ∧ _
  rw [eq]
  exact ⟨by simp, by simpa using h3⟩

end Refine.Stateless.Late

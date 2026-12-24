import Refine.MoulinMajority.Proof.Packed.CoordinatorSums
open Common MoulinMajority MoulinMajority.ByteBlame MoulinMajority.Packed
/-! # The coordinator in the round of the deal -/
noncomputable section
namespace Refine.Moulin.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_majority
open Moulin.Engine (nth)
open MoulinMajority.Check (le_per_mul)
open Refine.Moulin.Audit (Tab Is IsP IsQ IsZ tab_slice tab_vec tab_iff tab_p tab_q)
open Refine.Moulin.Coordinator (CutsAre MsgIs Parted entryOf formK givenTo)
variable {G : Setup} {t : MoulinMajority.Task G} {y : packed.layout.Layout} {l : Link G} {cuts : Slice wire.Cut} {m : Party G → ByteBlame.Parts G}
  {F : Type} {I : field.Scalar F} {h : Bool} {L : Laws I (modulus h)}

theorem forms_at (j : Party G) : formsOf t j = ((vectors t 2).map fun x => (x.2.1, (toldAt t j x).length)) ++ [(false, (t.slots - 1) * coverDealings t)] := by
  simp [formsOf, packing, Function.comp_def]
/-- What the coordinator reads in a message of the deal's round. -/
theorem body_two (Fa : Facts t) (ht : l.task = t) (h0 : l.attempts = 0) (hl : l.n = 1) (hm : CutsAre l cuts.val m) {i : Party G} (hi : i ∈ t.partyList) :
    ((m i).body t i).toCoordinator = MoulinMajority.unpack [(false, (t.slots - 1) * coverDealings t)] ((firstOf (m i)).getD 3 []) ∧ ∀ v < 3, ∀ b h N, vecOf t 2 v = (b, h, N) → ∀ j c,
      half h (((m i).body t i).deal b j c) = if (j, c) ∈ toldAt t i (b, h, N) then
        half h (MoulinMajority.unpack [(h, (toldAt t i (b, h, N)).length)] ((firstOf (m i)).getD v []) ((toldAt t i (b, h, N)).idxOf (j, c))) else 0 := by
  obtain ⟨f1, f2⟩ := packed_field Fa ht h0 (n := 2) (by omega) (by omega)
  simp only [show (2 : ℕ) ≠ 7 by decide, if_false] at f1 f2
  obtain ⟨_, hc⟩ := hm.at (ht ▸ good_olds.2 hi)
  obtain ⟨z, e1, e2, e3⟩ := find_packed hc.1 f1 f2
  have lz : z.length = 4 := by rw [← e3.length_eq, formK_packed Fa ht (good_olds.2 hi)]; simp [packing, vectors]
  obtain ⟨z0, z1, z2, z3, rfl⟩ : ∃ a b c d, z = [a, b, c, d] := by
    rcases z with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> first | exact ⟨_, _, _, _, rfl⟩ | simp at lz
  unfold Parts.body firstOf
  erw [e2]
  rw [e1]
  refine ⟨rfl, fun v hv d h N hx j c => ?_⟩
  have a (n y k) : half false (MoulinMajority.unpack [(true, n)] y k) = 0 := show (MoulinMajority.unpack [(true, n)] y k).1 = 0 by simp [MoulinMajority.unpack, cat, span]
  have b (n y k) : half true (MoulinMajority.unpack [(false, n)] y k) = 0 := show (MoulinMajority.unpack [(false, n)] y k).2 = 0 by simp [MoulinMajority.unpack, cat, span]
  interval_cases v <;> simp only [vecOf, vectors, List.getD_cons_zero, List.getD_cons_succ, Prod.mk.injEq, if_true] at hx <;>
    obtain ⟨rfl, rfl, rfl⟩ := hx <;> simp only [if_true, a, b, ite_self, vectors, List.getD_cons_zero, List.getD_cons_succ, List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons,
    List.sum_nil, Option.elim, Pi.add_apply, map_add, add_zero, true_and, Bool.false_eq_true, Bool.true_eq_false, false_and, if_false, map_zero, zero_add,
    apply_ite (half _)]
variable (hy : LayoutIs y t) (ht : l.task = t) (h0 : l.attempts = 0) (hl : l.n = 1) (ok : RoundOk l) (hm : CutsAre l cuts.val m)
  {e : prepare.Early} (hg : GroupIs e.ch.group t) (hf : FieldsAre l e.ch.fields.val)
include hy ht h0 hl hf in
theorem first_field {β : Type} {go : wire.Field → Result β} {Q : β → Prop} (h : ∀ f, FieldIs l f (.packed 2) → go f ⦃ Q ⦄) :
    (do let s ← channel.Channel.impl.fields e.ch; let f ← Slice.index_usize s 0#usize; go f) ⦃ Q ⦄ := by
  obtain ⟨f1, -⟩ := packed_field hy.facts ht h0 (n := 2) (by omega) (by omega)
  obtain ⟨lt, a⟩ := Coordinator.forall₂_at hf f1
  rw [show channel.Channel.impl.fields e.ch = Result.ok (alloc.vec.Vec.deref e.ch.fields) from rfl, bind_tc_ok]
  refine spec_bind (Slice.index_usize_spec _ 0#usize (by simpa [deref_val] using lt)) fun f ef => h f ?_
  simp only [ef, deref_val]; exact a
include hy ht h0 hl ok hm hg hf
/-- Each party of the side of vector v takes its sums of entries. -/
theorem coordinator_sums_spec [Fact (modulus h).Prime] (S : Side L h) (v : Usize) (hv : v.val < 3) {b : Bool} {N : ℕ} (hx : vecOf t 2 v.val = (b, h, N))
    {given : Slice (alloc.vec.Vec U8)} {A : Party G → Bytes} (hA : Pieces t given.val A) (hs : ∀ j, (A j).length ≤ 2 ^ 40) :
    packed.desk.sums I e y v cuts given ⦃ r => Pieces t r.val fun j => A j ++ MoulinMajority.pack [(h, (gotAt t j 2 (b, h, N)).length)] fun k =>
      outputs t (fun i => ((m i).body t i).deal b j) ((gotAt t j 2 (b, h, N)).getD k 0) ⦄ := by
  unfold packed.desk.sums
  have Fa := hy.facts; have mx := hy.max
  obtain ⟨-, c1, c2, c3, c4, -⟩ := Fa.counts
  have hb : b = decide (v.val ≠ 0) ∧ N ≤ 2 ^ 22 ∧ (nats y.counts.val)[v.val]? = some N ∧ ∀ j, (formsOf t j)[v.val]? = some (h, (toldAt t j (b, h, N)).length) := by
    rw [hy.counts]
    generalize v.val = w at *
    interval_cases w <;> simp only [vecOf, vectors, List.getD_cons_zero, List.getD_cons_succ, Prod.mk.injEq, gives, if_true] at hx <;>
      obtain ⟨rfl, rfl, rfl⟩ := hx <;> refine ⟨rfl, by omega, rfl, fun j => ?_⟩ <;> simp [forms_at, vectors, gives]
  refine first_field hy ht h0 hl hf fun f ff => spec_bind (coordinator_told_spec S hy ht h0 hl ok hm (by rw [deref_val]; exact ff.entry) v hb.2.2.2) fun told htold =>
    spec_bind (hy.side_spec hg v) ?_
  rintro ⟨side, _⟩ ⟨es, -⟩
  dsimp only at es
  rw [← hb.1] at es
  have ls : side.len.val = (holders t b).length := by simpa [placesOf] using congrArg List.length es
  refine spec_bind (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize told.len rfl) fun nx enx => ?_
  unfold packed.desk.sums_loop
  set P : Party G → Bytes := fun j => MoulinMajority.pack [(h, (gotAt t j 2 (b, h, N)).length)] fun k =>
    outputs t (fun i => ((m i).body t i).deal b j) ((gotAt t j 2 (b, h, N)).getD k 0)
  refine index_loop _ (fun p (z : Slice (alloc.vec.Vec U8) × alloc.vec.Vec Usize) => (Pieces t z.1.val fun j => A j ++ if j ∈ (holders t b).take p then P j else []) ∧
    Moulin.Audit.Tab IsN z.2.val t.partyList.length (onParties t.partyList (before t (b, h, N) p))) _ _ _ _ (by simp) ⟨by simpa using hA, ?_⟩ ?_ ?_
  · rw [enx.1, show told.len.val = t.partyList.length by simpa using htold.length_eq]
    exact Tab.replicate fun k hk => by simp [IsN, onParties, before, List.getElem?_eq_getElem hk]
  · rintro p it it' ⟨testVal, nx⟩ hp k ⟨J1, J2⟩
    rw [ls] at hp
    simp only [packed.desk.sums_loop.body, k, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (Pₘ := fun i => i.val = placeOf t (holders t b)[p.val]) ?_ fun i ei => ?_
    · have : p.val < side.val.length := by simpa [← ls] using hp
      step as ⟨i, ei⟩
      have := congrArg (·[p.val]?) es
      simpa [nats, placesOf, ei, List.getElem?_eq_getElem hp, List.getElem?_eq_getElem ‹p.val < side.val.length›] using this
    refine spec_bind (piece_put hg.sound (Packed.seats_nodup b) (side_sub b) hp J1 i ei) ?_
    rintro ⟨u, back⟩ ⟨eu, hb'⟩
    refine spec_bind (sums_for_spec hy hg v p hv hx hb.1 hb.2.1 hb.2.2.1 hp (told := told.deref) (by rw [deref_val]; exact htold) (next := nx.slice) J2
      (D := fun i j => ((m i).body t i).deal b j) fun i hi j c => (body_two Fa ht h0 hl hm hi).2 v.val hv _ _ _ hx j c) ?_
    rintro ⟨w, nx'⟩ ⟨hw, J3⟩
    have lg : (gotAt t (holders t b)[p.val] 2 (b, h, N)).length ≤ N := (List.length_filter_le ..).trans (by simp)
    refine spec_bind (S.write_spec (s := w.deref) (by rw [deref_val]; exact hw) (by omega)) fun o eo => ?_
    have lo := congrArg List.length eo; have lu := congrArg List.length eu
    rw [bytes_length] at lo lu; rw [Byte.pack_length] at lo
    have := size_le_six [(h, (gotAt t (holders t b)[p.val] 2 (b, h, N)).length)]; have := hs (holders t b)[p.val]
    exact spec_bind (extend_vec _ (fun _ => rfl) u o.deref (by rw [deref_val]; simp at *; omega)) fun u' eu' =>
      (spec_ok _).2 ⟨_, rfl, hb' u' (by rw [eu', bytes_append, deref_val, eu, eo]), J3⟩
  · rintro it it' ⟨testVal, _⟩ k ⟨J, -⟩
    simp only [packed.desk.sums_loop.body, k, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, J.congr fun j _ => ?_⟩
    rw [ls, List.take_length]
    split
    · rfl
    · have : gotAt t j 2 (b, h, N) = [] := List.filter_eq_nil_iff.2 fun c _ a =>
        ‹j ∉ _› (List.mem_rotate.1 (List.mem_of_mem_take (of_decide_eq_true a)))
      simp [this, MoulinMajority.pack, Form.size, le]
/-- Round 2: the pieces of all parties, and the covers. -/
theorem coordinator_deal_spec (d : packed.desk.Desk) {given : Slice (alloc.vec.Vec U8)} (hA : Pieces t given.val fun _ => []) (p : MoulinMajority.RoundLog G) :
    packed.desk.Desk.deal d e y cuts given ⦃ r => r.1.layout = d.layout ∧ r.1.nonces = d.nonces ∧
      Fps r.1.covers.val (Packed.width t * ((t.slots - 1) * coverDealings t)) (fun x => (outputs t (fun i => ((m i).body t i).toCoordinator) x).1) ∧
      Pieces t r.2.val fun j => givenTo l (p.gives t 2 fun i => (m i).body t i) j 2 ⦄ := by
  unfold packed.desk.Desk.deal
  have Fa := hy.facts; have mx := hy.max; have k2 := Fa.k2; have k63 := Fa.k63; have w1 := Fa.width_le; have ek := hy.k; have ew := hy.width
  obtain ⟨-, c1, c2, c3, c4, c5, -⟩ := Fa.counts
  have lo : t.partyList.length ≤ 128 := by rw [Task.partyList, length_sort]; exact Fa.old128
  have sz (h : Bool) (b N j z) (hN : N ≤ 2 ^ 22) : (MoulinMajority.pack [(h, (gotAt t j 2 (b, h, N)).length)] z).length ≤ 2 ^ 30 := by
    have : (gotAt t j 2 (b, h, N)).length ≤ N := (List.length_filter_le ..).trans (by simp)
    have := size_le_six [(h, (gotAt t j 2 (b, h, N)).length)]
    rw [Byte.pack_length]; simp at *; omega
  refine spec_bind (coordinator_sums_spec hy ht h0 hl ok hm hg hf (L := fpLaws) side_p 0#usize (by simp) (b := false) (N := (Packed.count t false).1) rfl hA (by simp)) fun g1 h1 =>
    spec_bind (coordinator_sums_spec hy ht h0 hl ok hm hg hf (L := fpLaws) side_p 1#usize (by simp) (b := true) (N := (Packed.count t true).1) rfl h1
      fun j => by simpa using (sz _ _ _ j _ (by omega)).trans (by norm_num)) fun g2 h2 =>
    spec_bind (coordinator_sums_spec hy ht h0 hl ok hm hg hf (L := fqLaws) side_q 2#usize (by simp) (b := true) (N := (Packed.count t true).2) rfl h2
      fun j => by rw [List.nil_append, List.length_append]; exact (Nat.add_le_add (sz _ _ _ j _ (by omega)) (sz _ _ _ j _ (by omega))).trans (by norm_num))
      fun g3 h3 => first_field hy ht h0 hl hf fun f ff => spec_bind (coordinator_told_spec (h := false) (L := fpLaws) side_p hy ht h0 hl ok hm (by rw [deref_val]; exact ff.entry) 3#usize
      (cnt := fun _ => (t.slots - 1) * coverDealings t) fun j => by simp [forms_at, vectors]) fun told htold => ?_
  refine spec_bind (Usize.sub_spec (x := y.k) (y := 1#usize) (by simp; omega)) fun i ⟨ei, _⟩ => spec_bind hy.coverings_spec fun i1 e1 => ?_
  replace ei : i.val = t.slots - 1 := by rw [← ek]; exact ei
  have b1 : (t.slots - 1) * coverDealings t ≤ 63 * 2 ^ 21 := Nat.mul_le_mul (by omega) c5
  refine spec_bind (Usize.mul_spec (x := i) (y := i1) (by rw [ei, e1]; omega)) fun len el => ?_
  rw [ei, e1] at el
  have lt : told.len.val = t.partyList.length := by simpa using htold.length_eq
  set R := rowsOf t.partyList len.val fun j g => (((m j).body t j).toCoordinator g).1
  refine spec_bind (?_ : _ ⦃ (r : alloc.vec.Vec field.Fp) => Moulin.Audit.Tab IsP r.val (len.val * t.partyList.length) R ⦄) fun rows hr => ?_
  · unfold packed.desk.Desk.deal_loop
    refine index_loop _ (fun q (r : alloc.vec.Vec field.Fp) => Moulin.Audit.Tab IsP r.val (len.val * q) R) _ _ _ _ (by simp) (Tab.nil _) ?_ ?_
    · intro a it it' r ha k J
      rw [lt] at ha
      have la : a.val < told.val.length := htold.length_eq ▸ ha
      simp only [packed.desk.Desk.deal_loop.body, k, bind_tc_ok]
      step as ⟨w, ew'⟩
      have hw := (tab_iff (h := false)).2 ((List.forall₂_iff_get.1 htold).2 a.val la ha)
      simp only [List.get_eq_getElem, ← ew', ← el] at hw
      have : len.val * a.val ≤ 63 * 2 ^ 21 * 128 := Nat.mul_le_mul (by omega) (by omega)
      refine spec_bind (extend_vec _ (fun _ => rfl) r w.deref (by rw [deref_val, J.1, hw.1]; omega)) fun r' er => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [er, deref_val, Nat.mul_succ]
      exact J.append (hw.congr fun g hg => by
        rw [show R (len.val * a.val + g) = _ from rowsOf_at ha hg, (body_two Fa ht h0 hl hm (List.getElem_mem ha)).1, el]; rfl)
    · intro it it' r k J
      simp only [packed.desk.Desk.deal_loop.body, k, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, lt ▸ J⟩
  have b2 : Packed.width t * len.val ≤ 128 * (63 * 2 ^ 21) := Nat.mul_le_mul w1.2.1 (by omega)
  refine spec_bind (Usize.mul_spec (x := y.width) (y := len) (by rw [ew]; omega)) fun i3 e3 => spec_bind (zeros_fp i3) fun z hz =>
    spec_bind (vandermonde_spec fpLaws _ y.width) fun ws ⟨gw, ews⟩ => ?_
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  have lz : z.slice.val.length = y.width.val * len.val := hz.1.trans e3
  refine spec_bind (mix_tab mx (ls := t.partyList) (sort_nodup _ _) (by omega) (s := t.parties) (fun j => mem_olds.symm) (rows := rows.deref) (D := len)
    (W := y.width) (by rw [deref_val]; exact hr) (ws := ws.deref) (w := fun r i => (G.point i : Moulin.Fp) ^ r) (by rwa [deref_val])
    (by rw [deref_val, ews, deref_val, hg.old]; simp [Function.comp_def]) (out := z.slice) (tab_goods hz) lz.le (by omega) (by omega))
    fun o ho => (spec_ok _).2 ⟨rfl, rfl, ?_, h3.congr fun j _ => ?_⟩
  · rw [lz, ew, el] at ho
    exact (tab_p.1 (ho.congr fun x _ => by simp [outputs, Prod.fst_sum])).fps
  · simp [givenTo, ht, vectors, gives, RoundLog.gives]
end Refine.Moulin.Packed

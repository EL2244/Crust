import Refine.GraupelKeygen.Proof.LateUploadDealt
import Refine.GraupelKeygen.Proof.Shares
import Refine.GraupelReshare.Proof.Deal
/-! # src/late.rs: streams and dealt points -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
namespace Round24
open Refine.GraupelReshare (limbBytes)
open Refine.GraupelFhe (Ring.add_limbs Ring.subtract_limbs Ring.combine_spec Scalar)
/-- The channel and the committee of a party. -/
structure Sits (U : Outside) (s : late.Late) (st : Late) : Prop where
  (channel : ChannelIs s.channel st.ch) (party : st.ch.party) (parties : st.ch.parties = first st.com.N)
  (com : ComIs s.committee st.com) (valid : st.com.Valid U)
variable {s : late.Late} {st : Late} {ring : graupel_fhe.opening.Ring}
omit X in theorem Sits.place (h : Sits U s st) : st.ch.place < st.com.N := by
  have := (h.channel.keys h.party).1
  rw [h.parties] at this
  simpa [Parties.places, first] using this
omit X in theorem sizes_spec {C} (h : ComIs s.committee C) : late.Late.sizes s ⦃ r => r.1.val = C.T ∧ r.2.val = C.N ⦄ := by
  unfold late.Late.sizes
  step as ⟨t, ht⟩
  exact ⟨by rw [ht, ← h.1]; scalar_tac, by rw [Committee.N, ← h.2.2]; simp [owned]⟩
omit X in theorem limbs_congr {n v} {x y : ℕ → ZQ} (h : Limbs n v x) (e : ∀ k < n, x k = y k) : Limbs n v y :=
  ⟨h.1, fun i hi k hk => e k hk ▸ h.2 i hi k hk⟩
/-- What a party adds up for the uploader at place i before the points come. -/
def early (U : Outside) (st : Late) (i : ℕ) : ℕ → ZQ := if st.com.Streamed i st.ch.place then st.stream U false i st.ch.place
  else if st.com.Travels i st.ch.place then -st.stream U true i st.ch.place else 0
theorem take_stream_spec (hp : Points U) (h : Sits U s st) (hr : IsRing ring) (i : Usize) (hi : i.val < st.com.N) {p}
    (hx : Limbs 15420 s.points.val.val p) : late.Late.take_stream s ring i ⦃ s' =>
      ∃ z, s' = { s with points := z } ∧ Limbs 15420 z.val.val (p + early U st i.val) ⦄ := by
  have me := h.place; have e := h.channel.place; have hN := h.valid.2.2.1
  unfold late.Late.take_stream
  step with sizes_spec h.com as ⟨t, n, ht, hn⟩
  step with streamed_spec i s.channel.place t n st.com ht hn (by omega) (by omega) (by omega) as ⟨b, hb⟩
  rw [e] at hb
  split
  · have c := hb.1 ‹_›
    step with stream_spec hp h.channel h.party rfl h.parties hN hash.label.POINT false i s.channel.place rfl
      (by rw [e]; exact c.1.symm) hi (by omega) (.inr e) as ⟨z, hz⟩
    simp only [Refine.Graupel.Residues.zz_mut, Refine.Graupel.Residues.zz_get, plumb]
    step with Ring.add_limbs hr s.points.val.slice z.val.deref 15420 _ _ hx (by rw [deref_val]; exact hz) as ⟨o, ho⟩
    exact ⟨_, rfl, limbs_congr ho fun k _ => by rw [early, if_pos c, e]; rfl⟩
  · have c : ¬ st.com.Streamed i.val st.ch.place := fun c => ‹¬ _› (hb.2 c)
    step with travels_spec i s.channel.place t n st.com ht hn (by omega) (by omega) (by omega) as ⟨b', hb'⟩
    rw [e] at hb'
    split
    · have c' := hb'.1 ‹_›
      step with stream_spec hp h.channel h.party rfl h.parties hN hash.label.ENCRYPT true i s.channel.place rfl
        (by rw [e]; exact c'.1.symm) hi (by omega) (.inr e) as ⟨z, hz⟩
      simp only [Refine.Graupel.Residues.zz_mut, Refine.Graupel.Residues.zz_get, plumb]
      step with Ring.subtract_limbs hr s.points.val.slice z.val.deref 15420 _ _ hx (by rw [deref_val]; exact hz) as ⟨o, ho⟩
      exact ⟨_, rfl, limbs_congr ho fun k _ => by rw [early, if_neg c, if_pos c', e]; simp [sub_eq_add_neg]⟩
    · have c' : ¬ st.com.Travels i.val st.ch.place := fun c => ‹¬ _› (hb'.2 c)
      exact (spec_ok _).2 ⟨s.points, rfl, by rw [early, if_neg c, if_neg c', add_zero]; exact hx⟩
theorem streams_spec (hp : Points U) (h : Sits U s st) (hr : IsRing ring) (t : Usize) (ht : t.val = st.com.T) {p}
    (hx : Limbs 15420 s.points.val.val p) : late.Late.upload_loop ⟨0#usize, t⟩ s ring ⦃ s' =>
      ∃ z, s' = { s with points := z } ∧ Limbs 15420 z.val.val (p + ∑ i ∈ Finset.range st.com.T, early U st i) ⦄ := by
  unfold late.Late.upload_loop
  have := h.valid.2.1
  refine index_loop _ (fun k s' => ∃ z, s' = { s with points := z } ∧ Limbs 15420 z.val.val (p + ∑ i ∈ Finset.range k, early U st i))
    _ _ _ _ (by simp) ⟨s.points, rfl, by simpa using hx⟩ ?_ ?_
  · rintro i it it' _ hi en ⟨z, rfl, hz⟩
    unfold late.Late.upload_loop.body
    simp only [en, bind_tc_ok]
    step with take_stream_spec (s := { s with points := z }) hp ⟨h.1, h.2, h.3, h.4, h.5⟩ hr i (by omega) hz as ⟨z', s', e, hz'⟩
    exact ⟨_, rfl, z', e, by rwa [Finset.sum_range_succ, ← add_assoc]⟩
  · rintro it it' _ en ⟨z, rfl, hz⟩
    unfold late.Late.upload_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, z, rfl, ht ▸ hz⟩

/-! ## The polynomial of an uploader -/
/-- The nodes among the first k places, and the value at a node. -/
def nodes (st : Late) (k : ℕ) : List ℕ := 0 :: ((List.range k).filter (st.com.Streamed st.ch.place ·)).map (· + 1)
def node (U : Outside) (st : Late) (a : ℕ → ZQ) (n : ℕ) : ℕ → ZQ := if n = 0 then a else st.stream U false st.ch.place (n - 1)
def Nodes (U : Outside) (st : Late) (a : ℕ → ZQ) (k : ℕ) (points : List U8) (values : List Words) : Prop :=
  nats points = nodes st k ∧ List.Forall₂ (fun (v : Words) n => Limbs 15420 v.val.val (node U st a n)) values (nodes st k)
omit X in theorem nodes_succ (k : ℕ) : nodes st (k + 1) = nodes st k ++ if st.com.Streamed st.ch.place k then [k + 1] else [] := by
  by_cases c : st.com.Streamed st.ch.place k <;> simp [nodes, List.range_succ, List.filter_append, c]
omit X in theorem nodes_length (k : ℕ) : (nodes st k).length ≤ k + 1 := by
  have := List.length_filter_le (fun j => decide (st.com.Streamed st.ch.place j)) (List.range k)
  simpa [nodes] using this
theorem add_stream_spec (hp : Points U) (h : Sits U s st) {a} (i : Usize) (hi : i.val < st.com.N) (ps vs)
    (hn : Nodes U st a i.val ps.val vs.val) : late.Late.add_stream s i ps vs ⦃ r => Nodes U st a (i.val + 1) r.1.val r.2.val ⦄ := by
  have me := h.place; have e := h.channel.place; have hN := h.valid.2.2.1; have := @usize_big
  obtain ⟨h1, h2⟩ := hn
  unfold late.Late.add_stream
  have l1 : ps.val.length ≤ i.val + 1 := by rw [← nats_length, h1]; exact nodes_length _
  have l2 : vs.val.length ≤ i.val + 1 := by rw [h2.length_eq]; exact nodes_length _
  step with sizes_spec h.com as ⟨t', n', ht', hn'⟩
  step with streamed_spec s.channel.place i t' n' st.com ht' hn' (by omega) (by omega) (by omega) as ⟨b, hb⟩
  rw [e] at hb
  split
  · have c := hb.1 ‹_›
    step as ⟨u, hu⟩
    have eu : u.val = i.val := by rw [hu]; scalar_tac
    step as ⟨u1, hu1⟩
    step as ⟨ps', hps⟩
    step with stream_spec hp h.channel h.party rfl h.parties hN hash.label.POINT false s.channel.place i rfl
      (by rw [e]; exact c.1.symm) (by omega) (by omega) (.inl e) as ⟨y, hy⟩
    step as ⟨vs', hvs⟩
    refine ⟨?_, ?_⟩
    · rw [nodes_succ, if_pos c, hps, nats_append, h1]; simp [nats, hu1, eu]
    · rw [nodes_succ, if_pos c, hvs]
      exact List.rel_append h2 (by simpa [node, e] using hy)
  · have c : ¬ st.com.Streamed st.ch.place i.val := fun c => ‹¬ _› (hb.2 c)
    exact (spec_ok _).2 (by rw [Nodes, nodes_succ, if_neg c, List.append_nil]; exact ⟨h1, h2⟩)
theorem nodes_spec (hp : Points U) (h : Sits U s st) (z : Words) {a} (hz : Limbs 15420 z.val.val a) :
    late.Late.nodes s z ⦃ r => Nodes U st a st.com.N r.1.val r.2.val ⦄ := by
  unfold late.Late.nodes late.Late.nodes_loop
  simp only [plumb]
  step with sizes_spec h.com as ⟨t, n, ht, hn⟩
  refine index_loop _ (fun k (x : alloc.vec.Vec U8 × alloc.vec.Vec Words) => Nodes U st a k x.1.val x.2.val) _ _ _ _ (by simp) ?_ ?_ ?_
  · refine ⟨by simp [nodes, nats, alloc.slice.Slice.into_vec], ?_⟩
    simpa [nodes, node, alloc.slice.Slice.into_vec] using hz
  · rintro i it it' ⟨ps, vs⟩ hi en hx
    unfold late.Late.nodes_loop.body
    simp only [en, bind_tc_ok]
    step with add_stream_spec hp h i (by omega) ps vs hx as ⟨ps', vs', h'⟩
    exact ⟨_, rfl, h'⟩
  · rintro it it' ⟨ps, vs⟩ en hx
    unfold late.Late.nodes_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ hx⟩
/-- The value at x of the polynomial through the nodes. -/
def poly (U : Outside) (st : Late) (a : ℕ → ZQ) (x k : ℕ) : ZQ :=
  let S := insert 0 (((Finset.range st.com.N).filter (st.com.Streamed st.ch.place)).image (· + 1))
  ∑ n ∈ S, Graupel.Reshare.basis Nat.cast S x n * node U st a n k
omit X in theorem poly_spec (h : Sits U s st) (hr : IsRing ring) {a} (points : Slice U8) (values : Slice Words)
    (hn : Nodes U st a st.com.N points.val values.val) (x : Usize) (hx : x.val ≤ 128) :
    claims.weights_at points x ⦃ w => graupel_fhe.opening.Ring.combine ring values w.deref ⦃ v => Limbs 15420 v.val.val (poly U st a x.val) ⦄ ⦄ := by
  have hN := h.valid.2.2.1; have me := h.place
  have nd : (nodes st st.com.N).Nodup := by
    refine List.nodup_cons.2 ⟨by simp, ((List.nodup_range.filter _).map fun _ _ e => by omega)⟩
  have few : (nodes st st.com.N).length ≤ 128 := by
    have := (travels_count st.com ⟨by have := h.valid.1; omega, h.valid.2.1⟩ me).1
    have e : ((List.range st.com.N).filter (st.com.Streamed st.ch.place ·)).length = st.com.T - 1 := by
      rw [← this, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]; congr 1; ext j; simp
    have := h.valid.2.1
    simp only [nodes, List.length_cons, List.length_map, e]; have := h.valid.1; omega
  have hS : (nodes st st.com.N).toFinset = insert 0 (((Finset.range st.com.N).filter (st.com.Streamed st.ch.place)).image (· + 1)) := by
    ext j; simp [nodes]
  have lp : points.val.length = (nodes st st.com.N).length := by rw [← hn.1, nats_length]
  have lv := hn.2.length_eq
  have at' (j) (hj : j < points.val.length) : points.val[j].val = (nodes st st.com.N).getD j 0 := by
    rw [← hn.1, List.getD_eq_getElem _ _ (by simpa using hj)]; simp [nats]
  refine spec_mono (weights_at_spec points x ((List.nodup_map_iff fun u v e => UScalar.eq_of_val_eq e).1 (hn.1 ▸ nd : (nats _).Nodup))
    (fun y hy => ?_) hx) fun w hw => ?_
  · have : y.val ∈ nodes st st.com.N := hn.1 ▸ List.mem_map_of_mem hy
    simp only [nodes, List.mem_cons, List.mem_map, List.mem_filter, List.mem_range] at this
    rcases this with e | ⟨j, ⟨hj, -⟩, e⟩ <;> omega
  have lw := hw.length_eq
  refine spec_mono (Ring.combine_spec hr values w.deref 15420 (fun j => node U st a ((nodes st st.com.N).getD j 0))
    (fun j => Graupel.Reshare.basis Nat.cast (nodes st st.com.N).toFinset x.val ((nodes st st.com.N).getD j 0))
    (by rw [lv]; simp [nodes]) (by omega) (by rw [deref_val]; omega) (fun j hj => ?_) fun j hj => ?_) fun v hv => limbs_congr hv fun k _ => ?_
  · rw [List.getD_eq_getElem _ _ (by omega)]; exact List.Forall₂.get hn.2 hj (by omega)
  · simp only [deref_val] at hj ⊢
    have := List.Forall₂.get hw hj (by omega)
    simp only [List.get_eq_getElem] at this
    rwa [at' j (by omega), hn.1] at this
  · rw [poly, ← hS, List.sum_toFinset _ nd, lv, Finset.sum_range, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
    exact Finset.sum_congr rfl fun j _ => by rw [List.getD_eq_getElem _ _ j.2]
/-- The points that travel to the first k places. -/
def sent (U : Outside) (st : Late) (a : ℕ → ZQ) (k : ℕ) : Bytes := ((List.range k).filter (st.com.Travels st.ch.place ·)).flatMap fun j =>
  limbBytes 15420 (poly U st a (j + 1) + st.stream U true st.ch.place j)
omit X in theorem limbs_lt {n v} {x : ℕ → ZQ} (h : Limbs n v x) : ∀ y ∈ v, y.val < 2 ^ 28 := fun y hy => by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have hl := h.1
  have hn : 0 < n := Nat.pos_of_ne_zero fun e => by simp [e] at hl; simp [hl] at hj
  have hi : j / n < 6 := (Nat.div_lt_iff_lt_mul hn).2 (by omega)
  have := h.2 _ hi _ (Nat.mod_lt j hn)
  rw [Nat.div_add_mod, getElem!_pos v j hj] at this
  have b := Refine.Graupel.Residues.prime_bound _ hi
  rw [this]; exact (Nat.mod_lt _ (by omega)).trans b.2
theorem send_point_spec (w : Wide) (hp : Points U) (h : Sits U s st) (hr : IsRing ring) {a} (points : Slice U8) (values : Slice Words)
    (hn : Nodes U st a st.com.N points.val values.val) (i : Usize) (hi : i.val < st.com.N) (y : alloc.vec.Vec U8) (hy : y.val.length < 2 ^ 41) :
    late.Late.send_point s ring i points values y ⦃ y' => y'.val.length ≤ y.val.length + 323820 ∧ bytes y'.val = bytes y.val ++
      if st.com.Travels st.ch.place i.val then limbBytes 15420 (poly U st a (i.val + 1) + st.stream U true st.ch.place i.val) else [] ⦄ := by
  have me := h.place; have e := h.channel.place; have hN := h.valid.2.2.1
  unfold late.Late.send_point
  step with sizes_spec h.com as ⟨t', n', ht', hn''⟩
  step with travels_spec s.channel.place i t' n' st.com ht' hn'' (by omega) (by omega) (by omega) as ⟨b, hb⟩
  rw [e] at hb
  split
  · have c := hb.1 ‹_›
    step as ⟨x, hx⟩
    step with poly_spec h hr points values hn x (by omega) as ⟨wt, hwt⟩
    step with hwt as ⟨v, hv⟩
    simp only [Refine.Graupel.Residues.zz_mut, Refine.Graupel.Residues.zz_get, plumb]
    step with stream_spec hp h.channel h.party rfl h.parties hN hash.label.ENCRYPT true s.channel.place i rfl
      (by rw [e]; exact c.1.symm) (by omega) (by omega) (.inl e) as ⟨z, hz⟩
    step with Ring.add_limbs hr v.val.slice z.val.deref 15420 _ _ hv (by rw [deref_val]; exact hz) as ⟨o, ho⟩
    have lo := ho.1
    refine spec_bind (Refine.Graupel.sharing_write_spec (alloc.vec.Vec.deref ⟨o⟩) (by simp [Slice.length, lo]) (by simp [Slice.length, lo])
      (by rw [deref_val]; exact limbs_lt ho)) fun u hu => ?_
    replace hu : bytes u.val.val = _ := hu.trans ((congrArg (fun l => Graupel.pack (2 ^ 28) (nats l)) (deref_val _)).trans
      (Refine.GraupelReshare.limbBytes_of_limbs ho))
    have lu : u.val.val.length = 323820 := by rw [← bytes_length, hu, Refine.GraupelReshare.limbBytes_length]
    refine spec_mono (extend_spec y u.val.deref (by rw [deref_val, lu, w]; omega)) fun y' hy' => ?_
    refine ⟨by rw [hy', List.length_append, deref_val, lu], ?_⟩
    rw [hy', bytes_append, deref_val, hu, if_pos c, hx, e]; rfl
  · have c : ¬ st.com.Travels st.ch.place i.val := fun c => ‹¬ _› (hb.2 c)
    exact (spec_ok _).2 ⟨by omega, by rw [if_neg c, List.append_nil]⟩
theorem send_points_spec (w : Wide) (hp : Points U) (h : Sits U s st) (hr : IsRing ring) {a} (points : Slice U8) (values : Slice Words)
    (hn : Nodes U st a st.com.N points.val values.val) (m : alloc.vec.Vec U8) (hm : m.val.length < 2 ^ 40) :
    late.Late.send_points s ring points values m ⦃ y => bytes y.val = bytes m.val ++ sent U st a st.com.N ⦄ := by
  have hN := h.valid.2.2.1
  unfold late.Late.send_points late.Late.send_points_loop
  step with sizes_spec h.com as ⟨t, n, ht, hn'⟩
  refine index_loop _ (fun k (y : alloc.vec.Vec U8) => bytes y.val = bytes m.val ++ sent U st a k ∧
    y.val.length ≤ m.val.length + 323820 * k) _ _ _ _ (by simp) ⟨by simp [sent], by simp⟩ ?_ ?_
  · rintro i it it' y hi en ⟨h1, h2⟩
    unfold late.Late.send_points_loop.body
    simp only [en, bind_tc_ok]
    step with send_point_spec w hp h hr points values hn i (by omega) y (by omega) as ⟨y', l', e'⟩
    refine ⟨_, rfl, ?_, l'.trans (by rw [Nat.mul_succ, ← Nat.add_assoc]; exact Nat.add_le_add_right h2 _)⟩
    rw [e', h1, List.append_assoc]
    refine congrArg (_ ++ ·) ?_
    rw [sent, sent, List.range_succ, List.filter_append, List.flatMap_append]
    refine congrArg (_ ++ ·) ?_
    by_cases c : st.com.Travels st.ch.place i.val
    · rw [if_pos c, List.filter_cons_of_pos (by simpa using c), List.filter_nil, List.flatMap_singleton]
    · rw [if_neg c, List.filter_cons_of_neg (by simpa using c), List.filter_nil, List.flatMap_nil]
  · rintro it it' y en hx
    unfold late.Late.send_points_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn' ▸ hx.1⟩

theorem deal_spec (hU : Lawful U) (h : Sits U s st) (hr : IsRing ring) (o : late.Own) (f : Lines) (ho : OwnIs o f) {p}
    (hx : Limbs 15420 s.points.val.val p) (m : alloc.vec.Vec U8) (hm : m.val.length < 2 ^ 40) :
    late.Late.deal s ring o m ⦃ r => (∃ z, r.1 = { s with points := z } ∧ Limbs 15420 z.val.val (p + st.dealing U f (st.ch.place + 1))) ∧
      bytes r.2.val = bytes m.val ++ ((List.range st.com.N).filter (st.com.Travels st.ch.place)).flatMap fun j =>
        limbBytes 15420 (st.dealing U f (j + 1) + st.stream U true st.ch.place j) ⦄ := by
  obtain ⟨w, -, -, hp, hf⟩ := hU
  have me := h.place; have e := h.channel.place; have hN := h.valid.2.2.1
  have eq (x) : poly U st (fun k => (dealt f k : ZQ)) x = st.dealing U f x := funext fun k =>
    Finset.sum_congr rfl fun n _ => by rw [node]; split <;> rfl
  unfold late.Late.deal
  step with dealt_spec hf hr o f ho as ⟨z, hz⟩
  step with nodes_spec hp h z hz as ⟨ps, vs, hn⟩
  have hn' : Nodes U st (fun k => (dealt f k : ZQ)) st.com.N ps.deref.val vs.deref.val := by simpa only [deref_val] using hn
  step with send_points_spec w hp h hr ps.deref vs.deref hn' m hm as ⟨y, hy⟩
  step as ⟨i, hi⟩
  step with poly_spec h hr ps.deref vs.deref hn' i (by omega) as ⟨wt, hwt⟩
  step with hwt as ⟨k, hk⟩
  simp only [Refine.Graupel.Residues.zz_mut, Refine.Graupel.Residues.zz_get, plumb]
  refine spec_bind (Ring.add_limbs hr s.points.val.slice k.val.deref 15420 _ _ hx (by rw [deref_val]; exact hk)) fun u hu =>
    (spec_ok _).2 ⟨⟨_, rfl, ?_⟩, ?_⟩
  · rw [← eq, ← e, ← hi]; exact hu
  · rw [hy, sent]; simp only [eq]
end Round24
end Refine.GraupelKeygen

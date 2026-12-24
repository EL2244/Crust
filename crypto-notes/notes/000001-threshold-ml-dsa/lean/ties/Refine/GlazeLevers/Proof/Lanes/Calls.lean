import Refine.GlazeLevers.Proof.Lanes.Lane
/-! # Shares and claims -/
noncomputable section
namespace Refine.GlazeLevers.Lanes
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_levers Classical
open Glaze (F Four Runs Flow Words64 cshake stream draws)
open Glaze.Argument (sample)
open Mldsa (Gives)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open GlazeLasting (TermsAre Terms nonzero Check.ClaimsAre Check.ClaimIs)
open GlazeLasting.Coin (Has word_zero word_one)
open GlazeLasting.Lanes (placeOf vec_at slice_at vec_get terms_push minus_one while_draws firstKept_lt draw_p_runs nonzero_eq unit claims_push mapM_eq)
open _root_.Glaze.Lasting (root)
open Finset

variable {l : layout.Layout} {L : Layout} {x : claims.Lanes} {y : Lanes}
/-- What the calls read of lane a. -/
structure Reads (L : Layout) (u : claims.Lane) (v : Lane) : Prop where
  forms : Forms u.forms.val L.squares (v.forms[·]!)
  small : ∀ s < L.squares, v.forms[s]!.length ≤ 64 ∧ ∀ z ∈ v.forms[s]!, z.1 < L.squares
  linear : Has u.linear.val (L.squares + 1) (v.linear[·]!)
  place : u.place.val.length = L.squares ∧ ∀ s < L.squares, u.place.val[s]!.val = v.place[s]! ∧ v.place[s]! < L.squares
  constant : Word u.constant v.constant
theorem reads {u v} (g : LaneIs u v) (f : Sized L v) : Reads L u v := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := f
  have n : u.place.val.length = L.squares := by rw [← f2, ← g.2.1, nats_length]
  have m := g.1.length_eq
  refine ⟨⟨m.trans f1, fun s hs => ?_⟩, fun s hs => ?_, f3 ▸ Has.of g.2.2.1, ⟨n, fun s hs => ⟨?_, ?_⟩⟩, g.2.2.2⟩
  · dsimp only
    rw [getElem!_pos u.forms.val s (by omega), getElem!_pos v.forms s (by omega)]; exact g.1.get (by omega) (by omega)
  · rw [getElem!_pos v.forms s (by omega)]; exact f5 _ (List.getElem_mem _)
  · rw [← g.2.1, getElem!_pos _ s (by omega), getElem!_pos _ s (by simp; omega)]; simp [nats]
  · rw [getElem!_pos _ s (by omega)]; exact f4 _ (List.getElem_mem _)
theorem lane_at (h : LanesIs x L y) (a : Usize) (ha : a.val < 5) : x.lanes.index_usize a ⦃ u => Reads L u y.lanes[a.val]! ⦄ := by
  have e := h.lanes.length_eq
  have f := h.fits.2.2.1
  step as ⟨u, hu⟩
  rw [hu, getElem!_pos y.lanes _ (by omega)]
  exact reads (List.Forall₂.get h.lanes (by omega) (by omega)) (h.fits.2.2.2 _ (List.getElem_mem _))
theorem place_at {u v} (h : Reads L u v) (s : Usize) (hs : s.val < L.squares) : u.place.index_usize s ⦃ r => r.val = v.place[s.val]! ⦄ :=
  spec_mono (vec_get _ s (h.place.1 ▸ hs)) fun r hr => hr ▸ (h.place.2 s hs).1
theorem differences_length (y : Lanes) (L : Layout) : (y.differences L).length = 5 * L.squares := by simp [Lanes.differences, List.length_flatMap]; omega
theorem differences_lt (hL : L.Fits) (h : y.Fits L) : ∀ d ∈ y.differences L, d.length ≤ 65 ∧ ∀ z ∈ d, z.1 < 256 * L.samples := by
  intro d m
  simp only [Lanes.differences, List.mem_flatMap, List.mem_map, List.mem_range] at m
  obtain ⟨a, ha, s, hs, rfl⟩ := m
  obtain ⟨f1, f2, -, f4, f5⟩ := h.2.2.2 y.lanes[a]! (by rw [getElem!_pos y.lanes _ (by have := h.2.2.1; omega)]; exact List.getElem_mem _)
  have b := f5 y.lanes[a]!.forms[s]! (by rw [getElem!_pos _ s (by omega)]; exact List.getElem_mem _)
  have p := f4 y.lanes[a]!.place[s]! (by rw [getElem!_pos _ s (by omega)]; exact List.getElem_mem _)
  refine ⟨by rw [List.length_cons, List.length_map]; omega, fun z m => ?_⟩
  rcases List.mem_cons.1 m with rfl | m
  · refine Lay.slot_lt hL _ ?_
    have := Lay.value_lt (L := L) (k := L.coins + 5 * y.group + a) (by have := h.2.1; omega) p.le
    unfold Layout.value at *; omega
  · obtain ⟨u, mu, rfl⟩ := List.mem_map.1 m
    exact Lay.slot_lt hL _ (Layout.value_lt h.1 (b.2 u mu).le)

theorem shares_ok [Ext] {slots : Slice U64} {a} (hL : L.Fits) (h : LanesIs x L y) (hs : Holding slots.val a) (hu : 256 * L.samples ≤ a.length) :
    x.shares slots ⦃ r => Holding r.val (y.shares L a) ⦄ := by
  have D := h.differences; have lt := differences_lt hL h.fits
  unfold claims.Lanes.shares claims.Lanes.shares_loop0 Lanes.shares
  generalize y.differences L = d at D lt
  have n := D.length_eq; have A := Has.of hs
  step with GlazeLasting.Coin.zeros_spec as ⟨z, hz⟩
  have e0 : x.differences.len.val = d.length := by simpa using n
  rw [e0] at hz
  simp only [GlazeLasting.Coin.secret_new, GlazeLasting.Coin.secret_deref, bind_tc_ok]
  generalize hf : (fun i : ℕ => ((d[i]!).map fun x => x.2 * a[x.1]!).sum) = f
  refine index_loop _ (fun k (o : alloc.vec.Vec U64) => Has o.val d.length fun i => if i < k then f i else 0) _ _ _ _ (by simp) (hz.congr (by simp)) ?_ ?_
  · intro k it it' o hk e ho
    have hk : k.val < d.length := by simpa [hz.1] using hk
    simp only [claims.Lanes.shares_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨u, hu'⟩
    have T : TermsAre u.val d[k.val] := hu' ▸ D.get (by omega) hk
    have lt := (lt _ (List.getElem_mem hk)).2
    have ek : f k.val = ((d[k.val]).map fun x => x.2 * a[x.1]!).sum := by rw [← hf]; simp [hk]
    generalize d[k.val] = s at T lt ek
    have ls := T.length_eq
    unfold claims.Lanes.shares_loop0_loop0
    refine spec_bind (index_loop _ (fun j (o : alloc.vec.Vec U64) => Has o.val d.length (Function.update (fun i => if i < k.val then f i else 0) k.val
      ((s.take j).map fun x => x.2 * a[x.1]!).sum)) (fun o => Has o.val d.length fun i => if i < k.val + 1 then f i else 0) _ _ _ (by simp)
      (ho.congr fun i _ => by by_cases q : i = k.val <;> simp [q]) ?_ ?_) fun o' ho' => (spec_ok _).2 ⟨o', rfl, ho'⟩
    · intro j it it' o hj e ho
      have hj : j.val < s.length := by simpa [ls] using hj
      have q := T.get (by omega : j.val < _) hj
      have := lt _ (List.getElem_mem hj); have := ho.1
      simp only [List.get_eq_getElem] at q
      simp only [claims.Lanes.shares_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, GlazeLasting.Coin.secret_deref, GlazeLasting.Coin.secret_deref_mut]
      step with vec_at ho k hk as ⟨v, hv⟩; step as ⟨p', p, hp⟩; step as ⟨i1, i', hi⟩
      have wp : Word p s[j.val].2 := by have := q.2; rwa [← hp] at this
      have e1 : i1.val = s[j.val].1 := by rw [← q.1, ← hi]
      step with slice_at A i1 (by omega) as ⟨f2, h2⟩; step with MoulinUnaided.fp_mul wp h2 as ⟨f3, h3⟩; step with MoulinUnaided.fp_add hv h3 as ⟨f4, h4⟩
      step as ⟨_, back, _, hback⟩
      refine ⟨_, rfl, ?_⟩
      rw [hback, alloc.vec.Vec.set_val_eq]
      have := ho.set k.val h4
      rw [Function.update_idem, Function.update_self, e1] at this
      rw [List.take_add_one, List.getElem?_eq_getElem hj, List.map_append, List.sum_append]
      simpa using this
    · intro it it' o e ho
      simp only [claims.Lanes.shares_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, ho.congr fun i _ => ?_⟩
      by_cases q : i = k.val
      · rw [q, Function.update_self, if_pos (by omega), ek, List.take_of_length_le (by simp [ls])]
      · rw [Function.update_of_ne q]; exact if_congr (by omega) rfl rfl
  · intro it it' o e ho
    simp only [claims.Lanes.shares_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, ho.holding (by simp) fun i hi => by rw [if_pos (by simpa [hz.1] using hi), ← hf]; simp [hi]⟩

variable {spare sums : Slice U64} {ss df : List F}
theorem equation_spec (w : Words64) (hl : LayoutIs l L) (h : LanesIs x L y) (hr : Holding spare.val ss) (hn : ss.length = 5 * L.groups) (hs : Holding sums.val df)
    (hd : df.length = 5 * L.squares) {all : Usize} (ha : all.val = L.squares) (k : Usize) (hk : k.val < 5) {it it'} (e : nextOf it = ok (some k, it'))
    {out : alloc.vec.Vec glaze_lasting.check.Claim} (ho : out.val.length ≤ 2 ^ 20) :
    claims.Lanes.claims_loop2.body x.coin x.group x.lanes l spare sums all it out ⦃ r => ∃ c v, r = cont (it', v) ∧ v.val = out.val ++ [c] ∧
      Check.ClaimIs c (y.equation L ss df k.val) ⦄ := by
  have := hl.good.squares_le; have := lanes_val; have := hl.fits.1.2.2.2.1
  have e3 := h.named.1; have e4 := h.named.2; have g := h.fits.2.1; have gc := h.fits.1
  have big := usize_big
  simp only [claims.Lanes.claims_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
  unfold claims.Lanes.claims_loop2_loop0 claims.Lanes.claims_loop2_loop1 Lanes.equation
  step with lane_at h k hk as ⟨u, rd⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  rw [lanes_val] at hi2
  step as ⟨i3, hi3⟩
  step with slice_at (Has.of hr) i3 (by omega) as ⟨f, hf⟩
  step with MoulinUnaided.fp_sub hf rd.constant as ⟨value, hv⟩
  rw [show i3.val = 5 * y.group + k.val by omega] at hv
  step as ⟨i4, hi4⟩
  refine spec_bind (Pₘ := fun v => TermsAre v.val ((List.range (L.squares + 1)).map fun s => (L.source y.coin s, y.lanes[k.val]!.linear[s]!)))
    (index_loop _ (fun j (v : alloc.vec.Vec (Usize × U64)) => TermsAre v.val ((List.range j).map fun s => (L.source y.coin s, y.lanes[k.val]!.linear[s]!)))
      _ _ _ _ (by simp) .nil ?_ ?_) fun t1 ht1 => ?_
  · intro s it it' v hj e hv
    have lo := hv.length_eq
    simp only [List.length_map, List.length_range] at lo
    simp only [claims.Lanes.claims_loop2_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with Lay.source_spec w hl x.coin s (e3 ▸ Layout.value_lt gc (by omega)) as ⟨j1, hj1⟩
    rw [e3] at hj1
    step with vec_at rd.linear s (by omega) as ⟨z, hw⟩
    step as ⟨v1, hv1⟩
    exact ⟨_, rfl, by rw [hv1, List.range_succ, List.map_append]; exact terms_push hv hj1 hw⟩
  · intro it it' v e hv
    simp only [claims.Lanes.claims_loop2_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hi4, ha] at hv⟩
  have l1 : t1.val.length ≤ 92 := by rw [ht1.length_eq]; simp; omega
  generalize (List.range (L.squares + 1)).map (fun s => (L.source y.coin s, y.lanes[k.val]!.linear[s]!)) = T at *
  generalize ss[5 * y.group + k.val]! - y.lanes[k.val]!.constant = V at *
  refine spec_bind (index_loop _ (fun j (p : alloc.vec.Vec (Usize × U64) × U64) => p.1.val.length = t1.val.length + j ∧ TermsAre p.1.val (T ++ (List.range j).map fun s =>
      (L.spare y.group k.val y.lanes[k.val]!.place[s]!, -(2 * L.weight y.lanes[k.val]!.place[s]! * df[k.val * L.squares + s]!))) ∧
      Word p.2 (V + ∑ s ∈ range j, L.weight y.lanes[k.val]!.place[s]! * df[k.val * L.squares + s]! ^ 2))
      (fun p => p.1.val.length = t1.val.length + L.squares ∧ TermsAre p.1.val (T ++ (List.range L.squares).map fun s =>
      (L.spare y.group k.val y.lanes[k.val]!.place[s]!, -(2 * L.weight y.lanes[k.val]!.place[s]! * df[k.val * L.squares + s]!))) ∧
      Word p.2 (V + ∑ s ∈ range L.squares, L.weight y.lanes[k.val]!.place[s]! * df[k.val * L.squares + s]! ^ 2))
      _ _ _ (by simp) ⟨rfl, by simpa using ht1, by simpa using hv⟩ ?_ ?_) ?_
  · rintro s it it' ⟨v, z⟩ hj e ⟨h0, h1, h2⟩
    have b2 := (rd.place.2 s (by omega)).2
    have b3 := Nat.mul_le_mul_right L.squares (show k.val ≤ 4 by omega)
    dsimp only at h0 h1 h2
    simp only [claims.Lanes.claims_loop2_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with place_at rd s (by omega) as ⟨j0, hj0⟩
    step with weight_spec hl j0 as ⟨a, ha0⟩
    step as ⟨j1, hj1⟩
    rw [ha] at hj1
    step as ⟨j2, hj2⟩
    step with slice_at (Has.of hs) j2 (by omega) as ⟨a1, ha1⟩
    step with MoulinUnaided.fp_mul ha0 ha1 as ⟨a2, ha2⟩
    step with place_at rd s (by omega) as ⟨j4, hj4⟩
    step with (Lay.spare_spec w hl x.group k (by omega) hk).1 j4 (by omega) as ⟨j5, hj5⟩
    rw [e4, hj4] at hj5
    step with MoulinUnaided.fp_add ha2 ha2 as ⟨a3, ha3⟩
    step with MoulinUnaided.fp_neg ha3 as ⟨a4, ha4⟩
    step as ⟨v1, hv1⟩
    step as ⟨j6, hj6⟩
    rw [ha] at hj6
    step as ⟨j7, hj7⟩
    step with slice_at (Has.of hs) j7 (by omega) as ⟨a5, ha5⟩
    step with MoulinUnaided.fp_mul ha2 ha5 as ⟨a6, ha6⟩
    step with MoulinUnaided.fp_add h2 ha6 as ⟨a7, ha7⟩
    rw [hj0, hj2, hj1] at ha4 ha7
    rw [hj7, hj6] at ha7
    refine ⟨_, rfl, by simp [hv1, h0]; omega, ?_, GlazeLasting.Coin.Word.congr ha7 (by rw [sum_range_succ]; ring)⟩
    rw [hv1, List.range_succ, List.map_append, ← List.append_assoc]
    exact terms_push h1 hj5 (GlazeLasting.Coin.Word.congr ha4 (by ring))
  · rintro it it' ⟨v, z⟩ e hv
    simp only [claims.Lanes.claims_loop2_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [ha] at hv⟩
  rintro ⟨t2, z⟩ ⟨h0, h1, h2⟩
  dsimp only at h0 h1 h2
  step with (Lay.spare_spec w hl x.group k (by omega) hk).2 as ⟨i5, hi5⟩
  step with minus_one as ⟨f1, hf1⟩
  step as ⟨t3, ht3⟩; step as ⟨o1, ho1⟩
  exact ⟨_, _, rfl, ho1, by rw [ht3]; exact terms_push h1 (e4 ▸ hi5) hf1, h2⟩

theorem claims_ok (w : Words64) (lambda link : Std.Array U64 4#usize) {lam lk : Four} (hl : LayoutIs l L) (h : LanesIs x L y) (hr : Holding spare.val ss)
    (hn : ss.length = 5 * L.groups) (hs : Holding sums.val df) (hd : df.length = 5 * L.squares) (h1 : Holding lambda.val (List.ofFn lam)) (h2 : Holding link.val (List.ofFn lk)) :
    claims.Lanes.claims x l spare sums lambda link ⦃ c => Check.ClaimsAre c.val (y.claims L ss df lam lk) ⦄ := by
  have := hl.good.squares_le; have := lanes_val
  have big := usize_big
  have ls := GlazeLasting.Coin.holding_length hs
  have D := h.differences; have ld := differences_length y L
  unfold claims.Lanes.claims claims.Lanes.claims_loop0 claims.Lanes.claims_loop1 claims.Lanes.claims_loop2 Lanes.claims
  rw [List.ofFn_eq_map]
  generalize y.differences L = d at D ld
  have n := D.length_eq
  step with Lay.squares_spec w hl as ⟨all, ha⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  generalize hT : (d.zipIdx.map _ : List GlazeLasting.Check.Claim) = T
  have lT : T.length = d.length := by simp [← hT]
  refine spec_bind (index_loop _ (fun j (v : alloc.vec.Vec glaze_lasting.check.Claim) => Check.ClaimsAre v.val (T.take j))
    (fun p => Check.ClaimsAre p.val T) _ _ _ (by simp) .nil ?_ ?_) fun o1 ho1 => ?_
  · intro s it it' v hj e hv
    have hj : s.val < d.length := by simpa [n] using hj
    have lo := hv.length_eq
    rw [List.length_take] at lo
    simp only [claims.Lanes.claims_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨u, hu⟩
    have cl : alloc.vec.CloneVec.clone (BuiltinClone (Usize × moulin_core.field.Fp)) u = ok u := by
      obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := (BuiltinClone (Usize × moulin_core.field.Fp)).clone) (s := u.slice) fun _ _ => rfl)
      simp [alloc.vec.CloneVec.clone, e, ← h]
    rw [cl, bind_tc_ok]
    step with slice_at (Has.of hs) s (by omega) as ⟨f2, hf2⟩
    step as ⟨v1, hv1⟩
    refine ⟨_, rfl, ?_⟩
    rw [hv1, List.take_add_one, List.getElem?_eq_getElem (by omega)]
    refine claims_push hv ?_
    simp only [← hT, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    exact ⟨hu ▸ D.get (by omega) hj, hf2⟩
  · intro it it' v e hv
    simp only [claims.Lanes.claims_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [n, lT])] at hv⟩
  have l1 : o1.val.length = 5 * L.squares := by rw [ho1.length_eq]; omega
  let G (j : ℕ) : GlazeLasting.Check.Claim := ⟨[(L.mu (y.coin / L.per) j, 1), (L.source y.coin L.squares, (List.ofFn lam)[j]!)], (List.ofFn lk)[j]!⟩
  have eG : (List.finRange 4).map (fun j : Fin 4 => (⟨[(L.mu (y.coin / L.per) j, 1), (L.source y.coin L.squares, lam j)], lk j⟩ : GlazeLasting.Check.Claim)) = (List.range 4).map G := rfl
  rw [eG]
  refine spec_bind (index_loop _ (fun j (v : alloc.vec.Vec glaze_lasting.check.Claim) => Check.ClaimsAre v.val (T ++ (List.range j).map G) ∧ v.val.length = 5 * L.squares + j)
    (fun p => p.1 = l ∧ Check.ClaimsAre p.2.val (T ++ (List.range 4).map G) ∧ p.2.val.length = 5 * L.squares + 4) _ _ _ (by simp)
    ⟨by simpa using ho1, l1⟩ ?_ ?_) ?_
  · rintro j it it' v hj e ⟨hv, lo⟩
    have hj : j.val < 4 := hj
    have p1 := hl.fits.1.1; have p2 := hl.fields.1; have p3 := h.named.1
    have b0 := Layout.block_lt h.fits.1
    simp only [claims.Lanes.claims_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨b, hb⟩
    rw [p2, p3] at hb
    step with Lay.mu_spec w hl b j (by omega) hj as ⟨mu, hmu⟩
    step with Lay.plain_spec w hl x.coin (p3 ▸ h.fits.1) as ⟨j1, hj1⟩
    step as ⟨f, hf⟩
    simp only [Std.lift, bind_tc_ok]
    step as ⟨f1, hf1⟩
    step as ⟨v1, hv1⟩
    refine ⟨_, rfl, ?_, by simp [hv1, lo]; omega⟩
    rw [hv1, List.range_succ, List.map_append, ← List.append_assoc]
    exact claims_push hv ⟨.cons ⟨by rw [← hb]; exact hmu, word_one⟩ (.cons ⟨p3 ▸ hj1, hf ▸ (Has.of h1).get _⟩ .nil), hf1 ▸ (Has.of h2).get _⟩
  · intro it it' v e hv
    simp only [claims.Lanes.claims_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, hv⟩
  rintro ⟨l', o2⟩ ⟨el, ho2, l2⟩
  obtain rfl : l = l' := el.symm
  generalize T ++ (List.range 4).map G = T' at ho2
  dsimp only at ho2 l2
  simp only [Std.uncurry_apply_pair]
  refine index_loop _ (fun j (v : alloc.vec.Vec glaze_lasting.check.Claim) => Check.ClaimsAre v.val (T' ++ (List.range j).map (y.equation L ss df)) ∧
    v.val.length = 5 * L.squares + 4 + j) _ _ _ _ (by simp) ⟨by simpa using ho2, l2⟩ ?_ ?_
  · rintro j it it' v hj e ⟨hv, lo⟩
    refine spec_mono (equation_spec w hl h hr hn hs hd ha j (by omega) e (out := v) (by omega)) ?_
    rintro _ ⟨c, v1, rfl, hv1, hc⟩
    refine ⟨_, rfl, ?_, by simp [hv1, lo]; omega⟩
    rw [hv1, List.range_succ, List.map_append, ← List.append_assoc]
    exact claims_push hv hc
  · intro it it' v e hv
    simp only [claims.Lanes.claims_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [lanes_val] using hv.1⟩
end Refine.GlazeLevers.Lanes

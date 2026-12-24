import Refine.GlazeSamples.Proof.Share.Spread
/-! # Points, weights and values of step 3 -/
noncomputable section
namespace Refine.GlazeSamples.Share.Own
open GlazeLasting GlazeLasting.Setup GlazeLasting.Setup.Share
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Classical Finset
open Common (Bytes)
open Mldsa (Gives)
open Glaze (F Flow Runs Words64 Vec draws text)
open MoulinUnaided (Word fp_add fp_sub fp_zero fp_centred)
open MoulinUnaided.Wire (Holding packMod write_values_p)
open MoulinUnaided.Ring (big)
attribute [local irreducible] Glaze.Runs
variable [X : glaze_lasting_samples.Ext] [A : Arith.Laws] {s : glaze_lasting_samples.setup.shape.Shape} {a : Ask} {p : pairs.Pairs} {π : Pairs}

theorem succ_spec (j : Usize) (h : j.val < 64) {β} {f : I64 → Result β} {Q} (k : ∀ i : I64, i.val = (j.val + 1 : ℕ) → f i ⦃ Q ⦄) :
    (do let i ← Std.lift (UScalar.hcast .I64 j); let i1 ← i + 1#i64; f i1) ⦃ Q ⦄ := by
  refine spec_bind (UScalar.hcast_inBounds_spec .I64 j (by scalar_tac)) fun i hi => ?_
  step as ⟨i1, e1⟩
  exact k i1 (by rw [e1, hi]; simp)
theorem weights_spec {pts : List ℕ} (pt : Vec I64) (hp : pt.val.map (·.val) = pts.map Nat.cast) (small : ∀ y ∈ pts, y ≤ 64) (t j : Usize) (ht : t.val = pts.length ∧ t.val ≤ 32)
    (hj : j.val < 32) (wt : Vec zq.Zq) (hw : wt.val.length ≤ 1024) : glaze_lasting_samples.setup.share.spread_loop1_loop0 ⟨0#usize, t⟩ pt wt j ⦃ r =>
      ∃ x, r.val = wt.val ++ x ∧ AreZ x ((List.range t.val).map fun k => weight pts k (j.val + 1)) ⦄ := by
  have := big32
  unfold glaze_lasting_samples.setup.share.spread_loop1_loop0
  refine index_loop _ (fun i (r : Vec zq.Zq) => ∃ x, r.val = wt.val ++ x ∧ AreZ x ((List.range i).map fun k => weight pts k (j.val + 1))) _ _ _ _ (by simp)
    ⟨[], by simp, .empty⟩ ?_ ?_
  · rintro k it it' r hk e ⟨x, k1, k2⟩
    have : r.val.length ≤ 1024 + 32 := by have := k2.length; rw [k1]; simp at this ⊢; omega
    simp only [glaze_lasting_samples.setup.share.spread_loop1_loop0.body, e, bind_tc_ok]
    refine succ_spec j (by omega) fun i hi => ?_
    step with weight_spec pt.deref (by rw [deref_val]; exact hp) small k (by omega) i ⟨hi, by omega⟩ as ⟨z, hz⟩
    step as ⟨u, hu⟩
    exact ⟨_, rfl, x ++ [z], by rw [hu, k1, List.append_assoc], by rw [List.range_succ, List.map_append]; exact k2.push hz⟩
  · rintro it it' r e k
    simp only [glaze_lasting_samples.setup.share.spread_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, k⟩
variable [L : Streams.Laws]
theorem spread_spec (hs : Shaped s a) (hp : PairsIs p π) (all : π.set = List.range a.N) (dg : Std.Array U8 64#usize) (w : Slice moulin_mpc.ring.int192.I192)
    (hw : w.val.length < 2 ^ 20) : Runs (glaze_lasting_samples.setup.share.spread s p dg w) (spread a π (bytes dg.val) (w.val.map big)) fun r y =>
      r.val.length = ((List.range a.N).filter fun j => j = π.place ∨ ¬ a.Near π.place j).length ∧
      ∀ i < r.val.length, AreZ r.val[i]!.val y[i]! ∧ y[i]!.length = w.val.length := by
  have := big32; have bv := batch_val
  have ⟨_, hT, hN, t2, tN, _, h32⟩ := hs
  have pl : π.place = p.place.val := by rw [hp.1]
  have own : p.place.val < a.N := by have := hp.2.2.2.2.1; rwa [all, List.length_range, pl] at this
  have sp : Spells glaze_lasting_samples.setup.share.POINT "glaze-lasting/point" := by unfold glaze_lasting_samples.setup.share.POINT; exact spells _ (by simp)
  let q1 (j : ℕ) : Bool := decide (j ≠ π.place ∧ a.Near π.place j)
  have e1 : (a.others π.place).filter (a.Near π.place) = (List.range a.N).filter q1 := by
    rw [Ask.others, erase_filter, List.filter_filter, List.range_eq_range']; exact List.filter_congr fun j _ => by simp [q1, Bool.and_comm]
  have c1 : ((List.range a.N).filter q1).length + 1 = a.T := by
    rw [← e1, ← near_count a.N h32 a.T tN π.place (pl ▸ own) (by omega)]; congr 2; exact List.filter_congr fun j _ => decide_eq_decide.2 Iff.rfl
  generalize hq : (fun j => decide (j = π.place ∨ ¬ a.Near π.place j)) = q2
  generalize eA : (List.range a.N).filter q1 = after at e1 c1
  generalize eP : 0 :: after.map (· + 1) = pts
  let fl (k : ℕ) : Flow := between π (bytes dg.val) "glaze-lasting/point" π.place after[k]!
  let κ (k x : ℕ) : ZQ := match k with | 0 => -((big w.val[x]! : ℤ) : ZQ) | k + 1 => nth (fl k) x
  let ω (r k : ℕ) : ZQ := weight pts k (((List.range a.N).filter q2)[r]! + 1)
  have small : ∀ y ∈ pts, y ≤ 64 := by
    rw [← eP, ← eA]; simp only [List.forall_mem_cons, List.forall_mem_map, List.mem_filter, List.mem_range]; exact ⟨by omega, fun _ h => by omega⟩
  refine Goes.runs ?_
  unfold glaze_lasting_samples.setup.share.spread
  simp only [moulin_core.secret.Secret.new, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
    alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
  refine Goes.step (spec_mono (P₀ := fun r : Vec I64 × Vec mldsa.keccak.Stream => r.1.val.map (·.val) = pts.map Nat.cast ∧
    List.Forall₂ (fun z j => Gives z (between π (bytes dg.val) "glaze-lasting/point" π.place j) 0) r.2.val after) ?_ fun ⟨pt, st⟩ ⟨p1, p2⟩ => ?_)
  · unfold glaze_lasting_samples.setup.share.spread_loop0
    refine index_loop _ (fun i (r : Vec I64 × Vec mldsa.keccak.Stream) => r.1.val.map (·.val) = (0 :: ((List.range i).filter q1).map (· + 1)).map Nat.cast ∧
      List.Forall₂ (fun z j => Gives z (between π (bytes dg.val) "glaze-lasting/point" π.place j) 0) r.2.val ((List.range i).filter q1)) _ _ _ _ (by simp)
      ⟨by simp [alloc.slice.Slice.into_vec], by simp⟩ ?_ ?_
    · rintro j it it' ⟨u, v⟩ hj e ⟨k1, k2⟩
      dsimp only at k1 k2
      have := filter_le q1 j.val; have l1 := congrArg List.length k1; have l2 := k2.length_eq
      simp only [List.length_map, List.length_cons] at l1
      simp only [glaze_lasting_samples.setup.share.spread_loop0.body, e, bind_tc_ok, filter_succ]
      show WP.spec (if _ then _ else _) _
      by_cases c : j.val = π.place
      · rw [if_neg (mt bne_val.1 (not_not.2 (c.trans pl))), if_neg (by simp [q1, c]), List.append_nil]; exact (spec_ok _).2 ⟨_, rfl, k1, k2⟩
      rw [if_pos (bne_val.2 (pl ▸ c))]
      refine spec_bind (near_spec hs p.place j (by omega)) fun b hb => ?_
      rw [← pl] at hb
      cases b
      · rw [if_neg (by simp), if_neg (by simpa [q1, c] using hb), List.append_nil]; exact (spec_ok _).2 ⟨_, rfl, k1, k2⟩
      rw [if_pos rfl, if_pos (by simpa [q1, c] using hb)]
      refine succ_spec j (by omega) fun i hi => ?_
      step as ⟨u', hu⟩
      refine spec_bind (between_spec hp all sp p.place j ⟨own, hN ▸ hj⟩ dg) fun z hz => ?_
      step as ⟨v', hv⟩
      exact ⟨_, rfl, by rw [hu, List.map_append, k1]; simp [hi], by rw [hv]; exact List.rel_append k2 (.cons (pl ▸ hz) .nil)⟩
    · rintro it it' ⟨u, v⟩ e k
      simp only [glaze_lasting_samples.setup.share.spread_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [hN, eA, eP] at k⟩
  have lp : s.threshold.val = pts.length := by rw [← eP, hT, ← c1]; simp
  dsimp only at p1 p2
  refine Goes.step (spec_mono (P₀ := fun r : Vec zq.Zq × Vec (Vec zq.Zq) => let R := ((List.range a.N).filter q2).length
    (r.1.val.length = s.threshold.val * R ∧ ∀ i < R, ∀ k < s.threshold.val, IsZ r.1.val[s.threshold.val * i + k]! (ω i k)) ∧
      r.2.val.length = R ∧ ∀ v ∈ r.2.val, AreZ v.val (.replicate w.val.length 0)) ?_ fun ⟨wt, o⟩ ⟨⟨w1, w2⟩, o1, o2⟩ => ?_)
  · unfold glaze_lasting_samples.setup.share.spread_loop1
    refine index_loop _ (fun j (r : Vec zq.Zq × Vec (Vec zq.Zq)) => let R := ((List.range j).filter q2).length
      (r.1.val.length = s.threshold.val * R ∧ ∀ i < R, ∀ k < s.threshold.val, IsZ r.1.val[s.threshold.val * i + k]! (ω i k)) ∧
        r.2.val.length = R ∧ ∀ v ∈ r.2.val, AreZ v.val (.replicate w.val.length 0)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro j it it' ⟨u, v⟩ hj e ⟨⟨k1, k2⟩, k3, k4⟩
      dsimp only at k1 k2 k3 k4
      have few := filter_le q2 j.val
      have m : s.threshold.val * ((List.range j.val).filter q2).length ≤ 32 * 32 := Nat.mul_le_mul (by omega) (by omega)
      have go (c : q2 j.val) : (do
          let u' ← glaze_lasting_samples.setup.share.spread_loop1_loop0 ⟨0#usize, s.threshold⟩ pt u j
          let z ← alloc.vec.from_elem zq.Zq.Insts.CoreCloneClone zq.Zq.ZERO w.len
          let v' ← alloc.vec.Vec.push v z
          ok (cont (it', u', v'))) ⦃ (r : ControlFlow _ (Vec zq.Zq × Vec (Vec zq.Zq))) => ∃ s', r = cont (it', s') ∧ let R := ((List.range (j.val + 1)).filter q2).length
            (s'.1.val.length = s.threshold.val * R ∧ ∀ i < R, ∀ k < s.threshold.val, IsZ s'.1.val[s.threshold.val * i + k]! (ω i k)) ∧
              s'.2.val.length = R ∧ ∀ v ∈ s'.2.val, AreZ v.val (.replicate w.val.length 0) ⦄ := by
        refine spec_bind (weights_spec pt p1 small s.threshold j ⟨lp, by omega⟩ (by omega) u (by omega)) fun u' ⟨x, x1, x2⟩ => spec_bind (zeros_z _) fun z hz => ?_
        have lx : x.length = s.threshold.val := by simpa using x2.length
        refine spec_bind (alloc.vec.Vec.push_spec v z (by omega)) fun v' hv => (spec_ok _).2 ⟨_, rfl, ?_⟩
        simp only [filter_succ, c, if_true, List.length_append, List.length_singleton, hv, x1]
        refine ⟨⟨by rw [k1, lx, Nat.mul_succ], fun i hi k hk => ?_⟩, by rw [k3], List.forall_mem_append.2 ⟨k4, by simpa using hz⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · have : s.threshold.val * (i + 1) ≤ s.threshold.val * ((List.range j.val).filter q2).length := Nat.mul_le_mul_left _ hi
          rw [Nat.mul_succ] at this
          rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos u.val]; exact k2 i hi k hk
        · have := x2.get (i := k) (by omega)
          rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega)]
          simp only [k1, Nat.add_sub_cancel_left, ω, get_count q2 (hN ▸ hj) c]
          rwa [getElem!_pos _ _ (by simpa using hk), List.getElem_map, List.getElem_range] at this
      simp only [glaze_lasting_samples.setup.share.spread_loop1.body, e, moulin_core.secret.Secret.new, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
    alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
      show WP.spec (if _ then _ else _) _
      by_cases c : j = p.place
      · rw [if_pos c]; exact go (by simp [← hq, c, pl])
      rw [if_neg c]
      refine spec_bind (near_spec hs p.place j (by omega)) fun b hb => ?_
      rw [← pl] at hb
      cases b
      · rw [if_neg (by simp)]; exact go (by simp [← hq, show ¬ a.Near π.place j.val by simpa using hb])
      · have : q2 j.val = false := by simp [← hq, hb.1 rfl, show j.val ≠ π.place from pl ▸ mt (eq_iff_val ..).2 c]
        rw [if_pos rfl]
        exact (spec_ok _).2 ⟨_, rfl, by simp only [filter_succ, this, Bool.false_eq_true, if_false, List.append_nil]; exact ⟨⟨k1, k2⟩, k3, k4⟩⟩
    · rintro it it' ⟨u, v⟩ e k
      simp only [glaze_lasting_samples.setup.share.spread_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hN ▸ k⟩
  dsimp only at w1 w2 o1 o2
  have few := filter_le q2 a.N; have la := p2.length_eq
  refine Goes.step (spec_mono (Usize.mul_spec (by rw [bv]; omega)) fun n hn => Goes.step (spec_mono (zeros_z n) fun kn hk =>
    Goes.step (spec_mono (core.num.Usize.div_ceil_spec _ _ (by omega)) fun b hb => ?_)))
  have mem (k) (h : k < s.threshold.val - 1) : after[k]! ∈ after := by rw [getElem!_pos _ _ (by omega)]; exact List.getElem_mem _
  have := batches_spec (s := s) (y := spread a π (bytes dg.val) (w.val.map big)) fl w st wt o kn b κ ω (fun r x => ∑ k ∈ range s.threshold.val, κ k x * ω r k)
    ⟨by rw [hb, bv]; simp, hw⟩ ⟨by omega, by omega, by omega, by rw [hk.length, List.length_replicate, hn, bv], w1⟩
    (fun k h no => by unfold spread; dsimp only; rw [e1, List.length_map, mapM_none (mem k h) no]; rfl) (fun _ => rfl) (fun _ => rfl)
    ⟨by omega, fun k h => ⟨_, rfl, _, List.getElem?_eq_getElem (by omega), by
      have := (List.forall₂_iff_get.1 p2).2 k (by omega) (by omega)
      simpa only [fl, getElem!_pos after k (by omega), List.get_eq_getElem] using this⟩⟩ w2 (fun _ _ => rfl)
    ⟨o1, fun r h => by
      have := o2 _ (List.getElem_mem (show r < o.val.length by omega))
      rw [getElem!_pos o.val r (by omega)]
      exact ⟨by simpa using this.length, fun x hx => by simpa [hx] using this.get! (i := x) (by simpa [this.length] using hx)⟩⟩
  rcases this with no | this
  · exact .inl no
  refine .inr (spec_mono this fun r ⟨⟨r1, r2⟩, r3⟩ => ?_)
  obtain ⟨D, d1, d2⟩ := mapM_some (f := fun j => drawsQ (between π (bytes dg.val) "glaze-lasting/point" π.place j) w.val.length) (l := after) fun j m => by
    obtain ⟨k, h, rfl⟩ := List.getElem_of_mem m
    simpa only [drawsQ, Option.isSome_map, fl, getElem!_pos after k h] using r3 k (by omega)
  refine ⟨_, by unfold spread; dsimp only; rw [e1, List.length_map, d1]; rfl, r1, fun i hi => ?_⟩
  rw [hq, eP, getElem!_pos (List.map ..) i (by simp; omega), List.getElem_map]
  refine ⟨.of_fun (r2 i (by omega)).1 fun x hx => ((r2 i (by omega)).2 x hx).congr ?_, by simp⟩
  rw [if_pos hx, hT]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← getElem!_pos (List.filter ..) i]
  congr 1
  rcases k with _ | k
  · simp [κ, hx]
  · have hk : k < after.length := by have := Finset.mem_range.1 hk; omega
    obtain ⟨q, q1, q2⟩ := Option.map_eq_some_iff.1 ((List.forall₂_iff_get.1 d2).2 k hk (d2.length_eq ▸ hk))
    simp only [κ, fl, getElem!_pos after k hk, List.getElem!_cons_succ, getElem!_pos D k (d2.length_eq ▸ hk)]
    exact (nth_eq q1 hx).symm.trans (congrArg (·[x]!) q2)
theorem centred_spec {v} (o : Slice U64) (ho : Holding o.val v) (x : Vec zq.Zq) (hx : x.val = []) :
    glaze_lasting_samples.setup.share.deal_loop0 ⟨0#usize, o.len⟩ o x ⦃ r => AreZ r.val (v.map fun y : F => (y.valMinAbs : ZQ)) ⦄ := by
  have := o.property; have lo := ho.size_eq
  unfold glaze_lasting_samples.setup.share.deal_loop0
  refine index_loop _ (fun i (r : Vec zq.Zq) => AreZ r.val ((v.take i).map fun y : F => (y.valMinAbs : ZQ))) _ _ _ _ (by simp) (by rw [hx]; exact .empty) ?_ ?_
  · intro i it it' r hi e k
    have hi : i.val < o.val.length := by simpa using hi
    have : r.val.length = i.val := by have := k.length; simp at this; omega
    simp only [glaze_lasting_samples.setup.share.deal_loop0.body, e, bind_tc_ok, moulin_core.secret.SecretVec.push, moulin_core.secret.SecretVec.room]
    step as ⟨f, hf⟩
    step with fp_centred (hf ▸ word_of ho hi) as ⟨c, hc⟩
    step as ⟨z, hz⟩; step as ⟨u, hu⟩
    refine ⟨_, rfl, ?_⟩
    rw [hu, List.take_succ_eq_append_getElem (lo ▸ hi), List.map_append]
    exact k.push (hz.congr (by rw [hc, getElem!_pos v _ (lo ▸ hi)]))
  · intro it it' r e k
    simp only [glaze_lasting_samples.setup.share.deal_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lo])] at k⟩

end Refine.GlazeSamples.Share.Own

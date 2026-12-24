import Refine.GlazeSamples.Proof.Transfers.Chooser
/-! # The holder of a run -/
noncomputable section
namespace Refine.GlazeSamples.Transfers.Turns
open GlazeLasting hiding check_eq
open GlazeLasting.Setup.Turns
open GlazeLasting.Setup hiding Run Chooser Holder End RunIs ChooserIs HolderIs EndIs turnBytes
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open Common (Bytes)
open Glaze (Words64 strs)
open GlazeJoined (cut)
open Trees (Grown)

theorem nats_at {ty} {l : List (UScalar ty)} {y : List ℕ} (h : nats l = y) {i : ℕ} (hi : i < l.length) : l[i]!.val = y[i]! := by
  rw [← h, getElem!_pos l i hi]; simp [nats, hi]
theorem clone16 (s : Slice U16) : alloc.slice.Slice.to_vec core.clone.CloneU16 s ⦃ v => v.val = s.val ⦄ := by
  step as ⟨v, hv⟩
  rw [hv]; rfl
/-- Three words agree just if their bits do, for bits that end at 160. -/
theorem same_words {a b : Three} {x y : Bits} (ha : Has a.val x) (hb : Has b.val y) (lx : Low x) (ly : Low y) :
    (a.val[0]!.val = b.val[0]!.val ∧ a.val[1]!.val = b.val[1]!.val ∧ a.val[2]!.val = b.val[2]!.val) ↔ x = y := by
  constructor
  · rintro ⟨p, q, r⟩
    funext j
    by_cases c : 160 ≤ j
    · rw [lx j c, ly j c]
    · have h1 := ha (j / 64) (by simp; omega) (j % 64) (Nat.mod_lt _ (by decide))
      have h2 := hb (j / 64) (by simp; omega) (j % 64) (Nat.mod_lt _ (by decide))
      rw [show UScalarTy.U64.numBits * (j / 64) + j % 64 = j from Nat.div_add_mod j 64] at h1 h2
      rw [← h1, ← h2]
      have : j / 64 = 0 ∨ j / 64 = 1 ∨ j / 64 = 2 := by omega
      rcases this with e | e | e <;> rw [e] <;> simp only [p, q, r]
  · rintro rfl
    have one (w : ℕ) (hw : w < 3) : a.val[w]!.val = b.val[w]!.val := eq_of_bits_below (k := 64) a.val[w]!.hBounds b.val[w]!.hBounds fun e he =>
      (ha w (by simpa using hw) e he).trans (hb w (by simpa using hw) e he).symm
    exact ⟨one 0 (by omega), one 1 (by omega), one 2 (by omega)⟩
theorem move (x c y : Bits) : x + c = y ↔ x = y + c := by
  have cc : c + c = 0 := funext fun j => add_self2 _
  exact ⟨fun h => by rw [← h, add_assoc, cc, add_zero], fun h => by rw [h, add_assoc, cc, add_zero]⟩

variable [X : Ext] [L : Sponges.Laws] {O : Grown} [G : Trees.Grows O]
theorem take_spec (w : Words64) {r ρ} (h : RunIs r ρ) (y c s : Slice U8) (seed : Std.Array U8 32#usize) (hy : y.val.length = 17280 + 26 * ρ.size)
    (hc : c.val.length = 216) (hs : s.val.length = 32 * 216) : setup.transfers.Holder.take r y c s seed ⦃ x =>
      Alike (fun a A => HolderIs a A ∧ A.run = ρ) x (ρ.hold O (bytes y.val) ⟨bytes c.val, bytes s.val⟩ (bytes seed.val)) ⦄ := by
  have := size_le ρ; have := usize_big; have sz := h.size; have dv := depth_val; have bv := base_val
  unfold setup.transfers.Holder.take
  step with G.size setup.transfers.DEPTH (by omega) as ⟨m, hm⟩
  step as ⟨t, ht⟩
  have : t.val * m.val = 17280 := by rw [ht, hm, dv]
  step as ⟨k, hk⟩
  step with slice_to y k (by omega) as ⟨front, hf⟩
  step with nodes_spec s (n := 216) hs as ⟨z, hz⟩
  have lz := strs_len hz
  simp only [zd, bind_tc_ok]
  refine spec_bind (G.puncture _ _ setup.transfers.DEPTH front c _ 27 h.trees (by omega) (by omega) (by omega) (by simp [hc, dv]) (by simp [hf, dv]; omega)
    (by simp [lz, dv])) fun ⟨held, failed⟩ ⟨p1, p2, p3, p4, p5, p6⟩ => ?_
  simp only [deref_val, dv, hz, hf, bytes_take, show k.val = 17280 by omega] at p1 p2 p3 p4 p5 p6
  simp only [Std.uncurry_apply_pair, check_eq, bind_tc_ok, Run.hold, decide_eq_true_eq, UScalar.eq_equiv failed, show (0#u64).val = 0 from rfl, p6]
  split <;> rename_i pass
  swap
  · simp only [branch_err, bind_tc_ok, GlazeLasting.Setup.Turns.residual, need_neg pass, error_bind, spec_ok, Alike]
  simp only [branch_ok, bind_tc_ok, need_pos pass, ok_bind, sn, sd]
  have : params.BASE.val * r.size.val = 216 * r.size.val := by rw [bv]
  step as ⟨i2, h2⟩
  step with filled core.clone.CloneU8 0#u8 rfl as ⟨cols, hcols⟩
  step as ⟨n, hn⟩
  set Δ := O.digits 8 (bytes c.val)
  obtain ⟨sum, hsum⟩ : ∃ sum : ℕ → ℕ → Bits, sum = fun τ =>
    ρ.spread τ (O.turned ρ.names 8 τ Δ (O.paths ρ.names 8 ((bytes y.val).take 17280) (bytes c.val) (cut 32 216 (bytes s.val)))) Δ[τ]! := ⟨_, rfl⟩
  obtain ⟨fix, hfix⟩ : ∃ fix : ℕ → Bits, fix = fun τ => if τ = 0 then 0 else bitsOf (((bytes y.val).drop (17280 + (τ - 1) * ρ.size)).take ρ.size) := ⟨_, rfl⟩
  obtain ⟨col, hcol⟩ : ∃ col : ℕ → ℕ → Bits, col = fun τ e => sum τ e + bit Δ[τ]! e • fix τ := ⟨_, rfl⟩
  have col0 (e) : col 0 e = sum 0 e := by simp only [hcol, hfix, if_true, smul_zero, add_zero]
  refine spec_bind (Pₘ := fun x : trees.Punctured × alloc.vec.Vec U8 => x.1 = held ∧ Cols x.2.val 216 ρ.size fun c => col (c / 8) (c % 8)) ?_ ?_
  · unfold setup.transfers.Holder.take_loop0
    refine index_loop _ (fun k (x : alloc.vec.Vec U8) => Cols x.val 216 ρ.size fun c => if c < 8 * k then col (c / 8) (c % 8) else 0) _ _ _ _ (by simp)
      (by rw [hcols, h2, bv, sz]; exact (cols_zero ..).congr fun c _ => by simp) ?_ ?_
    · intro b it it' x hb e inv
      simp only [setup.transfers.Holder.take_loop0.body, e, bind_tc_ok, sd, sm]
      step with vec_at held.digits b (by omega) as ⟨d, hd⟩
      have ed : d.val = Δ[b.val]! := hd ▸ nats_at p1 (by omega)
      step with G.turned _ _ setup.transfers.DEPTH b held h.trees (by omega) (by omega) (by omega) (by omega) (dv ▸ p3) (by rw [p5, p2, dv]) as ⟨lv, l1, l2⟩
      rw [dv] at l1 l2
      refine spec_bind (spread_spec w h b _ d (by omega) (by rw [deref_val, l2]; rfl)) fun nine hn9 => ?_
      rw [deref_val, l1, p1, p4, ed] at hn9
      replace hn9 : Cols nine.val 9 ρ.size (sum b.val) := by rw [hsum]; exact hn9
      refine spec_bind (Pₘ := fun i : Usize => i.val = if b.val = 0 then 0 else 8) (by
        split <;> rename_i q
        · simp [q]
        · rw [if_neg (show ¬ b.val = 0 from fun p => q (UScalar.eq_of_val_eq p))]; exact (spec_ok _).2 dv) fun i hi => ?_
      refine spec_bind (Pₘ := fun v : alloc.vec.Vec U8 => Cols v.val 9 ρ.size fun e => if e < 8 then col b.val e else sum b.val e) ?_ fun v hv => ?_
      · unfold setup.transfers.Holder.take_loop0_loop0
        refine index_loop _ (fun j (v : alloc.vec.Vec U8) => Cols v.val 9 ρ.size fun e => if e < j then col b.val e else sum b.val e) _ _ _ _ (by simp)
          (hn9.congr fun c _ => by simp) ?_ ?_
        · intro j it it' v hj e inv
          have pos : 0 < b.val ∧ j.val < 8 := by split_ifs at hi <;> omega
          have room := inv.room (c := j.val) (by omega); have lv := inv.1
          rw [← sz] at room
          have up : b.val * r.size.val ≤ 26 * r.size.val := Nat.mul_le_mul_right _ (by omega)
          simp only [setup.transfers.Holder.take_loop0_loop0.body, e, bind_tc_ok, sm, lift]
          step as ⟨a1, e1⟩
          have : a1.val * r.size.val + r.size.val = b.val * r.size.val := by rw [← Nat.succ_mul]; congr 1; omega
          step as ⟨a2, e2⟩
          step as ⟨a3, e3⟩
          step as ⟨a4, e4⟩
          step as ⟨a5, e5⟩
          step with slice_range y a3 a5 (by omega) as ⟨cor, hcor⟩
          step as ⟨a6, e6⟩
          step as ⟨a7, e7⟩
          have : a7.val * r.size.val = j.val * r.size.val + r.size.val := by rw [e7, Nat.succ_mul]
          step as ⟨a8, e8⟩
          step with vec_range_mut v a6 a8 (by omega) as ⟨u, back, u1, u2, hback⟩
          step with mask_spec _ j (by omega) as ⟨mk, hmk⟩
          have old := inv.2 j.val (by omega)
          beta_reduce at old
          rw [if_neg (lt_irrefl _), ← sz, ← e6, show r.size.val = a8.val - a6.val by omega, ← u1] at old
          have hc' := has_bits cor.val
          have ec : bitsOf (bytes cor.val) = fix b.val := by
            rw [hfix, hcor, bytes_take, bytes_drop]; simp only [if_neg pos.1.ne']; congr 3
            · omega
            · rw [e3, e2, e1, sz]; omega
          step with add_spec (c := bit Δ[b.val]! j.val) u cor (UScalar.cast .U8 mk) old (ec ▸ hc') (by simp [hcor]; omega) (fun e he => by
            rw [bit_low8 _ he, hmk e (by omega), ← ed]; simp) as ⟨u', v1, v2⟩
          refine ⟨_, rfl, ?_⟩
          rw [hback, e6, sz]
          refine (inv.set (by omega) v2 (by omega)).congr fun c _ => ?_
          by_cases q : c = j.val
          · rw [q, Function.update_self, if_pos (by omega), hcol]
          · rw [Function.update_of_ne q]; exact if_congr (by omega) rfl rfl
        · intro it it' v e inv
          simp only [setup.transfers.Holder.take_loop0_loop0.body, e, bind_tc_ok]
          refine ⟨_, rfl, inv.congr fun c _ => ?_⟩
          rw [hi]
          by_cases p : b.val = 0
          · rw [if_pos p, if_neg (Nat.not_lt_zero _), p, col0, ite_self]
          · rw [if_neg p]
      have l9 := hv.1; have lc := inv.1
      step as ⟨j, hj⟩
      rw [dv] at hj
      have up : j.val * r.size.val + 8 * r.size.val ≤ 216 * r.size.val := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
      step as ⟨j1, e1⟩
      step as ⟨j2, e2⟩
      step as ⟨j3, e3⟩
      have : j3.val * r.size.val = j.val * r.size.val + 8 * r.size.val := by rw [e3, dv, e2, hj]; ring
      step as ⟨j4, e4⟩
      step with vec_range_mut x j1 j4 (by omega) as ⟨p, back, _, lp, hback⟩
      have : setup.transfers.DEPTH.val * r.size.val = 8 * r.size.val := by rw [dv]
      step as ⟨j5, e5⟩
      step with vec_to v j5 (by omega) as ⟨q, hq⟩
      step with copied _ copy_ok p q (by simp [hq]; omega) as ⟨q', hq'⟩
      refine ⟨_, rfl, ?_⟩
      rw [hback, hq', hq, e1, hj, sz, show j5.val = 8 * ρ.size by omega]
      exact inv.tree hv (fun _ q => if_pos q) (by omega)
    · intro it it' x e inv
      simp only [setup.transfers.Holder.take_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, rfl, inv.congr fun c hc => if_pos (by omega)⟩
  rintro ⟨held', x⟩ ⟨same, hx⟩
  dsimp only at same hx
  subst held'
  simp only [Std.uncurry_apply_pair, lift, bind_tc_ok]
  refine spec_bind (clone16 _) fun d hd => ?_
  step as ⟨sv, hsv⟩
  simp only [hcol, hsum, hfix] at hx
  have lΔ : Δ.length = 27 := by rw [← p1, nats_length, p2]
  refine ⟨⟨h, by rw [hd, deref_val, p1], lΔ, fun x hx => ?_, cols_iff.1 hx, by simp [hsv], by simp⟩, rfl⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (p1 ▸ hx : x ∈ nats held.digits.val)
  exact p3 u hu

omit X G in
theorem test_spec {a A} (h : HolderIs a A) (y : Slice U8) (hy : y.val.length = 560) (n : Usize) (hn : n.val ≤ 8 * A.run.size) :
    setup.transfers.Holder.test a y n ⦃ x => Alike (fun s t => bytes s.val = t ∧ t.length = 64 * n.val) x (A.test (bytes y.val) n.val) ⦄ := by
  obtain ⟨hr, d1, d2, d3, hcol, s1, s2⟩ := h
  have := size_le A.run; have := usize_big; have sz := hr.size; have sv := sums_val
  have ld : a.digits.val.length = 27 := by rw [← d2, ← d1, nats_length]
  replace hcol := cols_iff.2 hcol
  unfold setup.transfers.Holder.test
  simp only [sd, sn, bind_tc_ok]
  refine spec_bind (weights_spec hr _ (by rw [deref_val, ← bytes_length, s1, s2])) fun w hw => ?_
  rw [deref_val, s1] at hw
  step with read_spec y (by omega) as ⟨u, hu⟩
  step as ⟨t, ht⟩
  set part := fun k => bitsOf (((bytes y.val).drop (20 * k)).take 20) with hpart
  set good := fun τ => A.run.weighed A.columns A.seed τ = part (τ + 1) + times (bit A.digits[τ]!) (part 0) with hgood
  refine spec_bind (Pₘ := fun o : U64 => o.val = 0 ↔ ∀ τ < 27, good τ) ?_ fun off hoff => ?_
  · unfold setup.transfers.Holder.test_loop0
    refine index_loop _ (fun k (o : U64) => o.val = 0 ↔ ∀ τ < k, good τ) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro b it it' o hb e inv
      simp only [setup.transfers.Holder.test_loop0.body, e, bind_tc_ok, zd, sd, lift]
      step with vec_at a.digits b (by omega) as ⟨d, hd⟩
      refine spec_bind (weigh_bytes_spec (col := A.columns) (chi := A.run.chi A.seed) a.run _ b _ d u sz (by omega) (by rw [deref_val]; exact hcol) (by omega) (by rw [deref_val]; exact hw) hu) fun own ho => ?_
      step as ⟨i1, e1⟩
      have : setup.transfers.SUMS.val * i1.val = 20 * i1.val := by rw [sv]
      step as ⟨i2, e2⟩
      step with slice_from y i2 (by omega) as ⟨s, hs⟩
      step with read_spec s (by simp [hs]; omega) as ⟨sent, hsent⟩
      rw [hs, bytes_drop, show i2.val = 20 * (b.val + 1) by omega] at hsent
      have low (k) : Low (part k) := low_bits (by simp)
      have := same_words ho hsent (Low.add (Low.sum fun ν hν => (low_chi _ _ _ (mem_range.1 hν)).times _) (Low.times _ (low 0))) (low _)
      rw [move, hd, nats_at d1 (by omega)] at this
      step as ⟨x0, f0⟩
      step as ⟨y0, g0⟩
      step as ⟨x1, f1⟩
      step as ⟨y1, g1⟩
      step as ⟨x2, f2⟩
      step as ⟨y2, g2⟩
      refine ⟨_, rfl, ?_⟩
      simp only [UScalar.val_or, UScalar.val_xor, Nat.or_eq_zero_iff, Nat.xor_eq_zero_iff, inv, Nat.forall_lt_succ_right]
      refine and_congr_right fun _ => Iff.trans ?_ this
      simp [f0, g0, f1, g1, f2, g2, and_assoc]
    · intro it it' o e inv
      simp only [setup.transfers.Holder.test_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, ht ▸ inv⟩
  step as ⟨off', e'⟩
  subst off'
  simp only [check_eq, bind_tc_ok, Holder.test, decide_eq_true_eq, UScalar.eq_equiv off, show (0#u64).val = 0 from rfl, hoff]
  split <;> rename_i pass <;> simp only [hgood, hpart] at pass
  swap
  · simp only [branch_err, bind_tc_ok, GlazeLasting.Setup.Turns.residual, need_neg pass, error_bind, spec_ok, Alike]
  simp only [branch_ok, bind_tc_ok, need_pos pass, ok_bind]
  step as ⟨m, hm⟩
  step with filled core.clone.CloneU8 0#u8 rfl as ⟨q, hq⟩
  set B := fun ν => A.run.out ν (A.columns · ν) ++ A.run.out ν fun c => A.columns c ν + bit A.digits[c / 8]! (c % 8) with hB
  refine spec_bind (Pₘ := fun x : alloc.vec.Vec U8 => bytes x.val = (List.range n.val).flatMap B) ?_
    fun x hx => (spec_ok _).2 ⟨hx, flat_length B 64 (by simp [hB, Run.out]) _⟩
  unfold setup.transfers.Holder.test_loop1
  refine index_loop _ (fun k (x : alloc.vec.Vec U8) => Wrote byte x.val (64 * n.val) (64 * k) ((List.range k).flatMap B)) _ _ _ _ (by simp)
    (.start (by simp [hq, hm])) ?_ ?_
  · intro j it it' x hj e inv
    have l := inv.1
    simp only [setup.transfers.Holder.test_loop1.body, e, bind_tc_ok, sd, sm, lift]
    step as ⟨j1, e1⟩
    step as ⟨j2, e2⟩
    step as ⟨j3, e3⟩
    step with vec_range_mut x j1 j3 (by omega) as ⟨s, back, _, ls, hb⟩
    refine spec_bind (string_spec (col := A.columns) hr _ (by rw [deref_val]; exact hcol) j (by omega) _ (by simp) 0 (by simp) s (by omega)) fun z ⟨z1, z2⟩ => ?_
    have one := inv.put z1 (by omega)
    rw [← e1, ← hb] at one
    have l' := one.1
    step as ⟨j4, e4⟩
    step as ⟨j5, e5⟩
    step as ⟨j6, e6⟩
    step as ⟨j7, e7⟩
    step with vec_range_mut (back z) j5 j7 (by omega) as ⟨s', back', _, ls', hb'⟩
    refine spec_bind (string_spec (col := A.columns) hr _ (by rw [deref_val]; exact hcol) j (by omega) _ (by rw [deref_val, ld]) (fun c => bit A.digits[c / 8]! (c % 8)) (fun i hi => by
      rw [deref_val, ld, if_pos (by omega), nats_at d1 (by omega)]) s' (by omega)) fun z' ⟨z3, z4⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have two := one.put z3 (by omega)
    rw [hb', show j5.val = j1.val + 32 by omega, flat_succ, show 64 * (j.val + 1) = j1.val + 32 + 32 by omega, hB, ← List.append_assoc]
    simpa only [show z.val.map byte = _ from z2, show z'.val.map byte = _ from z4, Pi.zero_apply, add_zero] using two
  · intro it it' x e inv
    simp only [setup.transfers.Holder.test_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, inv.all⟩
end Refine.GlazeSamples.Transfers.Turns

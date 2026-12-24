import Refine.SeedEngineFirm.Proof.Fit.Level
/-! # The values that narrow a set of points modulo 2^n -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Fit
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {t : keys.Terms} {ring : program.Ring} {count n : Usize} {v : ℕ → ℕ → Lam n.val}

/-- A chart modulo 2^n, with the places of its coordinates in words. -/
structure Gridded (C : Chart t ring count (Lam n.val)) (G : Grid n.val count.val (Lam n.val)) (whole : Bool) (e : small.Small) (h1 : 1 ≤ n.val) : Prop where
  kind : ring = .Z n ∨ ring = .L n
  bits : n.val < 64
  size : 0 < count.val ∧ G.D * count.val < 2 ^ 60
  len : C.len = count.val
  has : ∀ d u, C.Has d u → G.Has d u
  points : ∀ l, redL h1 (C.x l) = pointE (degreeOf t) l
  form : program.Ring.whole ring = ok whole
  lane : ∀ p, G.lane p = if whole then p / 256 else p % count.val
  read : ∀ (g : Slice U64) (b : U32) (l : Usize), b.val < 64 → g.val.length = G.D * count.val → l.val < count.val →
    (if whole then firm.fit.bit_of_whole g b l else firm.fit.bit_of_point e g b count l) ⦃ r =>
      elK r = ∑ c ∈ range G.D, (((g.val[G.pos l.val c]!).val.testBit b.val).toNat : K) * redL h1 G.z ^ c ⦄
variable {C : Chart t ring count (Lam n.val)} {G : Grid n.val count.val (Lam n.val)} {whole e h1} (S : Gridded C G whole e h1) (W : Words64) (h : Valid t)
include S W h

theorem gaps_spec (H T : U32) (d : Slice store.Data) (hH : H.val < 2 ^ t.n.val) (hT : members T.val ⊆ members H.val)
    (hd : List.Forall₂ (fun z l => C.Has z (v l)) d.val (listed H.val)) : firm.fit.gaps t ring H d T ⦃ out any => ∃ P, Panel t.f.val P (members T.val) ∧
      List.Forall₂ (fun (g : alloc.vec.Vec U64) l => Under n.val g.val ∧ G.Holds g.val fun i => v l i - lagr C.x P (C.x l) (v · i)) out.val (listed T.val) ∧
      ∀ j, any.val.testBit j = true ↔ ∃ g ∈ out.val, Set' g.val j ⦄ := by
  unfold firm.fit.gaps firm.fit.gaps_loop
  have := umax W
  have := S.size
  step as ⟨all, ha⟩
  refine panel_spec h T fun P _ hP => ?_
  have mask : firm.fit.mask ring 0#u64 ⦃ r => r.val = 2 ^ n.val - 1 ⦄ := by rcases S.kind with rfl | rfl <;> exact mask_spec _ S.bits
  have wide (a) : firm.fit.through_wide t ring H d P a = firm.fit.through t ring count H d P a := by
    rcases S.kind with rfl | rfl <;> simp only [firm.fit.through, bind_tc_ok, if_true]
  step with mask as ⟨bits, hb⟩
  refine part_loop _ (fun l (s : alloc.vec.Vec (alloc.vec.Vec U64) × U64) => List.Forall₂ (fun (g : alloc.vec.Vec U64) l => Under n.val g.val ∧
    G.Holds g.val fun i => v l i - lagr C.x (members P.val) (C.x l) (v · i)) s.1.val l ∧ ∀ j, s.2.val.testBit j = true ↔ ∃ g ∈ s.1.val, Set' g.val j)
    _ ha hT _ (by simp) _ ⟨.nil, by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, any⟩ L hi e' hi' m hl e ⟨k1, k2⟩
    dsimp only at k1 k2
    have q := S.has _ _ (along_at hd hi')
    simp only [firm.fit.gaps_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, vec_at all i hi,
      slice_at d i (hd.length_eq ▸ hi'), wide, alloc.vec.Vec.deref_mut, lift.eq_1 (_ : Slice _ × _)]
    rw [← e'] at q
    generalize all.val[i.val]! = l at m q ⊢
    refine part_turn T _ (mem_members.1 m).1 fun _ => ?_
    step with C.through (.Holder l) H P d v ⟨h, members_lt hH m, hH, hP.1.trans hT, P.hBounds⟩ (by omega) hd as ⟨r, hr, _⟩
    have hr := (S.has _ _ hr).2.2
    simp only [pointAt, C.holder] at hr
    step with row_spec r (by rw [hr.1]; omega) as ⟨there, ht⟩
    step with row_spec d.val[i.val]! (by rw [q.2.2.1]; omega) as ⟨gap, hg⟩
    step with less_spec (n := n.val) gap.slice there.deref bits any hb S.bits.le (by rw [deref_val, ht, hr.1]; exact (hg ▸ q.2.2.1).symm) as ⟨a, s, s1, s2⟩
    step with alloc.vec.Vec.push_spec x _ (by rw [k1.length_eq]; omega) as ⟨w, hw⟩
    replace s1 : Cells (fun (x : U64) (y : Lam n.val) => x.val < 2 ^ n.val ∧ (x.val : Lam n.val) = y) s.val (G.D * count.val) fun p => (((rowOf d.val[i.val]!)[p]!).val - ((rowOf r)[p]!).val : Lam n.val) := by
      rw [← q.2.2.1, ← hg, ← ht, ← deref_val there]; exact s1
    refine ⟨_, rfl, hw ▸ List.rel_append k1 (.cons ⟨all_of fun p hp => (s1.2 p (s1.1 ▸ hp)).1, s1.1, fun p hp => ?_⟩ .nil), fun j => ?_⟩
    · refine Eq.trans ?_ (congrArg₂ (· - ·) (q.2.2.2 p hp) (hr.2 p hp))
      rw [along, along, along, ← sum_sub_distrib]
      exact sum_congr rfl fun c hc => by rw [← sub_mul]; exact congrArg (· * _) (s1.2 _ (G.lt p hp c (mem_range.1 hc))).2
    · simp only [s2, k2, hw, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, vec_mk_val]
  · rintro it it' ⟨x, any⟩ e k
    simp only [firm.fit.gaps_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, _, hP, k⟩

omit S W h in
theorem odd_part (G : Grid n.val count.val (Lam n.val)) (h1 : 1 ≤ n.val) (f : ℕ → ℕ) (e : redL h1 (along G.z G.D f) = 0) : ∀ c < G.D, 2 ∣ f c := fun c hc => by
  obtain ⟨w, hw⟩ := ker_L h1 e
  have p : 2 ^ n.val = 2 ^ (n.val - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel h1]
  have := G.inj (fun c => 2 ^ (n.val - 1) * f c) (fun _ => 0) (by
    calc _ = 2 ^ (n.val - 1) * along G.z G.D f := by simp [along, mul_sum, mul_assoc]
      _ = _ := by rw [hw, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel h1, two_pow_L le_rfl]; simp [along]) c hc
  rw [Nat.zero_mod, p] at this
  exact Nat.dvd_of_mul_dvd_mul_left (by positivity) (Nat.dvd_of_mod_eq_zero this)
omit S W h in
theorem cast_half (a b : ℕ) : ((a / 2 ^ b : ℕ) : K) = (a.testBit b).toNat := by
  rw [Nat.toNat_testBit, ← cast_mod_pow (n := 1) (by simpa using CharP.cast_eq_zero K 2), pow_one]
theorem valued_wide (he : IsSmall e (degreeOf t)) (small : keys.Terms.small t = ok e) : @Valued t ring count K _ _ asField _ C (laneK W h he) := by
  rintro H T d v p hH hT big hd ⟨i, hi, bad, -⟩
  have := @usize_big
  have ap := C.apart.mono (hT.trans (members_range hH))
  have l32 := listed_le T.val
  have main : firm.fit.level t ring count H d T ⦃ y => ∃ u, List.Forall₂ (fun a l => elK a = u l) y.val (listed T.val) ∧
      ¬ Curve (pointE (degreeOf t)) t.f.val (members T.val) u ∧ ∀ U ⊆ members T.val, C.Fits v U → Curve (pointE (degreeOf t)) t.f.val U u ⦄ := by
    simp only [firm.fit.level, small, S.form, bind_tc_ok]
    step with gaps_spec S W h H T d hH hT hd as ⟨gaps, any, P, hP, g1, g2⟩
    have ln := g1.length_eq
    have nz : any.val ≠ 0 := fun z => bad ((curve_iff ap hP).2 fun j hj => by
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem (mem_listed'.2 hj)
      have q := (along_at g1 ha).2
      rw [getElem!_pos (listed T.val) a ha] at q
      refine (sub_eq_zero.1 ((q.2 i (S.len ▸ hi)).symm.trans (sum_eq_zero fun c hc => ?_))).symm
      simp only []
      rw [Nat.zero_of_testBit_eq_false (n := ((gaps.val[a]!).val[G.pos i c]!).val) fun b => Bool.eq_false_iff.2 fun s => by
        simpa [z] using (g2 b).2 ⟨_, at_mem (ln ▸ ha), _, q.1 ▸ G.lt i (S.len ▸ hi) c (mem_range.1 hc), s⟩]
      simp)
    have low := lowest nz any.hBounds
    step as ⟨b0, h0⟩
    rw [← h0] at low
    step as ⟨b, hb⟩
    rw [show b0.val = b.val by omega] at low
    step with last_lane_spec gaps.deref b whole count low.1 S.size.1 as ⟨lane, hlane⟩
    rw [deref_val] at hlane
    obtain ⟨g, m, set⟩ := (g2 _).1 low.2.1
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem m
    obtain ⟨j, hj, p, hp, set, ep⟩ := hlane.resolve_left fun k => k.2 a ha (by rwa [getElem!_pos gaps.val a ha])
    have q := along_at g1 (ln ▸ hj)
    obtain ⟨lt, c, hc, ec⟩ := G.onto p (q.2.1 ▸ hp)
    rw [S.lane, ← ep] at lt ec
    have bn : b.val < n.val := (Nat.pow_lt_pow_iff_right (by decide)).1 ((Nat.ge_two_pow_of_testBit set).trans_lt (q.1 _ (at_mem hp)))
    let f (i c : ℕ) := ((gaps.val[i]!).val[G.pos lane.val c]!).val / 2 ^ b.val
    have out : firm.fit.level_loop ⟨0#usize, gaps.len⟩ count e gaps b whole (alloc.vec.Vec.new k.K) lane ⦃ y =>
        Cells (elK · = ·) y.val gaps.val.length fun i => redL h1 (along G.z G.D (f i)) ⦄ := by
      unfold firm.fit.level_loop
      refine index_loop _ (fun i (s : Bool × alloc.vec.Vec k.K) => s.1 = whole ∧ Cells (elK · = ·) s.2.val i fun i => redL h1 (along G.z G.D (f i)))
        _ _ _ _ (by simp) ⟨rfl, rfl, nofun⟩ ?_ ?_
      · rintro i it it' ⟨w, y⟩ hi nx ⟨rfl, k⟩
        have hi : i.val < gaps.val.length := by simpa using hi
        have rd := S.read (gaps.val[i.val]!).deref b lane low.1 (by rw [deref_val]; exact (along_at g1 (ln ▸ hi)).2.1) lt
        simp only [firm.fit.level_loop.body, nx, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, vec_at gaps i hi]
        dsimp only at k rd
        split <;> rename_i w1 <;> simp only [w1, if_true, Bool.false_eq_true, if_false] at rd <;> step with rd as ⟨z, hz⟩ <;>
          step with alloc.vec.Vec.push_spec y z (by rw [k.1]; omega) as ⟨x, hx⟩ <;>
          exact ⟨_, rfl, by simp [w1], hx ▸ k.push (by rw [along_map]; simp only [hz, along, f, cast_half, deref_val])⟩
      · rintro it it' ⟨w, y⟩ nx ⟨-, k⟩
        simp only [firm.fit.level_loop.body, nx, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by simpa only [vec_len_val] using k⟩
    refine spec_mono out fun y hy => ?_
    have at' {i : ℕ} (hi : i < (listed T.val).length) : (listed T.val).idxOf (listed T.val)[i]! = i := by
      rw [getElem!_pos _ i hi, (listed_nodup _).idxOf_getElem]
    have key := level_fits (y := (v · lane.val)) (redL h1) S.points ap hP.1 (hP.2.2.elim id fun e => by have := hP.2.1; rw [e] at this ⊢; omega)
      (c := 2 ^ b.val) (fun z e => not_not.1 fun ne => by
        have := le_of_two_pow_L h1 (((unit_L h1 z).2 ne).mul_left_eq_zero.1 e)
        omega) (q := fun l => along G.z G.D (f ((listed T.val).idxOf l))) fun l hl => by
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem (mem_listed'.2 hl)
      have q := (along_at g1 ha).2
      rw [← getElem!_pos (listed T.val) a ha, at' ha]
      refine (q.2 _ lt).symm.trans ?_
      rw [along, along, mul_sum]
      refine sum_congr rfl fun c hc => ?_
      have : 2 ^ b.val ∣ ((gaps.val[a]!).val[G.pos lane.val c]!).val := Nat.dvd_of_mod_eq_zero (Nat.zero_of_testBit_eq_false fun i => by
        rw [Nat.testBit_mod_two_pow, Bool.and_eq_false_imp, decide_eq_true_eq]
        refine fun hi => Bool.eq_false_iff.2 fun s => ?_
        simpa [low.2.2 i hi] using (g2 i).2 ⟨_, at_mem (ln ▸ ha), _, q.1 ▸ G.lt _ lt c (mem_range.1 hc), s⟩)
      rw [← mul_assoc, ← Nat.mul_div_cancel' this]; simp [f]
    refine ⟨_, List.forall₂_iff_get.2 ⟨hy.1.trans ln, fun i a a' => ?_⟩, key.1 ⟨_, listed_at (ln ▸ hj), fun z => ?_⟩, fun U hU k => key.2 U hU (k _ (S.len ▸ lt))⟩
    · rw [List.get_eq_getElem, List.get_eq_getElem, ← getElem!_pos y.val i a, ← getElem!_pos (listed T.val) i a', at' a']
      exact hy.2 i (by omega)
    · rw [at' (ln ▸ hj)] at z
      have := odd_part G h1 _ z c hc
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ec] at set
      simp only [f] at this
      omega
  have e : firm.fit.values t (ring, count) H d T p = (do
      let y ← firm.fit.level t ring count H d T
      if y.val.isEmpty then firm.fit.coordinates t (ring, count) H d T p else ok y) := by
    rcases S.kind with rfl | rfl <;> simp [firm.fit.values, alloc.vec.Vec.is_empty]
  rw [e]
  step with main as ⟨u, y, y1, y2, y3⟩
  rw [if_neg (by have := y1.length_eq; rw [listed_length] at this; rw [List.isEmpty_iff_length_eq_zero]; omega)]
  exact (spec_ok _).2 ⟨u, y1, y2, y3⟩

omit S in
theorem gridded_Z (he : IsSmall e (degreeOf t)) (hc : count.val < cap) (h1 : 1 ≤ n.val) (hn : n.val ≤ 41) (h0 : 0 < count.val) :
    Gridded (chartZ W h count hc n h1 hn h0) (gridZ h count n h1 h0) false e h1 :=
  ⟨.inl rfl, by omega, ⟨h0, by have := cap_eq; have := he.1.bounds; show degreeOf t * _ < _; nlinarith⟩, rfl, fun _ _ k => k.2,
    fun l => by show redL h1 (digits _ _) = _; rw [digits_map, (zetaL_spec he.1 h1).2]; rfl, rfl, fun _ => rfl,
    fun g b l hb hg hl => by rw [show redL h1 (gridZ h count n h1 h0).z = _ from (zetaL_spec he.1 h1).2]; exact bit_of_point_spec he g b count l hb hg hl⟩
omit S in
theorem gridded_L (he : IsSmall e (degreeOf t)) (hc : count.val < cap) (h1 : 1 ≤ n.val) (hn : n.val ≤ 41) (h0 : 0 < count.val) :
    Gridded (chartL W h count hc n h1 hn) (gridL count n h1) true e h1 :=
  ⟨.inr rfl, by omega, ⟨h0, by have := cap_eq; show 256 * _ < _; omega⟩, rfl, fun _ _ k => k.2,
    fun l => by show redL h1 (digits _ _) = _; rw [digits_map, (zetaL_spec he.1 h1).2]; rfl, rfl, fun _ => rfl,
    fun g b l hb hg hl => by
      rw [show redL h1 (gridL count n h1).z = _ from redL_gen h1]
      exact bit_of_whole_spec g b l hb (by have : g.val.length = 256 * count.val := hg; omega)⟩

end Refine.SeedEngineFirm.Proof.Fit

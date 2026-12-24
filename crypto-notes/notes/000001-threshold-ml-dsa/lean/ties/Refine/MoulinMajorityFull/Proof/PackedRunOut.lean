import Refine.MoulinMajorityFull.Proof.PackedRunAttemptWord
import Refine.MoulinMajorityFull.Proof.PackedRunStages
import Refine.MoulinMajorityFull.Proof.ProgramPackedCalls
open Moulin MoulinMajority
open moulin_majority_full.dist moulin_majority_full.ntt
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Function
open Classical Aeneas.Std.WP Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Moulin.Engine (nth)
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type} {C : Setting G Self S}

omit X in
theorem forward_each_spec (x : Slice U64) (n : ℕ) (f : ℕ → Fp) (h : Fps x.val n f) (small : n ≤ 2816) :
    packed.prepare.forward_each x ⦃ r => Fps r.val n (Mapping.slots.apply n f) ⦄ := by
  have nv : N.val = 256 := by unfold N; rfl
  have sz : Mapping.slots.size = 256 := rfl
  have big := usize_room
  unfold packed.prepare.forward_each packed.prepare.forward_each_loop
  refine loop.spec_decr_nat (fun z => n - z.2.val) (fun z : Slice U64 × Usize => ∃ k, z.2.val = 256 * k ∧ 256 * k ≤ n ∧
    Fps z.1.val n (Circ.upTo .slots f k)) _ _ _ ?_ ⟨0, rfl, by omega, upTo_zero _ h⟩
  rintro ⟨s, a⟩ ⟨k, ha, hk, hs⟩
  dsimp only at ha hs
  have len := hs.1
  unfold packed.prepare.forward_each_loop.body
  step as ⟨i, hi⟩
  rw [nv] at hi
  split
  · next c =>
    have c : i.val ≤ s.val.length := by simpa using c
    have hb : k < n / Mapping.slots.size := by rw [sz]; omega
    step as ⟨j, hj⟩
    rw [nv] at hj
    step as ⟨u, back, hu, _, hback⟩
    have fu : Fps u.val 256 fun i => f (256 * k + i) := by rw [hu, ha, hj, ha]; exact upTo_block .slots hs hb
    step with forward_spec _ _ fu as ⟨r, hr⟩
    step as ⟨a1, ha1⟩
    refine ⟨⟨k + 1, by rw [ha1, nv]; omega, by omega, ?_⟩, by rw [ha1, nv]; omega⟩
    rw [hback, Slice.setSlice!_val, ha]
    refine upTo_step .slots hs hb (hr.congr fun k hk => ?_)
    simp only [Mapping.whole, Mapping.size, slot, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, mul_zero, zero_add]
  · next c =>
    have c : ¬ i.val ≤ s.val.length := by simpa using c
    exact (spec_ok _).2 (upTo_all _ (by rwa [show n / Mapping.slots.size = k by rw [sz]; omega]))
omit X in
theorem points_tab {c : program.Program} {m : Prog} (h : Is c m) (hw : ∀ w, m.wait w = false) {w : program.Wires} {v : Wv} {n : ℕ} {f : ℕ → Fp}
    (a : IsW c w v) {f₀} (b : m.Has v n f₀) (e₀ : m.follows = false → ∀ ys, ∀ j < n, f₀ ys j = f j) :
    c.points_at w ⦃ r => Tab IsP (show alloc.vec.Vec field.Fp from r).val (if m.follows then 0 else n) f ⦄ := by
  refine spec_mono (points_at_spec h a b.made) fun r ⟨e, g⟩ => tab_words.2 ⟨?_, g⟩
  rw [e 0, Prog.pointsAt]
  split
  · rfl
  · next fo =>
    rw [Wv.all, b.len, List.map_map]
    exact List.map_congr_left fun i hi => by
      simp only [Function.comp, hw, Bool.false_eq_true, if_false, (b.val i (List.mem_range.1 hi)).2,
        e₀ (by simpa using fo) _ i (List.mem_range.1 hi)]

def EntryAt (C : Setting G Self S) (s : S) (γ : ℕ → Broadcast G) (τ : Usize) (e : Option (Usize × alloc.vec.Vec field.Fp × signing.Attempt)) : Prop :=
  ∃ shown tr, e = some (τ, shown, tr) ∧ (Packed.coinOf C.t γ τ.val).isSome ∧
    Tab IsP shown.val 2816 (fun g => if C.party then 0 else shownOf C.t (C.R.read s) τ.val g) ∧
    Tab IsQ tr.image.val 1536 (fun j => if C.party then ((γ 7).word (1536 * τ.val + j)).2
      else nth (imageOf C.A (after (2816 * candidateOf C.t (γ 3) τ.val) (C.R.dy s))) j) ∧
    Tab IsQ tr.z.val (if C.party then 0 else 1280) (after (2816 * candidateOf C.t (γ 3) τ.val) (C.R.dy s)) ∧
    (C.keeps = true → Online.PointsIs tr τ.val ((Packed.ended C.t γ).out C.i (C.p.own s)))

omit X in
theorem first_part_spec (z : Slice field.Fq) : packed.prepare.first_part z ⦃ v => v.val = z.val.take 1280 ⦄ := by
  obtain ⟨ll, L1, el⟩ := spec_imp_exists (show fips.LEN_L ⦃ r => r.val = 1280 ⦄ by unfold fips.LEN_L fips.L fips.N; step*)
  simp only [packed.prepare.first_part, L1, bind_tc_ok]
  split
  · rw [bind_tc_ok]
    step as ⟨s7, e7⟩
    refine spec_mono (to_vec_val _ s7 fun _ => rfl) fun z1 ez => ?_
    rw [ez, e7, List.take_of_length_le (by scalar_tac)]; simp
  · rw [bind_tc_ok]
    step as ⟨s7, e7⟩
    refine spec_mono (to_vec_val _ s7 fun _ => rfl) fun z1 ez => ?_
    rw [ez, e7, el]; rfl

theorem outputs_spec (hC : C.Ok) {x : Self} {s : S} {γ : ℕ → Broadcast G} {fl : packed.prepare.Flow} {cs drawn}
    {made : Slice packed.prepare.Made} {u : Slice program.Masked} {good : alloc.vec.Vec (Usize × program.Wires)}
    (h : After11 C made.val u.val good (x, fl, cs) γ s) (hd : Drawn C γ drawn) {images : Slice field.Fq}
    (hi : Tab IsQ images.val (1536 * C.t.attempts) fun j => ((γ 7).word j).2) :
    packed.prepare.outputs_of fips.PublicKey.Insts.Moulin_majority_fullPackedPrepareImages fl C.key drawn made u images (alloc.vec.Vec.deref good)
      ⦃ outs => OutputsAt C s γ outs ⦄ := by
  obtain ⟨mw, ms, st, -, hm, hu, hg⟩ := h
  dsimp only at st hm hu hg
  have F := hC.task.facts
  have := F.K32; have := F.Kdvd; have := F.cands_le
  have big := usize_room
  have hco : COORDINATES.val = 2816 := by unfold COORDINATES; rfl
  obtain ⟨lk, K1, ek⟩ := spec_imp_exists (show fips.LEN_K ⦃ r => r.val = 1536 ⦄ by unfold fips.LEN_K fips.K fips.N; step*)
  obtain ⟨ll, L1, el⟩ := spec_imp_exists (show fips.LEN_L ⦃ r => r.val = 1280 ⦄ by unfold fips.LEN_L fips.L fips.N; step*)
  have I := st.pk.summed.1
  have W := st.rests.ready.2
  have fo : ms.follows = !C.keeps := st.pk.summed.2.2
  have val (kp : C.keeps = true) (z : Affine) : Packed.eval C.t C.i (C.p.own s) z = MoulinMajority.read (C.V s) z := by
    have : C.party = true := by simp only [Setting.keeps, Bool.and_eq_true] at kp; exact kp.1
    simp only [Setting.V, valsOf, this, if_true]; rfl
  have dg : (alloc.vec.Vec.deref good).val = good.val := Audit.deref_val _
  have dy := st.dy
  simp only [show ¬ (12 = 3) by omega, or_false] at dy
  have lg : good.val.length ≤ 32 := by
    have nd : (good.val.map (·.1.val)).Nodup := hg.rising.imp fun h => h.ne
    have := (List.subperm_of_subset nd (l₂ := List.range 32) fun τ hτ => List.mem_range.2 (by
      have := (hg.cover τ).1 hτ
      unfold Packed.coinOf at this
      split at this
      · omega
      · cases this)).length_le
    simpa using this
  unfold packed.prepare.outputs_of packed.prepare.outputs_of_loop
  refine spec_bind (span_loop _ (fun k (z : alloc.vec.Vec (Option (Usize × alloc.vec.Vec field.Fp × signing.Attempt))) =>
      Tab (fun e τ => EntryAt C s γ τ e) z.val k fun j => (good.val.getD j default).1)
    (fun z => z.1 = fl ∧ Tab (fun e τ => EntryAt C s γ τ e) z.2.val good.val.length fun j => (good.val.getD j default).1) _ _ _ (by simp)
    (.nil _) ?_ ?_) ?_
  · rintro i it it' kept _ hi' e J
    have hi' : i.val < good.val.length := by simpa [dg] using hi'
    have lk' : kept.val.length = i.val := J.1
    simp only [packed.prepare.outputs_of_loop.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun z => z = good.val[i.val]) (by step as ⟨z, hz⟩; simpa [dg] using hz) ?_
    rintro ⟨τ, coin⟩ eg
    refine spec_bind (Pₘ := fun z => z = good.val[i.val]) (by step as ⟨z, hz⟩; simpa [dg] using hz) ?_
    rintro ⟨τ', coin'⟩ eg'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eg.trans eg'.symm)
    have mem : (τ, coin) ∈ good.val := eg ▸ List.getElem_mem hi'
    have some' := (hg.cover τ.val).1 (List.mem_map_of_mem (f := (·.1.val)) mem)
    have lt : τ.val < C.t.attempts := by
      by_contra c; rw [Packed.coinOf, if_neg c] at some'; cases some'
    have lc := Packed.live_lt (t := C.t) (γ 3) τ.val (by unfold Task.candidates; omega)
    refine spec_bind (Audit.tab_vec drawn.live τ (live_tab hd) lt) fun c hc => ?_
    step with dist_attempts_spec as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    rw [h1] at h2
    have hb : i2.val < made.val.length := by rw [hm.1]; omega
    step as ⟨bk, hbk⟩
    step with dist_attempts_spec as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨a, ha⟩
    step as ⟨i5, h5⟩
    rw [h3] at h4; rw [hco, h4] at ha; rw [hco] at h5
    obtain ⟨M1, M2, M3⟩ := hbk ▸ hm.2 _ hb
    have top : (if (wv bk.nx).listed ≠ 0 then (wv bk.nx).base + a.val else (wv bk.nx).base + (wv bk.nx).step * a.val) < 2 ^ 32 := by
      split
      · next hl => have := M2.listed hl; have := st.rests.room.2.1.2; omega
      · next hl =>
        have := lt_missing I (M2.val a.val (by omega)).1
        simp only [Wv.get, not_not.1 hl, if_true] at this; omega
    refine spec_bind (Wires.slice_spec M1 ⟨a, i5⟩ (by simp; omega) (by rw [M2.len]; simp; omega) top) fun w hw => ?_
    have hx := M2.slice (a := a.val) (b := i5.val) (by omega) (by omega)
    rw [show i5.val - a.val = 2816 by omega] at hx
    refine spec_bind (points_tab I W hw (f := fun g => MoulinMajority.read (C.V s) (Packed.nonceCoeffs C.t (γ 3) τ.val g))
      hx fun _ _ g hg => by rw [after]; congr 2 <;> omega) fun g1 t1 => ?_
    simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, secret.Secret.Insts.CoreOpsDerefDeref.deref, secret.Secret.new, Std.lift,
      alloc.vec.Vec.deref_mut, bind_tc_ok, Std.uncurry]
    refine spec_bind (forward_each_spec _ _ _ (Batch.fps_of_tab t1) (by split <;> omega)) fun s1 f1 => ?_
    have t2 := Batch.tab_of_fps f1
    have hτ : τ.val < u.val.length := hu.1 ▸ lt
    step as ⟨mk, hmk⟩
    have U := hmk ▸ hu.2.1 _ hτ
    refine spec_bind (points_tab I W (U.isW _) U.has fun _ _ _ _ => rfl) fun s2 t3 => ?_
    have sv : ({ slice := s1 } : alloc.vec.Vec field.Fp).val = s1.val := rfl
    refine spec_bind (Check.secret_extend _ _ (by
      have a1 : s1.val.length ≤ 2816 := by rw [t2.1]; split <;> omega
      have a2 : (show alloc.vec.Vec field.Fp from s2).val.length ≤ 256 := by rw [t3.1]; split <;> omega
      rw [Audit.deref_val]; exact (Nat.add_le_add a1 a2).trans (by omega))) fun g3 e3 => ?_
    have e3 : (show alloc.vec.Vec field.Fp from g3).val = s1.val ++ (show alloc.vec.Vec field.Fp from s2).val := by
      rw [e3, Audit.deref_val]; rfl
    have rest (image z1 : alloc.vec.Vec field.Fq)
        (him : Tab IsQ image.val 1536 (fun j => if C.party then ((γ 7).word (1536 * τ.val + j)).2
          else nth (imageOf C.A (after (2816 * candidateOf C.t (γ 3) τ.val) (C.R.dy s))) j))
        (hz : Tab IsQ z1.val (if C.party then 0 else 1280) (after (2816 * candidateOf C.t (γ 3) τ.val) (C.R.dy s))) :
        (do let coin1 ← program.Program.points_at fl.packed.summed coin
            let s9 ← packed.prepare.candidate field.Fq.Insts.CoreMarkerCopy (alloc.vec.Vec.deref fl.mq) c
            let v4 ← alloc.slice.Slice.to_vec field.Fq.Insts.CoreCloneClone s9
            let i12 ← a + COORDINATES
            let s10 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice field.Fp) bk.revealed { start := a, «end» := i12 }
            let shown ← alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s10
            let kept1 ← alloc.vec.Vec.push kept (some (τ, shown, ({ image, z := z1, gate := g3, coin := coin1, mq := v4 } : signing.Attempt)))
            ok (ControlFlow.cont (it', kept1)) : Result (ControlFlow _
              (packed.prepare.Flow × alloc.vec.Vec (Option (Usize × alloc.vec.Vec field.Fp × signing.Attempt))))) ⦃ r => ∃ s', r = ControlFlow.cont (it', s') ∧
              Tab (fun e τ => EntryAt C s γ τ e) s'.val (i.val + 1) fun j => (good.val.getD j default).1 ⦄ := by
      obtain ⟨f0, cf, ce⟩ := (hg.coin _ mem).2
      refine spec_bind (points_tab I W (hg.coin _ mem).1 cf ce) fun c1 tc => ?_
      refine spec_bind (candidate_spec _ _ c st.mq.deref (by omega)) fun s9 t9 => spec_bind (to_vec_val _ _ fun _ => rfl) fun v4 e4 => ?_
      step as ⟨i12, h12⟩
      rw [hco] at h12
      have l3 := M3.1
      step as ⟨s10, h10⟩
      refine spec_bind (to_vec_val _ _ fun _ => rfl) fun sh esh => ?_
      step as ⟨k2, hk2⟩
      refine ⟨_, rfl, hk2 ▸ J.push ?_⟩
      rw [List.getD_eq_getElem _ _ hi', ← eg]
      refine ⟨_, _, rfl, some', ?_, him, hz, fun kp => ?_⟩
      · have := M3.slice (a := a.val) (b := i12.val) (by omega)
        rw [← h10, ← esh, show i12.val - a.val = 2816 by omega] at this
        exact this.congr fun g hg => by dsimp only; congr 2 <;> omega
      simp only [fo, kp, Bool.not_true, Bool.false_eq_true, if_false, if_true] at t2 t3 tc t9
      rw [if_pos (by rw [hc]; exact Nat.mul_le_mul_left _ lc), hc, ← e4] at t9
      refine ⟨?_, tc.congr fun j _ => (val kp _).symm, t9.congr fun j hj => ?_⟩
      · show Tab IsP (show alloc.vec.Vec field.Fp from g3).val (2816 + 256) _
        rw [e3]
        refine .append (t2.congr fun j hj => ?_) (t3.congr fun j hj => ?_)
        · rw [Gate.gateOf, if_pos hj, Batch.slots_apply _ _ hj]
          congr 1
          funext g
          simp only [Packed.ended, Packed.outs, some', if_true, val kp]
        · rw [Gate.gateOf, if_neg (by omega), Nat.add_sub_cancel_left]
          simp only [Packed.ended, Packed.outs, some', hj, and_self, if_true, val kp]
          exact (congrArg _ (mul_one _)).symm
      · simp only [Packed.ended, some', hj, and_self, if_true]; rfl
    rcases hk : C.key with _ | key
    · have mem' := hC.key.1.2 hk
      rw [if_pos mem'] at dy
      have il := hi.1
      have : lk.val * τ.val = 1536 * τ.val := by rw [ek]
      have cs := candidate_spec field.Fq.Insts.CoreMarkerCopy _ c dy.deref (by omega)
      rw [if_neg (by omega)] at cs
      refine spec_bind cs fun s5 _ => spec_bind (Pₘ := fun image => Tab IsQ image.val 1536 (fun j => if C.party then ((γ 7).word (1536 * τ.val + j)).2
          else nth (imageOf C.A (after (2816 * candidateOf C.t (γ 3) τ.val) (C.R.dy s))) j)) ?_ fun image him => spec_bind cs fun z tz => ?_
      · simp only [packed.prepare.image_of, K1, bind_tc_ok]
        step as ⟨i7, h7⟩
        step as ⟨s4, e4⟩
        step as ⟨s5, e5⟩
        · simp [Slice.length, e4]; omega
        refine spec_mono (to_vec_val _ s5 fun _ => rfl) fun image eim => ?_
        have := (hi.drop i7.val).take (m := 1536) (by omega)
        rw [← e4, show s4.val.take 1536 = image.val by rw [eim, e5, ek]; rfl] at this
        exact this.congr fun j _ => by rw [if_pos mem', h7, ek]
      have zl := tz.1
      refine spec_bind (first_part_spec z) fun z1 ez => rest image z1 him ?_
      rw [if_pos mem']; exact ⟨by simp [ez, zl], fun j hj => absurd hj (by simp [ez, zl])⟩
    · have mem' : C.party = false := Bool.eq_false_iff.2 fun e => by simp [hC.key.1.1 e] at hk
      obtain ⟨rho, T, pk⟩ := hC.key.2 key (by simp [hk])
      rw [if_neg (by simp [mem'])] at dy
      have cs := candidate_spec field.Fq.Insts.CoreMarkerCopy _ c dy.deref (by omega)
      rw [if_pos (by rw [hc]; exact Nat.mul_le_mul_left _ lc), hc] at cs
      refine spec_bind cs fun s5 t5 => spec_bind (images_spec pk (n := 1) t5 (by omega)) fun image him => spec_bind cs fun z tz => ?_
      refine spec_bind (first_part_spec z) fun z1 ez => rest image z1 ?_ ?_
      · exact him.congr fun j hj => by
          rw [if_neg (by simp [mem']), Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
          congr 2; funext g; simp [after]
      · rw [if_neg (by simp [mem']), ez]
        exact tz.take (by omega)
  · rintro it it' kept e J
    simp only [packed.prepare.outputs_of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa [dg] using J⟩
  rintro ⟨fl', kept⟩ ⟨rfl, J⟩
  refine spec_bind (points_tab I W (st.m.isW _) st.m.has fun _ _ _ _ => rfl) fun pm tm => (spec_ok _).2 ?_
  have nums : kept.val.map (fun e => (e.map (·.1.val)).getD 0) = good.val.map (·.1.val) := List.ext_getElem (by simp [J.1]) fun j h1 h2 => by
    obtain ⟨_, _, e, -⟩ := J.2 j (by simpa using h1)
    simp only [List.getElem_map, e, List.getD_eq_getElem _ _ (by simpa using h2 : j < good.val.length), Option.map_some, Option.getD_some]
  refine ⟨fun k hk => ?_, nums ▸ hg.rising, fun τ hτ => ?_, ?_⟩
  · obtain ⟨a, b, e⟩ := J.2 k hk
    exact ⟨_, a, b, e⟩
  · obtain ⟨k, hk, e⟩ := List.getElem_of_mem ((hg.cover τ).2 hτ)
    have hk' : k < good.val.length := by simpa using hk
    obtain ⟨_, _, e', -⟩ := J.2 k (J.1 ▸ hk')
    exact ⟨k, J.1 ▸ hk', by rw [e', ← e]; simp [List.getElem?_eq_getElem hk']⟩
  · rw [fo] at tm
    cases kp : C.keeps
    · simp only [kp, Bool.not_false, Bool.false_eq_true, if_false, if_true] at tm ⊢
      exact tm.congr fun j hj => absurd hj (Nat.not_lt_zero _)
    · simp only [kp, Bool.not_true, Bool.false_eq_true, if_false, if_true] at tm ⊢
      exact tm.congr fun j hj => by simp only [Packed.ended, Packed.outs, below, if_pos hj, val kp]
end Refine.MoulinMajorityFull.PackedRun

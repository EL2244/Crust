import DealtWrap.Protocol.Witness.Game
/-! # Points at which a rule decides, and the output of an honest run -/
noncomputable section
namespace DealtWrap.Protocol.Witness
open Common Finset Classical Function
open Gyre.Online (Bounds bounds mem_boxInt)
open DealtWrap.Witness (wide wide_val psi_small vAt_eq V_eq)
open scoped ENNReal
set_option synthInstance.maxSize 4096
attribute [local irreducible] check onVec onDig star sampleInBall lock response Test Passes

theorem output : Output := by
  intro W o t
  refine (rate W o).trans ?_
  rw [Env.Pr, Env.Pr, Env.law_map, Env.law_map, ← mean_ind_true, ← mean_ind_true, mean_map, mean_map]
  refine ENNReal.toReal_mono ?_ (mean_mono _ fun y hy => ?_)
  · rw [← mean_map, mean_ind_true]; exact PMF.apply_ne_top _ _
  · by_cases l : y.1.locked = true
    · rw [Env.law] at hy
      obtain ⟨T, hT, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      cases (PMF.mem_support_pure_iff ..).1 hT
      obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      obtain ⟨G, hG, -, h⟩ := fixed_of_tab _ (fun _ => none) (fun _ _ c => nomatch c) r hr
      rw [← unchanged] at h
      obtain ⟨x, e⟩ := (ends { W with G := G } .none o {}).2 r.1 h
      rw [← e] at l ⊢
      obtain ⟨-, a, b⟩ := honest_at x (.inl rfl) rfl
      obtain ⟨-, -, -, -, c, -, d⟩ := b (by_contra fun n => absurd ((a n).1.symm.trans l) nofun)
      rw [ind_pos l]; exact (ind_pos (d ((c.1 l).resolve_left nofun) hG)).ge
    · exact (ind_neg l).trans_le zero_le

namespace Point
/-- A function whose stream and tag tell the key 0 from the others. -/
def G₁ : (z : Oracle five) → z.Answer
  | .padW .. => 0 | .padV .. => 0 | .digV .. => 0 | .dig .. => 0 | .stream _ κ => if κ = 0 then 0 else 1 | .request _ => 0
  | .tag _ κ => if κ = 0 then 0 else 1
theorem ranged₁ (W : World) : World.Ranged { W with G := G₁ } := fun z => by
  cases z
  case stream => exact mem_boxInt fun i => by simp only [G₁]; split_ifs <;> simp
  all_goals exact PMF.mem_support_uniformOfFintype _
def side : Side := ⟨true, 0, 0, []⟩
def pt (W : World) (p : Plan) : Full :=
  ⟨⟨{ W with G := G₁ }, .none, side, p, fun i => if i = 2 then ((Pi.single 0 1, 0, 0, 0, 0), 0) else 0⟩, fun _ => 0, 0, 0, 0⟩
theorem mac_twin (W : World) : ∃ G f, World.Ranged { W with G := G } ∧ ∃ x : End { W with G := G } .none side { report := f },
    x.v.locked ∧ x.v.mask ≠ x.e.m := by
  let c := (pt W {}).c []
  let r : Vec 5 (ZMod M) → Vec 5 (ZMod M) := fun _ => wide 0 + fun i => ((scale c W.s.1 i : ℤ) : ZMod M)
  let f := pt W { report := r }
  have m0 : f.m = 0 := by show G₁ (.stream slot 0) = 0; simp [G₁]
  have hV : f.vText.vals = fun _ => 0 := by
    rw [Full.vText_eq _ rfl]
    funext j
    have : f.d.V j = ((16 * (0 : ℤ) : ℤ) : Fq) := by
      unfold Full.d
      rw [m0]
      exact V_eq (m := (0, 0)) (by rw [modq_zero, app_zero]) j
    rw [this]; simp
  have T : f.T f.o.msg := .inr (by rw [hV]; exact test_zero (bounds_c (pt W {}) []) _)
  have xi : f.tsum.1.2 = 0 := by rw [Full.tsum, sum_honest]; simp [f, pt, side]
  have kΔ : f.g.keys.1 = Pi.single 0 1 := by rw [keys_sum]; simp [f, pt, side, Change.set]
  have kΔ' : f.g.keys.2.1 = 0 := by rw [keys_sum]; simp [f, pt, side, Change.set]
  have key : f.key ≠ 0 := by
    have ms : f.msg' = f.o.msg := rfl
    rw [f.key_eq ⟨T, T⟩, ms, kΔ, kΔ', onDig_zero, onDig_zero, onVec_single, xi, f.key_true' (.inl rfl) rfl]
    have : ((0 : Vec 5 (ZMod M)) + scale (f.c f.o.msg) (fun i => ((f.W.s.1 i : ℤ) : ZMod M)) - f.told) 0 = -524000 := by
      change (0 : ZMod M) + scale c (fun i => ((W.s.1 i : ℤ) : ZMod M)) 0 - (wide 0 0 + ((scale c W.s.1 0 : ℤ) : ZMod M)) = _
      rw [cast_scale]; simp [wide]
    rw [this]
    intro h
    have := congrFun h 0
    simp [f, pt] at this
    exact absurd this (by decide +kernel)
  refine ⟨G₁, r, ranged₁ W, f.end' zero_mem (.inl rfl), (Full.locked_iff _).2 ⟨T, T⟩, ?_⟩
  change G₁ (.stream slot f.key) ≠ f.m
  rw [m0]
  simp only [G₁, if_neg key]
  exact fun e => absurd (congrFun e 0) (by simp)

def side2 : Side := ⟨false, 0, 0, []⟩
def pt2 (W : World) (xi : Vec 5 (ZMod M)) : Full :=
  ⟨⟨{ W with G := G₁ }, .check, side2, { shift := 5 - modq W.s.1 }, fun i => if i = 2 then ((0, 0, -1, 0, Pi.single (.inl 0) 1), 0) else 0⟩,
    fun i => if i = 2 then ((0, xi), 0) else 0, 0, 0, 0⟩
theorem keys2 (W xi) : (pt2 W xi).g.keys = (0, 0, -1, 0, Pi.single (.inl 0) 1) := by
  rw [keys_sum]; simp [pt2, side2, Change.set]
theorem D2 (W xi) : (pt2 W xi).D = 8 := by
  rw [Base.D_eq, keys2]
  change modq W.s.1 + 4 + -1 + (5 - modq W.s.1) = 8
  ring
theorem ok2 (W xi) : (pt2 W xi).Ok := fun j => by rw [D2]; exact le_of_eq (by decide +kernel : 8 = (8 : Fq).val)
theorem sum2 (W xi) : (pt2 W xi).tsum.1 = (0, xi) := by rw [Full.tsum, sum_honest]; simp [pt2, side2]
theorem m2 (W xi) : (pt2 W xi).m = 0 := by show G₁ (.stream slot 0) = 0; simp [G₁]
theorem w1_zero (b xi xi' u) : (Drawn.of 0 b xi u).w1 = (Drawn.of 0 b xi' u).w1 := by
  have z (v) : Mat.app 0 v = 0 := by funext k; simp [Mat.app, ringMul]
  have : raised 0 xi = raised 0 xi' := by funext k; simp only [raised, z]
  simp only [Drawn.of, this]
/-- A point of the variant at which the check would refuse. -/
theorem check_point (W : World) (A0 : W.a₀.2 = 0) : ∃ G δ, World.Ranged { W with G := G } ∧
    ∃ x : End { W with G := G } .check side2 { shift := δ }, x.v.locked ∧ x.v.mask = x.e.m ∧
      G (.tag 0 x.v.check) ≠ G (.tag 0 x.g.keys.2.2.2.1) := by
  let c := (pt2 W 0).c []
  obtain ⟨xi, sum⟩ : ∃ xi : Vec 5 (ZMod M), xi + scale c (pt2 W 0).toBase.key = wide 0 + fun i => ((scale c W.s.1 i : ℤ) : ZMod M) :=
    ⟨_, sub_add_cancel ..⟩
  let f := pt2 W xi
  have z (v) : Mat.app 0 v = 0 := by funext k; simp [Mat.app, ringMul]
  have hw (y) : (pt2 W y).d.w1 = (pt2 W 0).d.w1 := by
    unfold Full.d
    rw [m2, m2]
    change (Drawn.of W.a₀.2 (Gyre.Online.maskSample W.a₀.2 (0, 0)) (pt2 W y).tsum.1.2 0).w1 =
      (Drawn.of W.a₀.2 (Gyre.Online.maskSample W.a₀.2 (0, 0)) (pt2 W 0).tsum.1.2 0).w1
    rw [A0]
    exact w1_zero ..
  have hc : f.c [] = c := by
    change cOf _ _ f.w1 = cOf _ _ (pt2 W 0).w1
    rw [f.w1_eq rfl, (pt2 W 0).w1_eq rfl, hw]; rfl
  have hV : f.vText.vals = fun _ => 0 := by
    rw [Full.vText_eq _ rfl]
    funext j
    have : f.d.V j = ((16 * (0 : ℤ) : ℤ) : Fq) := by
      unfold Full.d
      rw [m2]
      exact V_eq (m := (0, 0)) (by rw [modq_zero, app_zero]) j
    rw [this]; simp
  have T : f.T f.o.msg := .inr (by
    rw [hV]
    change Test _ _ (f.c []) _ (f.psi [] []) _
    rw [f.psi_eq rfl, sum2, hc]
    change Test _ _ c _ (xi + scale c (pt2 W 0).toBase.key) _
    rw [sum]
    exact test_zero (bounds_c (pt2 W 0) []) _)
  have ck : f.chk ≠ 0 := by
    rw [f.chk_eq (ok2 W xi), Base.total, check_true, keys2, D2]
    rw [sum_eq_single (Sum.inl 0) (fun l _ h => by simp [Pi.single_eq_of_ne h]) (by simp)]
    intro h
    have h0 := congrFun h 0
    simp only [checked, Sum.elim_inl, Pi.single_eq_same, zero_add, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.zero_apply] at h0
    have h5 := product_eq_zero.1 h0
    have e5 : ((8 : Vec 5 Fq) - 4 - -1) 0 = 5 := by simp only [Pi.sub_apply, Pi.neg_apply, Pi.one_apply, Pi.ofNat_apply]; norm_num
    rw [e5] at h5
    exact absurd h5 (by decide +kernel)
  have l := (Full.locked_iff f).2 ⟨T, T⟩
  refine ⟨G₁, _, ranged₁ W, f.end' zero_mem (.inr ⟨ok2 W xi, .inl rfl⟩), l, check_parts.1 _ _ _ (f.end' zero_mem (.inr ⟨ok2 W xi, .inl rfl⟩)) l, ?_⟩
  change G₁ (.tag 0 f.chk) ≠ G₁ (.tag 0 f.g.keys.2.2.2.1)
  rw [keys2]
  simp only [G₁, if_neg ck, if_true]
  exact fun e => absurd (show (1 : ZMod 2) = 0 from congrFun (congrFun e 0) 0) (by decide)

/-- A function whose digests and stream tell the value 0 from the others. -/
def G₂ : (z : Oracle five) → z.Answer
  | .padW .. => 0 | .padV .. => 0 | .digV .. => 0 | .dig _ k _ _ => if k = 0 then 1 else 0 | .stream _ κ => if κ = 0 then 0 else 1
  | .request r => if r.msg = [] then 0 else 1 | .tag .. => 0
theorem ranged₂ (W : World) : World.Ranged { W with G := G₂ } := fun z => by
  cases z
  case stream => exact mem_boxInt fun i => by simp only [G₂]; split_ifs <;> simp
  all_goals exact PMF.mem_support_uniformOfFintype _
def pt₃ (W : World) (p : Plan) : Full :=
  ⟨⟨{ W with G := G₂ }, .none, side, p, fun i => if i = 3 then ((0, Pi.single 0 1, 0, 0, 0), Pi.single 0 1, 0) else 0⟩,
    fun i => if i = 2 then ((1, wide 0), 0) else 0, 0, 0, 0⟩
theorem tsum' (W p) : (pt₃ W p).tsum.1 = (1, wide 0) := by rw [Full.tsum, sum_honest]; simp [pt₃, side]
theorem keys' (W p) : (pt₃ W p).g.keys = (0, Pi.single 0 1, 0, 0, 0) := by rw [keys_sum]; simp [pt₃, side, Change.set]
theorem m' (W p) : (pt₃ W p).m = 0 := by show G₂ (.stream slot 0) = 0; simp [G₂]
theorem w01 : words 0 0 - words 1 0 ≠ 0 ∧ words 1 0 - words 0 0 ≠ 0 := by unfold words; decide +kernel
theorem T' (W p) (z : p.shift = 0) (r : p.report = id) (v : (pt₃ W p).vText.vals = fun _ => 0)
    (hc : (pt₃ W p).c (pt₃ W p).msg' = (pt₃ W p).c []) : (pt₃ W p).T [] ∧ (pt₃ W p).T (pt₃ W p).msg' := by
  have : (pt₃ W p).T [] := by
    refine .inr ?_
    rw [v, Full.told, show (pt₃ W p).p.report = id from r, id, Full.psi_eq (msg := (pt₃ W p).o.msg) _ hc, Base.key_true' _ (.inl rfl) z, tsum']
    refine (congrArg (fun y => Test _ _ _ _ (wide 0 + y) _) ?_).mp (test_zero (bounds_c _ []) _)
    exact funext fun i => cast_scale ..
  exact ⟨this, by rw [Full.T, hc]; exact this⟩
theorem shut (W p) (k : (pt₃ W p).key ≠ 0) : (pt₃ W p).view.mask ≠ (pt₃ W p).e.m := by
  change G₂ (.stream slot (pt₃ W p).key) ≠ (pt₃ W p).m
  rw [m']
  simp only [G₂, if_neg k]
  exact fun e => absurd (congrFun e 0) (by simp)
theorem digest_twin (W : World) : ∃ G w, World.Ranged { W with G := G } ∧ ∃ x : End { W with G := G } .none side { own := some w },
    x.v.locked ∧ x.v.mask ≠ x.e.m := by
  let p : Plan := { own := some (0, .of 19 fun _ => 0) }
  have t := T' W p rfl rfl (Text.vals_of fun _ => by norm_num) rfl
  refine ⟨G₂, _, ranged₂ W, (pt₃ W p).end' zero_mem (.inl rfl), (Full.locked_iff _).2 t, shut W p ?_⟩
  have ms : (pt₃ W p).msg' = (pt₃ W p).o.msg := rfl
  have d0 : (pt₃ W p).dg₀ = 0 := by
    have k : (pt₃ W p).tsum.1.1 = 1 := congrArg Prod.fst (tsum' W p)
    change (if (pt₃ W p).tsum.1.1 = 0 then 1 else 0 : Dig) = 0
    rw [k, if_neg fun e => absurd (show (1 : ZMod 2) = 0 from congrFun (congrFun e 0) 0) (by decide)]
  have d1 : (pt₃ W p).dg = 1 := by
    change (if (0 : Bits) = 0 then 1 else 0 : Dig) = 1
    rw [if_pos rfl]
  rw [(pt₃ W p).key_eq t, ms, keys', d0, d1, onVec_zero, onDig_single, onDig_single]
  intro h
  have := congrFun h 0
  simp only [sub_self, zero_smul, sum_const_zero, add_zero, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.zero_apply] at this
  exact w01.1 ((zero_add _).symm.trans this)
theorem request_twin (W : World) (h : W.H = fun _ => 0) : ∃ G, World.Ranged { W with G := G } ∧
    ∃ x : End { W with G := G } .none side { other := some [0] }, x.v.locked ∧ x.v.mask ≠ x.e.m := by
  let p : Plan := { other := some [0] }
  have hc : (pt₃ W p).c (pt₃ W p).msg' = (pt₃ W p).c [] := by
    change cOf W.H _ _ = cOf W.H _ _
    simp only [cOf, h]
  have hV : (pt₃ W p).vText.vals = fun _ => 0 := by
    rw [Full.vText_eq _ rfl]
    funext j
    have : (pt₃ W p).d.V j = ((16 * (0 : ℤ) : ℤ) : Fq) := by
      unfold Full.d
      rw [m']
      exact V_eq (m := (0, 0)) (by rw [modq_zero, app_zero]) j
    rw [this]; simp
  have t := T' W p rfl rfl hV hc
  refine ⟨G₂, ranged₂ W, (pt₃ W p).end' zero_mem (.inl rfl), (Full.locked_iff _).2 t, shut W p ?_⟩
  have r0 : (pt₃ W p).rq (pt₃ W p).o.msg = 0 := by show G₂ (.request ⟨[], slot, _⟩) = 0; simp [G₂]
  have r1 : (pt₃ W p).rq (pt₃ W p).msg' = 1 := by show G₂ (.request ⟨[0], slot, _⟩) = 1; simp [G₂]
  have o3 : ((pt₃ W p).share 3).2.1 = Pi.single 0 1 := rfl
  have hc' : (pt₃ W p).c (pt₃ W p).msg' = (pt₃ W p).c (pt₃ W p).o.msg := hc
  rw [(pt₃ W p).key_eq t, hc', keys', (pt₃ W p).dg_eq rfl, r0, r1, o3, onVec_zero, onDig_single, onDig_single, onDig_single]
  intro h
  have := congrFun h 0
  simp only [sub_self, zero_smul, sum_const_zero, add_zero, zero_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.zero_apply] at this
  exact w01.2 ((zero_add _).symm.trans this)
end Point

theorem twins : Twins := fun W => ⟨Point.mac_twin W, Point.digest_twin W, Point.request_twin W⟩
theorem needsCheck : NeedsCheck := ⟨check_parts.1, check_parts.2, Point.check_point⟩
end DealtWrap.Protocol.Witness

import Refine.Glaze.Proof.Listed.Loops
/-! # The check in integers computes the verdict -/
noncomputable section
namespace Refine.Glaze.Listed
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical Finset
open Fips204 (R)
open Mldsa (intProduct par set_get read_spec)
open Nonce (fits128 wideOf adjoint wide_val wide_ext ofFn_get)
open KeyCheck (one_spec wide part Short K1 K3)

variable {ρ : Row} {f : ℕ → ℤ}
theorem gamma_spec (d : params.Derived) (h : (rowOf d).In) (rest : key.Rest) (L : Usize) (hL : L.val = (rowOf d).l)
    (short : Short (rest.x.val.map ip) (2 ^ 9) ((rowOf d).l + (rowOf d).k)) (sc : I128) (hs : sc.val = rest.scale.val)
    (h1 : 1 ≤ rest.scale.val) (h2 : rest.scale.val ≤ 2520) {β : Type} (k : Nonce.Wide → Result β) (P : β → Prop)
    (next : ∀ g, wideOf g = gamma (rowOf d) (rest.x.val.map ip) rest.scale.val → (∀ i < 256, |(g.val[i]!).val| ≤ 2 ^ 108) → k g ⦃ P ⦄) : (do
      let sums ← key.three_sums L rest.x.deref rest.x.deref
      let a ← key.three_variances d
      let i7 ← sc * sc
      let i8 ← fixed.ONE
      let gamma ← key.weigh_three sums a i7 i8
      k gamma) ⦃ P ⦄ := by
  obtain ⟨t, et⟩ : ∃ t : Nonce.Rest, t.x = rest.x.val.map ip := ⟨⟨_, 0, default, default, default, default, default⟩, rfl⟩
  rw [← et] at short next
  step with Nonce.three_sums_spec (t := t) (n := t.x) (k := (rowOf d).k) L rest.x.deref rest.x.deref hL (by simp [et]) (by simp [et])
    ⟨short.length.1, short.length.1, h.sizes.2.1⟩ h.sizes.1
    (fun j hj => small_iff.2 fun i hi => by have := short.get hj i hi; rw [← getElem!_pos _ i hi]; omega)
    (fun j hj i hi => (short.term hj i hi).trans (by norm_num)) as ⟨s, es⟩
  have es : ∀ i : Fin 256, ((s.val[0]!).val[i.val]!).val = part t.x 0 (rowOf d).l i ∧
      ((s.val[1]!).val[i.val]!).val = part t.x (rowOf d).l ((rowOf d).l + 1) i ∧
      ((s.val[2]!).val[i.val]!).val = part t.x ((rowOf d).l + 1) ((rowOf d).l + (rowOf d).k) i := es
  step with three_spec d h as ⟨v, e0, e1, e2⟩
  have dd : 1 ≤ sc.val * sc.val ∧ sc.val * sc.val ≤ 2520 * 2520 := by rw [hs]; constructor <;> nlinarith
  refine spec_bind (Pₘ := fun E : I128 => E.val = sc.val * sc.val) (by
    have := fits128 (x := sc.val * sc.val) (by rw [abs_lt]; omega)
    clear es next short
    step as ⟨E, eE⟩
    exact eE) fun E eE => ?_
  step with one_spec as ⟨o, eo⟩
  have vs (p : ℕ) (hp : p < 3) : ((v.val[p]!).1.val, (v.val[p]!).2.val) ∈ [(rowOf d).v₁, (rowOf d).v₀, (rowOf d).v₂] := by
    obtain rfl | rfl | rfl : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    all_goals simp only [e0, e1, e2, List.mem_cons, true_or, or_true]
  have cuts (p : ℕ) (hp : p < 3) (i : ℕ) (hi : i < 256) :
      |(((s.val[p]!).val[i]!).val * ((v.val[p]!).2.val * o.val)).tdiv ((v.val[p]!).1.val * E.val)| ≤ 2 ^ 103 := by
    obtain ⟨a, -, b, -, -⟩ := h.variances _ (vs p hp)
    dsimp only at a b
    have c : |((s.val[p]!).val[i]!).val| ≤ 2 ^ 36 * (2 ^ 9) ^ 2 := by
      have := h.sizes.1
      obtain rfl | rfl | rfl : p = 0 ∨ p = 1 ∨ p = 2 := by omega
      exacts [(es ⟨i, hi⟩).1 ▸ short.part _ _ (by omega) _, (es ⟨i, hi⟩).2.1 ▸ short.part _ _ (by omega) _,
        (es ⟨i, hi⟩).2.2 ▸ short.part _ _ le_rfl _]
    have p0 : 0 < (v.val[p]!).1.val * E.val := mul_pos (by omega) (by omega)
    refine (tdiv_le c (by rw [eo]; positivity) p0).trans ?_
    rw [eo, Int.tdiv_eq_ediv_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left (show 1 ≤ E.val by omega) (show 0 ≤ (v.val[p]!).1.val by omega)
    exact Int.ediv_le_of_le_mul p0 (by omega)
  step with Nonce.weigh_three_spec s v E o (by omega) (by omega) (fun p hp => by
    have := h.variances _ (vs p hp); dsimp only at this; omega) _ (fun _ _ => rfl) cuts as ⟨g, eg⟩
  simp only [sum_range_succ, sum_range_zero, zero_add] at eg
  refine next g (wide_ext fun i hi => ?_) fun i hi => ?_
  · have a := es ⟨i, hi⟩
    rw [eg i hi, gamma, ofFn_get _ i hi, ← e0, ← e1, ← e2]
    dsimp only at a ⊢
    rw [a.1, a.2.1, a.2.2, eE, eo, hs, ← _root_.sq]
  · have a := cuts 0 (by norm_num) i hi
    have b := cuts 1 (by norm_num) i hi
    have c := cuts 2 (by norm_num) i hi
    rw [eg i hi]
    exact (abs_add_three _ _ _).trans (by linarith)

/-- The code from step 3 on. -/
def tail (d : params.Derived) (G old : Half) (g : Nonce.Wide) (u : Std.Array I128 3#usize) :
    Result (core.result.Result (Ints × Nonce.Wide) key.KeyCheck × check.Steps) := do
  let c ← check.cosines
  let inv ← check.cover d
  let values ← check.at G c
  let i25 ← check.HALF
  let a3 ← check.program_loop1 ⟨0#usize, i25⟩ d.scale old inv values
  let i26 ← check.HALF
  let kappa1 ← check.program_loop2 ⟨0#usize, i26⟩ a3 c (Array.repeat 128#usize 0#i128)
  let values1 ← check.at kappa1 c
  let gap ← core.num.I128.MIN + 1#i128
  let i27 ← check.HALF
  let gap1 ← check.program_loop3 ⟨0#usize, i27⟩ a3 values1 gap
  let i28 ← -. gap1
  let i29 ← i28 >>> 48#i32
  let i30 ← 1#i128 - i29
  let i31 ← Array.index_usize kappa1 0#usize
  let i32 ← i31 + i30
  let kappa2 ← Array.update kappa1 0#usize i32
  let a4 ← check.narrow kappa2
  let kappa3 ← key.self_adjoint a4
  let i33 ← Array.index_usize kappa3 0#usize
  let i34 ← key.KAPPA_ZERO_MAX
  let i35 ← Array.index_usize kappa3 0#usize
  let i36 ← key.KAPPA_ZERO_MAX
  let i37 ← -. i36
  if (decide (i33 > i34) || decide (i35 < i37)) = true then
    ok (core.result.Result.Err key.KeyCheck.Range, (⟨u, a3⟩ : check.Steps))
  else do
    let b5 ← key.over_pad d kappa3
    if b5 = true then ok (core.result.Result.Err key.KeyCheck.Pad, (⟨u, a3⟩ : check.Steps))
    else ok (core.result.Result.Ok (kappa3, g), (⟨u, a3⟩ : check.Steps))
theorem tail_spec (d : params.Derived) (h : (rowOf d).In) (G old : Half) (g : Nonce.Wide) (u : Std.Array I128 3#usize)
    (g1 : ∀ t < 128, (G.val[t]!).val = f t) (fl : ∀ t < 128, |f t| ≤ 2 ^ 60) (w : weight f ≤ 2 ^ 58) :
    tail d G old g u ⦃ r => told r.1 = if (29524 : ℤ) < |(kappa (rowOf d) f)[0]!| then .error .Range else
        if ¬ K3 (rowOf d).toRow (kappa (rowOf d) f) then .error .Pad else .ok (kappa (rowOf d) f, wideOf g) ⦄ := by
  unfold tail
  step with cosines_spec as ⟨c, hc⟩
  step with cover_spec d h as ⟨inv, einv⟩
  step with at_spec G hc f g1 fl as ⟨vals, ev⟩
  step with half_spec as ⟨m2, em2⟩
  step with targets_spec h w m2 em2 d.scale inv rfl einv old vals ev as ⟨tg', etg⟩
  step with half_spec as ⟨m3, em3⟩
  step with cuts_spec h w m3 em3 tg' _ hc etg as ⟨k1, ek1⟩
  obtain ⟨o1, o2⟩ := cut_le h w
  have o3 (t) : |cut (rowOf d) f t| ≤ 2 ^ 21 := by
    by_cases z : t = 0
    · exact z ▸ o1
    · exact (o2 t z).trans (by norm_num)
  step with at_spec k1 hc _ ek1 (fun t _ => (o3 t).trans (by norm_num)) as ⟨vals1, ev1⟩
  refine spec_bind (Pₘ := fun r : I128 => r.val = -2 ^ 127 + 1) (by
    have : core.num.I128.MIN.val = -2 ^ 127 := by simp [I128.rMin]
    have := fits128 (x := core.num.I128.MIN.val + 1) (by rw [abs_lt]; omega)
    clear etg ev ev1 ek1
    step as ⟨r, er⟩
    rw [er]; simp [I128.rMin]) fun gap egap => ?_
  step with half_spec as ⟨m4, em4⟩
  step with gap_spec h w m4 em4 tg' vals1 gap egap etg ev1 as ⟨gp, gp1, gp2⟩
  step with neg_spec gp (gp1.trans_lt (by norm_num)) as ⟨y1, ey1⟩
  step with shr y1 48#i32 48 rfl (by norm_num) as ⟨y2, ey2⟩
  rw [abs_le] at gp1 o1
  have := fits128 (x := 1 - y2.val) (by rw [abs_lt]; omega)
  step as ⟨y3, ey3⟩
  step with read_spec k1 0#usize (by decide) as ⟨y4, ey4⟩
  have ey4 : y4.val = cut (rowOf d) f 0 := by rw [ey4]; exact ek1 0 (by norm_num)
  have := fits128 (x := y4.val + y3.val) (by rw [abs_lt]; omega)
  step as ⟨y5, ey5⟩
  have l0 : y5.val = lifted (rowOf d) f 0 := by rw [ey5, ey4, ey3, ey2, ey1, gp2, lifted, if_pos rfl]
  step as ⟨k2, ek2⟩
  have lb (t) : |lifted (rowOf d) f t| < 2 ^ 62 := by
    by_cases z : t = 0
    · rw [z, ← l0, abs_lt]; omega
    · rw [lifted, if_neg z]; exact (o3 t).trans_lt (by norm_num)
  step with narrow_spec k2 (f := lifted (rowOf d) f) (fun t ht => by
    rw [ek2, set_get k1 0#usize y5 t (by decide)]
    split <;> rename_i z
    · rw [l0, show t = 0 from z]
    · rw [ek1 t ht, lifted, if_neg (show ¬ t = 0 from z)]) (fun t _ => lb t) as ⟨hv, ehv⟩
  step with KeyCheck.self_adjoint_spec hv (fun v hv' => by
    rw [ehv] at hv'; obtain ⟨t, -, rfl⟩ := List.mem_map.1 hv'; exact lb t) as ⟨κ, eκ⟩
  have eκ : ip κ = kappa (rowOf d) f := by rw [eκ, ehv]; rfl
  have zm : key.KAPPA_ZERO_MAX ⦃ r => r.val = 29524 ⦄ := by
    unfold key.KAPPA_ZERO_MAX; step as ⟨x, ex⟩; step as ⟨y, ey⟩; rw [ey, ex]; rfl
  step with read_spec κ 0#usize (by decide) as ⟨j1, ej1⟩
  step with zm as ⟨j2, ej2⟩
  step with read_spec κ 0#usize (by decide) as ⟨j3, ej3⟩
  step with zm as ⟨j4, ej4⟩
  step as ⟨j5, ej5⟩
  obtain rfl : j1 = j3 := ej1.trans ej3.symm
  have e0 : (kappa (rowOf d) f)[0]! = j1.val := by rw [← eκ, ip_get! _ _ (by norm_num), ej1]
  have test : (decide (j1 > j2) || decide (j1 < j5)) = true ↔ 29524 < |j1.val| := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt, IScalar.lt_equiv, ej2, ej5, ej4, lt_abs]; omega
  split <;> rename_i c7
  · rw [if_pos (e0 ▸ test.1 c7)]; exact (spec_ok _).2 rfl
  have k0 : ¬ (29524 : ℤ) < |(kappa (rowOf d) f)[0]!| := e0 ▸ fun x => c7 (test.2 x)
  rw [if_neg k0]
  step with KeyCheck.over_pad_spec d h.plain κ (eκ ▸ first h w k0) as ⟨b5, eb5⟩
  rw [eκ, show KeyCheck.rowOf d = (rowOf d).toRow from rfl] at eb5
  split <;> rename_i c8
  · rw [if_pos (eb5.1 c8)]; exact (spec_ok _).2 rfl
  · rw [if_neg fun x => c8 (eb5.2 x), ← eκ]; exact (spec_ok _).2 rfl

theorem upper_spec (d : params.Derived) (h : (rowOf d).In) (G : Half) (steps : check.Steps) (tau spread : I128)
    (et : tau.val = (rowOf d).tau) (es : spread.val = (rowOf d).spread) (g1 : ∀ t < 128, (G.val[t]!).val = f t) (f0 : 0 ≤ f 0)
    (fb : f 0 ≤ 2 ^ 108) (fl : ∀ t < 128, |f t| ≤ f 0) {α : Type} (k : Std.Array I128 3#usize → Result (core.result.Result α key.KeyCheck × check.Steps))
    (P : _ → Prop) (stop : ¬ K4 (rowOf d) f → ∀ s, P (.Err .Upper, s)) (next : K4 (rowOf d) f → f 0 ≤ 2 ^ 54 → ∀ u, k u ⦃ P ⦄) : (do
      let i10 ← 2#i128 * d.half_b2
      let i11 ← 1#i128 <<< 72#i32
      let i12 ← i11 / 1000000#i128
      let i13 ← i10 - i12
      let i14 ← 1#i128 <<< 12#i32
      let i15 ← i13 - i14
      let i16 ← G.index_usize 0#usize
      let i17 ← fixed.times tau i16
      let room ← i15 - i17
      let i18 ← G.index_usize 0#usize
      let a1 ← steps.upper.update 0#usize i18
      let (_, back) ← a1.index_mut_usize 1#usize
      if decide (room < 0#i128) = true then
        ok (core.result.Result.Err key.KeyCheck.Upper, { upper := back room, target := steps.target })
      else do
        let i19 ← check.HALF
        let squares ← check.program_loop0 ⟨1#usize, i19⟩ G 0#i128
        let i21 ← 2#u128 * IScalar.hcast UScalarTy.U128 squares
        let i22 ← fixed.isqrt i21
        let (_, back1) ← (back room).index_mut_usize 2#usize
        let i23 ← fixed.times spread (UScalar.hcast IScalarTy.I128 i22)
        let i24 ← fixed.times 100#i128 room
        if decide (i23 > i24) = true then
          ok (core.result.Result.Err key.KeyCheck.Upper, { upper := back1 (UScalar.hcast IScalarTy.I128 i22), target := steps.target })
        else k (back1 (UScalar.hcast IScalarTy.I128 i22))) ⦃ P ⦄ := by
  obtain ⟨-, -, z1, z2, z3, z4⟩ := h.sizes
  obtain ⟨-, -, n1, n2, -, -⟩ := h.numbers
  have hh : d.half_b2.val = (rowOf d).half := rfl
  have := fits128 (x := 2 * d.half_b2.val) (by rw [abs_lt]; omega)
  step as ⟨a1, ea1⟩
  step with shl 1#i128 72#i32 72 rfl (by norm_num) (by decide) as ⟨a2, ea2⟩
  have ea2 : a2.val = 2 ^ 72 := ea2
  step as ⟨a3, ea3⟩
  have ea3 : a3.val = 2 ^ 72 / 10 ^ 6 := by rw [ea3, ea2]; decide
  have := fits128 (x := a1.val - a3.val) (by rw [abs_lt]; omega)
  step as ⟨a4, ea4⟩
  step with shl 1#i128 12#i32 12 rfl (by norm_num) (by decide) as ⟨a5, ea5⟩
  have ea5 : a5.val = 2 ^ 12 := ea5
  have := fits128 (x := a4.val - a5.val) (by rw [abs_lt]; omega)
  step as ⟨a6, ea6⟩
  step with read_spec G 0#usize (by decide) as ⟨x0, ex0⟩
  have ex0 : x0.val = f 0 := by rw [ex0]; exact g1 0 (by norm_num)
  have tg : 0 ≤ tau.val * x0.val ∧ tau.val * x0.val ≤ 60 * 2 ^ 108 :=
    ⟨mul_nonneg (by omega) (by omega), mul_le_mul (by omega) (by omega) (by omega) (by norm_num)⟩
  step with times_spec tau x0 (by rw [abs_lt]; omega) as ⟨a7, ea7⟩
  have := fits128 (x := a6.val - a7.val) (by rw [abs_lt]; omega)
  step as ⟨rm, er⟩
  have er : rm.val = room (rowOf d) f := by rw [er, ea7, ea6, ea4, ea1, ea3, ea5, et, ex0, hh, room]
  step as ⟨x1, _⟩
  step as ⟨u1, _⟩
  step as ⟨_, back1, _, _⟩
  split <;> rename_i c5
  · exact (spec_ok _).2 (stop (fun x => by have := x.1; scalar_tac) _)
  have c5 : 0 ≤ room (rowOf d) f := by scalar_tac
  obtain ⟨r1, r2⟩ := room_le h f0 c5
  step with half_spec as ⟨m1, em1⟩
  step with squares_spec G m1 em1 g1 (fun t ht => (fl t ht).trans r1) as ⟨sq, esq, q0, q1⟩
  have q2 : ((IScalar.hcast .U128 sq).val : ℤ) = sq.val := by rw [Fx.hcastU]; omega
  refine spec_bind (Pₘ := fun p : U128 => p.val = 2 * (IScalar.hcast .U128 sq).val) (by
    have : 2 * (IScalar.hcast .U128 sq).val ≤ U128.max := by rw [Fx.max128]; omega
    step as ⟨p, ep⟩
    exact ep) fun p ep => ?_
  step as ⟨r, er'⟩
  have ed := root_cast p (2 * ∑ t ∈ Ico 1 128, f t ^ 2) (by rw [ep, ← esq, ← q2]; push_cast; rfl) r er'
  have d0 := Int.sqrt_nonneg (2 * ∑ t ∈ Ico 1 128, f t ^ 2)
  have d1 := sqrt_le (n := 2 * ∑ t ∈ Ico 1 128, f t ^ 2) (m := 2 ^ 58) (by norm_num) (by rw [← esq]; omega)
  rw [← ed] at d0 d1
  generalize UScalar.hcast .I128 r = sd at ed d0 d1
  step as ⟨_, back2, _, _⟩
  have : 0 ≤ spread.val * sd.val ∧ spread.val * sd.val ≤ 5490 * 2 ^ 58 :=
    ⟨mul_nonneg (by omega) d0, mul_le_mul (by omega) d1 d0 (by norm_num)⟩
  step with times_spec spread sd (by rw [abs_lt]; omega) as ⟨b1, eb1⟩
  step with times_spec 100#i128 rm (by rw [show (100#i128).val = 100 from rfl, abs_lt]; omega) as ⟨b2, eb2'⟩
  have test : b1.val ≤ b2.val ↔ K4 (rowOf d) f := by rw [eb1, eb2', es, ed, er, K4]; exact (and_iff_right c5).symm
  split <;> rename_i c6
  · exact (spec_ok _).2 (stop (fun x => by have := test.2 x; scalar_tac) _)
  have k4 := test.1 (by scalar_tac)
  exact next k4 r1 _

theorem either {α : Type} {c : Prop} [Decidable c] {x y : Result α} {P : α → Prop} (a : c → x ⦃ P ⦄) (b : ¬ c → y ⦃ P ⦄) :
    (if c then x else y) ⦃ P ⦄ := by split <;> [exact a ‹_›; exact b ‹_›]
theorem program_spec (d : params.Derived) (h : (rowOf d).In) (rest : key.Rest) (steps : check.Steps) :
    check.program d rest steps ⦃ r => told r.1 = verdict d rest ⦄ := by
  have lk : (par (setOf d.format)).l ≤ 7 ∧ (par (setOf d.format)).k ≤ 8 := by cases d.format <;> decide
  unfold check.program verdict
  step as ⟨l, el⟩
  step as ⟨k, ek⟩
  step as ⟨n, en⟩
  have en : n.val = (rowOf d).l + (rowOf d).k := by rw [en, el, ek]; rfl
  refine either (fun c1 => ?_) fun c1 => ?_
  · rw [if_neg fun x => by simp [UScalar.eq_equiv, en, x.1] at c1]; exact (spec_ok _).2 rfl
  have c1 : rest.x.val.length = (rowOf d).l + (rowOf d).k := by simpa [UScalar.eq_equiv, en] using c1
  refine either (fun c2 => ?_) fun c2 => ?_
  · rw [if_neg fun x => by have := x.2.1; clear x; scalar_tac]; exact (spec_ok _).2 rfl
  have c2 : 1 ≤ rest.scale.val := by scalar_tac
  have sm : key.SCALE_MAX.val = 2520 := by simp [key.SCALE_MAX]
  refine either (fun c3 => ?_) fun c3 => ?_
  · rw [if_neg fun x => by have := x.2.2; scalar_tac]; exact (spec_ok _).2 rfl
  have c3 : rest.scale.val ≤ 2520 := by scalar_tac
  rw [if_pos ⟨c1, c2, c3⟩]
  step with long_spec rest as ⟨b, eb⟩
  simp only [ct.open, bind_tc_ok, check]
  have ipg (j) (hj : j < rest.x.val.length) : (rest.x.val.map ip)[j]! = ip rest.x.val[j]! := Nonce.map_ip _ _ hj
  refine either (fun c4 => ?_) fun c4 => ?_
  · obtain ⟨j, hj, i, hi, big⟩ := eb.1 c4
    have := long_room (x := rest.x.val.map ip) h c2 c3 (lt_of_lt_of_eq hj c1) (Vector.getElem_mem hi)
      (by rwa [ipg j hj, ← getElem!_pos _ i hi, ip_get! _ _ hi])
    rw [if_pos fun x => this.not_ge x.1]; exact (spec_ok _).2 rfl
  have short : Short (rest.x.val.map ip) (2 ^ 9) ((rowOf d).l + (rowOf d).k) := by
    refine ⟨⟨by simpa using c1, h.sizes.2.1⟩, by norm_num, fun x hx v hv => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨i, hi, rfl⟩ := Vector.getElem_of_mem hv
    have hj' : j < rest.x.val.length := by simpa using hj
    rw [← getElem!_pos _ j hj, ipg j hj', ← getElem!_pos _ i hi, ip_get! _ _ hi]
    exact le_of_lt (not_le.1 fun x => c4 (eb.2 ⟨j, hj', i, hi, x⟩))
  step with KeyCheck.tau_spec d.format as ⟨t, et, tl⟩
  have et : (UScalar.hcast .I128 t).val = (rowOf d).tau := by
    rw [UScalar.hcast_val_eq, Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp only [IScalarTy.numBits]; omega), et]; rfl
  simp only [lift, bind_tc_ok]
  generalize UScalar.hcast .I128 t = tau at et
  step with KeyCheck.spread_spec d.format as ⟨sp, es, _, _⟩
  have es : (IScalar.cast .I128 sp).val = (rowOf d).spread := by rw [wide, es]; rfl
  generalize IScalar.cast .I128 sp = spread at es
  step as ⟨L, eL⟩
  refine gamma_spec d h rest L eL short _ (wide _) c2 c3 _ _ fun g eg gb => ?_
  have gl := gamma_le (x := rest.x.val.map ip) h c2
  rw [← eg] at gl ⊢
  generalize ef : (fun t : ℕ => (wideOf g)[t]!) = f
  have fg (t) (ht : t < 256) : (g.val[t]!).val = f t := by rw [← ef, ← wide_val g t ht]
  have f0 : 0 ≤ f 0 := ef ▸ (abs_nonneg _).trans (gl 0 (by norm_num))
  have fl (t) (ht : t < 128) : |f t| ≤ f 0 := ef ▸ gl t (by omega)
  have fb := (abs_le.1 (fg 0 (by norm_num) ▸ gb 0 (by norm_num))).2
  simp only [Array.to_slice_mut, uncurry_apply_pair]
  step with half_spec as ⟨hf, ehf⟩
  step as ⟨s3, e3, l3⟩
  step as ⟨s4, e4⟩
  have g1 (t : ℕ) (ht : t < 128) : (((Array.repeat 128#usize 0#i128).from_slice s4).val[t]!).val = f t := by
    rw [e4, ← fg t (by omega), Array.from_slice_val _ _ (by simp [l3, ehf]), e3, ehf]
    simp [List.slice, getElem!_pos, ht, show t < 256 by omega]
  generalize (Array.repeat 128#usize 0#i128).from_slice s4 = G at g1 ⊢
  refine upper_spec d h G steps tau spread et es g1 f0 fb fl (tail d G steps.target g) _ (fun x _ => (if_pos x).symm) fun k4 r1 u => ?_
  rw [if_neg (not_not.2 k4)]
  exact tail_spec d h G _ g u g1 (fun t ht => ((fl t ht).trans r1).trans (by norm_num)) (weight_le h f0 k4)

theorem fit_spec (d : params.Derived) (h : (rowOf d).In) (rest : key.Rest) : check.fit d rest ⦃ r => told r = verdict d rest ⦄ := by
  unfold check.fit
  step with program_spec d h rest _ as ⟨r, s, e⟩
  exact e
theorem reserved_spec (d : params.Derived) (h : (rowOf d).In) : key.reserved d ⦃ b => b = true ⦄ := by
  have a := h.variances (rowOf d).v₁ (by simp)
  have b := h.variances (rowOf d).v₂ (by simp)
  obtain ⟨-, s1, s2⟩ := h.reserve
  have smooth : params.Format.smoothing d.format ⦃ c => c.val = (rowOf d).smooth ∧ (c.val = 1183 ∨ c.val = 941) ⦄ := by
    simp only [rowOf]
    cases d.format <;> exact (spec_ok _).2 (by decide)
  unfold key.reserved
  step with two_spec d h as ⟨v, e1, e2⟩
  obtain ⟨e11, e12⟩ := Prod.ext_iff.1 e1
  obtain ⟨e21, e22⟩ := Prod.ext_iff.1 e2
  dsimp only at e11 e12 e21 e22
  step with smooth as ⟨c, ec, c2⟩
  rw [← ec] at s1
  simp only [lift, bind_tc_ok, key.SMOOTHING]
  step as ⟨m, em⟩
  have em : m.val = 1200 ^ 2 := by rw [em]; rfl
  have wm := wide m
  step as ⟨m8, em8⟩
  rw [wm, em] at em8
  step with Mldsa.read_spec v 1#usize (by decide) as ⟨x1, y1, f1⟩
  have e1' : (x1, y1) = v.val[1]! := f1
  have g1 : x1.val = (rowOf d).v₂.1 := by rw [← e21, ← show _ = v.val[1]! from f1]
  have f1 : y1.val = (rowOf d).v₂.2 := by rw [← e22, ← show _ = v.val[1]! from f1]
  have wy := wide y1
  have wx := wide x1
  step as ⟨p, ep⟩
  step with Mldsa.read_spec v 1#usize (by decide) as ⟨x2, y2, f2⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (f2.trans e1'.symm)
  rw [if_pos (by scalar_tac)]
  have wc := wide c
  step as ⟨n, en⟩
  step as ⟨n1, en1⟩
  rw [wc, en] at en1
  step as ⟨n2, en2⟩
  · rcases c2 with c2 | c2 <;> rw [en1, wc, c2] <;> scalar_tac
  · rcases c2 with c2 | c2 <;> rw [en1, wc, c2] <;> scalar_tac
  rw [wc, en1] at en2
  step with Mldsa.read_spec v 0#usize (by decide) as ⟨x0, y0, f0⟩
  have e0' : (x0, y0) = v.val[0]! := f0
  have g0 : x0.val = (rowOf d).v₁.1 := by rw [← e11, ← show _ = v.val[0]! from f0]
  have f0 : y0.val = (rowOf d).v₁.2 := by rw [← e12, ← show _ = v.val[0]! from f0]
  have wy := wide y0
  have wx := wide x0
  rcases c2 with c2 | c2 <;> rw [c2] at en2 s1 <;> (
    step as ⟨q, eq⟩
    step with Mldsa.read_spec v 0#usize (by decide) as ⟨x3, y3, f3⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (f3.trans e0'.symm)
    scalar_tac)
theorem design_spec [Ext] (row : params.Row) (d : params.Derived) (h : (rowOf d).In) (rest : key.Rest) :
    key.fit row d rest ⦃ r => told r = designed row d rest ⦄ := by
  unfold key.fit designed
  step with KeyCheck.sized_spec row d rest as ⟨b, hb⟩
  split <;> rename_i c
  · step with reserved_spec d h as ⟨b, eb⟩
    rw [if_pos eb, if_pos (hb.1 c)]; exact fit_spec d h rest
  · rw [if_neg fun x => c (hb.2 x)]; exact (spec_ok _).2 rfl
theorem computes : Computes := fun d rest h => ⟨fit_spec d h rest, program_spec d h rest, fun row => design_spec row d h rest⟩
theorem tests : Tests := by
  intro _ row d rest h
  obtain ⟨r, e, t⟩ := spec_imp_exists (design_spec row d h rest)
  rw [← t]
  unfold key.test
  rw [e]
  match r with
  | .Ok (κ, g) => exact ⟨κ, rfl, by simp [core.result.Result.Insts.CoreOpsTry.branch, pure]⟩
  | .Err _ => simp [told, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

end Refine.Glaze.Listed

import Graupel.Flat.Tamper.Proof.RowCore
open Common.Hop
/-! # Flat Graupel after a choice and a change: the table becomes uniform, at the price of the two problems -/
noncomputable section
namespace Graupel.Flat.Tamper.Stages
open Classical Function Common
open Graupel.Proof.Sign (Caps)
open Graupel.IdealKeygen (half samples_eq half_add)
open Graupel.Flat.Signer hiding late drawn Named early Rows Parts
open Graupel.Flat.Signer.Routes hiding route cells route_eq lazy_cells won table opening_table circular_table table_le_one
  opening_asks circular_asks table_ratio
open Graupel.Seed hiding dealt
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk
variable {G : Drawing} (K : Caps) (B : Published → Both G.X)

/-! ## The two problems, for any errors that fit the rows -/
theorem opening_asks : Asks ((toOpening G K).run B ()) 1 := by
  refine tabled_asks K B _ _ ?_
  exact fun _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩
theorem circular_asks (rests) : Asks ((toCircular G K rests).run B ()) 1 := by
  refine tabled_asks K B _ _ ?_
  exact fun _ => ⟨le_rfl, fun _ _ _ => trivial⟩
theorem arranged {n : PMF openingRows.R} {n' : PMF rowsOk.R} (noise : n.map arrangeOk = n') (b : Bool) (ok : Coefficients)
    (h : rowsOk.R) : (Rows.samples { openingRows with noise := n } b ok 0).map (fun y => (arrangeOk y.1 + h, arrangeOk y.2)) =
      Rows.samples { rowsOk with noise := n' } b ok (h * rowsOk.into ok) := by
  have one := samples_map (T := { openingRows with noise := n }) (T' := { rowsOk with noise := n' }) arrangeHom arrange_onto
    (arrange_mul · ok) noise b 0
  have two : (Rows.samples { rowsOk with noise := n' } b ok 0).map (fun y => (y.1 + h, y.2)) =
      Rows.samples { rowsOk with noise := n' } b ok (0 + h * rowsOk.into ok) := (moved b { rowsOk with noise := n' } ..).symm
  rw [← one, PMF.map_comp, zero_add] at two
  simp only [add_zero, comp_def] at two
  exact two
theorem opening_table {n : PMF openingRows.R} (noise : n.map arrangeOk = G.noiseOk) (b : Bool) :
    (oracleGame 1 openingRows.secret fun ok (_ : Unit) => Rows.samples { openingRows with noise := n } b ok 0).chance
      (fun _ => (toOpening G K).run B ()) = (table K B (mixed G G.seeds b)).toReal := by
  refine (capped_chance _ _ (opening_asks K B)).trans
    ((asked_tabled K B _ _ _ _ (fun ok k => (partsOf sparseTernary).bind fun S => (unif rowsSk.R).bind fun a =>
      (Rows.samples { openingRows with noise := n } b ok 0).map fun y => ((a, arrangeOk y.1 + payloadOkMoved k.g), S, a, y.2))
    fun s k f => ?_).trans (congrArg _ (congrArg _ (funext₂ fun k seed => ?_))))
  · simp only [Hop.via_bind, Hop.via_pure, Routes.via_sample, Routes.via_call, LawfulMonad.bind_assoc, LawfulMonad.pure_bind,
      Routes.lazy_sample, avg_then, avg_map, comp_def]
  let L (S a) (u : rowsOk.R) : Law G.X := fun c => (gammas (G.coset c) k.s).bind fun γ => ((G.seeds c).bind fun w =>
    (Rows.body { rowsSk with noise := G.noiseSk } a (S, w) (payloadSk (S, w) k.s γ)).bind fun b => .pure
      (seedOf (S, w), b, u + (payloadOkKey (S, w) k.s.1 + payloadOkLock k.g))).map fun y => settled y.2 k γ y.1
  have e (ok S a) := congrArg (avg · fun y => won K B k seed (a, y.1) (L S a y.2))
    ((arranged noise b ok (payloadOkMoved k.g)).trans (samples_eq ..))
  simp only [avg_then, avg_map, comp_def] at e ⊢
  refine (congrArg _ (funext fun ok => congrArg _ (funext fun S => congrArg _ (funext fun a => e ok S a)))).trans ?_
  simp only [avg_comm _ (unif rowsSk.R), avg_comm (partsOf sparseTernary) (unif rowsOk.R),
    avg_comm (coefficientsOf ternary) (unif rowsOk.R), won_avg]
  refine congrArg _ (funext fun a => congrArg _ (funext fun a' => congrArg _ (funext fun c => (PMF.bind_comm ..).trans ?_)))
  refine congrArg _ (funext fun S => congrArg _ (funext fun ok => (PMF.bind_comm ..).trans (congrArg _ (funext fun γ => ?_))))
  simp only [PMF.map_bind, PMF.pure_map]
  refine (PMF.bind_comm ..).trans (congrArg _ (funext fun w => (PMF.bind_comm ..).trans (congrArg _ (funext fun b => ?_))))
  rw [payloadOk, add_comm _ (_ * _), ← half_add, PMF.map_comp]
  rfl
variable (G) in
/-- Real or uniform rows under sk, and uniform rows under ok. -/
def upper (n : PMF circularRows.R) (rests : G.X → PMF (Fin 3 → Parts)) (real : Bool) (k : Holder) (a : Bodies) : Law G.X := fun c =>
  (partsOf sparseTernary).bind fun S => (unif rowsOk.R).bind fun b' => (gammas (G.coset c) k.s).bind fun γ => (rests c).bind fun v =>
    (half { circularRows with noise := n } real a.1 S (payloadSk (S, 0) 0 0)).map fun u =>
      settled (u + payloadSk (0, v) k.s γ, b') k γ (seedOf (0, v))
theorem circular_table (n : PMF circularRows.R) (rests) (b : Bool) :
    (oracleGame 1 circularRows.secret fun sk (_ : Unit) =>
      Rows.samples { circularRows with noise := n } b sk (payloadSk (sk, 0) 0 0)).chance
      (fun _ => (toCircular G K rests).run B ()) = (table K B (upper G n rests b)).toReal := by
  refine (capped_chance _ _ (circular_asks K B rests)).trans ((asked_tabled K B _ _ _ _
    (fun S _ => (Rows.samples { circularRows with noise := n } b S (payloadSk (S, 0) 0 0)).bind fun y =>
      (unif (rowsOk.R × rowsOk.R)).map fun r => ((y.1, r.1), y.2, r.2))
    fun s k f => ?_).trans (congrArg _ (congrArg _ (funext₂ fun k seed => ?_))))
  · simp only [Hop.via_bind, Hop.via_pure, Routes.via_sample, Routes.via_call, LawfulMonad.bind_assoc, LawfulMonad.pure_bind,
      Routes.lazy_sample, avg_then, avg_map, comp_def]
  simp only [samples_eq, avg_then, avg_map, comp_def, avg_prod (α := rowsOk.R), PMF.map_comp]
  simp only [avg_comm (partsOf sparseTernary) (unif rowsSk.R), won_avg]
  refine congrArg _ (funext fun a => (congrArg _ (funext fun S => avg_comm ..)).trans ((avg_comm ..).trans ?_))
  simp only [won_avg]
  refine congrArg _ (funext fun a' => congrArg _ (funext fun c => congrArg _ (funext fun S => (PMF.bind_comm ..).trans ?_)))
  exact congrArg _ (funext fun b' => (PMF.bind_comm ..).trans (congrArg _ (funext fun γ => PMF.bind_comm ..)))
section
variable {n : PMF circularRows.R}
  (split : n = Seed.narrow.bind fun e => G.noiseSk.map (· + fun i => RingSk.reduce _ (RingSk.element (placed e i))))
include split
theorem body_split (a S v s γ) : (Seed.narrow.bind fun e =>
      Rows.body { rowsSk with noise := G.noiseSk } a (S, Seed.joined v e) (payloadSk (S, Seed.joined v e) s γ)) =
    (Rows.body { circularRows with noise := n } a S (payloadSk (S, 0) 0 0)).map (· + payloadSk (0, v) s γ) := by
  unfold Rows.body
  rw [split]
  simp only [PMF.map_bind, PMF.map_comp]
  refine congrArg _ (funext fun e => congrArg (PMF.map · _) (funext fun n => ?_))
  show -(a * rowsSk.into (S, 0)) + n + payloadSk (S, Seed.joined v e) s γ =
    -(a * rowsSk.into (S, 0)) + (n + fun i => RingSk.reduce _ (RingSk.element (placed e i))) + payloadSk (S, 0) 0 0 + payloadSk (0, v) s γ
  rw [pay_joined, pay_split]; abel
theorem mixed_upper (rests : G.X → PMF (Fin 3 → Parts)) :
    mixed G (fun c => (rests c).bind fun v => Seed.narrow.map (Seed.joined v)) false = upper G n rests true := by
  funext k a c
  simp only [mixed, upper, half, Bool.false_eq_true, if_false, if_true, PMF.bind_const]
  refine congrArg _ (funext fun S => Eq.trans ?_ (PMF.bind_comm ..))
  refine congrArg _ (funext fun γ => Eq.trans ?_ (PMF.bind_comm ..))
  refine (PMF.bind_bind ..).trans (congrArg _ (funext fun v => (PMF.bind_map ..).trans ?_))
  have e := congrArg (PMF.bind · fun b => (unif rowsOk.R).map fun b' => settled (b, b') k γ (seedOf (0, v)))
    (body_split split a.1 S v k.s γ)
  simp only [PMF.bind_bind, PMF.bind_map] at e
  refine Eq.trans (congrArg _ (funext fun e => ?_)) (e.trans (PMF.bind_comm ..))
  exact congrArg (fun K => PMF.bind _ fun b => PMF.map (fun b' => settled (b, b') k γ K) _) (key_joined S v e)
end
/-- Uniform rows hide the payloads. -/
theorem upper_blind (n rests) : upper G n rests false = blind G fun c => (rests c).map fun v => seedOf (0, v) := by
  funext k a c
  refine ext_mean fun g => ?_
  simp only [upper, blind, half, Bool.false_eq_true, if_false, mean_bind, mean_map, mean_const]
  refine Eq.trans (congrArg _ (funext fun b' => congrArg _ (funext fun γ => congrArg _ (funext fun v =>
    mean_unif_congr (Equiv.addRight _) fun u => g (settled (u, b') k γ (seedOf (0, v))))))) ?_
  simp only [mean_comm _ (unif rowsSk.R)]

theorem exact_le {s o₁ o₂ c₁ c₂ k e f : ℝ} (f1 : 1 ≤ f) (k0 : 0 ≤ k) (e0 : 0 ≤ e) (a : s = o₁) (b : o₂ = c₁) (c : c₂ = k) :
    s ≤ f * (k + (|o₁ - o₂| + |c₁ - c₂| + e)) := by
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) f1)
  linarith [le_abs_self (o₁ - o₂), le_abs_self (c₁ - c₂)]
section
variable (B : Published → Both ideal.X)
theorem narrow_opening (b) : (Tamper.narrow.opening b).chance (fun _ => (toOpening ideal K).run B ()) =
    (table K B (mixed ideal ideal.seeds b)).toReal := opening_table (G := ideal) K B IdealKeygen.arrange_noise b
theorem narrow_circular (b) : (Tamper.narrow.circular b).chance (fun _ => (toCircular ideal K Tamper.narrow.rests).run B ()) =
    (table K B (upper ideal IdealKeygen.circularRows.noise IdealKeygen.Choice.seeds b)).toReal :=
  circular_table (G := ideal) K B IdealKeygen.circularRows.noise IdealKeygen.Choice.seeds b
theorem narrow_mixed : mixed ideal ideal.seeds false = upper ideal IdealKeygen.circularRows.noise IdealKeygen.Choice.seeds true :=
  (congrArg (mixed ideal · false) (funext fun _ => rfl)).trans
    (mixed_upper (G := ideal) IdealKeygen.noise_split IdealKeygen.Choice.seeds)
theorem narrow_blind : upper ideal IdealKeygen.circularRows.noise IdealKeygen.Choice.seeds false = blind ideal fun _ => unif _ :=
  (upper_blind ..).trans (congrArg (blind ideal) (funext IdealKeygen.Choice.uniform))
end
set_option exponentiation.threshold 1480 in
theorem _root_.Graupel.Flat.Tamper.narrow_holds : Rows Tamper.narrow := fun K name B => by
  refine exact_le (one_le_pow₀ (le_add_of_nonneg_right (by positivity))) ENNReal.toReal_nonneg (by positivity) ?_ ?_ ?_
  · rw [sign_eq, narrow_opening]
  · rw [narrow_opening, narrow_circular, narrow_mixed]
  · rw [narrow_circular, narrow_blind, blind_core]
theorem dealt_seeds : rowsSk.secret.map (·.2) = Seed.dealt := ext_mean fun g => by
  simp only [skSecrets, mean_bind', mean_map, mean_pure', mean_const]
theorem table_ratio {c : ℝ} (c0 : 0 ≤ c) {p p' : PMF (Fin 3 → Parts)} (h : RatioLe (.ofReal c) p p')
    (law : (Fin 3 → Parts) → Holder → Bodies → Law G.X) : (table K B fun k a x => p.bind (law · k a x)).toReal ≤
      c * (table K B fun k a x => p'.bind (law · k a x)).toReal := by
  rw [← ENNReal.toReal_ofReal c0, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (table_le_one ..))) ?_
  rw [← table_avg, ← table_avg]
  exact mean_law_le h _
theorem mixed_bind (p : PMF (Fin 3 → Parts)) (b) : mixed G (fun _ => p) b = fun k a x => p.bind fun w => mixed G (fun _ => .pure w) b k a x := by
  funext k a c
  simp only [mixed, PMF.pure_bind, PMF.bind_comm p]
theorem blind_bind {β : Type} (p : PMF β) (f : β → GeneratorSeed) :
    blind G (fun _ => p.map f) = fun k a x => p.bind fun w => blind G (fun _ => .pure (f w)) k a x := by
  funext k a c
  simp only [blind, PMF.pure_map, PMF.bind_comm p, PMF.map_comp]
  rfl
set_option exponentiation.threshold 1480 in
theorem _root_.Graupel.Flat.Tamper.wide_holds : Rows wide := fun K name B => by
  have fin (law) : table K B law ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (table_le_one ..)
  have o (b) : (wide.opening b).chance _ = _ := (opening_table (G := Tamper.dealt) K B arrange_noise b).trans
    (congrArg (fun p => (table K B (mixed Tamper.dealt (fun _ => p) b)).toReal) dealt_seeds)
  have c (b) : (wide.circular b).chance (fun _ => (toCircular Tamper.dealt K wide.rests).run B ()) = _ :=
    circular_table (G := Tamper.dealt) K B circularRows.noise (fun _ => seedRest) b
  have m : mixed Tamper.dealt (fun _ => Seed.summed) false = _ := mixed_upper (G := Tamper.dealt) noise_split fun _ => seedRest
  have real := table_ratio K B (by positivity) ratio.1 fun w => mixed Tamper.dealt (fun _ => .pure w) false
  have ideal := table_ratio K B (by positivity) ratio.2 fun w => blind Tamper.dealt fun _ => .pure (seedOf (0, w))
  have keys : Seed.summed.map (fun w => seedOf (0, w)) = seedRest.map fun v => seedOf (0, v) := ext_mean fun g => by
    simp only [Seed.summed, mean_bind, mean_map, key_joined, mean_const]
  have given : Seed.dealt.map (fun w => seedOf (0, w)) = (skSecrets 284.3).map seedOf := by rw [← dealt_seeds, PMF.map_comp]; rfl
  have near := avg_le_of_sets Proof.Rows.one_held.1 fun S => table_le_one K B (blind Tamper.dealt fun _ => .pure S)
  rw [table_avg, table_avg, ← blind_bind (f := fun S => S), ← blind_bind (f := fun S => S)] at near
  have mid (p : PMF GeneratorSeed) : p.map (fun S => S) = p := PMF.map_id p
  rw [mid, mid] at near
  have seed := toReal_le_add_ofReal (fin _) (by positivity) near
  rw [blind_core, Real.rpow_neg zero_le_two, show (1480 : ℝ) = (1480 : ℕ) by norm_num, Real.rpow_natCast, ← one_div] at seed
  rw [← mixed_bind, ← mixed_bind, m, ← o false, ← c true] at real
  rw [← blind_bind, ← blind_bind, keys, given, ← upper_blind circularRows.noise, ← c false] at ideal
  have top : (sign Tamper.dealt K name).chance B = _ := (sign_eq K B name).trans ((congrArg
    (fun p => (table K B (mixed Tamper.dealt (fun _ => p) true)).toReal) dealt_seeds).trans (o true).symm)
  rw [top, advantage, advantage, splitFactor]
  generalize (wide.opening true).chance _ = o₁, (wide.opening false).chance _ = o₂, (wide.circular true).chance _ = c₁,
    (wide.circular false).chance _ = c₂ at *
  have a := le_abs_self (o₁ - o₂); have b := le_abs_self (c₁ - c₂); have a0 := abs_nonneg (o₁ - o₂); have b0 := abs_nonneg (c₁ - c₂)
  have c : (1 : ℝ) ≤ 1 + 1 / 2 ^ 126 := le_add_of_nonneg_right (by positivity)
  generalize (1 + 1 / 2 ^ 126 : ℝ) = c' at *
  generalize (1 / 2 ^ 1480 : ℝ) = e at *
  nlinarith [mul_le_mul_of_nonneg_left ideal (zero_le_one.trans c), mul_le_mul_of_nonneg_left seed (sq_nonneg c'),
    mul_le_mul_of_nonneg_left b (zero_le_one.trans c), mul_nonneg a0 (sub_nonneg.2 (one_le_pow₀ (n := 2) c)),
    mul_nonneg b0 (mul_nonneg (zero_le_one.trans c) (sub_nonneg.2 c))]
end Graupel.Flat.Tamper.Stages

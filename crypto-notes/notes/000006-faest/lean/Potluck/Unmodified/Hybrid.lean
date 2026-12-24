import Potluck.Unmodified.Sign
/-! Running the simulator against a signer, the hybrid argument over `H₃`, and query counts. -/
namespace Faest.Unmodified
open Prog hiding pure bind
open Thr
variable {C : Ctx} {α β : Type} (H : Query → C.Ans)

theorem ex_congr (p : Prog C.O α) {f g : α → Rat} (h : ∀ a, f a = g a) : ex H p f = ex H p g := congrArg _ (funext h)

theorem lift_inPrf (real) (p : Prog C.O α) : (inPrf C p).lift (world C real) = p := by
  rw [inPrf, lift_lift]; exact lift_id p

def W (real : Bool) (D : Prog (PrfSig C) α) (f : α → Rat) : Rat := ex H (D.lift (world C real)) f

theorem W_unif (real n) (k : Fin (n + 1) → Prog (PrfSig C) α) (f) : W H real (.unif n k) f = avg fun i => W H real (k i) f :=
  ex_unif ..
theorem W_query (real q) (k : _ → Prog (PrfSig C) α) (f) :
    W H real (.query q k) f = ex H (world C real q) fun r => W H real (k r) f := ex_bind ..
theorem W_local (real) (p : Prog C.O β) (k : β → Prog (PrfSig C) α) (f) :
    W H real ((inPrf C p).bind k) f = ex H p fun r => W H real (k r) f := by
  simp only [W, lift_bind, lift_inPrf, ex_bind]
theorem W_in (real) (p : Prog C.O α) (f) : W H real (inPrf C p) f = ex H p f := by rw [W, lift_inPrf]

theorem hybrid_zero (D : Prog (PrfSig C) α) (f) : W H false (hybrid C D 0) f = W H false D f := by
  induction D with
  | pure a => rfl
  | unif n k ih => simp only [hybrid, W_unif, ih]
  | query q k ih =>
    cases q <;> rw [hybrid, W_query, W_query] <;> refine ex_congr H _ fun r => ?_
    · exact ih r
    · exact W_in ..

theorem hybrid_step (D : Prog (PrfSig C) α) (f j) : W H true (hybrid C D j) f = W H false (hybrid C D (j + 1)) f := by
  induction D generalizing j with
  | pure a => simp only [hybrid, W, lift_pure]
  | unif n k ih => simp only [hybrid, W_unif, ih]
  | query q k ih =>
    cases q with
    | ro q => rw [hybrid, hybrid, W_query, W_query]; exact ex_congr H _ fun r => ih r j
    | prf x =>
      cases j with
      | zero => rw [hybrid, hybrid, W_query, W_local]; exact ex_congr H _ fun r => (W_in ..).trans (hybrid_zero H _ f).symm
      | succ j => rw [hybrid, hybrid, W_local, W_local]; exact ex_congr H _ fun r => ih r j

theorem hybrid_last (D : Prog (PrfSig C) α) (f n) (h : D.AtMost PrfQ.isPrf n) : W H false (hybrid C D n) f = W H true D f := by
  induction D generalizing n with
  | pure a => simp only [hybrid, W, lift_pure]
  | unif m k ih => simp only [hybrid, W_unif]; exact avg_congr fun i => ih i n (h i)
  | query q k ih =>
    obtain ⟨h1, h2⟩ := atMost_query.1 h
    cases q with
    | ro q => rw [hybrid, W_query, W_query]; exact ex_congr H _ fun r => ih r n (h2 r)
    | prf x =>
      cases n with
      | zero => cases h1 rfl
      | succ j => rw [hybrid, W_local, W_query]; exact ex_congr H _ fun r => ih r j (h2 r)

theorem hybrid_sum (D : Prog (PrfSig C) Bool) {n} (h : D.AtMost PrfQ.isPrf n) :
    probWith H (D.lift (world C false)) = probWith H (D.lift (world C true)) + Ctx.sumTo n fun j => advPrf C H (hybrid C D j) := by
  have e (real) (D : Prog (PrfSig C) Bool) : probWith H (D.lift (world C real)) = W H real D fun b => ind (b = true) := probWith_eq ..
  simp only [advPrf, e, hybrid_step]
  rw [← hybrid_last H D _ n h, ← hybrid_zero]
  suffices ∀ (a : Nat → Rat) n, a 0 = a n + Ctx.sumTo n fun j => a j - a (j + 1) from this (fun j => W H false (hybrid C D j) _) n
  clear e h
  intro a n
  induction n with
  | zero => simp [Ctx.sumTo, Rat.add_zero]
  | succ n ih => simp [Ctx.sumTo, List.range_succ] at ih ⊢; grind

/-! ## The simulator against a signer -/

variable (k : C.Key) (pk : PK C.P)

def R (real : Bool) (P : Prog (SimSig C) α) (l : Log) (f : α × Log → Rat) : Rat :=
  W H real (P.simulate (record C (fun q => ask (S := PrfSig C) (.ro q)) (prfSign C k pk)) l) f

theorem W_bind (real) (p : Prog (PrfSig C) β) (g : β → Prog (PrfSig C) α) (f) :
    W H real (p.bind g) f = W H real p fun r => W H real (g r) f := by simp only [W, lift_bind, ex_bind]

theorem R_pure (real) (a : α) (l f) : R H k pk real (.pure a) l f = f (a, l) := rfl
theorem R_unif (real n) (c : Fin (n + 1) → Prog (SimSig C) α) (l f) :
    R H k pk real (.unif n c) l f = avg fun i => R H k pk real (c i) l f := W_unif ..
theorem R_bind (real) (p : Prog (SimSig C) β) (g : β → Prog (SimSig C) α) (l f) :
    R H k pk real (p.bind g) l f = R H k pk real p l fun r => R H k pk real (g r.1) r.2 f := by
  simp only [R, simulate_bind, W_bind]
theorem R_in (real) (p : Prog C.O α) (l f) : R H k pk real (inSim C p) l f = ex H p fun a => f (a, l) := by
  induction p with
  | pure a => rfl
  | unif n c ih => rw [inSim, lift_unif, R_unif, ex_unif]; exact avg_congr ih
  | query q c ih => exact ih (H q)
theorem R_sign (real b msg l f) : R H k pk real (ask (S := SimSig C) (.sign b msg)) l f =
    W H real (prfSign C k pk b msg) fun σ => f (σ, (msg, σ) :: l) := by
  rw [R, simulate_ask, record, W_bind]; rfl

theorem W_run (real msg f) : W H real (prfSign C k pk true msg) f =
    ex H (world C real (.prf (C.skPrefix pk.x ++ toBits k ++ toBits (val H (C.digest pk msg))))) fun t =>
      f ((val H (signWith C k pk (val H (C.digest pk msg)) t)).2.map Signature.toBits) := by
  have e (x) : lift (α := Coins C) (world C real) (ask (S := PrfSig C) (.prf x)) = world C real (.prf x) :=
    lift_ask (S := PrfSig C) (world C real) (.prf x)
  simp only [prfSign, bind_eq, pure_eq, W, lift_bind, lift_inPrf, e, lift_pure, ex_bind, ex_pure,
    ex_val H (noCoin_digest C pk msg), ex_val H (nc_signWith _ _ _ _)]

theorem W_real (b msg f) : W H true (prfSign C k pk b msg) f = ex H (C.signBits false k pk msg) f := by
  cases b
  · rw [prfSign, W_in]
  rw [W_run]
  simp only [world, ite_true, Ctx.signBits, Ctx.pickRho, Bool.false_eq_true, ite_false, sign_eq, bind_eq, pure_eq, ex_bind, ex_pure,
    ex_val H (noCoin_digest C pk msg), ex_val H (nc_signWith _ _ _ _), Ctx.zH3]

theorem R_wire (P : Prog (SimSig C) α) (l) (f : (α × Log) × Log → Rat) :
    ex H ((P.simulate (record C (fun q => ask (S := C.WSig) (.ro q)) fun _ msg => ask (S := C.WSig) (.sign msg)) l).simulate
      (C.wireOracles false k pk) l) f = R H k pk true P l fun r => f (r, r.2) := by
  induction P generalizing l with
  | pure a => rfl
  | unif n c ih => simp only [simulate_unif, ex_unif, R_unif, ih]
  | query q c ih =>
    cases q with
    | ro q => exact ih (H q) l
    | sign b msg =>
      have r := R_bind H k pk true (ask (S := SimSig C) (.sign b msg)) c l fun r => f (r, r.2)
      refine Eq.trans ?_ r.symm
      rw [R_sign, W_real, simulate_query, record]
      simp only [ask, query_bind, pure_bind', simulate_query]
      rw [Ctx.wireOracles]
      simp only [ex_bind, ex_pure]
      exact ex_congr H _ fun σ => ih σ _

variable {G : Group} (corrupt : List G.Party)

theorem experiment_eq (H : Query → G.C.Ans) (real strong A) : probWith H ((experiment corrupt strong A).lift (world G.C real)) =
    ex H G.C.keyGen fun kp => R H kp.1 kp.2 real (simulated corrupt A kp.2) [] fun r =>
      ex H (forged G.C strong kp.2 (pick r.1 r.2) r.2) fun b => ind (b = true) := by
  simp only [probWith_eq, experiment, bind_eq, R, W, lift_bind, lift_inPrf, ex_bind]

theorem cma_eq (H : Query → G.C.Ans) (strong A) :
    probWith H (cmaGame G.C strong (reduction corrupt A)) = probWith H ((experiment corrupt strong A).lift (world G.C true)) := by
  rw [experiment_eq]
  simp only [probWith_eq, cmaGame, reduction, bind_eq, pure_eq, simulate_bind, simulate_pure, ex_bind, ex_pure, R_wire]

/-! ## Counts -/

theorem zero_then {S : Sig} {p : S.Q → Bool} {a : Prog S α} {f : α → Prog S β} {n} (h : a.AtMost p 0) (hf : ∀ x, (f x).AtMost p n) :
    (a.bind f).AtMost p n := (h.bind hf).mono (by omega)

theorem inPrf_zero (p : Prog C.O α) : (inPrf C p).AtMost PrfQ.isPrf 0 :=
  atMost_lift_zero (fun q => atMost_ask (S := PrfSig C) (p := PrfQ.isPrf) (.ro q)) p

theorem hybrid_one (D : Prog (PrfSig C) α) (j) : (hybrid C D j).AtMost PrfQ.isPrf 1 := by
  induction D generalizing j with
  | pure a => trivial
  | unif n k ih => exact fun i => ih i j
  | query q k ih =>
    cases q with
    | ro q => rw [hybrid]; exact atMost_query.2 ⟨nofun, fun r => ih r j⟩
    | prf x =>
      cases j <;> rw [hybrid]
      · exact atMost_query.2 ⟨fun _ => Nat.le_refl _, fun r => inPrf_zero _⟩
      · exact zero_then (inPrf_zero _) fun r => ih r _

/-- Requests for runs and, if `owner`, for the owner. -/
def counted (owner : Bool) : SimQ → Bool | .ro _ => false | .sign b _ => b || owner

theorem simulated_count (owner : Bool) {p : Call G → Bool} (h1 : ∀ m, p (.sign m) = owner) (h2 : ∀ Q m x, p (.run Q m x) = true)
    {A : Forger G} {n} (hA : ∀ pk x, (A pk x).AtMost p n) (pk) : (simulated corrupt A pk).AtMost (counted owner) n := by
  have z {α} (p : Prog G.C.O α) : (inSim G.C p).AtMost (counted owner) 0 :=
    atMost_lift_zero (fun q => atMost_ask (S := SimSig G.C) (p := counted owner) (.ro q)) p
  simp only [simulated, bind_eq]
  refine zero_then (z _) fun a => AtMost.lift (p := p) (fun q => ?_) (hA _ _)
  cases q with
  | ro q => exact (atMost_ask (S := SimSig G.C) (p := counted owner) (.ro q)).mono (Nat.zero_le _)
  | sign m => rw [h1]; exact atMost_ask (S := SimSig G.C) (p := counted owner) (.sign false m)
  | run Q m x =>
    simp only [h2, ite_true, simulator, bind_eq, pure_eq]
    refine zero_then (z _) fun mu => ?_
    split
    · trivial
    split
    · exact AtMost.bind (n := 1) (m := 0) (atMost_ask (S := SimSig G.C) (p := counted owner) (.sign true _)) fun _ => z _
    · exact (z _).mono (Nat.zero_le _)

theorem record_count {S : Sig} {p : S.Q → Bool} {ro sign} {owner} (h1 : ∀ q, AtMost p (ro q) 0)
    (h2 : ∀ b m, AtMost p (sign b m) (if b || owner then 1 else 0)) {P : Prog (SimSig C) α} {n} (h : P.AtMost (counted owner) n) (l) :
    (P.simulate (record C ro sign) l).AtMost p n := by
  refine (atMost_simulate₂ (c₁ := 1) (c₂ := 0) (fun q l => ?_) h (atMost_false P 0) l).mono (by omega)
  cases q with
  | ro q => exact (h1 q).map _
  | sign b m => exact (h2 b m).map _

theorem experiment_count {A : Forger G} {n} (hA : ∀ pk x, (A pk x).AtMost Call.isRun n) (strong) :
    (experiment corrupt strong A).AtMost PrfQ.isPrf n := by
  simp only [experiment, bind_eq]
  refine zero_then (inPrf_zero _) fun kp => AtMost.bind (m := 0) ?_ fun _ => inPrf_zero _
  refine record_count (fun q => atMost_ask (S := PrfSig G.C) (p := PrfQ.isPrf) (.ro q)) (fun b m => ?_)
    (simulated_count corrupt false (fun _ => rfl) (fun _ _ _ => rfl) hA _) _
  cases b <;> simp only [prfSign, bind_eq, pure_eq, Bool.or_false, ite_true, Bool.false_eq_true, ite_false]
  · exact inPrf_zero _
  · exact zero_then (inPrf_zero _) fun _ => AtMost.bind (n := 1) (m := 0)
      (atMost_ask (S := PrfSig G.C) (p := PrfQ.isPrf) (.prf _)) fun _ => AtMost.map (inPrf_zero _) _

theorem directResources : DirectResources := fun G corrupt A => by
  refine ⟨fun n hA pk => ?_, fun _ _ => hybrid_one _ _⟩
  simp only [reduction, bind_eq, pure_eq]
  refine AtMost.map (record_count (fun q => atMost_ask (S := G.C.WSig) (p := Ctx.WQ.isSign) (.ro q)) (fun b m => ?_)
    (simulated_count corrupt true (fun _ => rfl) (fun _ _ _ => rfl) hA _) _) _
  rw [Bool.or_true]; exact atMost_ask (S := G.C.WSig) (p := Ctx.WQ.isSign) (.sign m)

end Faest.Unmodified

import Graupel.Proof.IdealKeygen.RowCounts
import Graupel.Proof.IdealKeygen.RowLaws
import Graupel.Proof.IdealKeygen.Stages
open Common.Hop
/-! # Graupel after the ideal key generation: the table becomes uniform, at the price of the two problems and no factor -/
noncomputable section
namespace Graupel.IdealKeygen
open Classical Function Common Graupel.Proof Graupel.Proof.Sign Graupel.Proof.Sign.Table
open Graupel (Key)
open Graupel.Proof.Two.Sign (holder)
open Graupel.Proof.Two.Sign.Table (avg_holder)
open Graupel.Tamper (Near any mm mb bm)
open Graupel.Release (noting noting_eq noted Freed core_noted)
open Graupel.Seed
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk

abbrev Shift := GeneratorSeed × Near
abbrev Law := Choice → PMF (Bodies × Next Shift)
variable (B : Public engine.toEngine → Both engine Shift Choice Bodies)
/-- The chance of a win for the holder k and the halves c1 in a, where law gives the reply to the choice. -/
def won (rho seed : Key) (A : Mat) (k : Holder) (a : Bodies) (law : Law) : ℝ≥0∞ :=
  value caps engine (cells ⟨rho, seed, A, a.1, a.2⟩) (B ⟨rho, k.T, seed, 0, 0⟩) law
def spread (G : Key → Key → Mat → Holder → ℝ≥0∞) : ℝ≥0∞ :=
  avg (unif Key) fun rho => avg (unif Key) fun seed => avg (unif Mat) fun A => avg (holder engine rho A) (G rho seed A)
def table (law : Holder → Bodies → Law) : ℝ := (spread fun rho seed A k =>
  avg (unif rowsSk.R) fun a => avg (unif rowsOk.R) fun a' => won B rho seed A k (a, a') (law k (a, a'))).toReal
/-- The reply, with the holder and the seed that the change moves. -/
def settled (b : Bodies) (k : Holder) (γ : Gamma) (K : GeneratorSeed) : Bodies × Next Shift :=
  (b, fun d => .pure (Tamper.shifted d ({ k with γ }, K)))
theorem won_avg {β : Type} (rho seed A k a) (μ : PMF β) (law : β → Law) :
    avg μ (fun b => won B rho seed A k a (law b)) = won B rho seed A k a fun c => μ.bind (law · c) := value_avg ..
theorem spread_avg {β : Type} (μ : PMF β) (G : β → Key → Key → Mat → Holder → ℝ≥0∞) :
    avg μ (fun b => spread (G b)) = spread fun rho seed A k => avg μ fun b => G b rho seed A k := by
  simp only [spread, Table.avg_comm μ]

/-! ## The laws at the choice -/
/-- Real rows under sk, and real or uniform rows under ok. -/
def mixed (real : Bool) (k : Holder) (a : Bodies) : Law := fun c => (partsOf sparseTernary).bind fun S =>
  (coefficientsOf ternary).bind fun ok => (cutGamma k.s c.centre).bind fun γ => c.values.bind fun w =>
    (narrowSk.body a.1 (S, w) (payloadSk (S, w) k.s γ)).bind fun b =>
      (half narrowOk real a.2 ok (payloadOk (S, w) k.s.1 k.D ok)).map fun b' => settled (b, b') k γ (seedOf (S, w))
theorem low_mean (c : Choice) (a : Bodies) (rho T seed A k) (S : Parts) (e : Fin 3 → Parts) (ok : Coefficients) (g : Bodies × Next Shift → ℝ≥0∞) :
    mean ((c.low ⟨⟨⟨rho, T, seed, 0, 0⟩, A, a.1, a.2⟩, k, (S, e), ok⟩).map fun κ => settled (halves κ) κ.k κ.k.γ (seedOf κ.x)) g =
      mean (cutGamma k.s c.centre) fun γ => mean c.values fun w => mean (narrowSk.body a.1 (S, w) (payloadSk (S, w) k.s γ)) fun b =>
        mean (narrowOk.body a.2 ok (payloadOk (S, w) k.s.1 k.D ok)) fun b' => g (settled (b, b') k γ (seedOf (S, w))) := by
  simp -proj only [Choice.low, Choice.draw, mean_bind', mean_map, mean_pure']
  rfl
/-- Real or uniform rows under sk, and uniform rows under ok. -/
def upper (real : Bool) (k : Holder) (a : Bodies) : Law := fun c => (partsOf sparseTernary).bind fun S =>
  (unif rowsOk.R).bind fun b' => (cutGamma k.s c.centre).bind fun γ => c.seeds.bind fun v =>
    (half circularRows real a.1 S (payloadSk (S, 0) 0 0)).map fun u => settled (u + payloadSk (0, v) k.s γ, b') k γ (seedOf (0, v))
theorem mixed_upper : mixed false = upper true := by
  funext k a c
  simp only [mixed, upper, half, Bool.false_eq_true, if_false, if_true, PMF.bind_const]
  refine congrArg _ (funext fun S => Eq.trans ?_ (PMF.bind_comm ..))
  refine congrArg _ (funext fun γ => Eq.trans ?_ (PMF.bind_comm ..))
  refine (PMF.bind_bind ..).trans (congrArg _ (funext fun v => (PMF.bind_map ..).trans ?_))
  have e := congrArg (PMF.bind · fun b => (unif rowsOk.R).map fun b' => settled (b, b') k γ (seedOf (0, v))) (body_split a.1 S v k.s γ)
  simp only [PMF.bind_bind, PMF.bind_map] at e
  refine Eq.trans (congrArg _ (funext fun e => ?_)) (e.trans (PMF.bind_comm ..))
  exact congrArg (fun K => PMF.bind _ fun b => PMF.map (fun b' => settled (b, b') k γ K) _) (key_joined S v e)

/-! ## The game with the ideal signer -/
theorem lazy_start (E : Two.Sign.Engine) (f : Up.Keys E → Code E Bool) : lazy (Top.dist E) (Two.Up.start E >>= f) (fun _ => none) true =
    avg (unif Key) fun rho => avg (unif Key) fun seed => avg (unif Mat) fun A => avg (holder E rho A) fun k =>
      avg (unif E.main.R) fun a => avg (unif E.sub.R) fun a' => avg E.main.secret fun x => avg E.sub.secret fun x' =>
        avg (E.main.body a x (E.pay x k.s k.γ)) fun b => avg (E.sub.body a' x' (E.fed x k x')) fun b' =>
          lazy (Top.dist E) (f ⟨⟨⟨rho, k.T, seed, b, b'⟩, A, a, a'⟩, k, x, x'⟩) (cells ⟨rho, seed, A, a, a'⟩) true := by
  simp only [Two.Up.start, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, Table.lazy_sample]
  refine congrArg _ (funext fun rho => congrArg _ (funext fun seed => ?_))
  rw [Table.lazy_call _ _ _ rfl]
  refine congrArg _ (funext fun A => ?_)
  rw [Table.lazy_call _ _ _ (by simp [Table.put_ne])]
  refine Eq.trans (congrArg _ (funext fun a => ?_)) (Table.avg_comm (unif E.main.R) ..)
  rw [Table.lazy_call _ _ _ (by simp [Table.put_ne])]
  refine Eq.trans (congrArg _ (funext fun a' => ?_)) (Table.avg_comm (unif E.sub.R) ..)
  simp only [Table.lazy_sample]; rfl
theorem moved_now (t : Holder × GeneratorSeed) (d : Shift) (f : _ → Code engine Bool) (T) :
    lazy (Top.dist engine.toEngine) (pure (Tamper.shifted d t) >>= f) T true =
      avg (.pure (Tamper.shifted d t)) fun r => lazy (Top.dist engine.toEngine) (f r) T true :=
  (avg_pure _ fun r => lazy (Top.dist engine.toEngine) (f r) T true).symm
theorem sign_eq : Game.chance sign B = table B (mixed true) := by
  have run (κ : Up.Keys engine) := run_layer caps engine (I₀ := Unit) (Graupel.Release.sign caps engine) (fun z => call (Sum.inr z)) id
    (fun _ _ => (id_map _).symm) (fun _ _ => rfl) Tamper.shifted (move := fun d s => pure (true, (Tamper.shifted d s.1.1, s.1.2), s.2))
    (fun _ _ => rfl) (first := fun _ => pure (bare κ.table.toPublic, κ, none, fresh engine (κ.k, seedOf κ.x)))
    (fun c : Choice => (fun κ => (halves κ, κ.k, seedOf κ.x)) <$> sample (c.low κ)) κ (κ.k, seedOf κ.x)
    (choose := fun c κ s => (fun κ => (halves κ, s.1, ((κ.k, seedOf κ.x), s.2.1.2), s.2.2)) <$> sample (c.low κ)) (fun _ => rfl)
    (B (bare κ.table.toPublic))
  have one (κ : Up.Keys engine) (p T) : lazy _ (whole caps engine (fun c : Choice => (fun κ => (halves κ, κ.k, seedOf κ.x)) <$> sample (c.low κ))
      (fun k d => pure (Tamper.shifted d k)) p) T true =
      value caps engine T p fun c => (c.low κ).map fun κ => settled (halves κ) κ.k κ.k.γ (seedOf κ.x) :=
    (whole_value p (fun c : Choice => (c.low κ).map fun κ => (halves κ, κ.k, seedOf κ.x)) (fun t d => .pure (Tamper.shifted d t))
      (fun c f T => by rw [bm, Table.lazy_sample, avg_map]; rfl) moved_now).trans (congrArg _ (funext fun c => PMF.map_comp ..))
  refine congrArg ENNReal.toReal ((congrArg (· true) (fixed_aside ..)).trans ?_)
  refine (congrArg (fun p => lazy _ (raise p) _ true) ((bm ..).trans ((bm ..).trans ((bm ..).trans
    ((bind_congr run).trans (Hop.via_bind ..).symm))))).trans ((congrArg (lazy _ · _ true) (raise_lower _)).trans ?_)
  refine (lazy_start ..).trans (congrArg _ (funext fun rho => congrArg _ (funext fun seed => congrArg _ (funext fun A =>
    congrArg _ (funext fun k => congrArg _ (funext fun a => congrArg _ (funext fun a' => ?_)))))))
  refine Eq.trans (b := avg rowsSk.secret fun x => avg rowsOk.secret fun x' =>
    won B rho seed A k (a, a') fun c => (c.low ⟨⟨⟨rho, k.T, seed, 0, 0⟩, A, a, a'⟩, k, x, x'⟩).map fun κ =>
      settled (halves κ) κ.k κ.k.γ (seedOf κ.x)) (congrArg _ (funext fun x => congrArg _ (funext fun x' => ?_))) ?_
  · refine (congrArg _ (funext fun b => (congrArg _ (funext fun b' => ?_)).trans (avg_const ..))).trans (avg_const ..)
    refine (one ..).trans (congrArg _ (funext fun c => ext_mean fun g => ?_))
    simp only [Choice.low, Choice.draw, mean_bind', mean_map, mean_pure']; rfl
  simp only [won_avg]
  refine congrArg _ (funext fun c => ext_mean fun g => ?_)
  simp -proj only [skSecrets, mean_bind, mean_bind', mean_pure']
  refine (congrArg _ (funext fun S => (congrArg _ (funext fun e => congrArg _ (funext fun ok => low_mean c (a, a') ..))).trans (mean_const ..))).trans ?_
  simp -proj only [mixed, half, if_true, mean_bind, mean_map]

/-! ## The two solvers -/
section
variable {Q : Type} {R : Q → Type} (C : Caps) (E : Two.Sign.Engine) (P : Plant E)
abbrev inside (z : Top) : Prog (Q ⊕ Top) (Two R (Top.Ans E)) (z.Ans E) := (route P z).via fun z => call (Sum.inr z)
theorem planted_step (x) (s : Now E) : noting C (planted C E (R := R)) (·.2.1.pk) x (((P, s.1.1), s.1.2), s.2) =
    (fun y => (y.1, ((P, y.2.1.1), y.2.1.2), y.2.2)) <$> (noting C (Sign.signing C E) (·.1.pk) x s).via (inside E P) := by
  simp only [noting_eq, Hop.via_map, via_code, planted_eq, Functor.map_map]
theorem planted_last (a) (s : Now E) : (planted C E (R := R) (P, s.1.1)).forges s.1.1.1.pk a (Graupel.Release.read s) =
    (verdict C E a s).via (inside E P) := by simp only [via_forges, planted_eq]
theorem told (a : (x : Q) → PMF (R x)) (p : Code E Bool) : (p.via (inside E P)).via (Table.tell a) = p.via (route P) := by
  simp only [Table.via_via, Table.via_call, Table.tell, Table.via_self]
end
theorem asked_tabled {Q S τ : Type} {R : Q → Type} (secret : PMF S) (answer : S → (x : Q) → PMF (R x))
    (start : Holder → Prog Q R (Bodies × τ)) (finish) (law : S → Holder → PMF (Bodies × τ)) (h : ∀ s k (f : _ → Code engine Bool),
      lazy (Top.dist engine.toEngine) (((start k).via fun x => sample (answer s x)) >>= f) (fun _ => none) true =
        avg (law s k) fun r => lazy (Top.dist engine.toEngine) (f r) (fun _ => none) true) :
    (Sign.asked secret answer).chance (fun _ => (tabled start finish).run B ()) = (spread fun rho seed A k => avg secret fun s =>
      avg (law s k) fun r => won B rho seed A k r.1 fun c => (cutGamma k.s c.centre).bind fun γ =>
        (finish c { k with γ } r.2).map fun y => settled y.2 k γ y.1).toReal := by
  let μ (k : Holder) (t : τ) (c : Choice) : Code engine (Bodies × Holder × GeneratorSeed) := sample (cutGamma k.s c.centre) >>= fun γ =>
    (fun y => (y.2, { k with γ }, y.1)) <$> sample (finish c { k with γ } t)
  have run (P : Plant engine.toEngine) (k : Holder) (t : τ) (s p) :
      (Prog.serve (tabled start finish).host p (some t, none, ((P, k, 0), .start, ()), .start) >>= fun y =>
        (tabled start finish).last y.1 y.2).via (Table.tell (answer s)) =
        (whole caps engine (μ k t) (fun k d => pure (Tamper.shifted d k)) p).via (route P) := by
    exact (congrArg _ (run_layer caps engine (noted (Reductions.tabled caps engine (R := R) fun _ => pure (0, 0, 0)) id id)
      (inside engine P) (fun s => (((P, s.1.1), s.1.2), s.2)) (planted_step caps engine P) (planted_last caps engine P) Tamper.shifted
      (fun _ _ => rfl) (μ k t) t (k, 0) (fun _ => rfl) p)).trans (told ..)
  rw [← spread_avg]
  refine (asked_aside ..).trans (congrArg _ (congrArg _ (funext fun s => ?_)))
  show lazy (Top.dist engine.toEngine) (Prog.via (R := Two R (Top.Ans engine.toEngine)) (Table.tell (answer s))
    (((fun y => (y.1, some y.2.1, y.2.2)) <$> (sample (unif (Key × Key × Mat)) >>= fun t => sample (holder engine t.1 t.2.2) >>= fun k =>
      (start k).via (fun x => call (Sum.inl x)) >>= fun r => pure ((⟨t.1, k.T, t.2.1, 0, 0⟩ : Public engine.toEngine), r.2, none,
        (((⟨t.1, t.2.1, t.2.2, r.1.1, r.1.2⟩ : Plant engine.toEngine), k, 0), Tries.start, ()), Freed.start))) >>= fun y =>
          (B y.1).serve (tabled start finish).host y.2 >>= fun y => (tabled start finish).last y.1 y.2)) (fun _ => none) true = _
  simp only [bind_map_left, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine (bind_true ..).trans ?_
  simp only [spread, Table.avg_prod]
  refine congrArg _ (funext fun rho => congrArg _ (funext fun seed => congrArg _ (funext fun A =>
    (bind_true ..).trans (congrArg _ (funext fun k => ?_)))))
  refine (congrArg (lazy _ · _ true) (Hop.via_bind _ (Prog.via (R' := Two R _) (fun x => call (Sum.inl x)) (start k)) _)).trans ?_
  simp only [Table.via_via, Table.via_call, Table.tell]
  refine (h ..).trans (congrArg _ (funext fun r => ?_))
  refine (congrArg (lazy _ · _ true) (run ..)).trans ((congrArg (· true) (lazy_cells ..).symm).trans ?_)
  refine (whole_value _ (fun c : Choice => (cutGamma k.s c.centre).bind fun γ => (finish c { k with γ } r.2).map fun y =>
    (y.2, { k with γ }, y.1)) (fun t d => .pure (Tamper.shifted d t)) (fun c f T => ?_) moved_now).trans (congrArg _ (funext fun c => ?_))
  · simp only [μ, LawfulMonad.bind_assoc, bind_map_left, Table.lazy_sample, Table.avg_then, avg_map, comp_def]
  · simp only [PMF.map_bind, PMF.map_comp]; rfl
/-- The reduction to ring-LWE under the opening key is exact. -/
theorem opening_table (b : Bool) : (openingLwe b).chance (fun _ => toOpening.run B ()) = table B (mixed b) := by
  refine (capped_chance _ _ (opening_asks B)).trans ((asked_tabled B _ _ _ _ (fun ok k => (partsOf sparseTernary).bind fun S =>
    (unif rowsSk.R).bind fun a => (openingRows.samples b ok 0).map fun y => ((a, arrangeOk y.1 + payloadOkMoved k.D), S, a, y.2))
    fun s k f => ?_).trans (congrArg _ (congrArg _ (funext₂ fun rho seed => funext₂ fun A k => ?_))))
  · simp only [Hop.via_bind, Hop.via_pure, Table.via_sample, Table.via_call, LawfulMonad.bind_assoc, LawfulMonad.pure_bind,
      Table.lazy_sample, Table.avg_then, avg_map, comp_def]
  let L (S a) (u : rowsOk.R) : Law := fun c => (cutGamma k.s c.centre).bind fun γ => (c.values.bind fun w =>
    (narrowSk.body a (S, w) (payloadSk (S, w) k.s γ)).bind fun b => .pure
      (seedOf (S, w), b, u + (payloadOkKey (S, w) k.s.1 + payloadOkLock k.D))).map fun y => settled y.2 k γ y.1
  have e (ok S a) := congrArg (avg · fun y => won B rho seed A k (a, y.1) (L S a y.2))
    ((arrange_samples b ok (payloadOkMoved k.D)).trans (samples_eq ..))
  simp only [Table.avg_then, avg_map, comp_def] at e ⊢
  refine (congrArg _ (funext fun ok => congrArg _ (funext fun S => congrArg _ (funext fun a => e ok S a)))).trans ?_
  simp only [Table.avg_comm _ (unif rowsSk.R), Table.avg_comm (partsOf sparseTernary) (unif rowsOk.R),
    Table.avg_comm (coefficientsOf ternary) (unif rowsOk.R), won_avg]
  refine congrArg _ (funext fun a => congrArg _ (funext fun a' => congrArg _ (funext fun c => (PMF.bind_comm ..).trans ?_)))
  refine congrArg _ (funext fun S => congrArg _ (funext fun ok => (PMF.bind_comm ..).trans (congrArg _ (funext fun γ => ?_))))
  simp only [PMF.map_bind, PMF.pure_map]
  refine (PMF.bind_comm ..).trans (congrArg _ (funext fun w => (PMF.bind_comm ..).trans (congrArg _ (funext fun b => ?_))))
  rw [payloadOk, add_comm _ (_ * _), ← half_add, PMF.map_comp]
  rfl
/-- The reduction to circular security is exact. -/
theorem circular_table (b : Bool) : (circular b).chance (fun _ => toCircular.run B ()) = table B (upper b) := by
  refine (capped_chance _ _ (circular_asks B)).trans ((asked_tabled B _ _ _ _ (fun S _ =>
    (circularRows.samples b S (payloadSk (S, 0) 0 0)).bind fun y => (unif (rowsOk.R × rowsOk.R)).map fun r => ((y.1, r.1), y.2, r.2))
    fun s k f => ?_).trans (congrArg _ (congrArg _ (funext₂ fun rho seed => funext₂ fun A k => ?_))))
  · simp only [Hop.via_bind, Hop.via_pure, Table.via_sample, Table.via_call, LawfulMonad.bind_assoc, LawfulMonad.pure_bind,
      Table.lazy_sample, Table.avg_then, avg_map, comp_def]
  simp only [samples_eq, Table.avg_then, avg_map, comp_def, Table.avg_prod (α := rowsOk.R), PMF.map_comp]
  simp only [Table.avg_comm (partsOf sparseTernary) (unif rowsSk.R), won_avg]
  refine congrArg _ (funext fun a => (congrArg _ (funext fun S => Table.avg_comm ..)).trans ((Table.avg_comm ..).trans ?_))
  simp only [won_avg]
  refine congrArg _ (funext fun a' => congrArg _ (funext fun c => congrArg _ (funext fun S => (PMF.bind_comm ..).trans ?_)))
  exact congrArg _ (funext fun b' => (PMF.bind_comm ..).trans (congrArg _ (funext fun γ => PMF.bind_comm ..)))

/-! ## The game with no table -/
theorem core_last (C : Caps) (E : Two.Sign.Engine) (P : Plant E) (a) (s : Now E) :
    Hop.second ((coring C E s.1.1).forges s.1.1.1.pk a (Graupel.Release.read s)) =
      (verdict C E a s).via fun z => (route P z).via (swapped E) := by
  rw [Hop.second, via_forges, via_forges, coring_eq, second_eq]; rfl
theorem lazy_core (E : Two.Sign.Engine) (f : Holder → GeneratorSeed → Key × (E.main.R × E.main.R) × E.sub.R × E.sub.R → ℝ≥0∞) :
    avg (Two.Sign.holders E) (fun k => avg (unif GeneratorSeed) fun K => avg (unif _) (f k K)) =
      avg (unif Key) fun rho => avg (unif Key) fun seed => avg (unif Mat) fun A => avg (holder E rho A) fun k =>
        avg (unif GeneratorSeed) fun K => avg (unif _) fun r => avg (unif _) fun r' => f k K (seed, r, r') := by
  simp only [Two.Sign.holders, Table.avg_then, Table.avg_prod (α := Key), Table.avg_prod (α := E.main.R × E.main.R)]
  refine congrArg _ (funext fun rho => ?_)
  simp only [Table.avg_comm (unif Key)]
abbrev coreHost (x s) := raise ((toCore.comp tableFree).host x s)
abbrev coreRoute (P : Plant engine.toEngine) (z : Top) := (route P z).via (swapped engine.toEngine)
theorem core_live (P u b b' c s x) (h : u.isNone ∧ b.isSome ∧ b'.isSome ∨ Sign.Call.isOra x) :
    coreHost (.inl (.inl x)) ((u, b, P, c), b', s) = (fun y => (y.1, (u, b, P, c), b', y.2)) <$>
      (noting caps (Sign.signing caps engine.toEngine) (·.1.pk) x s).via (coreRoute P) := by
  let E := engine.toEngine
  have only : b'.isSome ∨ Tamper.Only Sign.Call.isOra ((Reductions.toCore E).host x P) := h.imp (·.2.2) fun hx =>
    let ⟨f, e, w⟩ := Solver.shaped_profile (core_shaped E).1 x P hx; e ▸ (Tamper.only_weigh (w 0)).map _
  have e : toCore.host (.inl (.inl x)) (u, b, P, c) =
      (fun r => (r.1, u, b, r.2, c)) <$> ((Reductions.toCore E).host x P).via Tamper.widen :=
    (if_pos (h.imp_left (·.1))).trans ((congrArg _ ((if_pos (h.imp_left (·.2.1))).trans (congrArg _ (Hop.via_map ..)))).trans
      ((mm ..).trans (mm ..)))
  have under : (fun y t => raise ((Graupel.Release.core caps engine).inner (Fixed.Ans E) y t)) =
      Hop.under (Fixed.Ans E) (noting caps (coring caps E) (·.1.pk)) := by
    funext y t; rcases y with x | z
    exacts [raise_right _, rfl]
  refine (congrArg (fun q => raise (_ <$> Prog.serve _ q _)) e).trans ((congrArg (fun q => raise (_ <$> q)) ((Common.serve_map ..).trans
    (congrArg _ (Tamper.serve_widen _ _ _ _ _ _ b' only s)))).trans ((congrArg raise ((mm ..).trans (mm ..))).trans
      ((raise_map ..).trans ((congrArg _ ((raise_serve ..).trans (congrArg (Prog.serve · _ s) under))).trans ?_))))
  exact (mm (fun y => (y.1, (u, b, y.2.1, c), b', y.2.2)) ..).symm.trans ((congrArg _ (core_noted caps engine P x s)).trans (mm ..))
theorem core_run (P k K) (b : Bodies) (p) : (Prog.serve coreHost p ((some b, none, P, ⟨0, by simp⟩), none, fresh engine (k, K)) >>= fun y =>
      raise ((toCore.comp tableFree).last y.1 y.2)) = (whole caps engine (fun c : Choice => pure (b, c.centre))
        (fun c (d : Shift) => (·, K) <$> sample (Drift.move (c, d.2) k)) p).via (coreRoute P) := by
  have ora (u b b' c s z) : coreHost (.inl (.inl (.ora z))) ((u, b, P, c), b', s) = (·, (u, b, P, c), b', s) <$>
      (call z).via (coreRoute P) := (core_live P u b b' c s _ (.inr rfl)).trans ((congrArg _ (noting_ora ..)).trans (mm ..))
  exact run_whole caps engine (coreRoute P) (l := fun a s => raise ((toCore.comp tableFree).last a s)) _ _ _
    (fun c => ((none, none, P, c), none, fresh engine (k, K))) (fun c s => ((none, some true, P, c), some true, s))
    (by rintro ((z | _ | _) | _); exacts [ora .., rfl, rfl, rfl]) (by rintro _ (z | _ | _); exacts [ora .., rfl, rfl])
    (fun _ _ _ => core_live _ _ _ _ _ _ _ (.inl ⟨rfl, rfl, rfl⟩)) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ a s => (congrArg (fun q => raise (right q)) (id_map _)).trans
      ((raise_right _).trans (core_last caps engine P a s))) p
theorem core_won (rho seed A k K) (a b : Bodies) : lazy (laws (Fixed.dist engine.toEngine) Mid.dist)
    (Prog.serve coreHost (B ⟨rho, k.T, seed, 0, 0⟩) ((some b, none, ⟨rho, seed, A, a.1, a.2⟩, ⟨0, by simp⟩), none, fresh engine (k, K)) >>=
      fun y => raise ((toCore.comp tableFree).last y.1 y.2)) (fun _ => none) true =
    won B rho seed A k a fun c => .pure (b, fun d => (Drift.move (c.centre, d.2) k).map (·, K)) := by
  refine (congrArg (lazy _ · _ true) ((core_run ..).trans (Table.via_via ..).symm)).trans
    ((congrArg (· true) ((lazy_swapped ..).trans (lazy_cells ..).symm)).trans ?_)
  refine (whole_value _ (fun c : Choice => .pure (b, c.centre)) (fun c d => (Drift.move (c, d.2) k).map (·, K))
    (fun c f T => (avg_pure _ fun r => lazy _ (f r) T true).symm) fun c d f T => ?_).trans ?_
  · rw [bm, Table.lazy_sample, avg_map]; rfl
  · simp only [PMF.pure_map, won]
theorem core_eq : Game.chance tableFree (toCore.run B) = (spread fun rho seed A k => avg (unif GeneratorSeed) fun K =>
    avg (unif (rowsSk.R × rowsSk.R)) fun r => avg (unif (rowsOk.R × rowsOk.R)) fun r' => won B rho seed A k (r.1, r'.1) fun c =>
      .pure ((r.2, r'.2), fun d => (Drift.move (c.centre, d.2) k).map (·, K))).toReal := by
  rw [← chance_comp, chance_eq]
  refine congrArg _ (Eq.trans (b := avg (Two.Sign.holders engine) fun k => avg (unif GeneratorSeed) fun K =>
    avg (unif (Key × (rowsSk.R × rowsSk.R) × rowsOk.R × rowsOk.R)) fun x => won B k.pk.rho x.1 k.pk.A k (x.2.1.1, x.2.2.1) fun c =>
      .pure ((x.2.1.2, x.2.2.2), fun d => (Drift.move (c.centre, d.2) k).map (·, K))) ?_ ?_)
  · exact (bind_true ..).trans (congrArg _ (funext fun k => (bind_true ..).trans (congrArg _ (funext fun K => (bind_true ..).trans
      (congrArg _ (funext fun x => core_won B _ _ _ k K (x.2.1.1, x.2.2.1) (x.2.1.2, x.2.2.2)))))))
  refine (lazy_core engine _).trans (congrArg _ (funext fun rho => congrArg _ (funext fun seed => congrArg _ (funext fun A => ?_))))
  exact avg_holder engine rho A fun rho A k => avg (unif GeneratorSeed) fun K =>
    avg (unif (rowsSk.R × rowsSk.R)) fun r => avg (unif (rowsOk.R × rowsOk.R)) fun r' => won B rho seed A k (r.1, r'.1) fun c =>
      .pure ((r.2, r'.2), fun d => (Drift.move (c.centre, d.2) k).map (·, K))
/-- Uniform rows hide the payloads, and the seed is uniform, so Γ and the seed may be drawn at the change. -/
theorem upper_core : table B (upper false) = Game.chance tableFree (toCore.run B) := by
  rw [core_eq, table]
  refine congrArg _ (congrArg _ (funext₂ fun rho seed => funext₂ fun A k => Eq.symm ?_))
  simp only [Table.avg_prod (α := rowsSk.R), Table.avg_prod (α := rowsOk.R), Table.avg_comm (unif GeneratorSeed), won_avg]
  refine congrArg _ (funext fun a => (Table.avg_comm ..).trans (congrArg _ (funext fun a' => ?_)))
  rw [won_avg]
  refine value_congr _ fun c T q => ?_
  simp only [upper, half, Bool.false_eq_true, if_false, Table.avg_then, avg_map, avg_pure, avg_const, comp_def, settled]
  have shift (b' γ v) : (avg (unif rowsSk.R) fun u => after caps engine T (q (u + payloadSk (0, v) k.s γ, b')) fun d =>
      .pure (Tamper.shifted d ({ k with γ }, seedOf (0, v)))) = avg (unif rowsSk.R) fun u => after caps engine T (q (u, b')) fun d =>
        .pure (Tamper.shifted d ({ k with γ }, seedOf (0, v))) := mean_unif_congr (Equiv.addRight _) fun u =>
    after caps engine T (q (u, b')) fun d => .pure (Tamper.shifted d ({ k with γ }, seedOf (0, v)))
  simp only [shift, Table.avg_comm _ (unif rowsSk.R), after_avg]
  refine congrArg _ (funext fun u => (Table.avg_comm ..).trans (congrArg _ (funext fun b' => (after_avg ..).trans ?_)))
  refine congrArg _ (funext fun d => ext_mean fun g => ?_)
  simp only [Drift.move, mean_bind, mean_map, mean_pure]
  refine (mean_comm ..).trans (congrArg _ (funext fun γ => Eq.symm ?_))
  refine (mean_map c.seeds (fun v => seedOf (0, v)) fun K => g (Tamper.shifted d ({ k with γ }, K))).symm.trans ?_
  rw [c.uniform]
  exact mean_unif_congr (Equiv.addRight d.1) fun K => g ({ k with γ := γ + d.2 }, K)
theorem rows : Rows := fun B => by
  rw [sign_eq, advantage, advantage, opening_table, opening_table, circular_table, circular_table, ← upper_core, mixed_upper]
  linarith [le_abs_self (table B (mixed true) - table B (upper true)), le_abs_self (table B (upper true) - table B (upper false))]
end Graupel.IdealKeygen

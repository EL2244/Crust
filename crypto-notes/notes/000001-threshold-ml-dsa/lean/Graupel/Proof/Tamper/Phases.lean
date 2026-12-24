import Graupel.Proof.Tamper.Late
import Graupel.Proof.Tamper.Plan
open Common.Hop
/-! # Layers that take a change: the run as two phases -/
noncomputable section
namespace Graupel.Tamper.Phase
open Classical Function Common
open Common (Game Layer Nothing)
open Graupel.Proof Graupel.Proof.Hops.Tool
open scoped ENNReal
variable {I Q α I' Q' α' D Z Z' σ β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

/-- Calls before the change are answered by ora, and k runs the rest. -/
def phases (ora : (x : Q) → Prog Z V (R x)) (k : D → Prog Q R α → Prog Z V β) (lost : β) :
    Prog (Q ⊕ D) (Named R D) α → Prog Z V β
  | .ret _ => pure lost
  | .draw p f => .draw p fun b => phases ora k lost (f b)
  | .ask (.inl x) f => ora x >>= fun r => phases ora k lost (f r)
  | .ask (.inr d) f => k d (erase (f ()))
theorem via_phases (r : (z : Z) → Prog Z' V' (V z)) (ora : (x : Q) → Prog Z V (R x)) (k : D → Prog Q R α → Prog Z V β) (lost p) :
    (phases ora k lost p).via r = phases (fun x => (ora x).via r) (fun d q => (k d q).via r) lost p := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext ih)
  | ask y f ih => rcases y with x | d; exacts [(Common.via_bind ..).trans (bind_congr ih), rfl]
theorem fixed_phases (g : (z : Z) → V z) {ora : (x : Q) → Prog Z V (R x)} {a : (x : Q) → R x} (h : ∀ x, fixed g (ora x) = .pure (a x))
    (k : D → Prog Q R α → Prog Z V Bool) (p) :
    fixed g (phases ora k false p) true = upto a (fun d q => fixed g (k d q) true) p := by
  induction p with
  | ret b => exact PMF.pure_apply_of_ne _ _ nofun
  | draw q f ih => exact (bind_true ..).trans (congrArg _ (funext ih))
  | ask y f ih =>
    rcases y with x | d
    · refine Eq.trans ?_ (ih (a x))
      exact congrArg (· true) ((fixed_bind ..).trans ((congrArg (PMF.bind · _) (h x)).trans (PMF.pure_bind ..)))
    · rfl
theorem le_phases (g : (z : Z) → V z) {ora : (x : Q) → Prog Z V (R x)} {a : (x : Q) → R x} (h : ∀ x, fixed g (ora x) = .pure (a x))
    (k : D → Prog Q R α → Prog Z V β) (lost : β) (f : β → Prog Z V Bool) (p) :
    upto a (fun d q => fixed g (k d q >>= f) true) p ≤ fixed g (phases ora k lost p >>= f) true := by
  induction p with
  | ret b => exact zero_le
  | draw q f ih => exact (Hyb.avg_mono _ ih).trans_eq (bind_true ..).symm
  | ask y f ih =>
    rcases y with x | d
    · refine (ih (a x)).trans_eq (Eq.symm ((congrArg (fixed g · true) (Law.bind_assoc ..)).trans ?_))
      exact congrArg (· true) ((fixed_bind ..).trans ((congrArg (PMF.bind · _) (h x)).trans (PMF.pure_bind ..)))
    · rfl
theorem leaves_erase {P : α → Prop} {p : Prog (Q ⊕ D) (Named R D) α} (h : Leaves P p) : Leaves P (erase p) := by
  induction p with
  | ret a => exact h
  | draw q f ih => exact fun b => ih b (h b)
  | ask y f ih => rcases y with x | d; exacts [fun r => ih r (h r), ih () (h ())]
/-- A split of the rest of each program, for programs whose outputs meet P. -/
theorem upto_split {a : (x : Q) → R x} {Φ Ψ Ψ' : D → Prog Q R α → ℝ≥0∞} {P : α → Prop}
    (h : ∀ d q, Leaves P q → Φ d q ≤ Ψ d q + Ψ' d q) {p} (l : Leaves P p) : upto a Φ p ≤ upto a Ψ p + upto a Ψ' p := by
  induction p with
  | ret b => exact zero_le
  | draw q f ih => exact (Hyb.avg_mono _ fun b => ih b (l b)).trans_eq (Hyb.avg_add ..)
  | ask y f ih => rcases y with x | d; exacts [ih _ (l _), h _ _ (leaves_erase (l ()))]

section
variable (L : Layer I R α I' R' α') (o : Q → Bool) (no : (x : Q) → R x) (lost : α')
theorem serve_live (move : D → L.σ → _) (p : Prog (Q ⊕ D) (Named R D) β) (b : Bool) (s : L.σ) :
    Prog.serve (late L o no lost move).host p (some b, s) =
    (fun r => (r.1, some b, r.2)) <$> (erase p).serve L.host s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext fun c => ih c s)
  | ask y f ih =>
    rcases y with x | d
    · refine (bm ..).trans (Eq.trans ?_ (mb ..).symm)
      exact bind_congr fun r => ih _ _
    · exact ih () s
variable (mv : D → L.σ → L.σ) {ora : (x : Q) → Prog (Q' ⊕ L.Z) (Two R' L.V) (R x)} {s : L.σ}
theorem serve_early (h : ∀ x, o x → L.host x s = (·, s) <$> ora x) (rest : ∀ x, ¬ o x → ora x = pure (no x)) (p) :
    (Prog.serve (late L o no lost fun d s => pure (true, mv d s)).host p (none, s) >>= fun r =>
      (late L o no lost fun d s => pure (true, mv d s)).last r.1 r.2) =
      phases ora (fun d q => q.serve L.host (mv d s) >>= fun r => L.last r.1 r.2) lost p := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext ih)
  | ask y f ih =>
    rcases y with x | d
    · refine (Law.bind_assoc ..).trans ?_
      by_cases hx : o x
      · refine (congrArg (· >>= _) ((host_live L o no lost _ x (none, s) (.inr hx)).trans ((congrArg _ (h x hx)).trans
          (mm ..)))).trans ((bm ..).trans (bind_congr ih))
      · refine (congrArg (· >>= _) (host_refused L o no lost _ x (none, s) (by simpa using hx))).trans ((ih _).trans ?_)
        exact (congrArg (· >>= fun r => phases ora _ lost (f r)) (rest x hx)).symm
    · refine (congrArg (· >>= _) (serve_live L o no lost _ (f ()) true (mv d s))).trans ((bm ..).trans (bind_congr fun r => ?_))
      exact id_map' _
end
/-- The chance in a game on oracles whose change always passes. -/
theorem chance_phases [∀ x, Nonempty (R x)] (ν : (z : Z) → PMF (V z)) (law : Prog Z V β) (i : β → I) (s : β → σ)
    (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (o : Q → Bool) (mv : D → σ → σ)
    (ora : (x : Q) → Prog Z V (R x)) (same : ∀ b x, o x → h x (s b) = (·, s b) <$> ora x) (rest : ∀ x, ¬ o x → ora x = pure (any x))
    (A) : (game (Game.on ν ((fun b => (i b, s b)) <$> law) h l) o fun d s => (true, mv d s)).chance A =
      (lazy ν (law >>= fun b => phases ora (fun d q => q.serve h (mv d (s b)) >>= fun r => l r.1 r.2) false (A (i b)))
        (fun _ => none) true).toReal := by
  rw [Game.chance, odds, Layer.run]
  refine congrArg (fun p : PMF Bool => (p true).toReal) ((fixed_aside ..).trans (congrArg (lazy ν · _) ?_))
  refine (congrArg raise ((bm ..).trans ((congrArg (· >>= _) (Common.via_map ..)).trans ((bm ..).trans (bind_congr fun b =>
    serve_early (Game.on ν ((fun b => (i b, s b)) <$> law) h l) o any false mv (ora := fun x => lower (ora x))
      (fun x hx => (congrArg lower (same b x hx)).trans (Common.via_map ..)) (fun x hx => congrArg lower (rest x hx)) _))))).trans ?_
  refine (raise_bind ..).trans (congrArg₂ _ (raise_lower _) (funext fun b => (via_phases ..).trans ?_))
  congr 1
  · exact funext fun x => raise_lower _
  · funext d q
    refine (raise_bind ..).trans (congrArg₂ _ ((raise_serve ..).trans (congrArg (Prog.serve · q _) ?_)) (funext fun r => raise_lower _))
    exact funext fun x => funext fun t => raise_lower _

/-! ## The games with one signer on fresh blocks -/
open Graupel.Proof.Sign
/-- The replies before the change, when no value is written into the hash. -/
def early (up : (z : Inner) → Prog Z V z.Ans) : (x : Sign.Call Inner (Fin 8)) → Prog Z V (InReply x)
  | .ora z => up z
  | x => pure (any x)
/-- The same at a fixed table. -/
def heard (g : (z : Inner) → z.Ans) : (x : Sign.Call Inner (Fin 8)) → InReply x
  | .ora z => g z
  | x => any x
theorem early_rest (up : (z : Inner) → Prog Z V z.Ans) (x) (h : ¬ x.isOra) : early up x = pure (any x) := by
  cases x <;> first | rfl | exact (h rfl).elim
theorem fixed_early {g : (z : Z) → V z} {up : (z : Inner) → Prog Z V z.Ans} {a} (h : ∀ z, fixed g (up z) = .pure (a z)) (x) :
    fixed g (early up x) = .pure (heard a x) := by cases x <;> first | rfl | exact h _
theorem reading_none (up : (z : Inner) → Prog Z V z.Ans) (z) : reading up (fun _ => none) z = up z := by
  rcases z with (_ | _) | _ <;> rfl
/-- The run against the code c, which is made after the change. -/
def running (up : (z : Inner) → Prog Z V z.Ans) (c : Near → Sign.Code V Inner.Ans β (Fin 8) Unit Cover) (pk : PK) :
    Prog (Sign.Call Inner (Fin 8) ⊕ Near) (Named InReply Near) Sign.Output → Prog Z V Bool :=
  phases (early up) (fun d q => run (c d) caps pk ((c d).forges pk) q (.start, fun _ => none)) false
theorem fixed_running (g : (z : Inner) → z.Ans) (c : Near → Sign.Code Inner.Ans Inner.Ans β (Fin 8) Unit Cover) (pk p) :
    fixed g (running call c pk p) true =
      upto (heard g) (fun d q => fixed g (run (c d) caps pk ((c d).forges pk) q (.start, fun _ => none)) true) p :=
  fixed_phases g (fixed_early fun _ => rfl) ..
abbrev Caller := Sign.Given → Prog (Sign.Call Inner (Fin 8) ⊕ Near) (Named InReply Near) Sign.Output
/-- The chance that the caller forges against the holder k. -/
def worth (m : Mode) (B : Caller) (k : Holder) : ℝ≥0∞ :=
  lazy Inner.dist (running call (fun d => code caps engine.toEngine m (d.move k)) k.pk (B k.given)) (fun _ => none) true
theorem tried_eq (m : Mode) (reads : ∀ k, (code caps engine.toEngine m k).ora = reading call) (B) :
    (tried m).chance B = (avg (Two.Sign.holders engine) (worth m B)).toReal := by
  refine (chance_phases Inner.dist (sample (Two.Sign.holders engine)) Holder.given (fun k => (k, Tries.start, fun _ => none))
    (Sign.hosting caps (code caps engine.toEngine m) (·.pk)) _ _ (fun (d : Near) s => (d.move s.1, s.2)) (early call)
    (fun k x hx => ?_) (early_rest _) B).trans (congrArg _ ((bind_true ..).trans (congrArg _ (funext fun k => ?_))))
  · rcases x with z | _ | _ <;> try cases hx
    refine (mm ..).trans ?_
    rw [reads, reading_none]; rfl
  · refine congrArg (fun k' => lazy Inner.dist (phases _ k' false _) _ true) (funext fun d => funext fun q => ?_)
    refine (congrArg (· >>= _) (serve_hosting ..)).trans ((bm ..).trans (bind_congr fun r => ?_))
    simp only [decide_true, Bool.and_true, id_map']; rfl
theorem worth_top (m B) : avg (Two.Sign.holders engine) (worth m B) ≠ ⊤ := top_of fun _ => PMF.coe_le_one _ _
end Graupel.Tamper.Phase

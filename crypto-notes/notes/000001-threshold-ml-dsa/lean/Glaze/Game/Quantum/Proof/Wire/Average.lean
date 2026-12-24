import Glaze.Game.Quantum.Proof.Wire.Countable
import Glaze.Game.Quantum.Proof.Joined.Layers
/-! # A bound at each fixed table of the private oracles lifts to the games that draw the tables -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.Quantum.Tossing.Averaging
open Common hiding Vec
open Common.Hop Common.Channels Classical Function OnEngine
open Sessions.Desks (Averages averages_won won good)
open Moulin.Engine (Setup Face After Crs)
open MoulinUnaided.EngineWire
open OnWire (limits desk)
open scoped ENNReal

section
variable {I Q Q' Z α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
/-- The calls of the first kind are drawn from a host, and those of the second go on. -/
def drawing (H : (x : Q) → σ → PMF (R x × σ)) : (y : Q ⊕ Z) → σ → Prog Z V (Two R V y × σ)
  | .inl x, s => sample (H x s)
  | .inr z, s => .ask z fun v => .ret (v, s)
/-- The calls of the second kind are read from a fixed table. -/
def fixing (g : (z : Z) → V z) : (y : Q ⊕ Z) → Prog Q R (Two R V y)
  | .inl x => call x
  | .inr z => pure (g z)
variable (H : (x : Q) → σ → PMF (R x × σ)) (ν : (z : Z) → PMF (V z)) (g : (z : Z) → V z)
theorem law_keeps (p : Prog (Q ⊕ Z) (Two R V) β) (s : σ) (T) :
    (lawWith H (p.serve (keeps ν) T) s).map (fun r => (r.1.1, r.2)) = lazy ν (p.serve (drawing H) s) T := by
  induction p generalizing s T with
  | ret a => exact PMF.pure_map ..
  | draw l k ih => exact (PMF.map_bind ..).trans (congrArg l.bind (funext fun b => ih b s T))
  | ask y k ih =>
    rcases y with x | z
    · exact (PMF.map_bind ..).trans (congrArg (H x s).bind (funext fun r => ih r.1 r.2 T))
    · show (lawWith H ((keeps ν (.inr z) T).bind fun r => (k r.1).serve (keeps ν) r.2) s).map _ =
        lazy ν (.ask z fun v => (k v).serve (drawing H) s) T
      cases h : T z with
      | some v => rw [lazy_ask_some _ h]; simp only [keeps, h]; exact ih v s T
      | none =>
        rw [lazy_ask_none _ h]; simp only [keeps, h]
        exact (PMF.map_bind ..).trans (congrArg (ν z).bind (funext fun v => ih v s _))
theorem law_aside (p : Prog (Q ⊕ Z) (Two R V) β) (s : σ) : lawWith H (aside ν p) s = lazy ν (p.serve (drawing H) s) fun _ => none := by
  rw [aside, lawWith_map, law_keeps]
theorem fixed_drawing (p : Prog (Q ⊕ Z) (Two R V) β) (s : σ) : fixed g (p.serve (drawing H) s) = lawWith H (p.via (fixing g)) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask y k ih =>
    rcases y with x | z
    exacts [congrArg (H x s).bind (funext fun r => ih r.1 r.2), ih (g z) s]
theorem lazy_then (q : Prog Z V β) (f : β → PMF γ) (T) : lazy ν (q >>= fun r => sample (f r)) T = (lazy ν q T).bind f := by
  rw [lazy_bind, lazy_eq_map, PMF.bind_map]
  exact congrArg _ (funext fun r => PMF.bind_pure _)
theorem averages_aside (Γ : Game I R α) (p : I → Prog (Q ⊕ Z) (Two R V) α) :
    Averages ν (.ofReal (Γ.chance fun i => aside ν (p i))) fun g => .ofReal (Γ.chance fun i => (p i).via (fixing g)) := by
  refine ⟨sample (lazyT Γ.ν (raise (Γ.first ())) fun _ => none) >>= fun y => (p y.1.1).serve (drawing Γ.law) (y.1.2, y.2) >>= fun r =>
    sample (lazy Γ.ν (raise (Γ.last r.1 r.2.1)) r.2.2), ?_, fun g => ?_⟩
  · rw [valued]
    refine (bind_true ..).trans (congrArg _ (funext fun y => ?_))
    refine (congrArg (· true) (lazy_then ν _ _ _)).trans ((bind_true ..).trans ?_)
    rw [← law_aside]; rfl
  · beta_reduce
    rw [valued]
    refine (bind_true ..).trans (congrArg _ (funext fun y => ?_))
    refine (congrArg (· true) (fixed_bind g ((p y.1.1).serve (drawing Γ.law) (y.1.2, y.2)) _)).trans ((bind_true ..).trans ?_)
    rw [fixed_drawing]
    exact congrArg _ (funext fun r => congrArg (· true) (PMF.bind_pure _))
theorem chance_same (Γ : Game I R α) {B B' : I → Prog Q R α} (e : ∀ i, (B i).Same (B' i)) : Γ.chance B = Γ.chance B' := by
  rw [chance_eq, chance_eq]
  refine congrArg (fun μ : PMF Bool => (μ true).toReal) (Prog.Same.lazy_eq ?_ Γ.ν _)
  exact Prog.Same.right _ fun y => ((e y.1).serve _ _).left _
theorem same_abs {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} (abs : σ → τ)
    (e : ∀ x s, ((fun r => (r.1, abs r.2)) <$> h x s).Same (h' x (abs s))) (p : Prog Q R β) (s : σ) :
    ((fun r => (r.1, abs r.2)) <$> p.serve h s).Same (p.serve h' (abs s)) := by
  induction p generalizing s with
  | ret a => exact .refl _
  | draw l k ih => exact Prog.Same.right (sample l) fun b => ih b s
  | ask x k ih =>
    refine .trans ?_ ((e x s).left fun r => (k r.1).serve h' r.2)
    rw [bind_map_left]
    show ((fun r => (r.1, abs r.2)) <$> (h x s >>= fun r => (k r.1).serve h r.2)).Same _
    rw [_root_.map_bind]
    exact .right _ fun r => ih r.1 r.2
theorem onLeft_fixing (p : Prog Q R β) : (onLeft p).via (fixing g) = p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem onRight_fixing (p : Prog Z V β) : ((onRight (RQ := R) p).via (fixing g)).Same (sample (fixed g p)) := by
  induction p with
  | ret a => exact fun _ _ s => (PMF.pure_map (·, s) a).symm
  | draw l k ih => exact fun σ h s => (congrArg l.bind (funext fun b => ih b σ h s)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact ih (g z)
theorem onRight_drawing (p : Prog Z V β) (s : σ) : (onRight p).serve (drawing H) s = (·, s) <$> p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem same_of_law {p : Prog Q R β} {l : PMF β} (e : ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) t, lawWith h p t = l.map (·, t)) :
    p.Same (sample l) := fun σ h t => e σ h t
end

variable {G : Setup} {F : Face G} {Φ : Suite G} {α β : Type} (ρ : Moulin.Engine.Rules G) (K : After F α) (I : Anew.Tosser Φ.plan)

/-! ## The game above the tosses, over such a host -/
def merged (u : ((Parties G × K.σ) × Gadgets Φ) × Tosses.State Φ.plan) : (Parties G × K.σ) × Gadgets Φ := (u.1.1, { u.1.2 with toss := u.2 })
theorem step_mid (s : Crs G) (x) (u) : ((fun r => (r.1, merged K r.2)) <$> Law.nest (midway Φ ρ K s) (drawing I.host) x u).Same
    (Anew.mid ρ s K x (merged K u)) := by
  obtain ⟨⟨w, z⟩, t⟩ := u
  have quiet (x : Prim Φ) (e : Anew.gadgets x { z with toss := t } = (gadgets x z).map fun r => (r.1, { r.2 with toss := t })) :
      ((fun r => (r.1, merged K r.2)) <$> ((fun r => (r.1.1, r.1.2, r.2)) <$> (onRight (mid ρ s K (.inr x) (w, z))).serve (drawing I.host) t)).Same
        (Anew.mid ρ s K (.inr x) (merged K ((w, z), t))) := by
    rw [onRight_drawing]
    show Prog.Same _ (_ <$> sample (Anew.gadgets x { z with toss := t }))
    rw [e]
    exact same_map (gadgets x z) (fun r => (r.1, { r.2 with toss := t })) fun r => (r.1, w, r.2)
  rcases x with x | x
  · refine .of_eq ?_
    show _ <$> _ <$> (onRight (mid ρ s K (.inl x) (w, z))).serve (drawing I.host) t = _
    rw [onRight_drawing]
    simp only [mid, Anew.mid, Functor.map_map]; rfl
  cases x
  case toss x => exact same_map (I.host x t) (fun r => (r.1, { z with toss := r.2 })) fun r => (r.1, w, r.2)
  all_goals
    refine quiet _ ?_
    simp only [gadgets, Anew.gadgets]
    try split_ifs
    all_goals simp only [PMF.pure_map, PMF.map_comp]; try rfl
variable (A : Attacker F Φ α)
theorem run_toss : (tossLayer Φ ρ K).run A () = aside K.ν (constants >>= fun s => onRight K.init >>= fun y =>
    (OnWire.wired A (y.1, s)).serve (midway Φ ρ K s) ((⟨[], [], 0⟩, y.2), .init Φ) >>= fun r => onRight (K.last r.1 r.2.1.2)) := by
  refine congrArg (aside K.ν) ((LawfulMonad.bind_assoc (m := Prog _ (Two (Tosses.Call.Ans Φ.plan) K.V)) ..).trans (congrArg _ (funext fun s => ?_)))
  refine (LawfulMonad.bind_assoc (m := Prog _ (Two (Tosses.Call.Ans Φ.plan) K.V)) ..).trans (congrArg _ (funext fun y => ?_))
  exact Joining.carried_pair (fun s : Crs G => wire limits s.W) (midway Φ ρ K) s _ _ _ fun a z => onRight (K.last a z.1.2)
theorem good_pr {q : Prog K.Z K.V (Bool × Tosses.State Φ.plan)} {p : Prog K.Z K.V Prop} (h : (Prod.fst <$> q).Same ((decide ·) <$> p)) :
    (Common.avg (lazy K.ν q fun _ => none) fun r => good (fun _ => True) r.1 r.2).toReal = (Env.random K.ν).Pr p := by
  rw [← lazy_decide, ← h.lazy_eq, lazy_map, map_true]
  exact congrArg _ (congrArg _ (funext fun r => by rcases r with ⟨_ | _, _⟩ <;> simp [good, indB]))
attribute [local irreducible] constants midway Anew.mid OnWire.wired in
theorem left_fixed : (val I.host (good fun _ => True) ((tossLayer Φ ρ K).run A ()) (.init _)).toReal =
    (Env.random K.ν).Pr (Anew.midGame ρ K (OnWire.wired A)) := by
  rw [val, run_toss, law_aside]
  refine good_pr K ?_
  rw [Anew.midGame, serve_seq, _root_.map_bind, _root_.map_bind]
  refine ((((same_of_law fun _ => lawWith_constants).serve _ _).left _).trans ?_).trans ((same_of_law fun _ => lawWith_constants).left _).symm
  rw [serve_sample, bind_map_left]
  refine .right _ fun s => ?_
  rw [serve_seq, onRight_drawing, bind_map_left, _root_.map_bind, _root_.map_bind]
  refine .right _ fun y => ?_
  rw [serve_seq, _root_.map_bind, _root_.map_bind]
  refine .trans ?_ ((same_abs (merged K) (step_mid ρ K I s) (OnWire.wired A (y.1, s)) (((⟨[], [], 0⟩, y.2), .init Φ), .init _)).left _)
  rw [Law.serve_serve, bind_map_left, bind_map_left]
  refine .right _ fun r => .of_eq ?_
  rw [onRight_drawing]
  simp only [Functor.map_map, Bool.decide_eq_true]; rfl

/-! ## The compiler, at a fixed table -/
variable {Z : Type} {V : Z → Type} {σ : Source Φ.plan V} {g : (z : Z) → V z} (h₁ : ∀ x z, I.host x z = fixed g (host σ false x z))
  (h₂ : ∀ s j k c v u z, I.opening s j k c v u z = fixed g (opening σ s j k c v u z))
include h₁ h₂
theorem step_tosser (L S x z) : ((tosser (F := F) σ L S x z).via (fixing g)).Same (Anew.tossing L S x z) := by
  have plain (x z) : ((onRight (RQ := Moulin.Engine.Move.Reply (F := F)) (host σ false x z)).via (fixing g)).Same (sample (I.host x z)) :=
    h₁ x z ▸ onRight_fixing g _
  rcases x with x | ⟨s, j⟩ | ⟨⟨s, e⟩, i, d⟩ | ⟨s, d, r⟩
  · exact plain (.G x) z
  · exact plain (.commit s j) z
  · rw [tosser, Anew.tossing]
    rcases z.vowed ((s, e), i) with _ | ⟨c, _ | r⟩
    · exact plain _ z
    · simp only [Common.via_bind, onLeft_fixing, via_sample]
      refine .right _ fun y => .right _ fun l => .right _ fun v => .right _ fun u => ?_
      rw [h₂]; exact onRight_fixing g _
    · exact plain _ z
  · exact plain (.read s d r) z
theorem step_rewiring (L S x z) : ((rewiring (F := F) σ L S x z).via (fixing g)).Same (Anew.compiling L S x z) := by
  rcases x with x | x
  · exact .of_eq (onLeft_fixing g _)
  cases x
  case toss x =>
    refine .trans (.of_eq (Common.via_map ..)) (.trans ((step_tosser I h₁ h₂ L S x z.2.toss).map _) (.of_eq ?_))
    simp only [Anew.compiling, Anew.simulated, Functor.map_map]
  all_goals exact .of_eq (onLeft_fixing g _)
omit h₁ h₂
/-- The code of the compiler, with its private calls left open. -/
def compilerCode (σ : Source Φ.plan V) (x : F.I × Crs (naming limits G).N) : Prog (Moulin.Engine.Move F ⊕ Z) (Two Moulin.Engine.Move.Reply V) α :=
  Prod.fst <$> (OnWire.wired A (x.1, (naming limits G).str x.2 ⟨.make 0⟩)).serve (rewiring σ limits x.2)
    (fun _ => none, ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩)
attribute [local irreducible] wire rewiring in
theorem run_rewired (σ : Source Φ.plan V) (ν) : (rewired σ ν).run A = fun x => aside ν (compilerCode A σ x) := funext fun x =>
  congrArg (aside ν) ((Joining.carried_pair (fun S : Crs (naming limits G).N => wire limits ((naming limits G).str S ⟨.make 0⟩).W)
    (rewiring σ limits) x.2 _ _ _ fun a _ => pure a).trans (map_eq_pure_bind ..).symm)
include h₁ h₂ in
theorem code_fixed (x) : ((compilerCode A σ x).via (fixing g)).Same (Anew.compile limits (OnWire.wired A) x) := by
  rw [compilerCode, Common.via_map, Common.via_serve]
  exact (Prog.Same.serve_host _ (step_rewiring I h₁ h₂ limits x.2) _).map _
end Averaging
open Averaging in
theorem idealSide_of (h : Fixes) : IdealSide := fun G F Φ α ρ K A le => by
  have nn := Common.Hop.chance_nonneg (MoulinUnaided.Engine.Shared.game (MoulinUnaided.EngineWire.naming OnWire.limits G) ρ K) ((byPoints Φ).run A)
  rw [idealGame, Common.Hop.Moment.chance_box]
  refine ENNReal.toReal_le_of_le_ofReal nn ?_
  rw [byPoints, run_rewired]
  refine (Sessions.Desks.averages_won (host (points Φ.plan) false) (fun _ => True) _ _).le' (averages_aside _ _ _) fun g => ?_
  obtain ⟨I, h₁, h₂⟩ := h Φ.plan _ _ (points Φ.plan) g
  rw [chance_same _ (code_fixed I A h₁ h₂), ← funext₂ h₁]
  refine le_of_eq_of_le (ENNReal.ofReal_toReal ?_).symm (ENNReal.ofReal_le_ofReal ((left_fixed ρ K I A).trans_le (le I)))
  exact ne_top_of_le_ne_top ENNReal.one_ne_top Sessions.Desks.val_le_one
end Glaze.Game.Quantum.Tossing

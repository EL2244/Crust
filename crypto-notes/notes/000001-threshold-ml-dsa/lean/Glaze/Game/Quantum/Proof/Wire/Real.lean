import Glaze.Game.Quantum.Proof.Wire.Plan
import Glaze.Game.Quantum.Proof.Joined.Layers
import Glaze.Game.Quantum.Proof.Tosses.Moved
/-! # From the real game to real tosses over ideal tags and ciphertexts -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.Quantum.Tossing.Reals
open Common hiding Vec
open Common.Channels Classical Function
open Moulin.Engine (Setup Face After Crs)
open MoulinUnaided.EngineWire
open OnWire (limits desk)
open scoped ENNReal

section
variable {Q Z τ β : Type} {RQ : Q → Type} {V : Z → Type} (H : (x : Q) → τ → PMF (RQ x × τ)) (ν : (z : Z) → PMF (V z))
theorem kept_left (x : Q) (e : Tab V) (T : τ) : under H (keeps ν) (.inl x) (e, T) = (H x T).map fun r => (r.1, e, r.2) := by
  simp only [under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem kept_right (p : Prog Z V β) (e : Tab V) (T : τ) :
    lawWith (under H (keeps ν)) (onRight p) (e, T) = (lawWith (ro ν) p e).map fun r => (r.1, r.2, T) := by
  rw [onRight, lawWith_via, ← lawWith_abs (h := ro ν) (fun e => (e, T)) fun z e => ?_]
  refine .symm ((lawWith_call _ (Sum.inr z) _).trans ?_)
  cases h : e z with
  | some v => rw [ro_some _ h, PMF.pure_map]; simp only [under, keeps, h]; exact PMF.pure_map _ _
  | none => rw [ro_none _ h, PMF.map_comp]; simp only [under, keeps, h, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
end

variable {G : Setup} {F : Face G} (Φ : Suite G) {α : Type} (ρ : Moulin.Engine.Rules G) (K : After F α)
/-- The hops on streams and tags, with the tosses left real. -/
theorem prims_real {Z : Prog (Prim Φ) (Prim.Ans Φ) Prop} {a : ℕ} (ha : Z.Calls isTest a) :
    Channels.win (under (streamHost Φ) primitives) Z ((fun _ _ _ => default, .init _), fun _ => none) ≤
      Channels.win (forms false true) Z (.init Φ) + a * (Fintype.card Φ.Tag : ℝ≥0∞)⁻¹ := by
  have c := Coupled.run_mean (c := fun _ => 0) (κ := 1) (δ := 0) (Inv := fun _ => Agree) le_rfl
    (fun x s t _ _ hi => by simpa using step_streams x s t hi) (spent_zero Z)
    (s := ((fun _ _ _ => default, .init _), fun _ => none)) (t := .init Φ) ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩ (F := ind) ind_le_one
  simp only [pow_zero, one_mul, mul_zero, add_zero] at c
  exact c.trans (tags_le true ha _)
theorem gadgets_toss {γ : Type} (x : Prim Φ) (hx : ∀ y, x ≠ .toss y) (b : Gadgets Φ) (t) (φ : x.Ans → Gadgets Φ → Tosses.State Φ.plan → γ) :
    (gadgets x { b with toss := t }).map (fun r => φ r.1 r.2 b.toss) = (forms false true x b).map fun r => φ r.1 { r.2 with toss := t } r.2.toss := by
  have e : forms false true x b = gadgets x b := by
    rw [← forms_false]; cases x <;> first | rfl | exact absurd rfl (hx _)
  rw [e]
  cases x
  case toss y => exact absurd rfl (hx y)
  all_goals
    simp only [gadgets]
    try split_ifs
  all_goals first | (simp only [PMF.pure_map, PMF.map_comp]; done) | (simp only [PMF.pure_map, PMF.map_comp]; rfl)
attribute [local irreducible] constants wire in
theorem layer_run (A : MoulinUnaided.EngineWire.Attacker F Φ α) : (tossLayer Φ ρ K).run A () = aside K.ν (constants >>= fun s => onRight K.init >>= fun y =>
    (OnWire.wired A (y.1, s)).serve (midway Φ ρ K s) ((⟨[], [], 0⟩, y.2), .init Φ) >>= fun r => onRight (K.last r.1 r.2.1.2)) := by
  refine congrArg (aside K.ν) ?_
  refine (LawfulMonad.bind_assoc (m := Prog _ (Two (Tosses.Call.Ans Φ.plan) K.V)) ..).trans (congrArg _ (funext fun s => ?_))
  refine (LawfulMonad.bind_assoc (m := Prog _ (Two (Tosses.Call.Ans Φ.plan) K.V)) ..).trans (congrArg _ (funext fun y => ?_))
  exact Joining.carried_pair (fun s : Crs G => wire limits s.W) (fun s => midway Φ ρ K s) s _ _ _ fun a z => onRight (K.last a z.1.2)
attribute [local irreducible] constants wire in
theorem layer_whole (A : MoulinUnaided.EngineWire.Attacker F Φ α) :
    Channels.win (Tosses.host true) ((· = true) <$> (tossLayer Φ ρ K).run A ()) (.init _) = Channels.win (forms false true) (From.whole ρ K (OnWire.wired A)) (.init Φ) := by
  rw [layer_run, Channels.win, aside, mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_seq, lawWith_constants, mean_map, From.whole, win_draw]
  refine mean_congr _ fun s _ => ?_
  erw [mean_lawWith_seq, kept_right, mean_map, win_draw]
  refine mean_congr _ fun y _ => ?_
  erw [mean_lawWith_seq, mean_lawWith_serve]
  refine win_inside (ops ρ K s) (verdict K) (forms false true) (under (under (Tosses.host true) (keeps K.ν)) (midway Φ ρ K s))
    (fun a b => ((a.1, { b with toss := .init _ }), a.2, b.toss)) (fun x a b => ?_) (fun x a b => ?_) _ (fun x a b => ?_) _
    ((⟨[], [], 0⟩, y.1.2), y.2) (.init Φ)
  · rw [under]; erw [kept_right]; simp only [mid, ops, lawWith_map, PMF.map_comp]; rfl
  · by_cases h : ∃ y, x = .toss y
    · obtain ⟨y, rfl⟩ := h
      rw [under]
      erw [lawWith_call_seq, kept_left]
      simp only [forms, PMF.map_comp, PMF.bind_map, PMF.map_bind, comp_def, lawWith, PMF.pure_map]
      rfl
    · have hx (y) : x ≠ .toss y := fun e => h ⟨y, e⟩
      have m (z) : midway Φ ρ K s (.inr x) z = onRight (mid ρ s K (.inr x) z) := by
        cases x <;> first | rfl | exact absurd rfl (hx _)
      rw [under, m]; erw [kept_right]
      simp only [mid, lawWith_map, lawWith_sample, PMF.map_comp]
      exact gadgets_toss Φ x hx b (.init _) fun v z t => (v, (a.1, z), a.2, t)
  · dsimp only; erw [kept_right]; rw [MoulinUnaided.EngineWire.verdict, mean_map, mean_map, mean_lawWith_map]
theorem realSide_of (h : Moved) : RealSide := fun G F Φ α ρ K A m hA => by
  intro D
  have calls : (From.whole ρ K (OnWire.wired A)).Calls isTest (256 * m) := fun s y => calls_inside _ _ (Prog.Calls.map
    (Prog.Calls.serve (k := 256) (o := isMessage) (fun x w => by
      have := calls_wire (o := isTest) (a := 1) (b := 0) (c := 0) (fun x => by simp) limits s.W x w
      exact this.mono (by simp)) ((hA _).of_le fun y => by cases y <;> exact id) _)) _
  have c := prims_real Φ calls
  rw [← From.open_whole, ← layer_whole, ← wins_eq_r] at c
  have f2 : ((256 * m : ℕ) : ℝ≥0∞) * (Fintype.card Φ.Tag : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp)
  have r := toReal_le_add (PMF.apply_ne_top _ _) f2 c
  have p (x : Prog K.Z K.V Prop) : (Env.random K.ν).Pr x = (mean (lawWith (ro K.ν) x fun _ => none) fun r => ind r.1).toReal := by
    rw [Env.pr_eq_mean]; exact congrArg _ (mean_pure ..)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv] at r
  rw [← p] at r
  have d := hashed_le K D
  rw [h Φ.plan, OnWire.chance, prfMany, div_eq_mul_inv, wins]
  push_cast at r
  change (Env.random K.ν).Pr (aside _ D) ≤ _ at r
  linarith
end Glaze.Game.Quantum.Tossing.Reals
theorem Glaze.Game.Quantum.Tossing.realSide : Glaze.Game.Quantum.Tossing.RealSide :=
  Glaze.Game.Quantum.Tossing.Reals.realSide_of Glaze.Game.Quantum.Tossing.moved

import Common.OracleGames.Proof.CountLaw
import Glaze.Finer.Game.Proof.Parts.Frugal
-- A copy of `Glaze.Game.Proof.Parts.ThriftyEngine` for cells of 11 bits and more signers.
/-! # The compiler, the real game and the engine's solvers answer a small call by one draw or one call -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.OnParts
open Common hiding Vec
open Common.Threshold Function Classical OnEngine
open Moulin.Engine (Setup Face After Crs Top Mode World)
open OnWire (limits desk)
open MoulinUnaided.EngineWire
variable {G : Setup} {α : Type} {F : Face G} {Φ : Suite G} {b : ℕ} (c : F.Q → Bool)

/-- The draws of the tables of the engine's oracle are light. -/
def TablesLight (Φ : Suite G) (b : ℕ) : Prop := (∀ s j r z, Light b (Tosses.hash (P := Φ.plan) (.commit s j r) z)) ∧
  ∀ x i t, Light b (Parts.byParts (Λ := Φ.tables) (.part x i) t)
def small : MoulinUnaided.EngineWire.Move F Φ ⊕ MoulinUnaided.EngineWire.Small Φ → Bool
  | .inl (.G (.commit ..)) | .inr _ => true | .inl (.base x) => c x | _ => false
def asked : (MoulinUnaided.EngineWire.Op F ⊕ Prim Φ) ⊕ MoulinUnaided.EngineWire.Small Φ → Bool
  | .inl (.inr (.toss (.G (.commit ..)))) | .inr _ => true | .inl (.inl (.base x)) => c x | _ => false
def tabled {Q : Type} (o : Q → Bool) : Q ⊕ Parts.Call Φ.tables → Bool | .inl y => o y | .inr (.part ..) => true | _ => false
def onNet : Moulin.Engine.Move F → Bool | .base x => c x | _ => false
def onTop : Top F → Bool | .base x => c x | _ => false
variable {c}

theorem brief_wiring (W x w) (m : small (Φ := Φ) c x) : Brief b (asked c) (wiring limits W x w) := by
  rcases x with (x | _ | _ | _ | _ | (_ | _ | _) | _) | y
  case inl.base => exact ⟨m, fun _ => ⟨_, rfl⟩⟩
  case inl.G.commit => exact ⟨rfl, fun _ => ⟨_, rfl⟩⟩
  case inr => exact ⟨rfl, fun _ => ⟨_, rfl⟩⟩
  all_goals exact absurd m Bool.false_ne_true
theorem frugal_wired (x) : Frugal b (small c) (asked c) fun A : Asker F Φ α => wired A x :=
  ((Frugal.self x).serve (brief_wiring _) _).map _
theorem brief_keeping (hΦ : TablesLight Φ b) {Q : Type} {R : Q → Type} {o : Q → Bool} (y t) (m : tabled (Φ := Φ) o y) :
    Brief b o (keeping (R := R) Parts.byParts y t) := by
  rcases y with y | (_ | _ | _)
  case inl => exact (Brief.asks (o := o) (x := y) m).map _
  case inr.part => exact .draws (hΦ.2 ..)
  all_goals exact absurd m Bool.false_ne_true
theorem brief_compiling (hΦ : TablesLight Φ b) (S x z) (m : asked (Φ := Φ) c x) : Brief b (tabled (onNet c)) (compilingParts limits S x z) := by
  rcases x with ((x | _ | _ | _ | _) | (_ | _ | _ | _ | ((_ | _ | _) | _ | _ | _) | _)) | y
  case inl.inl.base => exact ⟨m, fun _ => ⟨_, rfl⟩⟩
  case inl.inr.toss.G.commit => exact ⟨hΦ.1 .., fun _ => ⟨_, rfl⟩⟩
  case inr => exact ⟨rfl, fun _ => ⟨_, rfl⟩⟩
  all_goals exact absurd m Bool.false_ne_true
theorem frugal_compile (hΦ : TablesLight Φ b) (x) : Frugal b (small c) (onNet c) fun A : Asker F Φ α => compile A x :=
  ((((frugal_wired _).serve (brief_compiling hΦ _) _).map _).serve (brief_keeping hΦ) _).map _

theorem brief_answer (ρ s) (μ : Mode F) (x w) (m : c x) : Brief b (onTop c) (ofCoins (Moulin.Engine.answer ρ s μ (.base x) w)) := by
  simp only [Moulin.Engine.answer]
  split_ifs
  exacts [⟨m, fun _ => ⟨_, rfl⟩⟩, trivial]
theorem brief_shared (ρ S) (μ : Mode F) (x w) (m : onNet c x) : Brief b (onTop c) (ofCoins (MoulinUnaided.Engine.Shared.answer ρ S μ x w)) := by
  cases x
  case base x => exact brief_answer ρ MoulinUnaided.Engine.Shared.noStr μ x w m
  all_goals exact absurd m Bool.false_ne_true
theorem frugal_simulator (ν : MoulinUnaided.Engine.Shared.Naming G) (ρ i) : Frugal b (onNet c) c
    fun B : F.I × Crs ν.N → Net F α => (MoulinUnaided.Engine.Shared.simulator ν ρ).run B i := by
  refine Frugal.layer (oz := fun _ => false) _ (fun x t m => ?_) (fun _ h => absurd h Bool.false_ne_true) i
  refine Brief.via (o := onTop c) ((ofCoins_map ..).symm ▸ (brief_shared ρ _ _ x t.2 m).map _) fun y m => ?_
  cases y
  case base y => exact .asks m
  all_goals exact absurd m Bool.false_ne_true

variable {K : After F α} (hK : ∀ x k, c x → Brief b (fun _ => true) (K.answer x k))
include hK
theorem brief_around (y k) (m : onTop c y) : Brief b (fun _ => true) (K.around y k) := by
  cases y
  case base y => exact hK y k m
  all_goals exact absurd m Bool.false_ne_true
theorem frugal_under (hν : ∀ z, Light b (K.ν z)) (ν : MoulinUnaided.Engine.Shared.Naming G) (ρ) {ι β : Type} (pre : ι → Moulin.Engine.M β) (post accept i) :
    Frugal b (onNet c) (fun _ => false) fun B : F.I × Crs ν.N → Net F α => (MoulinUnaided.Engine.Shared.under ν ρ K pre post accept).run B i := by
  refine Frugal.layer (oz := fun _ => true) _ (fun x t m => ?_) (fun z _ => hν z) i
  exact (((brief_shared ρ _ _ x t.2.1 m).serve (brief_around hK) _).map _).via fun _ _ => .asks rfl
theorem brief_below (hΦ : TablesLight Φ b) (ρ s x z) (m : asked (Φ := Φ) c x) : Brief b (tabled Sum.isLeft) (belowParts ρ s K x z) := by
  rcases x with ((x | _ | _ | _ | _) | (_ | _ | _ | _ | ((_ | _ | _) | _ | _ | _) | _)) | y
  case inl.inl.base =>
    refine Brief.via (o := Sum.isLeft) (Brief.map (Brief.via (o := fun _ => true) (Brief.serve (o := onTop c) ?_ (brief_around hK) _)
      fun _ _ => ?_) _) fun _ m => ?_
    exacts [(ofCoins_map ..).symm ▸ (brief_answer ρ s _ x _ m).map _, ⟨rfl, fun _ => ⟨_, rfl⟩⟩, ⟨m, fun _ => ⟨_, rfl⟩⟩]
  case inl.inr.toss.G.commit => exact ⟨hΦ.1 .., fun _ => ⟨_, rfl⟩⟩
  case inr => exact ⟨rfl, fun _ => ⟨_, rfl⟩⟩
  all_goals exact absurd m Bool.false_ne_true
attribute [local irreducible] constants in
theorem frugal_open (hΦ : TablesLight Φ b) (ρ) : Frugal b (small c) Sum.isLeft fun A : Asker F Φ α => openGame ρ K A := by
  refine (Frugal.serve (o' := tabled Sum.isLeft) ?_ (brief_keeping hΦ) _).map _
  exact .after _ fun s => .after _ fun (i, k) => ((frugal_wired (i, s)).serve (brief_below hK hΦ ρ s) _).bind _
theorem frugal_prf (hΦ : TablesLight Φ b) (ρ) : Frugal b (small c) Sum.isLeft fun A : Asker F Φ α => toPrf K (openGame ρ K A) := by
  refine (frugal_open hK hΦ ρ).via fun y m => ?_
  rcases y with y | y
  exacts [⟨rfl, fun _ => ⟨_, rfl⟩⟩, absurd m Bool.false_ne_true]
theorem frugal_hash (hΦ : TablesLight Φ b) (ρ) : Frugal b (small c) (fun _ => true) fun A : Asker F Φ α => toHash K (openGame ρ K A) := by
  refine ((frugal_open hK hΦ ρ).serve (fun y T m => ?_) _).bind _
  rcases y with y | y
  exacts [⟨rfl, fun _ => ⟨_, rfl⟩⟩, absurd m Bool.false_ne_true]
omit hK

/-! ## The joined game -/
variable {Γ : Setting} {P : Above Γ} {M : Model P.scheme} {C : Finset (Party Γ.ρ)} {R : ℕ}
/-- The calls of the oracles that a mark names. -/
def onOracle {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (c : O → Bool) : Common.Threshold.Move S → Bool
  | .oracle z => c z | _ => false
def onCall (c : P.O → Bool) : (rest C R M).Call → Bool := Sum.elim (onOracle c) fun _ => false
theorem small_of {Ψ : Suite (setup Γ C R)} (c : P.O → Bool) (x) (m : isSmall (M := M) (Φ := Ψ) c x) : small (F := (rest C R M).face) (onCall c) x := by
  rcases x with (((_ | _ | _ | _) | _) | _ | _ | _ | _ | (_ | _ | _) | _) | y <;> exact m
theorem frugal_translate (c : P.O → Bool) (i) : Frugal b (onCall c) (onOracle c)
    fun B : (rest C R M).I → Prog (rest C R M).Call (rest C R M).Reply (Forgery (types Γ)) => translate B i := by
  refine ((Frugal.self i).serve (fun x w m => ?_) _).map _
  rcases x with (_ | _ | _ | _) | _
  case inl.oracle => exact ⟨m, fun _ => ⟨_, rfl⟩⟩
  all_goals exact absurd m Bool.false_ne_true
theorem frugal_reduce {Ψ : Suite (setup Γ C R)} (hΨ : TablesLight Ψ b) (c : P.O → Bool) (r x) :
    Frugal b (isSmall c) (onOracle c) fun A : Attacker M Ψ => reduce r A x :=
  ((frugal_translate c x).comp fun i => (frugal_simulator (F := (rest C R M).face) _ _ i).comp (frugal_compile hΨ)).mono le_rfl (small_of c)
    fun _ m => m
theorem brief_rest (x k) (m : onCall (fun _ => true) x) : Brief b (fun _ => true) (((rest C R M).after layout).answer x k) := by
  rcases x with (_ | _ | _ | _) | _
  case inl.oracle => exact ⟨rfl, fun _ => ⟨_, rfl⟩⟩
  all_goals exact absurd m Bool.false_ne_true
theorem brief_drawn (x k) (m : onCall (fun _ => true) x) : Brief b (fun _ => true) (((draw (C := C) (R := R) (M := M)).after layout).answer x k) := by
  rcases x with (_ | _ | _ | _) | _
  case inl.oracle => exact ⟨rfl, fun _ => ⟨_, rfl⟩⟩
  all_goals exact absurd m Bool.false_ne_true
theorem thrifty_of (h : ∀ (G : Setup) (Φ : Suite G), TablesLight Φ (2 ^ 17)) : OneDraw := fun Γ P M C R Φ r => by
  have s := small_of (M := M) (Ψ := Φ) fun _ => true
  refine ⟨fun x => (frugal_reduce (h ..) _ r x).mono le_rfl (fun _ m => m) fun y m => ?_,
    (frugal_prf (F := (rest C R M).face) brief_rest (h ..) _).mono le_rfl s fun _ m => m,
    (frugal_hash (F := (rest C R M).face) brief_rest (h ..) _).mono le_rfl s fun _ m => m, fun b hb hν ι β pre post accept i => ?_⟩
  · cases y <;> exact m
  · have t : TablesLight Φ b := ⟨fun _ _ _ _ => ((h _ Φ).1 ..).raise hb, fun _ _ _ => ((h _ Φ).2 ..).raise hb⟩
    exact ((frugal_under (F := (rest C R M).face) brief_drawn hν _ _ pre post accept i).comp (frugal_compile t)).mono le_rfl s fun _ m => m

end Glaze.Game.OnParts

import Graupel.Proof.IdealKeygen.Plan
import Graupel.Turns.Keys.Strong.Proof.LowPlan
import Graupel.Turns.Keys.Strong.Statement.Plain
open Graupel.Proof
/-! # After key generation, the strong forms of Graupel: the games and the hops above the ideal signer -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Plain
open Classical Finset Function Common Common.Threshold
open Common (Game Layer Gains Sends)
open Common.Hop (once)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Two.Up.Held (Ask floods)
open Graupel.Tamper (Change any ora)
open Graupel.Tamper.Release (Opens)
open Graupel.IdealKeygen (halves bare blank below)
open Graupel.Release.Marks (Done given beyondGoal)
open WithTokens (drawing low)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (o : Origin) (C : Finset Party)

/-! ## The games -/
def ideal (strict : Bool) : Game (Given E) (Reply o (Moves F T N) Change) (Forgery types) := let Γ := Graupel.ideal F T N .opened C strict
  (graupel F T N C).playing o C Γ.ν (fun z => call (Sum.inr (Sum.inl z))) [] Γ.host (noting F T N Opens)
    (fun f l g => (Release.Marks.ideal F T N C strict).last f (g, l)) false
def listing := WithTokens.both o (Release.Marks.control (rosters E T N C) (links F T N C) caps) Wide.Call.isOra ((none, [], []), []) id
  (fun (d : Change) s => ((d.below s.1.1, s.1.2), s.2)) fun b s => ((below b s.1.1, s.1.2), s.2)
def shares := let L := Release.Marks.shares (rosters E T N C) (links F T N C) caps 0
  drawing o (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Wide.Op.isOra (Prod.map blank id) halves
    fun d κ s => (d.store E T N C κ s.1, s.2)
def middle := let L := Release.Marks.middle (rosters E T N C) (links F T N C) caps 0
  drawing o (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Wide.Op.isOra (Prod.map blank id) halves
    fun d κ s => (d.store E T N C κ s.1, s.2)
variable (E)
def guard := IdealKeygen.relayed (D := o.Choice) (Tamper.passing (Release.Marks.guard (rosters E T N C)) Ask.isOra any (none, []) id
  fun (d : Change) s => pure (d.low s.1, s.2)) (onBelow Ask.isOra) any (Prod.map bare id) halves fun κ s => (s.1, κ, s.2.2)
def holders := let L := Graupel.Release.holders (rosters E T N C) caps 0 given
  drawing o (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Ask.isOra id id fun d κ s => d.store E T N C κ s
def handed := let L := Graupel.Release.handed (rosters E T N C) caps 0 given
  drawing o (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Ask.isOra id id fun d κ s => d.store E T N C κ s
def offsets := IdealKeygen.relayed (D := o.Choice) (Tamper.passing (Graupel.Release.passing
    (Reductions.toHeld (rosters E T N C) (Sign.Output × List Done)) (Up.Keys engine)) Ask.isOra any (none, []) id
    fun (d : Change) s => pure ⟨d.below s.T, d.disks E T N C 0 s.d, s.y⟩) (onBelow Ask.isOra) any id id
  fun (κ : Up.Keys engine) s => (s.1, ⟨below (halves κ) s.2.T, s.2.d, s.2.y⟩)
def held := let L := Graupel.Release.held (rosters E T N C) caps 0 given
  drawing o (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Up.Held.Call.isOra id id fun _ _ s => s
def asks := let L := Graupel.Release.asks (rosters E T N C) caps 0 given
  drawing o (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Up.Held.Call.isOra id id fun _ _ s => s
variable {E}

/-! ## The hops -/
def Always (p : ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (o : Origin) (_ : Finset Party), Forger F T N o → Prop) : Prop :=
  ∀ E F T N o C A, T ≤ N → N ≤ 128 → #C < T → p E F T N o C A
def Fitting (p : ∀ (E : Evaluator) (_ : Primitives E) (_ _ : ℕ) (_ : Origin) (_ : Finset Party), Prop) : Prop :=
  ∀ E F T N o C, (rosters E T N C).Fits → p E F T N o C
/-- A list that wins solves MSIS, or the packed list goes beyond the released attempts. -/
def Split : Prop := ∀ (form : Form) (E : Evaluator) (F : Primitives E) T N o C n (A : Caller F T N o Graupel.Many),
  (∀ i, Leaves (·.2.2.length ≤ n) (A i)) → chance F T N o C Opens (goal F T N form) A ≤
    World.rom.msis65 ((solver F T N o C n form).run A) + chance F T N o C Opens (beyondGoal F T N) ((first F T N o n form).run A)
/-- Each count lies below the count on ciphertexts, at one more ε in the clear. -/
def Counts : Prop := ∀ (form : Form) (E : Evaluator) (F : Primitives E) T N (o : Origin) C (c : Count) (ε : ℝ) A, 0 ≤ ε →
  o.Correct E ε → chance F T N o C c.test (goal F T N form) A ≤ chance F T N o C Opens (goal F T N form) A + (c.error ε - ε)
def Outer : Prop := Always fun _ F T N o C A => chance F T N o C Opens (beyondGoal F T N) A ≤
  advantage (prf F) ((toPrf F T N o C (beyondGoal F T N)).run A ()) + collision F ((toCollision F T N o C).run A ()) + 1 / 2 ^ 257 +
    (ideal F T N o C false).chance A
def Mus : Prop := Always fun _ F T N o C A => ∀ (v : Gains) (M : ℕ), v.Bounds (isOracle o) A → Sends (isOracle o) A M →
  (ideal F T N o C false).chance A ≤ (ideal F T N o C true).chance A + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512)
def Mirrors : Prop := Always fun _ F T N o C A => (∀ i, Leaves (fun f : Forgery types => weight f.sig.h ≤ 55) (A i)) →
  (ideal F T N o C true).chance A ≤
    (Commit.real (Up.seals caps engine.toEngine)).chance ((shares F T N o C).run ((listing F T N o C).run ((toWide F T N o C).run A)))
def Waits : Prop := Fitting fun _ F T N o C => ∀ B,
  (Commit.last (Up.seals caps engine.toEngine)).chance ((shares F T N o C).run ((listing F T N o C).run B)) ≤
    (Up.Pad.real (Wide.pads (rosters _ T N C) (links F T N C))).chance ((middle F T N o C).run ((listing F T N o C).run B))
def Agrees : Prop := Fitting fun E F T N o C => ∀ B,
  (Up.Pad.ideal (Wide.pads (rosters _ T N C) (links F T N C))).chance ((middle F T N o C).run ((listing F T N o C).run B)) ≤
    (once Up.Draws.dist false).chance
      ((holders E T N o C).run ((guard E T N o C).run ((toHanded F T N o C).run ((control F T N o C).run B))))
def Fresh : Prop := Fitting fun E _ T N o C => ∀ B,
  (once Up.Draws.dist true).chance ((holders E T N o C).run B) ≤ Game.chance (handed E T N o C) B
def Avoids : Prop := Always fun E F T N o C A => ∀ i, Law.Calls (onBelow Tamper.resharing)
  ((guard E T N o C).run ((toHanded F T N o C).run ((control F T N o C).run ((toWide F T N o C).run A))) i) 0
def Relayed : Prop := Fitting fun E _ T N o C => ∀ B, (∀ i, Law.Calls (onBelow Tamper.resharing) (B i) 0) →
  Game.chance (handed E T N o C) B ≤ Game.chance (held E T N o C) ((offsets E T N o C).run B)
variable (E) in
/-- The keys for which some draw and change pass the test and miss the bounds on phases have chance at most e. -/
def Rare (e : ℝ) : Prop := Graupel.chance (Two.Actual.keys engine) (fun κ => ∃ c : o.Choice, ∃ κ' ∈ (low o c κ).support, ∃ d : Change,
  d.passes κ' ∧ ¬ (rosters E T N C).Exact (d.low κ')) ≤ .ofReal e
def Ranged : Prop := ∀ (E : Evaluator) T N (o : Origin) C ε, 0 ≤ ε → o.Correct E ε → Rare E T N o C (ε + 2 ^ (-194 : ℝ))
def Hop5 : Prop := Fitting fun E _ T N o C => ∀ e, 0 ≤ e → Rare E T N o C e → ∀ B, Game.chance (held E T N o C) B ≤
  (floods (Sign.Top.dist engine.toEngine) N 0 SumRequest.real).chance ((asks E T N o C).run B) + e
/-- The hash answers by v, and the matrix at rho is A. -/
def trueAsk {E : Two.Sign.Engine} {S : Two.Up.Setup E} {D D₀ ρ : Type} (v : Bytes → Out) (rho : Key) (A : Mat) :
    (x : (Ask S ⊕ D) ⊕ D₀) → IdealKeygen.Drawn (Tamper.Named Up.Held.Ask.Reply D) D₀ ρ x → Prop
  | .inl (.inl x), y => Sign.Low.trueAsk v rho A x y
  | _, _ => True
/-- The caller returns a list of valid signatures with different commitments. -/
def Sound {E : Two.Sign.Engine} {S : Two.Up.Setup E} {D D₀ ρ : Type} (B : Two.Up.Given S → Prog _
    (IdealKeygen.Drawn (Tamper.Named (Up.Held.Ask.Reply (S := S)) D) D₀ ρ) Sign.Output) : Prop :=
  ∀ v A i, Sign.Low.Gives (trueAsk v i.1.rho A) (Sign.Low.Sound v ⟨i.1.rho, A, high i.1.T⟩) (B i)
def Packed : Prop := ∀ (E : Evaluator) (F : Primitives E) T N o C n (A : Caller F T N o Graupel.Many), let A' := (packs F T N o n).run A
  (∀ i, Leaves (fun f : Forgery types => weight f.sig.h ≤ 55) (A' i)) ∧
  Sound ((toHanded F T N o C).run ((control F T N o C).run ((toWide F T N o C).run A')))
def Known : Prop := Fitting fun E _ T N o C => ∀ B, Sound B →
  (floods (Sign.Top.dist engine.toEngine) N 0 (SumRequest.ideal (2 ^ caps.bits))).chance
      ((asks E T N o C).run ((offsets E T N o C).run ((guard E T N o C).run B))) ≤
    Game.chance (sign o fun _ => False) ((toSign E T N o C).run ((toHeld E T N o C).run B))
def Hop10 : Prop := ∀ o B v, Sign.Positive v → v.Bounds ora B →
  Common.Near (Game.chance (bare' o .ideal) B) (Game.chance (bare' o .hidden) B)
    (v.hideX 1 (Sign.own caps) Sign.eSeed) (v.hideE 1 (Sign.own caps) Sign.eSeed)
structure Hops : Prop where
  (split : Split) (counts : Counts) (outer : Outer) (mus : Mus) (mirrors : Mirrors) (waits : Waits) (agrees : Agrees) (fresh : Fresh)
  (avoids : Avoids) (relayed : Relayed) (ranged : Ranged) (hop5 : Hop5) (packed : Packed) (known : Known) (hop10 : Hop10)
end Graupel.Turns.Keys.Strong.Plain

import MoulinUnaided.Carries.Proof.Model.Simulator
open Common Common.Coin Shared.Circuit.Stock
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α σ ι : Type}

def coveredRealC : Code G := fun D j x => do
  let v : Fin 86 → O ← family fun i => hard (G := G) (if i.val < 2 then 1 else 128)
  D.coveredC (fun | .line .ca => D.plain (coverW v 0) .ca + coverE (G := G) v 0 .ca | .cm g => D.hide (coverW v 0) g
                   | .line (.cb g) => D.plain (coverW v 0) (.cb g) + coverE (G := G) v 0 (.cb g) | _ => 0) j x
def coveredFlatC : Code G := fun D j x => do
  let u : Field G → O ← (flat : PartyProg G _)
  D.coveredC (fun | .line .ca => u (.line .ca) | .cm g => u (.cm g) | .line (.cb g) => u (.line (.cb g)) | _ => 0) j x
def stagedC (n : ℕ) : Code G := fun D j x => do
  let (w, e) ← secrets j (.around 3.2 0)
  let e0 : Fin 1 → O ← family fun _ => hard (G := G) 1; let e1 : Fin 1 → O ← family fun _ => hard (G := G) 1
  let nz : Fin 176 → O ← family fun _ => hard (G := G) 1
  let u : Field G → O ← (flat : PartyProg G _)
  D.formedC (fun
    | .line (.ua i c) => if n < 1 then D.plain w (.ua i c) + e (.ua i c) else if i = j then u (.line (.ua i c)) else 0
    | .line (.ub g) => if n < 1 then D.plain w (.ub g) + e (.ub g) else u (.line (.ub g))
    | .kb r => if n < 2 then Γ • (w .sk) - D.s.ka r * w .uk + e1 r else u (.kb r)
    | .ka r => if n < 3 then D.s.ka r * w .sk + e0 r else u (.ka r)
    | .ct k => if n < 3 then D.s.a k * w .sk + (Moulin.P : ℤ) • nz k else u (.ct k) | _ => 0) j x

def CoversC : Prop := ∀ (G : Setup) (D : Scene G) j, D.Ok j → let real : Code G := fun D => D.partyC
  Dom (grow (-94)) 0 (D.run j real) (D.run j (coveredRealC)) ∧ Dom (grow (-94)) 0 (D.run j (coveredRealC)) (D.run j real)
def FormsC : Prop := ∀ (G : Setup) (D : Scene G) j, D.Ok j → let e := long true D.s + pow2 (-139)
  Dom (grow (-83)) e (D.run j (coveredFlatC)) (D.run j (stagedC 0)) ∧
  Dom (grow (-83)) (grow (-83) * e) (D.run j (stagedC 0)) (D.run j (coveredFlatC))
def SoundnessC : Prop := ∀ (G : Setup) (D : Scene G) j (σ : Type) (h : Network G σ) u, D.Ok j → D.s.Binding →
  mean (flows false h (logged do D.partyC j (← drawn j)) u) (fun r =>
    if ∃ kept ∈ r.1.1, ∃ y ∈ r.1.2, ∃ k ∈ y.2.2, D.Reads j y.1 y.2.1 k ∧ ¬ D.Sound y.1 y.2.1 y.2.2 kept then 1 else 0) ≤
  pow2 (-130.74) + long false D.s

variable (H : Bytes → Out) (ρ : Rules G) (𝒜 : Adv F α) (U : Upper F) (event : α → U.σ → Prop)
def plantedC (μ : Crs G → Trapdoor G → Mode F) : ℝ := PrM H do
  let s ← crs
  let ((f, _), w) ← U.play fun k => do let π ← trapdoor; let s := s.withTrapdoor π; runsC ρ s (μ s π) 𝒜 k
  pure (decide (event f w))
def gameAtC (i : ℕ) (own : Option (Code G)) (back : Bool) : ℝ :=
  plantedC H ρ 𝒜 U event fun s π => hybridC ρ s π i own back
def wonC (i : ℕ) (back : Bool) (own : Code G) : ℝ := PrM H do solveC ρ 𝒜 U event i back (← crs) own
def IsolatesC : Prop := Always fun G _ _ H ρ 𝒜 U event => ∀ i back (s : Crs G), s.Rings →
  ∃ (σ : Type) (pre : PMF (Option (Scene G × Party G × σ))) (h : Network G σ) (g : Kept G → σ → ℝ≥0∞), (∀ a u, g a u ≤ 1) ∧
    (∀ y, some y ∈ pre.support → y.1.Ok y.2.1 ∧ ∃ π, y.1.s = s.withTrapdoor π) ∧
    ∀ own, distM H (solveC ρ 𝒜 U event i back s own) true = mean pre (·.elim 0 fun y => worth true h (y.1.run y.2.1 own) y.2.2 g)
def PlantsC : Prop := Always fun G _ _ H ρ 𝒜 U event => chanceC H ρ U 𝒜 event ≤
  ∑ n ∈ range (32 * G.n), lwe H 16 Q0 6 6 (toPlantC ρ 𝒜 U event n) + plantedC H ρ 𝒜 U event fun s _ => realC ρ s
def StopsC : Prop := Always fun G _ _ H ρ 𝒜 U event =>
  plantedC H ρ 𝒜 U event (fun s _ => realC ρ s) ≤ gameAtC H ρ 𝒜 U event 0 none false + soundnessError ρ.nb + G.n / 2 ^ 295
def DrawsC : Prop := Always fun _ _ _ H ρ 𝒜 U event => ∀ i, gameAtC H ρ 𝒜 U event i none false ≤
  Real.exp (2 ^ (-75.791 : ℝ)) * gameAtC H ρ 𝒜 U event i (some fun D => D.partyC) false
def SplitsC : Prop := Always fun _ _ _ H ρ 𝒜 U event => ∀ i,
  gameAtC H ρ 𝒜 U event i (some fun D => D.partyC) false - wonC H ρ 𝒜 U event i false (fun D => D.partyC) ≤
    gameAtC H ρ 𝒜 U event (i + 1) none false - wonC H ρ 𝒜 U event i true (fun D => D.partyC) ∧
  wonC H ρ 𝒜 U event i true (fun D => D.partyC) ≤ gameAtC H ρ 𝒜 U event (i + 1) none false
def HopsC : Prop := Always fun G _ _ H ρ 𝒜 U event => ∀ i back, let w := wonC H ρ 𝒜 U event i back
  |w (coveredRealC) - w (coveredFlatC)| ≤ lwe H 1 Q 1 3 (toCkC ρ 𝒜 U event i back) ∧
  |w (stagedC 0) - w (stagedC 1)| ≤ ∑ j ∈ univ \ G.C, lwe H 16 Q0 6 38 (toRkC ρ 𝒜 U event i back j) ∧
  |w (stagedC 1) - w (stagedC 2)| ≤ lwe H 1 Q 1 1 (toUkC ρ 𝒜 U event i back) ∧
  |w (stagedC 2) - w (stagedC 3)| ≤ lwe H 1 Q 1 177 (toSkC ρ 𝒜 U event i back)
def RedrawsC : Prop := Always fun _ _ _ H ρ 𝒜 U event => ∀ i,
  wonC H ρ 𝒜 U event i false (stagedC 3) = wonC H ρ 𝒜 U event i true (stagedC 3)
def EndsC : Prop := Always fun _ _ _ H ρ 𝒜 U event =>
  gameAtC H ρ 𝒜 U event ρ.nb none false = boxedAtC H ρ 𝒜 U event
def WholeC : Prop := Always fun _ _ _ H ρ 𝒜 U event =>
  chanceC H ρ U 𝒜 event ≤ boundC ρ 𝒜 U event H (boxedAtC H ρ 𝒜 U event)
end Moulin.Engine

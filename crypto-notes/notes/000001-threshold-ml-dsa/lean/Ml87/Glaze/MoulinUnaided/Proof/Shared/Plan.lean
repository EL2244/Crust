import Ml87.Glaze.MoulinUnaided.Statement.EngineShared
import Ml87.Glaze.MoulinUnaided.Proof.EngineSharedSpec
-- A copy of `MoulinUnaided.Proof.Shared.Plan`, cut to what is used here, with no constant changed.
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α σ ι : Type} (ν : Naming G)

def strOf (S : Moulin.Engine.Task G → Crs G) : Move F → Crs G | .start _ t => S t | _ => noStr
def Peeks (w : World G) : Move F → Prop | .coin e d => Early w e d | _ => False
theorem answer_late (ρ : Rules G) (S : Moulin.Engine.Task G → Crs G) (μ : Mode F) {x : Move F} {w : World G} (h : ¬ Peeks w x) :
    answer ρ S μ x w = Moulin.Engine.answer ρ (strOf S x) μ x w := by
  cases x <;> first | rfl | exact if_neg h
theorem answer_early (ρ : Rules G) (S : Moulin.Engine.Task G → Crs G) (μ : Mode F) {e : Echo} {d : Digest G} {w : World G} (h : Early w e d) :
    answer ρ S μ (.coin e d) w = pure (some (w.coin e d, 0), w) := if_pos h
abbrev Adv (F : Face G) (ν : Naming G) (α : Type) := F.I → Crs ν.N → Coin.Prog (Move F) Move.Reply α
variable (H : Bytes → Out) (ρ : Rules G) (𝒜 : Adv F ν α) (U : Upper F) (event : α → U.σ → Prop)
def runs (s : Crs ν.N) (μ : Mode F) (𝒜 : Adv F ν α) (i : F.I) : Mid F (α × World G) :=
  (𝒜 i s).serve (answer ρ (ν.str s) μ) ⟨[], [], [], []⟩
def chance : ℝ := PrM H do
  let s ← crs
  let ((f, _), w) ← U.play (runs ν ρ s (real ρ) 𝒜)
  pure (decide (event f w))
def sim (i : F.I) : Mid F α := do
  let s ← crs; let π ← trapdoors ν; let s := s.withTrapdoor π
  Prod.fst <$> runs ν ρ s (hybrid ρ (ν.str s) (ν.keys π) ρ.nb) 𝒜 i
def toPlant (n : ℕ) (A : Fin 6 → Fin 6 → O) (b : Fin 6 → O) : M Bool := do
  let s ← crs
  let ((f, _), w) ← U.play fun i => do
    let s := { s with Ae := fun e i => A i e }.withTrapdoor (← trapdoors ν) n
    let s := { s with W := fun c g => if c ∈ ν.N.C ∧ 32 * c.val + g.val = n then b else s.W c g }
    runs ν ρ s (real ρ) 𝒜 i
  pure (decide (event f w))
def solve (i : ℕ) (back : Bool) (s : Crs ν.N) (own : Code G) : M Bool := do
  let ((f, v), w) ← U.play fun k => do
    let π ← trapdoors ν; let s := s.withTrapdoor π
    runs ν ρ s (hybrid ρ (ν.str s) (ν.keys π) i own back) 𝒜 k
  pure (decide (event f w ∧ i ∈ v.passed))
def solver (i : ℕ) (back : Bool) (pre : ι → M (Crs ν.N × Code G)) (x : ι) : M Bool :=
  pre x >>= fun y => solve ν ρ 𝒜 U event i back y.1 y.2
def plantTerm : ℝ := ∑ n ∈ range (32 * ν.N.n), lwe H 16 Q0 6 6 (toPlant ν ρ 𝒜 U event n) + 128 * #ν.cover / 2 ^ 294
def hide : ℝ := ∑ i ∈ range ρ.nb, ∑ back, (lwe H 1 Q 1 3 (fun A b => solver ν ρ 𝒜 U event i back (forCk ν) (A, b)) +
  ∑ n ∈ univ \ ν.N.C, lwe H 16 Q0 6 38 (fun A b => solver ν ρ 𝒜 U event i back (forRk ν n) (A, b)) +
  lwe H 1 Q 1 1 (fun A b => solver ν ρ 𝒜 U event i back (forUk ν) (A, b)) +
  lwe H 1 Q 1 177 (fun A b => solver ν ρ 𝒜 U event i back (forSk ν) (A, b))) + ρ.nb * 2 ^ (-135 : ℝ)
def bound (x : ℝ) : ℝ := plantTerm ν H ρ 𝒜 U event + soundnessError ρ.nb + factor ρ.nb * (hide ν H ρ 𝒜 U event + x)
def boxedAt : ℝ := PrM H do
  let (i, w) ← U.init
  let (f, w) ← (sim ν ρ 𝒜 i).serve (shut U) w
  pure (decide (event f w))

def Rows : Prop := ∀ (N : Setup) (cover : Finset (Finset (Party N))), (∀ B ∈ cover, #B ≤ 127) →
  mean (lawD (G := N) true (family fun _ : Party N => family fun _ : Fin 32 => do
    pure ((← family fun _ : Fin 6 => hard 16), (← family fun _ : Fin 6 => hard 16)))) (fun π : Trapdoor N =>
  if (∀ c g e, In 16 ((π c g).1 e) ∧ In 16 ((π c g).2 e)) ∧ ∀ B ∈ cover, ∀ g,
    ∑ c ∈ B, (len2 (π c g).1 + len2 (π c g).2) ≤ 4050 ^ 2 then 0 else 1) ≤ 128 * #cover / 2 ^ 295
def Setting : Prop := ν.Ok ∧ Moulin.Engine.Setting H ρ U event
def planted (μ : Crs ν.N → Trapdoor ν.N → Mode F) : ℝ := PrM H do
  let s ← crs
  let ((f, _), w) ← U.play fun k => do let π ← trapdoors ν; let s := s.withTrapdoor π; runs ν ρ s (μ s π) 𝒜 k
  pure (decide (event f w))
def gameAt (i : ℕ) (own : Option (Code G)) (back : Bool) : ℝ :=
  planted ν H ρ 𝒜 U event fun s π => hybrid ρ (ν.str s) (ν.keys π) i own back
def won (i : ℕ) (back : Bool) (own : Code G) : ℝ := PrM H do solve ν ρ 𝒜 U event i back (← crs) own
def Always (p : ∀ (G : Setup) (F : Face G) (α : Type) (ν : Naming G) (_ : Bytes → Out) (_ : Rules G) (_ : Adv F ν α)
    (U : Upper F), (α → U.σ → Prop) → Prop) : Prop :=
  ∀ G F α ν H ρ 𝒜 U event, Setting ν H ρ U event → p G F α ν H ρ 𝒜 U event
def Isolates : Prop := Always fun G _ _ ν H ρ 𝒜 U event => ∀ i back (s : Crs ν.N), s.Rings →
  ∃ (σ : Type) (pre : PMF (Option (Scene G × Party G × σ))) (h : Network G σ) (g : Kept G → σ → ℝ≥0∞), (∀ a u, g a u ≤ 1) ∧
    (∀ y, some y ∈ pre.support → y.1.Ok y.2.1 ∧ ∃ π, y.1.s = ν.str (s.withTrapdoor π) y.1.t) ∧
    ∀ own, distM H (solve ν ρ 𝒜 U event i back s own) true =
      mean pre (·.elim 0 fun y => worth true h (y.1.run y.2.1 own) y.2.2 g)
def Plants : Prop := Always fun _ _ _ ν H ρ 𝒜 U event => chance ν H ρ 𝒜 U event ≤
  ∑ n ∈ range (32 * ν.N.n), lwe H 16 Q0 6 6 (toPlant ν ρ 𝒜 U event n) + planted ν H ρ 𝒜 U event fun _ _ => real ρ
def Stops : Prop := Always fun _ _ _ ν H ρ 𝒜 U event => planted ν H ρ 𝒜 U event (fun _ _ => real ρ) ≤
  gameAt ν H ρ 𝒜 U event 0 none false + soundnessError ρ.nb + 128 * #ν.cover / 2 ^ 295
def Draws : Prop := Always fun _ _ _ ν H ρ 𝒜 U event => ∀ i, gameAt ν H ρ 𝒜 U event i none false ≤
  Real.exp (2 ^ (-75.791 : ℝ)) * gameAt ν H ρ 𝒜 U event i (some fun D => D.party) false
def Splits : Prop := Always fun _ _ _ ν H ρ 𝒜 U event => ∀ i,
  gameAt ν H ρ 𝒜 U event i (some fun D => D.party) false - won ν H ρ 𝒜 U event i false (fun D => D.party) ≤
    gameAt ν H ρ 𝒜 U event (i + 1) none false - won ν H ρ 𝒜 U event i true (fun D => D.party) ∧
  won ν H ρ 𝒜 U event i true (fun D => D.party) ≤ gameAt ν H ρ 𝒜 U event (i + 1) none false
def Hops : Prop := Always fun _ _ _ ν H ρ 𝒜 U event => ∀ i back, let w := won ν H ρ 𝒜 U event i back
  let by' {ι : Type} (pre : ι → M (Crs ν.N × Code _)) := solver ν ρ 𝒜 U event i back pre
  |w (coveredReal) - w (coveredFlat)| ≤ lwe H 1 Q 1 3 (fun A b => by' (forCk ν) (A, b)) ∧
  |w (staged 0) - w (staged 1)| ≤ ∑ n ∈ univ \ ν.N.C, lwe H 16 Q0 6 38 (fun A b => by' (forRk ν n) (A, b)) ∧
  |w (staged 1) - w (staged 2)| ≤ lwe H 1 Q 1 1 (fun A b => by' (forUk ν) (A, b)) ∧
  |w (staged 2) - w (staged 3)| ≤ lwe H 1 Q 1 177 (fun A b => by' (forSk ν) (A, b))
def Redraws : Prop := Always fun _ _ _ ν H ρ 𝒜 U event => ∀ i,
  won ν H ρ 𝒜 U event i false (staged 3) = won ν H ρ 𝒜 U event i true (staged 3)
def Ends : Prop := Always fun _ _ _ ν H ρ 𝒜 U event =>
  gameAt ν H ρ 𝒜 U event ρ.nb none false = boxedAt ν H ρ 𝒜 U event
def Whole : Prop := Always fun _ _ _ ν H ρ 𝒜 U event =>
  chance ν H ρ 𝒜 U event ≤ bound ν H ρ 𝒜 U event (boxedAt ν H ρ 𝒜 U event)
end MoulinUnaided.Engine.Shared

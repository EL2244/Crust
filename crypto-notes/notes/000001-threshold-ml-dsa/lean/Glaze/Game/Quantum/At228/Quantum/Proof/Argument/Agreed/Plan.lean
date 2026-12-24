import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Defs
/-! # The board rarely differs: the parts -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (Able Single Takes binds notes upTo)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (Counts challengeReads digestReads extractions short)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Argument.Agree
export Glaze.Game.Quantum.Argument.Agree (Moves Placed Walks)
end Glaze.Game.At228.Quantum.Argument.Agree
namespace Glaze.Game.At228.Quantum.Databases
export Glaze.Game.Quantum.Databases (Graded noted)
end Glaze.Game.At228.Quantum.Databases
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Agree
open Common hiding Vec
open Common.Threshold Polynomial Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call DB first Slot beside lift)
open Finset hiding image
open At228.Argument (Able binds upTo Takes notes IsChallenge tested HidesRow gaps agreeing colsOf Leads Single Runs)
open scoped ENNReal
variable {Γ : Setting}

/-! ## Chances -/
/-- **Labels may be calls.** -/
def Shifted : Prop := ByCounts fun _ C cap _ _ _ _ 𝒟 => deeply (five C cap) 𝒟 (·.2) ≤ fed C cap 𝒟 [] fun flag _ _ => flag
/-- The counts of the player. -/
structure Counts (C : Finset (Party Γ.ρ)) (cap q d h m : ℕ) (𝒟 : User Γ) : Prop where
  hash : ((ahead C cap).player 𝒟 ()).Caps isHash (Slot Want.isApart 1) q d (digestReads h m cap)
  extract : ((ahead C cap).player 𝒟 ()).Caps isExtract (Slot Want.isApart 1) q d (extractions m)
  challenge : ((ahead C cap).player 𝒟 ()).Caps isChallenge (Slot Want.isApart 1) q d (challengeReads h m)
  label : ((ahead C cap).player 𝒟 ()).Caps isLabel (Slot Want.isApart 1) q d (2 ^ 12 * cap)
  shown : ((ahead C cap).player 𝒟 ()).Caps isShown (Slot Want.isApart 1) q d (18 * m)
def Tallied : Prop := ByCounts fun _ C cap q d h m 𝒟 => Counts C cap q d h m 𝒟
/-- **A label is rarely early.** -/
def Timely : Prop := ∀ (Γ : Setting) C cap q d h m (𝒟 : User Γ), Counts C cap q d h m 𝒟 →
  fed C cap 𝒟 [] (fun _ _ early => early) ≤ (18 * m) ^ 2 / 2 ^ 512
/-- **Labels may be drawn first.** -/
def Taped : Prop := ∀ (Γ : Setting) C cap (𝒟 : User Γ) E (n : ℕ) (c : ℝ), (∀ ω : List Dig, ω.length = n → fed C cap 𝒟 ω E ≤ c) → fed C cap 𝒟 [] E ≤ c
/-- **All oracles but one may be fixed.** -/
def Parted : Prop := ∀ (Γ : Setting) (δ : Dare Γ) (α : Type) (p : Prog (Apart Γ) Told α) (E : α → Prop) (c : ℝ), 0 ≤ c →
  (∀ g, Extract.chance (R := Nothing) (fun e _ => e.elim) () (fun r => E r.1) (aside (fun _ => Common.unif δ.W) (p.via (δ.part g))) ≤ c) →
  (Env.random toldLaw).Pr (E <$> p) ≤ c
/-- **The four oracles** cover all challenges. -/
def Four' : Prop := ∀ Γ : Setting, ∃ δ₁ δ₂ δ₃ δ₄ : Dare Γ, δ₁.ε = 2⁻¹ ^ 242 ∧ δ₂.ε = 2⁻¹ ^ 263 ∧ δ₃.ε = 2⁻¹ ^ 252 ∧ δ₄.ε = 2⁻¹ ^ 229 ∧
  ∀ z, IsChallenge z → δ₁.pick z ≠ none ∨ δ₂.pick z ≠ none ∨ δ₃.pick z ≠ none ∨ δ₄.pick z ≠ none
/-- **A new entry seldom changes** what is spoilt or unlucky. -/
def Slow : Prop := ∀ (Γ : Setting) (δ : Dare Γ) g (ω : List Dig) (n k l : ℕ),
  Databases.Graded mark (Spoilt ω) (δ.Hits g) n k l ((3 * n + k + l + ω.length + 1) / 2 ^ 512) δ.ε
/-- **The list of calls** is backed by the lists of the player with the tape inside, and with no early label the run stays within it. -/
def Traced : Prop := ∀ (Γ : Setting) (δ : Dare Γ) g (S : Regs) (α : Type) (t : Extract.Player S (Cell Γ) (Tag Γ) Dig (Want.Ans (Γ := Γ)) α)
  (ω : List Dig) ok q d, t.Caps isLabel ok q d ω.length →
  Extract.Ends (fun r => (∀ e ∈ r.1.1.2, δ.Backs g ω r.2.1 r.2.2.1 r.2.2.2 e.1 e.2) ∧
      (¬ r.1.2.early → Moves (Diary.trail r.1.1.2).step t.skel ∅ r.1.1.1 r.1.2.seen))
    (Databases.noted ((kept t []).serve (beside (feed (δ.part g))) (fun a s => lift (pure (a, s))) { tape := ω }) [] [] [])
/-- **The flag needs an unlucky challenge.** -/
def Calm : Prop := ∀ (Γ : Setting) C cap (D : Plays Γ) (V : Trail Γ) D₀ γ₀ (flag : Prop) s, Γ.ρ ∈ rows → V.Fits D₀ γ₀ →
  Moves V.step ((ahead C cap).run D) ∅ flag s → flag → ∃ z, V.Struck z
/-- **One oracle** costs one term. -/
def Priced : Prop := ByCounts fun Γ C cap q d h m 𝒟 => ∀ (δ : Dare Γ) (ω : List Dig), ω.length = 2 ^ 12 * cap →
  fed C cap 𝒟 ω δ.Bad ≤ roundLoss q d h m cap δ.ε

/-! ## Trees in a set of calls -/
section Trees
variable (V : Trail Γ) (C : Finset (Party Γ.ρ)) (W : Dig → Dig → Dig → Prop)
/-- Nodes of a block, stored nodes of a pool's tree, and these with the written nodes `W`. -/
def Nodes (l r x : Dig) : Prop := ∃ y, V (.hash (.inr (.inr (.inl (l, r))))) y ∧ narrow y = x
def Stored (l r z : Dig) : Prop := V (.hash (.inr (.inr (.inr (.inr (l, r)))))) z
def Joined (l r z : Dig) : Prop := Stored V l r z ∨ W l r z
/-- The values that stand in the tree of an honest pool. -/
inductive Ours : Dig → Prop
  | label {y} : V.label y → Ours y
  | leaf {y} : V.label y → Ours (widen (narrow y))
  | zero : Ours 0
  | block {a root t y} : a.2.1 ∉ C → V (.hash (.inr (.inr (.inr (.inl (a, root, t)))))) y → Ours (widen (narrow y))
  | node {l r z} : Stored V l r z → Ours l → Ours r → Ours z
/-- The written nodes have distinct labels and honest children. -/
structure Spine (seen : Finset Dig) (g : Bench Γ) : Prop where
  path : ∀ h l r z, g.path h (l, r) = some z → W l r z
  ours : ∀ l r z, W l r z → V.label z ∧ z ∈ seen ∧ Ours V C l ∧ Ours V C r
  single : Single W
/-- An honest pool stands in the calls. -/
def Stands (id : B32) (i : Party Γ.ρ) (m : Faked) : Prop := ∀ b < m.B, ∃ y ∈ m.block b, ∃ a ∈ short (id, i, b),
  (∃ u, V (.hash (.inr (.inr (.inr (.inl (a, y.2.tree.top, y.2.test)))))) u ∧ narrow u = y.2.digest) ∧
  (∀ p : Fin 8192, Leads (Nodes V) 13 p (y.1 p) y.2.tree.top ∧ ∃ l, V.label l ∧ y.1 p = narrow l) ∧
  Leads (Joined V W) (depth Γ m.B) b (widen y.2.digest) m.tree.top
/-- Nothing is written under the name of a cheater. -/
def Clear (g : Bench Γ) : Prop := ∀ b : Name Γ, b.2.1 ∈ C → g.toil b = none ∧ (∀ p, g.leaf (b, p) = none) ∧ ∀ k, g.entries (b, k) = none
/-- A leaf opens at a position of the honest work. -/
def Shut (g : Bench Γ) : Prop := ∀ b p, g.leaf (b, p) ≠ none → g.toil b ≠ none ∧ ∃ P, Placed (fun j w => V.told (.inr (b, j)) w) P ∧ p ∈ P
end Trees

/-! ## The steps of the ghost -/
/-- **An honest pool** adds its written nodes and stands. -/
def Makes : Prop := ∀ (Γ : Setting) C (V : Trail Γ) W (g g' : Bench Γ) seen seen' id i root B, Γ.ρ ∈ rows → Spine V C W seen g → i ∉ C → 0 < B →
  B * Γ.ρ.K < 2 ^ 16 → V.label root → root ∉ seen → Moves V.step (makes g (id, i, root) B) (insert root seen) g' seen' →
  ∃ W' m, (∀ l r z, W l r z → W' l r z) ∧ insert root seen ⊆ seen' ∧ Spine V C W' seen' g' ∧
    g' = { g with path := g'.path, faked := update g.faked (id, i) (some m) } ∧ m.B = B ∧ m.tree.top = root ∧ Stands V W' id i m
/-- **An honest opening** writes under its name alone, at the positions of its work. -/
def Opens : Prop := ∀ (Γ : Setting) (V : Trail Γ) (g g' : Bench Γ) (m : Faked) id i (c : Shown) o, let b : Name Γ := (id, i, c.1 / Γ.ρ.K)
  g.toil b = none → Walks V.deep (g.pen true (m.prove id i c)) (o, g') →
  g'.path = g.path ∧ g'.faked = g.faked ∧ g'.found = g.found ∧ (∀ b', b' ≠ b → g'.toil b' = g.toil b') ∧ (∀ w ∈ g'.toil b, w.1.2.1 = c) ∧
    (∀ b' p, g'.leaf (b', p) ≠ none → g.leaf (b', p) ≠ none ∨
      b' = b ∧ g'.toil b ≠ none ∧ ∃ P, Placed (fun j w => V.told (.inr (b, j)) w) P ∧ p ∈ P) ∧
    ∀ b' k, g'.entries (b', k) ≠ none → g.entries (b', k) ≠ none ∨ b' = b
/-- **Soundness of one proof** over given leaves. -/
def Solid : Prop := ∀ (Γ : Setting) lv (γ : Tables Γ) (t : Start Γ) q v n, let w := γ (.inl (.finish t q v n))
  let γ' := γ (.inl (tested t)); let e := γ (.inl (.points t q)); let test := t.2.2.2.2.2.1
  let G := spotsIn test (lv t.1 t.2.2.2.2.1) γ' e v
  e ∈ (Ora₃.points t q).law.support → Identities t (γ (.inl (.mix t))) q e v.1 →
  (∀ p ∈ w.2, ∃ top, lv t.1 t.2.2.2.2.1 p = some (leafValues γ' test e v p top)) →
  (∀ z ∈ [tested t, .mix t, .points t q], ¬ Unlucky lv γ z (γ (.inl z))) → ¬ (#G ≤ 90 ∧ w.2 ⊆ G) →
  ∃ R ∈ rowsIn test (lv t.1 t.2.2.2.2.1) γ', Solves Γ.ρ t.2.1 fun c => held (colsOf R) c + offset t.2.2.2.1 t.2.2.2.2.2.2 c
/-- **An opening that checks against the root of a cheater** has values behind it that meet the relation. -/
def Sounds : Prop := ∀ (Γ : Setting) C (V : Trail Γ) D₀ γ₀ W seen (g : Bench Γ) (r : Root Γ) B (c : FullClaim Γ) (o : Opening) e (ok : Prop),
  Γ.ρ ∈ rows → V.Fits D₀ γ₀ → Spine V C W seen g → Clear C g → r.2.1 ∈ C → B * Γ.ρ.K < 2 ^ 16 → Tame c.w.rounded →
  Walks V.deep (pull r B) e → Walks V.deep (g.reads (o.check r B c.shown)) ok → ok →
  (∃ x ∈ e c.n, ∃ radius, x.Proves c radius) ∨ ∃ z, V.Struck z
/-- **An opening that checks against an honest root** has the statement of the honest proof. -/
def Owns : Prop := ∀ (Γ : Setting) C (V : Trail Γ) D₀ γ₀ W seen (g : Bench Γ) id i (m : Faked) (c : Shown) (o : Opening) (ok : Prop),
  V.Fits D₀ γ₀ → Spine V C W seen g → Shut V g → Stands V W id i m →
  Walks V.deep (g.reads (o.check (id, i, m.tree.top) m.B c)) ok → ok →
  (∃ w ∈ g.toil (id, i, c.1 / Γ.ρ.K), w.1.2.1 = c) ∨ ∃ z, V.Struck z

end Glaze.Game.At228.Quantum.Argument.Agree

import Glaze.Game.Quantum.At228.Quantum.Statement.Argument
import Glaze.Game.Quantum.Databases.Statement
import Glaze.Game.Quantum.At228.Proof.Argument.Plan
import Glaze.Game.Quantum.Proof.Argument.Plan
/-! # Lemma P against quantum calls: the worlds and the parts

Each world is a front over the cells and the private oracles, and all read the oracles by `Bench.read`. Up to world four the cells are a true random oracle, and a step
holds for each environment with bounded gains. World five has the database. -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (Able)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (Signed digestReads extractions)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Argument
export Glaze.Game.Quantum.Argument (Ghost)
end Glaze.Game.At228.Quantum.Argument
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument
open Common hiding Vec
open Common.Threshold Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call)
open Finset hiding image
open At228.Argument (Half halfPool Able)
variable {Γ : Setting} {σ β : Type}

abbrev Plays (Γ : Setting) := Prog (Ora₃ Γ ⊕ Use Γ) (Uses Γ) Prop
abbrev Uses' (Γ : Setting) (σ : Type) := Noted Γ → (x : Use Γ) → Bench Γ × σ → Deep Γ (x.Ans × Bench Γ × σ)
/-- The chance of `E` with true random oracles, where an extraction gives nothing. -/
def truly (F : Extract.Front (Uses Γ) Prop (Cell Γ) (Tag Γ) Dig (Apart.Ans (Γ := Γ)) β) (D : Plays Γ) (E : β → Prop) : ℝ :=
  (Env.random Apart.law).Pr (E <$> aside (fun _ : Cell Γ => Common.unif Dig)
    ((F.run D).via fun | .hash c => call (Sum.inr c) | .extract _ => pure none | .other x => call (Sum.inl x)))
/-- The chance of `E` with the database. -/
def deeply (F : Extract.Front (Uses Γ) Prop (Cell Γ) (Tag Γ) Dig (Apart.Ans (Γ := Γ)) β) (𝒟 : User Γ) (E : β → Prop) : ℝ :=
  (Env.random Apart.law).Pr (E <$> Extract.simulated mark (F.player 𝒟 ()) 𝒟.start)
/-- The true check of an opening. -/
def checks (n : Noted Γ) (g : Bench Γ) (r : Root Γ) (c : FullClaim Γ) (o : Opening) : Deep Γ Prop := g.reads (o.check r ((n.size r.1).getD 0) c.shown)

/-- World zero: the argument. -/
def runZero : Uses' Γ (B32 × Party Γ.ρ → Option Made) := fun n x s => (fun r => (r.1, s.1, r.2)) <$> s.1.reads (arguing n x s.2)
/-- World one: salted leaves open late. -/
def runOne : Uses' Γ (B32 × Party Γ.ρ → Option Half) := fun n => fun
  | .commit id i B e, s => (fun r => (r.1.tree.top, r.2, update s.2 (id, i) (some r.1))) <$> s.1.pen false (halfPool id i B e)
  | .accept .., s => pure ((), s)
  | .prove id i c r, s => (s.2 (id, i)).elim (pure (none, s)) fun m => (fun y => (y.1, y.2, s.2)) <$> s.1.pen false (m.prove id i c r)
  | .verify r c o, s => (fun ok => (decide ok, s)) <$> checks n s.1 r c o
/-- An honest pool with a tree that is read from the oracle. -/
def grown (g : Bench Γ) (id : B32) (i : Party Γ.ρ) (B : ℕ) : Deep Γ (Dig × Bench Γ) := do
  let blocks ← each B fun b => do
    let x ← sample (Common.unif (Fin 8192 → Dig)); let t ← sample (Common.unif At228.Test); (x, ·) <$> g.reads (front (id, i, b) x fun _ => t)
  let leaves ← sample (Common.unif (Fin (B * Γ.ρ.K) → Dig))
  let tree ← g.reads (HashTree.grow (fun l r => ora₃ (.tree l r)) (depth Γ B) (poolLeaves B _ (fun b => (blocks b).2.digest) leaves))
  pure (tree.top, { g with faked := update g.faked (id, i) (some ⟨B, fun b => if h : b < B then some (blocks ⟨b, h⟩) else none,
    fun n => if h : n < B * Γ.ρ.K then leaves ⟨n, h⟩ else 0, tree⟩) })
/-- Worlds two, three and four: simulated openings. If `plants` holds, roots are drawn and written, and if `toils` holds, the work has tries of its own. -/
def runFake (plants toils : Bool) : Uses' Γ (B32 × Party Γ.ρ → ℕ → Leaf) := fun n => fun
  | .commit id i B e, s => (fun r => (r.1, r.2, update s.2 (id, i) e)) <$>
      if plants then do let root ← sample (Common.unif Dig); (root, ·) <$> s.1.made (id, i, root) B else grown s.1 id i B
  | .accept .., s => pure ((), s)
  | .prove id i c r, s => (s.1.faked (id, i)).elim (pure (none, s)) fun m => if Able m.B (s.2 (id, i) c.n) c r then
      (fun y => (y.1, y.2, s.2)) <$> s.1.pen toils (m.prove id i c.shown) else pure (none, s)
  | .verify r c o, s => (fun ok => (decide ok, s)) <$> checks n s.1 r c o
/-- World five: extraction, with the board as a ghost. -/
def runFive (C : Finset (Party Γ.ρ)) : Uses' Γ (Ghost Γ) := fun n =>
  let board (c) (x : Ask₂ Γ) (z : Ideal Γ) : Deep Γ (x.Ans × Ideal Γ) := sample (ideal₂ (· ∈ C) c x z)
  fun
  | .commit id i B e, (g, s) => do
    let (root, z) ← board (some i) (.commit id fun m => if m < B * Γ.ρ.K then some (e m) else none) s.2.1
    pure (root, ← g.made (id, i, root) B, update s.1 (id, i) e, z, s.2.2)
  | .accept r B, (g, s) => do let (e, g) ← g.look C r B; pure ((), g, s.1, (← board none (.bind r e) s.2.1).2, s.2.2)
  | .prove id i c r, (g, s) => (g.faked (id, i)).elim (pure (none, g, s)) fun m => do
    let (ok, z) ← board (some i) (.prove (id, i, m.tree.top) c r) s.2.1
    let (o, g) ← if Able m.B (s.1 (id, i) c.n) c r then g.opening id i c.shown else pure (none, g)
    pure (o, g, s.1, z, s.2.2 ∨ ¬ (ok ↔ Able m.B (s.1 (id, i) c.n) c r))
  | .verify r c o, (g, s) => do
    if ← checks n g r c o then
      let (_, z) ← board none (.prove r c (radiusFor ((g.found r).getD fun _ => none) c)) s.2.1
      let (held, z) ← board none (.verify r c) z
      pure (true, g, s.1, z, s.2.2 ∨ ¬ held)
    else pure (false, g, s)
variable (C : Finset (Party Γ.ρ)) (cap : ℕ)
def zero := world₄ C cap runZero (fun _ => none) fun a _ => a
def one := world₄ C cap runOne (fun _ => none) fun a _ => a
def fake (plants toils : Bool) := world₄ C cap (runFake plants toils) (fun _ _ => (⟨0, 0, 0, 0⟩, 0)) fun a _ => a
/-- The result, and the flag of the ghost. -/
def five := world₄ C cap (runFive C) (fun _ _ => (⟨0, 0, 0, 0⟩, 0), {}, False) fun a s => (a, s.2.2.2)
def six := world₄ C cap (benching C) {} fun a _ => a

/-! ## The parts -/
/-- A claim for all environments with bounded gains and at most `m` uses. -/
def ByGains (claim : ∀ (Γ : Setting) (_ : Finset (Party Γ.ρ)) (_cap _m : ℕ) (_ : Gains) (_ : Plays Γ), Prop) : Prop :=
  ∀ Γ C cap m v D, Γ.ρ ∈ rows → (v.Bounds Sum.isLeft fun _ : Unit => D) → Law.Calls (!·.isLeft) D m → claim Γ C cap m v D
/-- A claim for all quantum environments within the counts. -/
def ByCounts (claim : ∀ (Γ : Setting) (_ : Finset (Party Γ.ρ)) (_cap _q _d _h _m : ℕ) (_ : User Γ), Prop) : Prop :=
  ∀ Γ C cap q d h m 𝒟, Γ.ρ ∈ rows → 𝒟.Caps Sum.isLeft 1 q d h → Law.Calls (!·.isLeft) (𝒟.tree ()).skel m → claim Γ C cap q d h m 𝒟
/-- **Part R.** The oracles of the argument may be read from the cells. -/
def Routed : Prop := ∀ (Γ : Setting) C cap (D : Plays Γ),
  (Env.random Ora₃.law).Pr (Prod.fst <$> D.serve (serving C cap (fun z s => (·, s) <$> ora₃ z) arguing) ({}, fun _ => none)) = truly (zero C cap) D id
/-- **Part A.** Salts. -/
def Salted : Prop := ByGains fun _ C cap m v D => let n := digestReads 0 m cap
  Near (truly (zero C cap) D id) (truly (one C cap) D id) (v.hideX 1 n (1 / 2 ^ 256)) (v.hideE 1 n (1 / 2 ^ 256))
/-- **Part B.** Openings are simulated, at no cost. -/
def Blinded : Prop := ∀ (Γ : Setting) C cap (D : Plays Γ), Γ.ρ ∈ rows → truly (one C cap) D id ≤ truly (fake C cap false false) D id
/-- **Part C.** Roots are written, one height at a time. -/
def Planted : Prop := ByGains fun _ C cap m v D => let n := digestReads 0 m cap; Signed v →
  Near (truly (fake C cap false false) D id) (truly (fake C cap true false) D id) (17 * v.freshX 1 n m (1 / 2 ^ 512)) (17 * v.freshE 1 n m (1 / 2 ^ 512))
/-- **Part D.** The tries of honest work are drawn anew. -/
def Toiled : Prop := ByGains fun _ C cap m v D => let n := 2 ^ 21 * m
  Near (truly (fake C cap true false) D id) (truly (fake C cap true true) D id) (v.freshX 1 n m (1 / 2 ^ 7000)) (v.freshE 1 n m (1 / 2 ^ 7000))
/-- **Part E.** Extraction disturbs little. -/
def Measured : Prop := ByCounts fun _ C cap q _ h m 𝒟 =>
  √(truly (fake C cap true true) (𝒟.shadow ()) id) ≤ √(deeply (five C cap) 𝒟 (·.1)) + 8 * (q + digestReads h m cap) * √(extractions m / 2 ^ 512)
/-- **Part F.** The board rarely differs. -/
def Agreed : Prop := ByCounts fun _ C cap q d h m 𝒟 => deeply (five C cap) 𝒟 (·.2) ≤ roundLoss q d h m cap (2⁻¹ ^ 242) +
  roundLoss q d h m cap (2⁻¹ ^ 263) + roundLoss q d h m cap (2⁻¹ ^ 252) + roundLoss q d h m cap (2⁻¹ ^ 229) + (18 * m) ^ 2 / 2 ^ 512
/-- **Part G.** The board answers as the ghost does. -/
def Boarded : Prop := ByCounts fun _ C cap _ _ _ _ 𝒟 => deeply (five C cap) 𝒟 (fun r => r.1 ∧ ¬ r.2) ≤ deeply (six C cap) 𝒟 id

end Glaze.Game.At228.Quantum.Argument

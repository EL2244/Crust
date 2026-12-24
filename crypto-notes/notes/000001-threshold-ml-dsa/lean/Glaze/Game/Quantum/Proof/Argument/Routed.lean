import Glaze.Game.Quantum.Proof.Argument.Plan
import Glaze.Game.Proof.Argument.RareWork
import Glaze.Game.Proof.Argument.Run
import Common.Hops.Main
import Common.Hops.Proof.ExpandA.Exact
/-! # Part R: the oracles of the argument are read from the cells -/
noncomputable section
namespace Glaze.Game.Quantum.Argument
open Common hiding Vec
open Function Classical
open _root_.Quantum.Extract (Call)
open scoped ENNReal
namespace Cells
variable {Γ : Setting} {α β σ : Type}

/-- A route that sends each point to a point of its own, and keeps the laws, keeps the law of each program. -/
theorem lazy_route {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z))
    (r : (z : Z) → Prog Z' V' (V z)) (back : Z' → Option Z)
    (h : ∀ z, ∃ y, ∃ m : V' y → V z, r z = m <$> call y ∧ (ν' y).map m = ν z ∧ back y = some z) (p : Prog Z V α) :
    lazy ν' (p.via r) (fun _ => none) = lazy ν p fun _ => none := by
  choose e m hr hm hb using h
  rw [funext hr]
  exact Hop.tables.1 _ _ _ _ _ ν ν' e m p (fun a b c => Option.some.inj ((hb a).symm.trans (c ▸ hb b))) hm
theorem unif_narrow : (Common.unif Dig).map narrow = Common.unif Seed := ext_mean fun φ => by rw [mean_map, Game.Argument.mean_narrow]

/-- The private oracles and the cells. -/
abbrev All (Γ : Setting) := Apart Γ ⊕ Cell Γ
abbrev All.Ans : All Γ → Type := Two Apart.Ans fun _ => Dig
def All.law : (z : All Γ) → PMF z.Ans := laws Apart.law fun _ => Common.unif Dig
def sink : (x : Call (Cell Γ) (Tag Γ) (Apart Γ)) → Prog (All Γ) All.Ans (x.Reply Dig Apart.Ans)
  | .hash c => call (Sum.inr c) | .extract _ => pure none | .other x => call (Sum.inl x)
/-- Code of a front, on true random oracles. -/
def sunk (p : Deep Γ α) : Prog (All Γ) All.Ans α := p.via sink
theorem truly_eq (F : _root_.Quantum.Extract.Front (Uses Γ) Prop (Cell Γ) (Tag Γ) Dig (Apart.Ans (Γ := Γ)) β) (D : Plays Γ) (E : β → Prop) :
    truly F D E = (mean (lazy All.law (sunk (F.run D)) fun _ => none) fun b => ind (E b)).toReal := by
  unfold truly Env.Pr
  rw [Env.law_map, Env.law_random, ExpandA.Swap.lazy_aside, ← mean_ind_true, mean_map]
  congr 4
theorem run_world (C : Finset (Party Γ.ρ)) (cap : ℕ) (run : Uses' Γ σ) (s : σ) (D : Plays Γ) :
    (world₄ C cap run s fun a _ => a).run D = Prod.fst <$> D.serve (serving C cap (fun z s => (·, s) <$> s.1.read z) run) ({}, {}, s) := rfl

/-- A block under its full name. -/
def long (a : Short Γ) : Name Γ := (a.1, a.2.1, a.2.2)
theorem long_short {b : Name Γ} {a} (h : short b = some a) : long a = b := by
  unfold short at h; split_ifs at h; cases h; rfl
theorem short_long (a : Short Γ) : short (long a) = some a := dif_pos a.2.2.2
/-- The call that a point answers while nothing is written. -/
def back : All Γ → Option (Ora₃ Γ)
  | .inl (.inl z) => some z
  | .inr (.inl (a, p, x, some s)) => some (.leaf (long a) p x s)
  | .inr (.inr (.inl (a, k, x, some s))) => some (.entries (long a) k x s)
  | .inr (.inr (.inr (.inl (l, r)))) => some (.node l r)
  | .inr (.inr (.inr (.inr (.inl (a, root, t))))) => some (.block (long a) root t)
  | .inr (.inr (.inr (.inr (.inr (l, r))))) => some (.tree l r)
  | _ => none
theorem read_route (z : Ora₃ Γ) : ∃ y, ∃ m : All.Ans y → z.Ans, sunk (({} : Bench Γ).read z) = m <$> call y ∧ y.law.map m = z.law ∧ back y = some z := by
  have far (z : Ora₃ Γ) : ∃ y, ∃ m : All.Ans y → z.Ans, sunk (apart (.inl z)) = m <$> call y ∧ y.law.map m = z.law ∧ back y = some z :=
    ⟨.inl (.inl z), id, rfl, PMF.map_id _, rfl⟩
  cases z with
  | leaf b p x s =>
    rw [Bench.read]
    rcases h : short b with _ | a
    · exact far _
    · exact ⟨.inr (.inl (a, p, x, some s)), narrow, rfl, unif_narrow, by rw [back, long_short h]⟩
  | entries b k x s =>
    rw [Bench.read]
    split_ifs with c
    · rcases h : short b with _ | a
      · exact far _
      · exact ⟨.inr (.inr (.inl (a, ⟨k, c⟩, x, some s))), narrow, rfl, unif_narrow, by rw [back, long_short h]⟩
    · exact far _
  | node l r => exact ⟨.inr (.inr (.inr (.inl (l, r)))), narrow, rfl, unif_narrow, rfl⟩
  | block b root t =>
    rw [Bench.read]
    rcases h : short b with _ | a
    · exact far _
    · exact ⟨.inr (.inr (.inr (.inr (.inl (a, root, t))))), narrow, rfl, unif_narrow, by rw [back, long_short h]⟩
  | tree l r => exact ⟨.inr (.inr (.inr (.inr (.inr (l, r))))), id, rfl, PMF.map_id _, rfl⟩
  | finish t q v n => exact far _
  | degree b root => exact far _
  | mix t => exact far _
  | points t q => exact far _
/-- World zero is the argument, with its calls sent to the cells. -/
theorem run_zero (C : Finset (Party Γ.ρ)) (cap : ℕ) (D : Plays Γ) : (zero C cap).run D =
    ({} : Bench Γ).reads (Prod.fst <$> D.serve (serving C cap (fun z s => (·, s) <$> ora₃ z) arguing) ({}, fun _ => none)) := by
  rw [zero, run_world, Bench.reads, via_map, via_serve,
    ← serve_abs (fun s : Noted Γ × (B32 × Party Γ.ρ → Option Made) => (s.1, ({} : Bench Γ), s.2)) (fun x s => ?_) D ({}, fun _ => none),
    Functor.map_map]
  rcases x with z | x
  · simp only [serving, via_map, ora₃, via_call, Functor.map_map]
  · simp only [serving]
    split_ifs
    · simp only [runZero, Bench.reads, via_map, Functor.map_map]
    · rfl
end Cells
open Cells

theorem routed : Routed := fun Γ C cap D => by
  rw [truly_eq, run_zero]
  unfold sunk Bench.reads
  rw [via_via]
  exact congrArg ENNReal.toReal ((congrFun (congrArg _ (Env.law_random ..)) _).trans ((mean_ind_true _).symm.trans
    (congrArg (mean · _) (lazy_route Ora₃.law All.law _ back read_route _).symm)))

end Glaze.Game.Quantum.Argument

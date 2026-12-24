import Common.Hops.Proof.LawVal
import Common.Tools.Mean
import Graupel.Proof.SignTableVia
import Graupel.Statement.Reductions.SignSolvers
open Common.Hop
noncomputable section
namespace Graupel.Proof.Sign.Table
open Classical Function Graupel.Proof.Games Common
open Graupel (Key)
open Common (Game Layer Nothing)
open scoped ENNReal
variable {Q Z S α β : Type} {V : Z → Type} (C : Caps) (E : Engine) (B : Caller E)

theorem avg_then (p : PMF β) (f : β → PMF α) (φ : α → ℝ≥0∞) : avg (p.bind f) φ = avg p fun b => avg (f b) φ := avg_bind ..
theorem avg_comm (p : PMF α) (p' : PMF β) (F : α → β → ℝ≥0∞) :
    avg p (fun a => avg p' fun b => F a b) = avg p' fun b => avg p fun a => F a b := mean_comm p p' F
theorem avg_prod [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (φ : α × β → ℝ≥0∞) :
    avg (unif (α × β)) φ = avg (unif α) fun a => avg (unif β) fun b => φ (a, b) := mean_unif_prod φ
theorem lazy_sample (ν : (z : Z) → PMF (V z)) (p : PMF β) (f : β → Prog Z V Bool) (T : Tab V) :
    lazy ν (sample p >>= f) T true = avg p fun b => lazy ν (f b) T true := bind_true ..
def put (T : Tab V) (z : Z) (v : V z) : Tab V := update T z (some v)
theorem put_same (T : Tab V) (z : Z) (v : V z) : put T z v z = some v := update_self ..
theorem put_ne (T : Tab V) {z z' : Z} (h : z' ≠ z) (v : V z) : put T z v z' = T z' := update_of_ne h ..
theorem lazy_call (ν : (z : Z) → PMF (V z)) (z : Z) (f : V z → Prog Z V Bool) {T : Tab V} (h : T z = none) :
    lazy ν (call z >>= f) T true = avg (ν z) fun v => lazy ν (f v) (put T z v) true :=
  (congrArg (· true) (lazy_ask_none f h)).trans (bind_true ..)

def after (k : Holder × GeneratorSeed) (i : Public E) : Prog Top (Top.Ans E) Bool :=
  (B i).serve (hosting C (signing C E) (·.1.pk)) (k, Tries.start, ()) >>= fun y => (signing C E y.2.1).forges y.2.1.1.pk y.1 y.2.2
def route {E : Engine} (P : Plant E) : (z : Top) → Prog Top (Top.Ans E) (z.Ans E)
  | .inl z => call (Sum.inl z)
  | .inr z => P.read (fun z => call (Sum.inr z)) z
def won (rho seed : Key) (A : Mat) (k : Holder) (r : Rowed E) : ℝ≥0∞ := lazy (Top.dist E)
  ((after C E B (k, r.1) ⟨rho, k.T, seed, r.2.1.2, r.2.2.2⟩).via (route ⟨rho, seed, A, r.2.1.1, r.2.2.1⟩)) (fun _ => none) true

def cells {E : Engine} (P : Plant E) : Tab (Top.Ans E) :=
  put (put (put (fun _ => none) (.inr (.a P.rho)) P.A) (.inr (.main P.seed)) P.main) (.inr (.sub P.seed)) P.sub
theorem route_eq (P : Plant E) : route P = fromTable (cells P) := by
  funext z
  rcases z with z | rho | seed | seed
  · simp [route, fromTable, cells, put_ne]
  · by_cases h : rho = P.rho
    · subst h; simp [route, fromTable, cells, Plant.read, put_ne, put_same]
    · simp [route, fromTable, cells, Plant.read, put_ne, h]
  · by_cases h : seed = P.seed
    · subst h; simp [route, fromTable, cells, Plant.read, put_ne, put_same]
    · simp [route, fromTable, cells, Plant.read, put_ne, h]
  · by_cases h : seed = P.seed
    · subst h; simp [route, fromTable, cells, Plant.read, put_same]
    · simp [route, fromTable, cells, Plant.read, put_ne, h]
theorem lazy_cells (P : Plant E) (p : Prog Top (Top.Ans E) Bool) :
    lazy (Top.dist E) p (cells P) = lazy (Top.dist E) (p.via (route P)) fun _ => none := by
  rw [route_eq, lazy_fromTable]; simp only [Option.or_none]
end Graupel.Proof.Sign.Table

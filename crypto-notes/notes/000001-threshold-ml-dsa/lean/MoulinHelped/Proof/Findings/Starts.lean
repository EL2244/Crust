import Common.Hops.Proof.Eval
import Quantum.Proof.BaseServe
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinHelped.Model.MacField
import MoulinHelped.Model.Program
noncomputable section
namespace MoulinHelped.Find
open Classical
open Moulin (Fp)
open Moulin.Proof (Row)
variable {S α β : Type}

def Starts : Program S α → Prop | .step _ _ => True | _ => False

theorem starts_bind {p : Program S α} (h : Starts p) (f : α → Program S β) : Starts (p >>= f) := by
  cases p with
  | step c k => trivial
  | _ => exact h.elim

theorem starts_map {p : Program S α} (h : Starts p) (f : α → β) : Starts (f <$> p) := starts_bind h _

theorem starts_par {p : Program S α} {q : Program S β} (hp : Starts p) (hq : Starts q ∨ ∃ b, q = .done b) :
    Starts (p.par q) := by
  cases p with
  | step c k =>
    rcases hq with hq | ⟨b, rfl⟩
    · cases q with
      | step c' k' => trivial
      | _ => exact hq.elim
    · exact starts_map (show Starts (Program.step c k) from trivial) _
  | _ => exact hp.elim

theorem starts_claims [AddCommGroup S] [Module Fp S] [One S] (mask : Option Bool) (n : ℕ) (p : Pairs S) (v : ℕ → S) :
    Starts (openRelations mask n p v) := trivial

theorem starts_foldr [Zero α] (L : List (Program S α)) (h : ∀ x ∈ L, Starts x) :
    Starts (L.foldr (fun x y => (fun z => z.1 :: z.2) <$> x.par y) (pure [])) ∨
      ∃ b, L.foldr (fun x y => (fun z => z.1 :: z.2) <$> x.par y) (pure []) = .done b := by
  induction L with
  | nil => exact Or.inr ⟨[], rfl⟩
  | cons x L ih =>
    exact Or.inl (starts_map (starts_par (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))) _)

theorem starts_all [Zero α] {n : ℕ} (hn : 0 < n) {p : ℕ → Program S α} (h : ∀ i, Starts (p i)) : Starts (all n p) := by
  unfold all
  refine starts_map ?_ _
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [List.range_succ_eq_map, List.map_cons, List.foldr_cons]
  exact starts_map (starts_par (h 0) (starts_foldr _ fun y hy => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy; exact h _)) _

theorem starts_batching [AddCommGroup S] [Module Fp S] [One S] (r : Row) (kept e : ℕ → S) (K : ℕ) (hK : 4 ≤ K)
    (live : ℕ → ℕ) : Starts (batchProgram r kept e K live) := by
  unfold batchProgram
  refine starts_bind (starts_par (starts_bind (starts_all (by omega) fun b => ?_) _) (Or.inl ?_)) _
  · unfold nonceBlock
    exact starts_bind (starts_map (starts_claims _ _ _ _) _) _
  · unfold noiseAndMasks
    exact starts_bind (starts_all (by omega) fun i => starts_map (starts_claims _ _ _ _) _) _

end MoulinHelped.Find

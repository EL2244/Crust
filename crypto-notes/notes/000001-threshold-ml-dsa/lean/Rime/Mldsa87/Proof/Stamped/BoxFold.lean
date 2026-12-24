import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVia
import Common.Tools.Prog
import Quantum.Proof.BaseServe
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Share.Over
open Classical Function Common
variable {Z σ α β γ : Type} {V : Z → Type}

def foldE : (n : ℕ) → (Fin n → β → σ → σ) → (Fin n → β) → σ → σ
  | 0, _, _, s => s
  | n + 1, u, b, s => foldE n (fun k => u k.succ) (fun k => b k.succ) (u 0 (b 0) s)
theorem fixed_each_fold (g : (z : Z) → V z) {n : ℕ} (f : Fin n → StateT σ (Prog Z V) α) (law : Fin n → PMF β)
    (φ : Fin n → β → α) (u : Fin n → β → σ → σ) (Reach : Fin n → σ → Prop)
    (hf : ∀ k s, Reach k s → fixed g (f k s) = (law k).map fun b => (φ k b, u k b s))
    (hr : ∀ k k' b s, k ≠ k' → Reach k s → Reach k (u k' b s)) (s : σ) (hs : ∀ k, Reach k s) :
    fixed g (each n f s) = (each n law).map fun b => (fun k => φ k (b k), foldE n u b s) := by
  induction n generalizing s with
  | zero =>
    show PMF.pure _ = PMF.map _ (PMF.pure _)
    rw [PMF.pure_map]; exact congrArg (fun v => PMF.pure (v, s)) (funext fun i => i.elim0)
  | succ n ih =>
    show fixed g ((f 0 s) >>= fun r => (each n (fun k => f k.succ) r.2) >>= fun r' => pure ((Fin.cons r.1 r'.1 : Fin (n + 1) → α), r'.2)) = _
    rw [fixed_bind, hf 0 s (hs 0), PMF.bind_map]
    show _ = PMF.map _ ((law 0).bind fun a => (each n fun k => law k.succ).bind fun v => PMF.pure (Fin.cons a v : Fin (n + 1) → β))
    rw [PMF.map_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [comp_apply, fixed_bind, ih (fun k => f k.succ) (fun k => law k.succ) (fun k => φ k.succ) (fun k => u k.succ)
      (fun k => Reach k.succ) (fun k s h => hf k.succ s h) (fun k k' b s ne h => hr k.succ k'.succ b s (fun e => ne (Fin.succ_injective _ e)) h)
      _ (fun k => hr k.succ 0 a s (Fin.succ_ne_zero k) (hs k.succ)), PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun v => ?_)
    simp only [comp_apply, fixed_pure, PMF.pure_map]
    exact congrArg PMF.pure (Prod.ext (funext fun i => by cases i using Fin.cases <;> rfl) rfl)
theorem foldE_same (π : σ → γ) {n : ℕ} (u : Fin n → β → σ → σ) (hu : ∀ k b s, π (u k b s) = π s) (b : Fin n → β) (s : σ) :
    π (foldE n u b s) = π s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact (ih (fun k => u k.succ) (fun k b s => hu k.succ b s) (fun k => b k.succ) _).trans (hu 0 (b 0) s)
theorem foldE_one (π : σ → γ) {n : ℕ} (u : Fin n → β → σ → σ) (k₀ : Fin n) (w : β → γ → γ)
    (hu : ∀ k b s, π (u k b s) = if k = k₀ then w b (π s) else π s) (b : Fin n → β) (s : σ) :
    π (foldE n u b s) = w (b k₀) (π s) := by
  induction n generalizing s with
  | zero => exact k₀.elim0
  | succ n ih =>
    show π (foldE n _ _ _) = _
    cases k₀ using Fin.cases with
    | zero =>
      rw [foldE_same π (fun k => u k.succ) (fun k b s => by rw [hu]; simp [Fin.succ_ne_zero]), hu]; simp
    | succ k₀ =>
      rw [ih (fun k => u k.succ) k₀ (fun k b s => by rw [hu]; simp [Fin.succ_inj])]
      rw [hu]; simp [(Fin.succ_ne_zero k₀).symm]
theorem mean_bind (p : PMF α) (f : α → PMF β) (F : β → ENNReal) : avg (p.bind f) F = avg p fun a => avg (f a) F := avg_bind ..
theorem mean_map (p : PMF α) (f : α → β) (F : β → ENNReal) : avg (p.map f) F = avg p fun a => F (f a) := avg_map ..
end Rime.Mldsa87.Share.Over

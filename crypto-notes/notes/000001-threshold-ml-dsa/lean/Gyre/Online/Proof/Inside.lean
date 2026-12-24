import Gyre.Online.Proof.Plan
import Common.Tools.Prog
/-! # The run with every attempt simulated is the reduction's run inside the stock game

The reduction's steps read the hash as a fixed function and call nothing but the signer. The signer's log holds only
entries that the simulated run's log holds too, so a win there is a win in the stock game. -/
noncomputable section
namespace Gyre.Online
open Classical
open Finset hiding image
open Common hiding law
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal
variable {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type}

/-! ## The parts of the simulation commute with a change of host -/
section Natural
variable (hash : Bytes → Prog Q R Out) (g : (x : Q) → Prog Q' R' (R x))
theorem via_failing (t mu n) : (failing hash t mu n).via g = failing (fun x => (hash x).via g) t mu n := by
  simp only [failing, via_map, via_firstSome, via_bind, via_sample, via_challengeOf',
    via_pure]
theorem via_fit (A t s) : (fit hash A t s).via g = fit (fun x => (hash x).via g) A t s := by
  simp only [fit, via_bind, via_sample, via_pure]
theorem via_simulate (t mu) :
    (LowerBounds.Exact.simulate hash t mu).via g = LowerBounds.Exact.simulate (fun x => (hash x).via g) t mu := by
  simp only [LowerBounds.Exact.simulate, via_bind, via_sample, via_challengeOf', via_pure]
theorem via_failures (t mu n) : (failures hash t mu n).via g = failures (fun x => (hash x).via g) t mu n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [failures, via_bind, via_simulate, via_ite, via_pure, via_map, ih]
theorem via_asks (L t mu) : (asks hash L t mu).via g = asks (fun x => (hash x).via g) L t mu := by
  simp only [asks, via_bind, via_firstSome, via_sample, via_failures, via_pure]
/-- What the simulation shows once the signer's answer is known. -/
def after (A : Mat) (t : Vec 6 Fq) (mu : Bytes) (s : Option Sig) : Prog Q R Shown := do
  (← s.elim (pure none) (fit hash A t)).elim ((·, none) <$> failing hash t mu 128) pure
theorem via_after (A t mu s) : (after hash A t mu s).via g = after (fun x => (hash x).via g) A t mu s := by
  unfold after
  rw [via_bind]
  congr 1
  · cases s
    · rfl
    · exact via_fit ..
  · funext x
    cases x
    · simp only [Option.elim_none, via_map, via_failing]
    · rfl
theorem simulated_eq (L A t signer mu) : simulated hash L A t signer mu = asks hash L t mu >>= fun a =>
    (if a then signer else pure none) >>= fun s => (·, s) <$> after hash A t mu s := by
  unfold simulated after
  refine congrArg _ (funext fun a => ?_)
  split_ifs <;> simp only [map_bind, bind_pure_comp, pure_bind]
end Natural

/-- A program with no calls, as a program of any host. -/
def embed (p : Closed α) : Prog Q R α := p.via fun e => e.elim
theorem serve_embed (h : (x : Q) → σ → Closed (R x × σ)) (p : Closed α) (s : σ) :
    (embed p : Prog Q R α).serve h s = (·, s) <$> p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x => exact x.elim

/-- The programs that call the signer. -/
abbrev Asking := Prog (Empty ⊕ Bytes) (Two (fun _ : Empty => Unit) fun _ => Option Sig)
/-- The signer with its log. -/
def signing (signer : Bytes → Closed (Option Sig)) :
    (x : Empty ⊕ Bytes) → Log → Closed (Two (fun _ : Empty => Unit) (fun _ => Option Sig) x × Log)
  | .inl y, _ => y.elim
  | .inr m, log => (fun s => (s, (m, s) :: log)) <$> signer m
/-- The reduction's answer to an attempt. -/
def answer (H : Bytes → Out) (L : ℕ) (A : Mat) (t : Vec 6 Fq) (mu m : Bytes) : Asking Shown :=
  Prod.fst <$> simulated (fun x => pure (H x)) L A t (call (R := Two (fun _ : Empty => Unit) fun _ => Option Sig) (.inr m)) mu

theorem mean_answer_le {H L A t mu m} (signer : Bytes → Closed (Option Sig)) (log : Log)
    {φ : Shown × Option Sig → ℝ≥0∞} {ψ : Shown × Log → ℝ≥0∞}
    (h1 : ∀ x s, φ (x, s) ≤ ψ (x, (m, s) :: log)) (h2 : ∀ x, φ (x, none) ≤ ψ (x, log)) :
    mean (law (simulated (fixedHash H) L A t (signer m) mu)) φ ≤
      mean (law ((answer H L A t mu m).serve (signing signer) log)) ψ := by
  have e1 : (asks (fun x => pure (H x)) L t mu : Asking Prop) = embed (asks (fixedHash H) L t mu) :=
    (via_asks (fixedHash H) _ L t mu).symm
  have e2 (s) : (after (fun x => pure (H x)) A t mu s : Asking Shown) = embed (after (fixedHash H) A t mu s) :=
    (via_after (fixedHash H) _ A t mu s).symm
  simp only [answer, simulated_eq, e1, e2, serve_map, serve_seq, serve_embed, law_map, law_bind, mean_map,
    mean_bind]
  refine mean_mono _ fun a _ => ?_
  split_ifs
  · simp only [serve_call, signing, law_map, mean_map]
    exact mean_mono _ fun s _ => mean_mono _ fun x _ => h1 x s
  · simp only [serve_pure, law_pure, mean_pure]
    exact mean_mono _ fun x _ => h2 x

theorem wins_mono {H pk strong o} {log log' : Log} (h : log' ⊆ log) : wins H pk strong o log ≤ wins H pk strong o log' := by
  refine mul_le_mul_right (ind_mono ?_) _
  split_ifs
  · exact fun n c => n (h c)
  · exact fun n c => n (List.map_subset _ h c)

theorem val_le {H L A t pk strong} (signer : Bytes → Closed (Option Sig))
    (h : (x : Empty ⊕ Ask) → Asking (Two (fun _ : Empty => Unit) (fun _ => Shown) x))
    (hh : ∀ d m, h (.inr (d, m)) = answer H L A t (muOf H pk m) m) (p : Run) {log log' : Log} (sub : log' ⊆ log) :
    val (fun _ _ m => law (simulated (fixedHash H) L A t (signer m) (muOf H pk m))) (wins H pk strong) p log ≤
      mean (law ((p.via h).serve (signing signer) log')) fun r => wins H pk strong r.1 r.2 := by
  induction p generalizing log log' with
  | ret o => exact (wins_mono sub).trans_eq (by rw [Prog.via, Prog.serve, law_ret, mean_pure])
  | draw p k ih =>
    rw [val, Prog.via, Prog.serve, law_draw, mean_bind]
    exact mean_mono _ fun b _ => ih b sub
  | ask x k ih =>
    rcases x with y | ⟨d, m⟩
    · exact y.elim
    rw [val, Prog.via, Law.serve_bind, law_bind', mean_bind, hh]
    exact mean_answer_le signer log' (fun x s => ih x (List.cons_subset_cons _ sub))
      fun x => ih x (List.subset_cons_of_subset _ sub)

theorem inside : Inside := by
  intro H E L strong B a s
  dsimp only
  have e : ((World.plain H E).mldsa true Stock.key L 55).oracle (a, s) =
      signing fun m => firstSome (Stock.attempt (fixedHash H) 55 a.2 s (muOf H (.of a (image a.2 s)) m)) L := by
    funext x log
    rcases x with y | m
    · exact y.elim
    · rfl
  rw [e]
  exact val_le _ _ (fun d m => rfl) _ (List.Subset.refl _)
end Gyre.Online

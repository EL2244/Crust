import Nunatak.Band.Proof.Online.Step
import Nunatak.Band.Proof.Online.Run
import Gyre.Online.Proof.Inside
import Gyre.Online.Proof.RateAsk
/-! # The run with every attempt simulated is the reduction's run inside the stock game

The reduction reads the hash as a fixed function and calls nothing but the signer, at most once an attempt. The signer's
log holds only entries that the simulated run's log holds too, so a win there is a win in the stock game. -/
noncomputable section
namespace Nunatak.Band.Chain
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open Gyre.Online
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal
variable {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type}

section Natural
variable (hash : Bytes → Prog Q R Out) (g : (x : Q) → Prog Q' R' (R x))
theorem via_flat (A t n mu) : (Band.flat hash A t n mu).via g = Band.flat (fun x => (hash x).via g) A t n mu := by
  simp only [Band.flat, via_bind, via_sample, via_challengeOf', via_pure]
theorem via_failing (A t n mu) :
    (Band.failing hash A t n mu).via g = Band.failing (fun x => (hash x).via g) A t n mu := by
  simp only [Band.failing, via_map, via_firstSome, via_flat]
theorem via_fit (A t n s) : (Band.fit hash A t n s).via g = Band.fit (fun x => (hash x).via g) A t n s := by
  simp only [Band.fit, via_bind, via_sample, via_pure]
/-- What the simulation shows once the signer's answer is known. -/
def after (A : Mat) (t : Vec 6 Fq) (n : Named) (mu : Bytes) (s : Option Sig) : Prog Q R Band.Shown := do
  (← s.elim (pure none) (Band.fit hash A t n)).elim (Band.failing hash A t n mu) pure
theorem via_after (A t n mu s) : (after hash A t n mu s).via g = after (fun x => (hash x).via g) A t n mu s := by
  unfold after
  rw [via_bind]
  congr 1
  · cases s
    · rfl
    · exact via_fit ..
  · funext x
    cases x
    · simp only [Option.elim_none, via_failing]
    · rfl
theorem simulated_eq (L A t n signer mu) : Band.simulated hash L A t n signer mu = asks hash L t mu >>= fun a =>
    (if a then signer else pure none) >>= after hash A t n mu := by
  unfold Band.simulated after
  refine congrArg _ (funext fun a => ?_)
  split_ifs <;> simp only [pure_bind]
end Natural

theorem own_eq (H L A s n mu) : own H L A s n mu = law (asks (fixedHash H) L (image A s) mu >>= fun a =>
    (if a then firstSome (Stock.attempt (fixedHash H) 55 A s mu) L else pure none) >>= fun σ =>
      (·, σ) <$> after (fixedHash H) A (image A s) n mu σ) := by
  unfold own callOnce after
  refine congrArg law (congrArg _ (funext fun a => ?_))
  split_ifs <;> simp only [map_bind, bind_pure_comp, pure_bind]

/-- The reduction's answer to an attempt. -/
def answer (H : Bytes → Out) (L : ℕ) (A : Mat) (t : Vec 6 Fq) (n : Named) (mu m : Bytes) : Asking Band.Shown :=
  Band.simulated (fun x => pure (H x)) L A t n (call (R := Two (fun _ : Empty => Unit) fun _ => Option Sig) (.inr m)) mu

theorem mean_answer_le {H L A s n mu m} (signer : Bytes → Closed (Option Sig))
    (hs : signer m = firstSome (Stock.attempt (fixedHash H) 55 A s mu) L) (log : Log)
    {φ : Band.Shown × Option Sig → ℝ≥0∞} {ψ : Band.Shown × Log → ℝ≥0∞}
    (h1 : ∀ x s, φ (x, s) ≤ ψ (x, (m, s) :: log)) (h2 : ∀ x, φ (x, none) ≤ ψ (x, log)) :
    mean (own H L A s n mu) φ ≤ mean (law ((answer H L A (image A s) n mu m).serve (signing signer) log)) ψ := by
  have e1 : (asks (fun x => pure (H x)) L (image A s) mu : Asking Prop) = embed (asks (fixedHash H) L (image A s) mu) :=
    (via_asks (fixedHash H) _ L _ mu).symm
  have e2 : (after (fun x => pure (H x)) A (image A s) n mu : _ → Asking Band.Shown) =
      fun σ => embed (after (fixedHash H) A (image A s) n mu σ) :=
    funext fun σ => (via_after (fixedHash H) _ A _ n mu σ).symm
  simp only [answer, simulated_eq, own_eq, e1, e2, ← hs, serve_seq, serve_embed, law_map, law_bind, mean_map, mean_bind]
  refine mean_mono _ fun a _ => ?_
  split_ifs
  · simp only [serve_call, signing, law_map, mean_map]
    exact mean_mono _ fun s _ => mean_mono _ fun x _ => h1 x s
  · simp only [serve_pure, law_pure, mean_pure]
    exact mean_mono _ fun x _ => h2 x

theorem val_le {H L A s pk strong} (signer : Bytes → Closed (Option Sig))
    (hs : ∀ m, signer m = firstSome (Stock.attempt (fixedHash H) 55 A s (muOf H pk m)) L)
    (h : (x : Empty ⊕ Band.Ask) → Asking (Two (fun _ : Empty => Unit) (fun _ => Band.Shown) x))
    (hh : ∀ n m, h (.inr (n, m)) = answer H L A (image A s) n (muOf H pk m) m) (p : RunD Named Band.Shown)
    {log log' : Log} (sub : log' ⊆ log) : valD (fun _ n m => own H L A s n (muOf H pk m)) (wins H pk strong) p log ≤
      mean (law ((p.via h).serve (signing signer) log')) fun r => wins H pk strong r.1 r.2 := by
  induction p generalizing log log' with
  | ret o => exact (wins_mono sub).trans_eq (by rw [Prog.via, Prog.serve, law_ret, mean_pure])
  | draw p k ih =>
    rw [valD, Prog.via, Prog.serve, law_draw, mean_bind]
    exact mean_mono _ fun b _ => ih b sub
  | ask x k ih =>
    rcases x with y | ⟨n, m⟩
    · exact y.elim
    rw [valD, Prog.via, Law.serve_bind, law_bind', mean_bind, hh]
    exact mean_answer_le signer (hs m) log' (fun x s => ih x (List.cons_subset_cons _ sub))
      fun x => ih x (List.subset_cons_of_subset _ sub)

theorem inside (H : Bytes → Out) (E : Rho → Mat) (L : ℕ) (strong : Bool) (B : Band.Forger (.plain H E)) (a : Rho × Mat)
    (s : Pair) : valD (fun _ n m => own H L a.2 s n (muOf H (.of a (image a.2 s)) m)) (wins H (.of a (image a.2 s)) strong)
      (B (a, image a.2 s)) [] ≤
    mean (law ((Band.toStock (.plain H E) L B (a, image a.2 s)).serve
      (((World.plain H E).mldsa true Stock.key L 55).oracle (a, s)) [])) fun r =>
      wins H (.of a (image a.2 s)) strong r.1 r.2 := by
  have e : ((World.plain H E).mldsa true Stock.key L 55).oracle (a, s) =
      signing fun m => firstSome (Stock.attempt (fixedHash H) 55 a.2 s (muOf H (.of a (image a.2 s)) m)) L := by
    funext x log
    rcases x with y | m
    · exact y.elim
    · rfl
  rw [e]
  exact val_le _ (fun _ => rfl) _ (fun n m => rfl) _ (List.Subset.refl _)

/-! ## The count of calls -/
section Calls
variable {o : Q → Bool} {hash : Bytes → Prog Q R Out}
theorem calls_flat (hh : ∀ x, (hash x).Calls o 0) (A t n mu) : (Band.flat hash A t n mu).Calls o 0 :=
  Prog.Calls.sample_bind fun v => Prog.Calls.sample_bind fun _ =>
    Prog.Calls.bind (b := 0) (calls_challenge hh mu v.1) fun _ => trivial
theorem calls_failing (hh : ∀ x, (hash x).Calls o 0) (A t n mu) : (Band.failing hash A t n mu).Calls o 0 := by
  refine Prog.Calls.map ?_
  have := Prog.Calls.firstSome (o := o) (a := 0)
    (p := (fun x : Band.Shown => if x.2 = none then some x else none) <$> Band.flat hash A t n mu)
    (Prog.Calls.map (calls_flat hh A t n mu)) 128
  simpa using this
theorem calls_fit (hh : ∀ x, (hash x).Calls o 0) (A t n σ) : (Band.fit hash A t n σ).Calls o 0 :=
  Prog.Calls.bind (b := 0) (hh _) fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ =>
    Prog.Calls.sample_bind fun _ => trivial
theorem calls_after (hh : ∀ x, (hash x).Calls o 0) (A t n mu σ) : (after hash A t n mu σ).Calls o 0 := by
  refine Prog.Calls.bind (a := 0) (b := 0) ?_ fun shown => ?_
  · cases σ with
    | none => trivial
    | some σ => exact calls_fit hh A t n σ
  · cases shown with
    | none => exact calls_failing hh A t n mu
    | some x => trivial
theorem calls_simulated (hh : ∀ x, (hash x).Calls o 0) (L A t n) {signer : Prog Q R (Option Sig)}
    (hs : signer.Calls o 1) (mu) : (Band.simulated hash L A t n signer mu).Calls o 1 := by
  rw [simulated_eq]
  refine Prog.Calls.bind (a := 0) (b := 1) (calls_asks hh L t mu) fun b => ?_
  refine Prog.Calls.bind (a := 1) (b := 0) ?_ (calls_after hh A t n mu)
  split_ifs
  exacts [hs, trivial]
end Calls
end Nunatak.Band.Chain

namespace Nunatak.Band
open Classical Common Nunatak.Band.Chain

/-- The reduction asks the stock signer at most once for each attempt. -/
theorem asksOnce : Asks := by
  intro W L N B hB pk
  have hh (x : Bytes) : (LowerBounds.Exact.up W (W.hash x)).Calls Sum.isRight 0 := by
    exact Prog.Calls.via (Q' := W.Q ⊕ Bytes) (o := fun _ => false) (k := 0) (m := 0)
      (fun y => Prog.Calls.call_zero rfl _) (Prog.Calls.none (W.hash x) 0)
  have := Prog.Calls.via (Q := W.Q ⊕ Band.Ask) (R := Two W.R fun _ => Band.Shown) (Q' := W.Q ⊕ Bytes)
    (R' := Two W.R fun _ => Option Sig) (o := Sum.isRight) (o' := Sum.isRight) (k := 1) (m := N) (g := fun
    | .inl y => call (R := Two W.R fun _ => Option Sig) (Sum.inl y)
    | .inr (n, m) => do
      Band.simulated (fun x => LowerBounds.Exact.up W (W.hash x)) L pk.1.2 pk.2 n
        (call (R := Two W.R fun _ => Option Sig) (Sum.inr m))
        (← digest (fun x => LowerBounds.Exact.up W (W.hash x)) (.of pk.1 pk.2) m)) (by
      rintro (y | ⟨n, m⟩)
      · exact Prog.Calls.call_zero rfl _
      · exact Prog.Calls.bind (a := 0) (b := 1) (Prog.Calls.digest (k := 0) hh _ m) fun mu =>
          calls_simulated hh L _ _ _ (Prog.Calls.call_one _) mu) (hB pk)
  rw [one_mul] at this
  exact this
end Nunatak.Band

import Gyre.Band.Proof.Step
import Gyre.Online.Proof.Inside
import Gyre.Online.Proof.RateAsk
/-! # The run with every attempt simulated is the reduction's run inside the stock game -/
noncomputable section
namespace Gyre.Band
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open Gyre.Online
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal
variable {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type}

section Natural
variable (hash : Bytes → Prog Q R Out) (g : (x : Q) → Prog Q' R' (R x))
theorem via_flat (t d mu) : (flat hash t d mu).via g = flat (fun x => (hash x).via g) t d mu := by
  simp only [flat, via_bind, via_sample, via_challengeOf', via_pure]
theorem via_failing (t d mu) : (failing hash t d mu).via g = failing (fun x => (hash x).via g) t d mu := by
  simp only [failing, via_map, via_firstSome, via_flat]
theorem via_fit (A t d s) : (fit hash A t d s).via g = fit (fun x => (hash x).via g) A t d s := by
  simp only [fit, via_bind, via_sample, via_pure]
/-- What the simulation shows once the signer's answer is known. -/
def after (A : Mat) (t d : Vec 6 Fq) (mu : Bytes) (s : Option Sig) : Prog Q R Shown := do
  (← s.elim (pure none) (fit hash A t d)).elim (failing hash t d mu) pure
theorem via_after (A t d mu s) : (after hash A t d mu s).via g = after (fun x => (hash x).via g) A t d mu s := by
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
theorem simulated_eq (L A t d signer mu) : simulated hash L A t d signer mu = asks hash L t mu >>= fun a =>
    (if a then signer else pure none) >>= after hash A t d mu := by
  unfold simulated after
  refine congrArg _ (funext fun a => ?_)
  split_ifs <;> simp only [pure_bind]
end Natural

theorem own_eq (H L A s d mu) : own H L A s d mu = law (asks (fixedHash H) L (image A s) mu >>= fun a =>
    (if a then firstSome (Stock.attempt (fixedHash H) 55 A s mu) L else pure none) >>= fun σ =>
      (·, σ) <$> after (fixedHash H) A (image A s) d mu σ) := by
  unfold own callOnce after
  refine congrArg law (congrArg _ (funext fun a => ?_))
  split_ifs <;> simp only [map_bind, bind_pure_comp, pure_bind]

/-- The reduction's answer to an attempt. -/
def answer (H : Bytes → Out) (L : ℕ) (A : Mat) (t d : Vec 6 Fq) (mu m : Bytes) : Asking Shown :=
  simulated (fun x => pure (H x)) L A t d (call (R := Two (fun _ : Empty => Unit) fun _ => Option Sig) (.inr m)) mu

theorem mean_answer_le {H L A s d mu m} (signer : Bytes → Closed (Option Sig))
    (hs : signer m = firstSome (Stock.attempt (fixedHash H) 55 A s mu) L) (log : Log)
    {φ : Shown × Option Sig → ℝ≥0∞} {ψ : Shown × Log → ℝ≥0∞}
    (h1 : ∀ x s, φ (x, s) ≤ ψ (x, (m, s) :: log)) (h2 : ∀ x, φ (x, none) ≤ ψ (x, log)) :
    mean (own H L A s d mu) φ ≤ mean (law ((answer H L A (image A s) d mu m).serve (signing signer) log)) ψ := by
  have e1 : (asks (fun x => pure (H x)) L (image A s) mu : Asking Prop) = embed (asks (fixedHash H) L (image A s) mu) :=
    (via_asks (fixedHash H) _ L _ mu).symm
  have e2 : (after (fun x => pure (H x)) A (image A s) d mu : _ → Asking Shown) =
      fun σ => embed (after (fixedHash H) A (image A s) d mu σ) :=
    funext fun σ => (via_after (fixedHash H) _ A _ d mu σ).symm
  simp only [answer, simulated_eq, own_eq, e1, e2, ← hs, serve_seq, serve_embed, law_map, law_bind, mean_map, mean_bind]
  refine mean_mono _ fun a _ => ?_
  split_ifs
  · simp only [serve_call, signing, law_map, mean_map]
    exact mean_mono _ fun s _ => mean_mono _ fun x _ => h1 x s
  · simp only [serve_pure, law_pure, mean_pure]
    exact mean_mono _ fun x _ => h2 x

theorem val_le {H L A s pk strong} (signer : Bytes → Closed (Option Sig))
    (hs : ∀ m, signer m = firstSome (Stock.attempt (fixedHash H) 55 A s (muOf H pk m)) L)
    (h : (x : Empty ⊕ Ask) → Asking (Two (fun _ : Empty => Unit) (fun _ => Shown) x))
    (hh : ∀ d m, h (.inr (d, m)) = answer H L A (image A s) d (muOf H pk m) m) (p : RunOf Shown) {log log' : Log}
    (sub : log' ⊆ log) : val (fun _ d m => own H L A s d (muOf H pk m)) (wins H pk strong) p log ≤
      mean (law ((p.via h).serve (signing signer) log')) fun r => wins H pk strong r.1 r.2 := by
  induction p generalizing log log' with
  | ret o => exact (wins_mono sub).trans_eq (by rw [Prog.via, Prog.serve, law_ret, mean_pure])
  | draw p k ih =>
    rw [Online.val, Prog.via, Prog.serve, law_draw, mean_bind]
    exact mean_mono _ fun b _ => ih b sub
  | ask x k ih =>
    rcases x with y | ⟨d, m⟩
    · exact y.elim
    rw [Online.val, Prog.via, Law.serve_bind, law_bind', mean_bind, hh]
    exact mean_answer_le signer (hs m) log' (fun x s => ih x (List.cons_subset_cons _ sub))
      fun x => ih x (List.subset_cons_of_subset _ sub)

theorem inside (H : Bytes → Out) (E : Rho → Mat) (L : ℕ) (strong : Bool) (B : Forger (.plain H E)) (a : Rho × Mat)
    (s : Pair) : val (fun _ d m => own H L a.2 s d (muOf H (.of a (image a.2 s)) m)) (wins H (.of a (image a.2 s)) strong)
      (B (a, image a.2 s)) [] ≤
    mean (law ((toStock (.plain H E) L B (a, image a.2 s)).serve
      (((World.plain H E).mldsa true Stock.key L 55).oracle (a, s)) [])) fun r =>
      wins H (.of a (image a.2 s)) strong r.1 r.2 := by
  have e : ((World.plain H E).mldsa true Stock.key L 55).oracle (a, s) =
      signing fun m => firstSome (Stock.attempt (fixedHash H) 55 a.2 s (muOf H (.of a (image a.2 s)) m)) L := by
    funext x log
    rcases x with y | m
    · exact y.elim
    · rfl
  rw [e]
  exact val_le _ (fun _ => rfl) _ (fun d m => rfl) _ (List.Subset.refl _)

/-! ## The count of calls -/
section Calls
variable {o : Q → Bool} {hash : Bytes → Prog Q R Out}
theorem calls_flat (hh : ∀ x, (hash x).Calls o 0) (t d mu) : (flat hash t d mu).Calls o 0 :=
  Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun v =>
    Prog.Calls.bind (b := 0) (calls_challenge hh mu v.1) fun _ => trivial
theorem calls_failing (hh : ∀ x, (hash x).Calls o 0) (t d mu) : (failing hash t d mu).Calls o 0 := by
  refine Prog.Calls.map ?_
  have := Prog.Calls.firstSome (o := o) (a := 0)
    (p := (fun x : Shown => if x.2.2 = none then some x else none) <$> flat hash t d mu)
    (Prog.Calls.map (calls_flat hh t d mu)) 128
  simpa using this
theorem calls_fit (hh : ∀ x, (hash x).Calls o 0) (A t d σ) : (fit hash A t d σ).Calls o 0 :=
  Prog.Calls.bind (b := 0) (hh _) fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ =>
    Prog.Calls.sample_bind fun _ => trivial
theorem calls_after (hh : ∀ x, (hash x).Calls o 0) (A t d mu σ) : (after hash A t d mu σ).Calls o 0 := by
  refine Prog.Calls.bind (a := 0) (b := 0) ?_ fun shown => ?_
  · cases σ with
    | none => trivial
    | some σ => exact calls_fit hh A t d σ
  · cases shown with
    | none => exact calls_failing hh t d mu
    | some x => trivial
theorem calls_simulated (hh : ∀ x, (hash x).Calls o 0) (L A t d) {signer : Prog Q R (Option Sig)} (hs : signer.Calls o 1)
    (mu) : (simulated hash L A t d signer mu).Calls o 1 := by
  rw [simulated_eq]
  refine Prog.Calls.bind (a := 0) (b := 1) (calls_asks hh L t mu) fun b => ?_
  refine Prog.Calls.bind (a := 1) (b := 0) ?_ (calls_after hh A t d mu)
  split_ifs
  exacts [hs, trivial]
end Calls

theorem asksOnce : Asks := by
  intro W L N B hB pk
  have hh (x : Bytes) : (LowerBounds.Exact.up W (W.hash x)).Calls Sum.isRight 0 := by
    exact Prog.Calls.via (Q' := W.Q ⊕ Bytes) (o := fun _ => false) (k := 0) (m := 0)
      (fun y => Prog.Calls.call_zero rfl _) (Prog.Calls.none (W.hash x) 0)
  have := Prog.Calls.via (Q := W.Q ⊕ Ask) (R := Two W.R fun _ => Shown) (Q' := W.Q ⊕ Bytes)
    (R' := Two W.R fun _ => Option Sig) (o := Sum.isRight) (o' := Sum.isRight) (k := 1) (m := N) (g := fun
    | .inl y => call (R := Two W.R fun _ => Option Sig) (Sum.inl y)
    | .inr (d, m) => do
      simulated (fun x => LowerBounds.Exact.up W (W.hash x)) L pk.1.2 pk.2 d
        (call (R := Two W.R fun _ => Option Sig) (Sum.inr m))
        (← digest (fun x => LowerBounds.Exact.up W (W.hash x)) (.of pk.1 pk.2) m)) (by
      rintro (y | ⟨d, m⟩)
      · exact Prog.Calls.call_zero rfl _
      · exact Prog.Calls.bind (a := 0) (b := 1) (Prog.Calls.digest (k := 0) hh _ m) fun mu =>
          calls_simulated hh L _ _ _ (Prog.Calls.call_one _) mu) (hB pk)
  rw [one_mul] at this
  exact this
end Gyre.Band

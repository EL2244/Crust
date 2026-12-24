import Common.LowBits.Proof.GameHost
/-! # Worlds in which the hash settles into a fixed function -/
noncomputable section
namespace Common.LowBits
open Classical Function
open scoped ENNReal
variable {α : Type}

/-- The oracles forget unread calls, the matrix has the law `μ` apart from them, and an answer of the hash stays once it
is given. `Has s x o` says that the state `s` has fixed the answer `o` at `x`. -/
structure Settles (W : World) (μ : PMF (Rho × Mat)) where
  forgets : Forgets W.env.answer
  matrix : ∀ s, lawWith W.env.answer W.matrix s = μ.map (·, s)
  Has : W.env.σ → Bytes → Out → Prop
  known : ∀ s x o, Has s x o → lawWith W.env.answer (W.hash x) s = .pure (o, s)
  learns : ∀ s x, ∀ r ∈ (lawWith W.env.answer (W.hash x) s).support, Has r.2 x r.1 ∧ ∀ y o, Has s y o → Has r.2 y o

namespace Settles
variable {W : World} {μ : PMF (Rho × Mat)} (S : Settles W μ)
include S
theorem settled {D : List Bytes} {s : W.env.σ} {H : Bytes → Out} (e : ∀ x ∈ D, S.Has s x (H x)) (p : P α)
    (w : Within D p) (f : α → ℝ≥0∞) : val W.env.answer (p.via W.hash) s f = mean (fixed H p) f := by
  induction p with
  | ret a => exact (val_pure ..).trans (mean_pure ..).symm
  | draw p k ih =>
    refine (val_draw ..).trans (Eq.trans ?_ (mean_bind ..).symm)
    exact le_antisymm (mean_mono_on fun b hb => (ih b (w b hb)).le) (mean_mono_on fun b hb => (ih b (w b hb)).ge)
  | ask x k ih =>
    refine (val_bind (W.hash x) (fun r => (k r).via W.hash) s f).trans ?_
    rw [S.known s x _ (e x w.1), mean_pure]
    exact ih _ (w.2 _)
/-- Calls the hash on each input of a list. -/
def fill (W : World) : List Bytes → W.Prog Unit
  | [] => pure ()
  | x :: D => W.hash x >>= fun _ => fill W D
theorem filled (D : List Bytes) (s : W.env.σ) : ∀ r ∈ (lawWith W.env.answer (fill W D) s).support,
    (∀ x ∈ D, ∃ o, S.Has r.2 x o) ∧ ∀ y o, S.Has s y o → S.Has r.2 y o := by
  induction D generalizing s with
  | nil =>
    intro r hr
    obtain rfl : r = ((), s) := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨nofun, fun _ _ h => h⟩
  | cons x D ih =>
    intro r hr
    rw [fill, lawWith_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨r₁, h₁, h₂⟩ := hr
    obtain ⟨a, b⟩ := S.learns s x r₁ h₁
    obtain ⟨c, d⟩ := ih r₁.2 r h₂
    refine ⟨fun y hy => ?_, fun y o h => d y o (b y o h)⟩
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [⟨_, d _ _ a⟩, c y hy]
/-- On programs that call inside a finite list, the world acts as a hash function drawn ahead. -/
theorem eager (D : List Bytes) (s : W.env.σ) : ∃ τ : PMF (Bytes → Out), ∀ (α : Type) (p : P α) (f : α → ℝ≥0∞),
    Within D p → val W.env.answer (p.via W.hash) s f = mean τ fun H => mean (fixed H p) f := by
  refine ⟨(lawWith W.env.answer (fill W D) s).map fun r x => if h : ∃ o, S.Has r.2 x o then h.choose else default,
    fun α p f w => ?_⟩
  rw [← S.forgets.prog (fill W D), mean_map]
  have key : ∀ r ∈ (lawWith W.env.answer (fill W D) s).support, val W.env.answer (p.via W.hash) r.2 f =
      mean (fixed (fun x => if h : ∃ o, S.Has r.2 x o then h.choose else default) p) f := fun r hr =>
    S.settled (fun x hx => by
      have h := (S.filled D s r hr).1 x hx
      rw [dif_pos h]; exact h.choose_spec) p w f
  exact le_antisymm (mean_mono_on fun r hr => (key r hr).le) (mean_mono_on fun r hr => (key r hr).ge)
end Settles

theorem lawWith_call {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (x : Q) (s : σ) :
    lawWith h (call x) s = h x s := PMF.bind_pure _
theorem tabled_learns {Q : Type} {R : Q → Type} (ν : (x : Q) → PMF (R x)) (T : (x : Q) → Option (R x)) (x : Q) :
    ∀ r ∈ (tabled ν x T).support, r.2 x = some r.1 ∧ ∀ y o, T y = some o → r.2 y = some o := by
  intro r hr
  cases e : T x with
  | some v =>
    rw [random_some ν e, PMF.mem_support_pure_iff] at hr
    subst hr
    exact ⟨e, fun _ _ h => h⟩
  | none =>
    rw [random_none ν e, PMF.mem_support_map_iff] at hr
    obtain ⟨v, -, rfl⟩ := hr
    refine ⟨update_self x (some v) T, fun y o h => ?_⟩
    have xy : y ≠ x := fun xy => by subst xy; rw [e] at h; cases h
    show update T x (some v) y = some o
    rw [update_of_ne xy, h]

def settlesPlain (H : Bytes → Out) (expandA : Rho → Mat) :
    Settles (.plain H expandA) ((unif Rho).map fun rho => (rho, expandA rho)) where
  forgets := forgets_fixed _
  matrix s := by
    rw [PMF.map_comp]
    exact congrArg (unif Rho).bind (funext fun _ => rfl)
  Has _ x o := H x = o
  known _ _ _ h := by subst h; rfl
  learns s x r hr := by
    obtain rfl : r = (H x, s) := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨rfl, fun _ _ h => h⟩
def settlesRom : Settles .rom (unif _) where
  forgets := forgets_tabled _
  matrix _ := rfl
  Has T x o := T x = some o
  known _ _ _ h := (lawWith_call ..).trans (random_some _ h)
  learns T x r hr := tabled_learns _ T x r (lawWith_call (tabled fun _ : Bytes => unif Out) x T ▸ hr)
def settlesRomWith {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) : Settles (.romWith ν) (unif _) where
  forgets := forgets_tabled _
  matrix _ := rfl
  Has T x o := T (.inl x) = some o
  known _ _ _ h := (lawWith_call ..).trans (random_some _ h)
  learns T x r hr := by
    have := tabled_learns _ T (Sum.inl x) r ((lawWith_call ..).symm.trans rfl ▸ hr)
    exact ⟨this.1, fun y o => this.2 (.inl y) o⟩
end Common.LowBits

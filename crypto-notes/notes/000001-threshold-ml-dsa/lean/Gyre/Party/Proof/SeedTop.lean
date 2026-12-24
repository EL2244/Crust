import Gyre.Party.Proof.SeedGuess
/-! # Seeds from its five steps -/
noncomputable section
namespace Gyre.Party.Seeds
open Common Classical Function
open Gyre.Engine (Setup)
open Gyre.Party.Bridge Gyre.Party.Drawn
open scoped ENNReal

def cellAt (g : Table) : Tag → Input → Seed
  | .kem, b => g (.linkKemSeed, b) | .link, b => g (.linkCoins, b) | .batch, b => g (.batchSeed, b) | .nonce, b => g (.nonce, b)
  | .spare, b => g (.spareSeed, b) | .hedgeSeed, b => g (.hedgeSeed, b) | .hedge, b => g (.hedge, b) | .sign, b => g (.signCoins, b)
  | .session, b => g (.sessionSeed, b) | .key, b => g (.dealtKey, b) | .coin, b => g (.spareCoins, b)
def split (g : Table) : Pt → Seed32 := fun y => if y.2.2 then hi (cellAt g y.1 y.2.1) else lo (cellAt g y.1 y.2.1)
theorem whole_split (g t b) : whole (split g) t b = cellAt g t b := halves.right_inv _
theorem swap_swap (y : Table × (Pt → Seed32)) : (merge (merge y.1 y.2) (split y.1), split (merge y.1 y.2)) = y := by
  refine Prod.ext (funext fun ⟨l, b⟩ => ?_) (funext fun ⟨t, b, u⟩ => ?_)
  · cases l <;> first | rfl | exact whole_split ..
  · have : cellAt (merge y.1 y.2) t b = whole y.2 t b := by cases t <;> rfl
    cases u <;> simp [split, this, whole, lo_glue, hi_glue]
theorem mean_merge (G : Table → ℝ≥0∞) : mean (unif Table) G = mean (unif Table) fun g => mean (unif (Pt → Seed32)) fun s => G (merge g s) := by
  have := mean_unif_equiv (⟨fun y => (merge y.1 y.2, split y.1), fun y => (merge y.1 y.2, split y.1), swap_swap, swap_swap⟩ :
    Table × (Pt → Seed32) ≃ _) fun y => G y.1
  rw [mean_unif_prod, mean_unif_prod] at this
  simp only [mean_const] at this; exact this.symm
section
variable {Q α β σ : Type} {R : Q → Type}
theorem closed_bind (c : Prog Empty (fun _ => Unit) α) (f : α → Prog Empty (fun _ => Unit) β) :
    Env.closed.law (c >>= f) = (Env.closed.law c).bind fun x => Env.closed.law (f x) := by
  simp only [Env.closed, Env.law_fixed]
  induction c with
  | ret x => exact (PMF.pure_bind x fun x => fixed _ (f x)).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x => exact x.elim
theorem closed_serve (h : (x : Q) → σ → Prog Empty (fun _ => Unit) (R x × σ)) (c : Prog Q R α) (s : σ) :
    Env.closed.law (c.serve h s) = lawWith (fun x s => Env.closed.law (h x s)) c s := by
  induction c generalizing s with
  | ret x => exact Env.law_pure ..
  | draw l k ih => exact (Env.law_sample_seq ..).trans (congrArg l.bind (funext fun b => ih b s))
  | ask x k ih => exact (closed_bind ..).trans (congrArg _ (funext fun r => ih r.1 r.2))
end
theorem accepts_pure (H : Bytes → Out) (k m s) : ∃ P, accepts (fun x => (pure (H x) : Prog Empty (fun _ => Unit) Out)) 55 k m s = pure P := by
  simp only [accepts, verify, recompute, digest, pure_bind]
  exact ⟨_, rfl⟩
theorem pure_true {P : Prop} : Env.closed.law (pure P : Prog Empty (fun _ => Unit) Prop) = .pure True ↔ P := by
  rw [Env.law_pure]
  exact ⟨fun h => by have := congrArg (mean · ind) h; simp only [mean_pure, ind_true] at this; by_contra c; simp [ind_neg c] at this,
    fun h => by rw [eq_true h]⟩
variable (p : Setup) (κ : Fixed) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (wide : Bool) (NG N : ℕ) (𝒜 : Adversary)
theorem real_eq (M : Table → Machine) : Party.game p κ M H E NG N 𝒜 = (mean (unif Table) fun g => mean (unif (Fin p.N → Seed)) fun ids =>
    mean (unif (Fin p.N → Seed)) fun links => mean (lawWith (fun x u => Env.closed.law (Party.answer p κ g (M g) ids links x u))
      (𝒜 (keysOf κ ids)) ⟨[], none, [], [], []⟩) fun r => ind (Wins (p := p) H E NG N r.1 r.2)).toReal := by
  unfold Party.game Env.Pr; rw [← mean_ind_true]
  simp only [Env.law_sample_seq, closed_bind, closed_serve, mean_bind]
  refine congrArg _ (mean_congr _ fun g _ => mean_congr _ fun ids _ => mean_congr _ fun links _ => mean_congr _ fun ⟨⟨name, m, σ⟩, s⟩ _ => ?_)
  unfold Wins; dsimp only
  cases s.disk.find? fun x => ((M g).sharing x.2).name = name with
  | none => simp [Env.law_pure]
  | some h =>
    obtain ⟨P, e⟩ := accepts_pure H (.of (((M g).sharing h.2).rho, E ((M g).sharing h.2).rho) ((M g).sharing h.2).t) m σ
    simp only [e, pure_bind, Option.mem_def, Option.some.injEq, exists_eq_left', pure_true, closed_bind]
    simp only [Env.law_pure, PMF.pure_bind, mean_pure]
theorem drawn_eq : Drawn.game (p := p) κ H E Ends wide NG N 𝒜 = (mean (unif Table) fun g => mean (unif (Fin p.N → Seed)) fun ids =>
    mean (unif (Fin p.N → Seed)) fun kem => mean (unif (Fin p.N → Fin p.N → Seed32)) fun coins =>
      mean (lawWith (fun x u => Env.closed.law (Drawn.answer κ g H E Ends wide ids x u)) (𝒜 (keysOf κ ids)) ⟨[], none, [], [], [], ⟨kem, coins⟩⟩)
        fun r => ind (Won H E NG N r.1 r.2 ∨ r.2.Clash)).toReal := by
  unfold Drawn.game Env.Pr; rw [← mean_ind_true]
  simp only [Env.law_sample_seq, closed_bind, closed_serve, mean_bind]
  refine congrArg _ (mean_congr _ fun g _ => mean_congr _ fun ids _ => mean_congr _ fun kem _ => mean_congr _ fun coins _ =>
    mean_congr _ fun ⟨⟨name, m, σ⟩, s⟩ _ => ?_)
  unfold Won; dsimp only
  by_cases c : s.Clash
  · simp [c, Env.law_pure]
  rw [if_neg c]; simp only [c, or_false]
  cases s.disk.find? fun x => x.2.sharing.name = name with
  | none => simp [Env.law_pure]
  | some h =>
    obtain ⟨P, e⟩ := accepts_pure H (.of (h.2.sharing.rho, E h.2.sharing.rho) h.2.sharing.t) m σ
    simp only [e, pure_bind, Option.mem_def, Option.some.injEq, exists_eq_left', pure_true, closed_bind]
    simp only [Env.law_pure, PMF.pure_bind, mean_pure]
end Gyre.Party.Seeds

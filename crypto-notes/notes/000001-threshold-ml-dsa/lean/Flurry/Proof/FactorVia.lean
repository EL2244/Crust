import Flurry.Proof.FactorBase
import Common.Prog
import Common.Tools.Prog
import Common.MLDSA
import Common.Basic
import Common.Laws
import Common.Oracle
/-! # A game whose calls are sent on is the game of the code whose calls are sent on -/
noncomputable section
open Common
namespace Flurry.Factored
open Classical Finset Function
variable {G : Setting} {Q Q' Q'' σ α β : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
  (ρ : (x : Q) → Prog Q' R' (R x))

theorem avia_bind (p : Act σ R α) (f : α → Act σ R β) : Act.via ρ (p >>= f) = Act.via ρ p >>= fun a => Act.via ρ (f a) := by
  funext s
  show ((p >>= f).run s).via ρ = (Act.via ρ p >>= fun a => Act.via ρ (f a)).run s
  rw [act_run_bind, act_run_bind, via_bind]
  congr 1; funext r; rcases r with ⟨_ | a, s'⟩ <;> rfl
theorem avia_pure (a : α) : Act.via ρ (pure a : Act σ R α) = pure a := rfl
theorem avia_need (a : Option α) : Act.via ρ (need a : Act σ R α) = need a := rfl
theorem avia_test (p : Prop) : Act.via ρ (test p : Act σ R Unit) = test p := rfl
theorem avia_mem : Act.via ρ (mem : Act (Mem G × σ) R _) = mem := rfl
theorem avia_put (m : Mem G) : Act.via ρ (put m : Act (Mem G × σ) R _) = put m := rfl
theorem avia_sec (p : Act σ R α) : Act.via ρ (sec (G := G) p) = sec (Act.via ρ p) := funext fun _ => via_map ..
theorem avia_map (f : α → β) (p : Act σ R α) : Act.via ρ (f <$> p) = f <$> Act.via ρ p := by
  rw [map_eq_pure_bind, avia_bind, map_eq_pure_bind]; rfl
theorem avia_ite (c : Prop) [Decidable c] (p p' : Act σ R α) :
    Act.via ρ (if c then p else p') = if c then Act.via ρ p else Act.via ρ p' := by split <;> rfl
theorem avia_each {n : ℕ} (f : Fin n → Act σ R α) : Act.via ρ (each n f) = each n fun i => Act.via ρ (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each_succ_run, avia_bind, ih, avia_pure]
theorem avia_lift (p : StateT σ (Prog Q R) α) :
    Act.via ρ (liftM p : Act σ R α) = liftM (m := StateT σ (Prog Q' R')) (fun s => (p s).via ρ) := by
  funext s
  show ((liftM p : Act σ R α).run s).via ρ = (liftM (m := StateT σ (Prog Q' R')) (fun s => (p s).via ρ) : Act σ R' α).run s
  rw [lift_run, lift_run, via_map]
theorem avia_via (ρ' : (x : Q') → Prog Q'' R'' (R' x)) (p : Act σ R α) :
    Act.via ρ' (Act.via ρ p) = Act.via (fun x => (ρ x).via ρ') p := funext fun _ => via_via ..
theorem avia_self (p : Act σ R α) : Act.via call p = p := funext fun _ => via_self _
variable (c : Code G σ R)
theorem H_via (x : GIn G) : Act.via ρ (c.callG x) = (c.via ρ).callG x := funext fun _ => via_map ..
theorem hide_via (st sd) : Act.via (α := Dig × Cover) ρ (c.callG (.commit st sd)) = (c.via ρ).callG (.commit st sd) := H_via ..
theorem key_via (e) : Act.via (α := Dig) ρ (c.callG (.key e)) = (c.via ρ).callG (.key e) := H_via ..
theorem bind_via (b ct y) : Act.via (α := Dig) ρ (c.callG (.bind b ct y)) = (c.via ρ).callG (.bind b ct y) := H_via ..
theorem turns_via (k) : Act.via ρ (c.turns k) = (c.via ρ).turns k := (avia_map ..).trans (congrArg _ (H_via ..))
theorem spins_via (ct) : Act.via ρ (c.spins ct) = (c.via ρ).spins ct := (avia_map ..).trans (congrArg _ (H_via ..))
theorem fips_via (y : Bytes) (s : σ) : (c.callH y s).via ρ = (c.via ρ).callH y s := via_map ..
theorem state_via (p : StateT σ (Prog Q R) α) (f : α → StateT σ (Prog Q R) β) (s : σ) :
    ((p >>= f) s).via ρ = (p s).via ρ >>= fun r => (f r.1 r.2).via ρ := via_bind ..
theorem muOf_via (pk msg : Bytes) (s : σ) : (muOf c.callH pk msg s).via ρ = muOf (c.via ρ).callH pk msg s := by
  simp only [muOf, state_via, fips_via]; rfl
theorem pads_via (S st sd d) : Act.via ρ (c.pads S st sd d) = (c.via ρ).pads S st sd d := by
  simp only [Code.pads, avia_each, avia_ite, avia_bind, hide_via, avia_test, avia_pure]
theorem step_via (rho A) (x : Call G) : Act.via ρ (step c rho A x) = step (c.via ρ) rho A x := by
  cases x with
  | g x => exact funext fun _ => via_map ..
  | h y => exact funext fun _ => via_map ..
  | finish κ sp sum =>
    simp only [step, avia_bind, avia_mem, avia_need]
    congr 1; funext s; congr 1; funext k
    cases k.done with
    | some d => rfl
    | none =>
      simp only [Option.elim, avia_bind, avia_sec, avia_put, avia_pure, pads_via, turns_via]; rfl
  | name i p => rfl
  | peek => rfl
  | vouch κ => simp only [step, avia_bind, avia_mem, avia_need, avia_test, avia_put]
  | agree κ j => simp only [step, avia_bind, avia_mem, avia_need, avia_test, avia_sec, avia_put, avia_pure]; rfl
  | check κ tag =>
    simp only [step, avia_bind, avia_mem, avia_need, avia_test, avia_sec, avia_put, avia_pure, avia_each, avia_ite]; rfl
  | offer grp i => simp only [step, avia_bind, avia_mem, avia_test, avia_sec, avia_put, avia_pure]; rfl
  | «open» n e sum =>
    simp only [step, avia_bind, avia_mem, avia_need, avia_test, avia_sec, avia_put, avia_pure, key_via]; rfl
  | commit κ => simp only [step, avia_bind, avia_mem, avia_need, avia_sec, avia_put, avia_pure]; rfl
  | reveal κ τ salt S L sum msg =>
    simp only [step, avia_bind, avia_mem, avia_need, avia_test, avia_sec, avia_put, avia_pure, avia_lift, muOf_via]; rfl
  | answer τ sd =>
    simp only [step, avia_bind, avia_mem, avia_need, avia_sec, avia_put, avia_pure, avia_lift, fips_via, pads_via,
      spins_via, bind_via]
    rfl
  | enter grp i r ds sum v => simp only [step, avia_bind, avia_mem, avia_test, avia_sec, avia_put, avia_pure, turns_via]; rfl
  | give κ j nu γ => simp only [step, avia_bind, avia_mem, avia_need, avia_test, avia_sec, avia_put, avia_pure]; rfl
  | take κ J γ tag =>
    simp only [step, avia_bind, avia_mem, avia_need, avia_sec, avia_put, avia_pure, avia_each, avia_ite]; rfl
theorem recompute_via (k msg sg) (s : σ) : (recompute c.callH k msg sg s).via ρ = recompute (c.via ρ).callH k msg sg s := by
  simp only [recompute, digest, state_via, fips_via]; rfl
theorem reading_via (A) (W : Forgery G → Prop → Read → Mem G → σ → α) (rho f) (s : σ) :
    (reading c A W rho f s).via ρ = reading (c.via ρ) A W rho f s := by
  simp only [reading, verify, state_via, recompute_via, fips_via]; rfl
theorem game_via (c : Mat → Code G σ R) (start : PMF σ) (W) (𝒜 : Attacker G) :
    (game c start W 𝒜).via ρ = game (fun A => (c A).via ρ) start W 𝒜 := by
  have e (A rho x s) : ((step (c A) rho A x).run s).via ρ = (step ((c A).via ρ) rho A x).run s :=
    congrFun (step_via ρ (c A) rho A x) s
  simp only [game, play, via_bind, via_sample, via_serve, via_pure, reading_via, e]
theorem code_via_via (ρ' : (x : Q') → Prog Q'' R'' (R' x)) : (c.via ρ).via ρ' = c.via fun x => (ρ x).via ρ' := by
  simp only [Code.via, via_via, avia_via]
theorem code_via_self : c.via call = c := by simp only [Code.via, via_self, avia_self]
end Flurry.Factored

import Ml87.Glaze.Centred.Game.Proof.Honest.PoolRun
-- A copy of `Glaze.Centred.Game.Proof.Honest.Marked` at the constants of ML-DSA-87.
/-! # The honest run over the argument: a flag for openings that show nothing -/
noncomputable section
namespace Glaze.Game.Run
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {Q α β σ : Type} {R : Q → Type}

/-! ## The direct run as a program -/
section Direct
variable {O : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO} (bad : Party Γ.ρ → Prop) (code : Codes 𝒮) (S : Finset (Party Γ.ρ))
def turning (x : Command (types Γ) ⊕ 𝒮.In) (i : Party Γ.ρ) : StateT (Whole 𝒮) (Prog O RO) (Option 𝒮.Out) := fun w =>
  if i ∈ S then sample 𝒮.coins >>= fun u => (fun r => (some r.1.1.1, update w.1 i r.1.2, r.2)) <$> (code i x u (w.1 i)).serve (𝒮.link bad i) w.2
  else pure (none, w)
def directing : (x : Act 𝒮) → Whole 𝒮 → Prog O RO (x.Ans × Whole 𝒮)
  | .oracle y, w => (·, w) <$> call y
  | .net y, w => (fun r => ((), w.1, r.2)) <$> 𝒮.ideal bad none y w.2
  | .round x, w => each _ (turning bad code S x) w
theorem fixed_each_state (g : (x : Q) → R x) {n : ℕ} (f : Fin n → StateT σ (Prog Q R) β) (s : σ) :
    fixed g (each n f s) = each (M := StateT σ PMF) n (fun i s => fixed g (f i s)) s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [each_succ_state]
    refine (Threshold.Witness.fixed_bind g (f 0 s) _).trans (congrArg _ (funext fun r => (Threshold.Witness.fixed_bind g (each n (fun i => f i.succ) r.2) _).trans ?_))
    rw [ih]; rfl
theorem fixed_directing (g : (x : O) → RO x) (x w) : fixed g (directing bad code S x w) = direct g bad code S x w := by
  cases x with
  | oracle y => exact (Threshold.Witness.fixed_map ..).trans (PMF.pure_map ..)
  | net y => exact Threshold.Witness.fixed_map ..
  | round x =>
    refine (fixed_each_state ..).trans (congrArg (fun m => each (M := StateT (Whole 𝒮) PMF) _ m w) (funext₂ fun i w => ?_))
    change _ = turnAt g bad code S x i w
    unfold turning turnAt turn
    split_ifs
    · rw [PMF.map_bind]; exact congrArg _ (funext fun u => (Threshold.Witness.fixed_map ..).trans (by rw [fixed_serve]; rfl))
    · rfl
end Direct

/-! ## Errors -/
/-- All but a mass `ε` of the results meet `P`. -/
def Mostly (P : α → Prop) (ε : ℝ≥0∞) (p : PMF α) : Prop := mean p (fun a => ind ¬ P a) ≤ ε
namespace Mostly
variable {P P' : α → Prop} {ε ε' : ℝ≥0∞} {p : PMF α}
theorem of_all (h : ∀ a ∈ p.support, P a) : Mostly P 0 p := ((mean_ind_eq_zero ..).2 fun a ha => not_not.2 (h a ha)).le
theorem mono (h : Mostly P ε p) (hP : ∀ a ∈ p.support, P a → P' a) (e : ε ≤ ε') : Mostly P' ε' p :=
  ((mean_ind_mono _ fun a ha => mt (hP a ha)).trans h).trans e
theorem bind {T : β → Prop} {f : α → PMF β} (h : Mostly P ε p) (h' : ∀ a ∈ p.support, P a → Mostly T ε' (f a)) : Mostly T (ε + ε') (p.bind f) := by
  rw [Mostly, mean_bind, add_comm]
  exact (mean_le_add_bad (g' := fun _ => ε') _ (fun _ => mean_ind_le_one ..) fun a ha n => h' a ha (not_not.1 n)).trans
    (by rw [mean_const]; gcongr; exact h)
theorem seq {T : β → Prop} {f : α → PMF β} (h : ∀ a ∈ p.support, Mostly T ε (f a)) : Mostly T ε (p.bind f) := by
  simpa using (of_all (P := fun _ => True) fun _ _ => trivial).bind fun a ha _ => h a ha
theorem map {T : β → Prop} {f : α → β} (h : Mostly (fun a => T (f a)) ε p) : Mostly T ε (p.map f) := (mean_map ..).trans_le h
theorem each {n : ℕ} (m : Fin n → StateT σ PMF β) (I : ℕ → σ → Prop) (T : Fin n → β → Prop) (e : Fin n → ℝ≥0∞)
    (step : ∀ (i : Fin n) s, I i s → Mostly (fun r => T i r.1 ∧ I (i + 1) r.2) (e i) (m i s)) {s} (h : I 0 s) :
    Mostly (fun r => (∀ i, T i (r.1 i)) ∧ I n r.2) (∑ i, e i) (each n m s) := by
  induction n generalizing I s with
  | zero => exact (of_all fun r hr => by cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨fun i => i.elim0, h⟩).mono (fun _ _ => id) zero_le
  | succ n ih =>
    rw [each_succ_state, Fin.sum_univ_succ]
    exact (step 0 s h).bind fun r _ a => map ((ih _ (fun k => I (k + 1)) (fun i => T i.succ) _ (fun i => step i.succ) a.2).mono
      (fun v _ b => ⟨Fin.cases a.1 b.1, b.2⟩) le_rfl)
end Mostly
theorem lawWith_only {h : (x : Q) → σ → PMF (R x × σ)} {ok : Q → Prop} {I : σ → Prop}
    (keep : ∀ x s, ok x → I s → ∀ r ∈ (h x s).support, I r.2) {p : Prog Q R α} (hp : Only ok p) {s} (hs : I s) :
    ∀ r ∈ (lawWith h p s).support, I r.2 := fun _ hr =>
  let ⟨_, e⟩ := (cpl_run (h' := h) (Rel := fun s t => s = t ∧ I s) (fun x s _ o e => e.1 ▸ (Cpl.self _).imp fun r _ m =>
    ⟨m.1 ▸ rfl, m.1 ▸ rfl, keep x s o e.2 r (m.1 ▸ m.2)⟩) p hp ⟨rfl, hs⟩).support hr; e.2.2

/-! ## The coordinator with a flag -/
/-- The opening shows no position, since the work ran out. -/
def Bare (o : Opening) : Prop := ∀ p, o.proof.shown p = none
abbrev Openings (Γ : Setting) := Party Γ.ρ → Option Opening
/-- `opened`, with a flag that is set once an opening shows nothing. -/
def marked (x : Act (scheme₂ Γ)) (m : Openings Γ × Prop) : Prog (Act (scheme₃ Γ)) Act.Ans (x.Ans × Openings Γ × Prop) :=
  (fun r => (r.1, r.2, m.2 ∨ ∃ i, ∃ o ∈ r.2 i, Bare o)) <$> opened x m.1
def lead₃ (J : Job Γ) (pub : Public × Pair) (last : Party Γ.ρ) : Prog (Act (scheme₃ Γ)) Act.Ans (Option Sig × Prop) :=
  (fun r => (r.1, r.2.2)) <$> (J.lead₂ (step := step₂) pub last).run.serve marked (fun _ => none, False)
def laws₃ : (y : Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) → PMF (Hashes₃ Γ y)
  | .inl _ => Common.unif Out | .inr (.inl (.inl z)) => z.law | .inr (.inl (.inr z)) => z.law | .inr (.inr z) => z.law
/-- All pools have blocks of `K` attempts, and a proved attempt lies in its block. -/
def Tidy (K : ℕ) (l : Ledger Γ) : Prop := ∀ id p, l.pools id = some p → p.order.K = K ∧ ∀ b ct n c os, p.stage b = .proved ct n c os → n < K
/-- The chance that the work runs out. -/
def tiny : ℝ≥0∞ := (4095 / 4096) ^ 2 ^ 20

end Glaze.Game.Run

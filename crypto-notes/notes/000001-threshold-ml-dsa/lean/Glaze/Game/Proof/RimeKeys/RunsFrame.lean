import Glaze.Game.Proof.RimeKeys.RunsRounds
/-! # Honest key generation: pair keys that are drawn at their first read, and the run up to round 3 beside its draws -/
noncomputable section
namespace Glaze.Game.RimeKeys.Runs
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
open Generated (PairKeys)
open Generated.Runs
variable {Γ : Setting} {tests : ℕ → Pair → Prop} {hides : Prop} {u α : Type} {i : Party Γ.ρ} {H : (x : Under Γ) → u → PMF (Hashes₃ Γ x × u)}
  {bad : Party Γ.ρ → Prop} {runs : Party Γ.ρ → ℕ} {Qa Qs Qr : ℕ}

/-- The keys at the salt, with `K` at the places that were not read. -/
def filled (salt : Dig) (t : Dig × Party Γ.ρ × Party Γ.ρ → Option B32) (K : PairKeys Γ.ρ) : PairKeys Γ.ρ := fun a b => (t (salt, a, b)).getD (K a b)
def worth (salt : Dig) (G : PairKeys Γ.ρ → ℝ≥0∞) (t : Dig × Party Γ.ρ × Party Γ.ρ → Option B32) : ℝ≥0∞ :=
  mean (Common.unif (PairKeys Γ.ρ)) fun K => G (filled salt t K)
variable {salt : Dig} {G : PairKeys Γ.ρ → ℝ≥0∞}
theorem worth_cell {_ : DecidableEq (Dig × Party Γ.ρ × Party Γ.ρ)} {t : Dig × Party Γ.ρ × Party Γ.ρ → Option B32} {p} (e : t p = none) :
    mean (Common.unif B32) (fun m => worth salt G (update t p (some m))) = worth salt G t := by
  obtain ⟨v, a, b⟩ := p
  by_cases c : v = salt; swap
  · have same (m : B32) : filled salt (update t (v, a, b) (some m)) = filled salt t :=
      funext₃ fun K x y => by rw [filled, update_of_ne fun h => c (Prod.mk.inj h).1.symm]; rfl
    simp only [worth, same, mean_const]
  subst c
  let swap : PairKeys Γ.ρ × B32 ≃ PairKeys Γ.ρ × B32 :=
    Function.Involutive.toPerm (fun x => (update x.1 a (update (x.1 a) b x.2), x.1 a b)) fun x => by simp
  have s := mean_unif_equiv swap fun x => G (filled v t x.1)
  rw [mean_unif_prod, mean_unif_prod] at s
  simp only [mean_const] at s
  rw [worth, ← s, mean_comm]
  refine mean_congr _ fun m _ => mean_congr _ fun K _ => congrArg G (funext₂ fun x y => ?_)
  show _ = filled v t (update K a (update (K a) b m)) x y
  by_cases h : (x, y) = (a, b)
  · cases h; simp [filled, e]
  · rw [filled, filled, update_of_ne fun c => h (Prod.mk.inj c).2]
    by_cases hx : x = a
    · subst hx; rw [update_self, update_of_ne fun c => h (by rw [c])]
    · rw [update_of_ne hx]
theorem keeps_mean {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {Ψ : σ → ℝ≥0∞} (one : ∀ x s, mean (h x s) (fun r => Ψ r.2) ≤ Ψ s)
    (p : Prog Q R α) (s : σ) : mean (lawWith h p s) (fun r => Ψ r.2) ≤ Ψ s := by
  induction p generalizing s with
  | ret a => exact (mean_pure ..).le
  | draw l k ih => exact (mean_bind ..).trans_le (mean_le _ fun b _ => ih b s)
  | ask x k ih => exact (mean_bind ..).trans_le ((mean_mono _ fun r _ => ih r.1 r.2).trans (one x s))
theorem worth_board {σ : Type} {Q : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (c x) (z : Board Γ) (s : σ) :
    mean (lawWith h (board bad c x z) s) (fun r => worth salt G r.1.2.keys) ≤ worth salt G z.keys := by
  cases x with
  | sign x => cases c <;> exact (mean_pure ..).le
  | check l x => exact (mean_pure ..).le
  | key v l =>
    cases c with
    | none => exact (mean_pure ..).le
    | some i =>
      rw [board, Option.elim_some, mean_lawWith_map, cell]
      cases e : z.keys (v, min i l, max i l) with
      | none =>
        rw [Option.elim_none, mean_lawWith_map, mean_lawWith_sample]
        dsimp only
        exact (worth_cell e).le
      | some m => rw [Option.elim_some, mean_lawWith_pure]
  | coins x y => simp only [board]; split <;> simp only [mean_lawWith_map, mean_const, le_refl]
theorem worth_net (M : Model (scheme₇ Γ tests hides)) (p : Net Γ tests hides α) (z : Outer Γ tests hides u) :
    mean (lawWith (net H M) p z) (fun r => worth salt G r.2.1.shared.keys) ≤ worth salt G z.1.shared.keys := by
  refine keeps_mean (Ψ := fun z : Outer Γ tests hides u => worth salt G z.1.shared.keys) (fun x z => ?_) p z
  rw [net, Common.under, mean_map]
  rcases x with x | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · simp only [Model.answer, mean_lawWith_map, mean_const, le_refl]
  · rw [Model.answer]
    split
    swap; · exact (mean_pure ..).le
    rw [mean_lawWith_sample_seq]
    refine mean_le _ fun _ _ => ?_
    rw [mean_lawWith_seq]
    simp only [mean_lawWith_pure]
    rw [mean_lawWith_serve]
    refine keeps_mean (Ψ := fun w : Env₇ Γ u => worth salt G w.1.keys) (fun y w => ?_) _ (z.1.shared, z.2)
    rw [Common.under, mean_map]
    rcases y with y | y
    · simp only [Scheme.link, mean_lawWith_map, mean_const, le_refl]
    · exact worth_board ..
  · rw [Model.answer]; split <;> exact (mean_pure ..).le
  · rw [Model.answer]
    split
    · rw [mean_lawWith_map]; exact worth_board ..
    · exact (mean_pure ..).le

/-- Salt and matrix, read before the parties read them. -/
def ahead (e₁ e₂ : Entries Γ.ρ) : Prog (Ora₇ Γ.ρ) Ora₇.Ans (Dig × Rho × Mat) := do
  let y ← call (R := Ora₇.Ans) (.salt e₁ fun l => (e₂ l).bytes); let A ← call (R := Ora₇.Ans) (.matrix y.2); pure (y.1, y.2, A)
theorem law_ahead {e₁ e₂ : Entries Γ.ρ} {T : Cells Γ} (fresh : Fresh T) (F : (Dig × Rho × Mat) × Cells Γ → ℝ≥0∞) (g : Rho × Mat → ℝ≥0∞)
    (le : ∀ salt a T', Grown T T' → Holds e₁ e₂ salt a T' → F ((salt, a), T') ≤ g a) :
    mean (lawWith (ro Ora₇.law) (ahead e₁ e₂) T) F ≤ mean (Common.unif (Rho × Mat)) g := by
  simp only [ahead, mean_lawWith_seq, lawWith_call, mean_lawWith_pure]
  have f₁ := fresh (.salt e₁ fun l => (e₂ l).bytes) trivial
  have f₂ (rho) := fresh (.matrix rho) trivial
  rw [ro_none _ f₁, mean_map]
  refine le_trans (mean_mono _ (g' := fun y : Dig × Rho => mean (Common.unif Mat) fun A => g (y.2, A)) fun y _ => ?_) ?_
  · have apart : Ora₇.matrix y.2 ≠ .salt e₁ fun l => (e₂ l).bytes := nofun
    rw [ro_none _ ((update_of_ne apart ..).trans (f₂ y.2)), mean_map]
    refine mean_mono _ fun A _ => le y.1 (y.2, A) _ (fun z v e => ?_) ⟨(update_of_ne apart.symm ..).trans (update_self ..),
      update_self (Ora₇.matrix y.2) (some A) (update T _ _)⟩
    have n₁ : z ≠ .matrix y.2 := fun c => by subst c; rw [f₂] at e; cases e
    have n₂ : z ≠ .salt e₁ fun l => (e₂ l).bytes := fun c => by subst c; rw [f₁] at e; cases e
    exact (update_of_ne n₁ ..).trans ((update_of_ne n₂ ..).trans e)
  · show mean (Common.unif (Dig × Rho)) _ ≤ _
    simp only [mean_unif_prod, mean_const, le_refl]
/-- **The frame.** A network that relays rounds 1 and 2 and goes on with `tail` runs beside a draw of the matrix and the samples. -/
theorem frame {β} (C : Finset (Party Γ.ρ)) (pos : ∀ i, 0 < runs i) (tail : Turn Γ tests hides → Net Γ tests hides α)
    (W : α × Config (scheme₇ Γ tests hides) → Prog (Under Γ ⊕ Ora₇ Γ.ρ) (Hashes₇ Γ) β) (s : u) (φ : β → ℝ≥0∞) (g : Rho × Mat → (Party Γ.ρ → Samples) → ℝ≥0∞)
    (h : ∀ salt a d r z, Hidden (· ∈ C) salt a d r z → mean (lawWith (net H (model₇ Γ tests hides runs Qa Qs Qr)) (tail r) z)
      (fun y => mean (lawWith (base Ora₇.law H) (W (y.1, y.2.1)) y.2.2) fun b => φ b.1) ≤ g a d) :
    mean (lawWith H (aside Ora₇.law ((model₇ Γ tests hides runs Qa Qs Qr).play C (fun x => relayed x.2 2 >>= tail) >>= W)) s) (fun r => φ r.1) ≤
      mean (Common.unif (Rho × Mat)) fun a => mean (each Γ.ρ.N fun _ => samples) (g a) := by
  rw [mean_aside]
  have unfold (st : Held₇ Γ tests hides) : relayed st 2 = relayed st 1 >>= fun r => everyone 0 (.inr (.next (entries r.1))) r.2 := rfl
  simp only [Model.play, unfold, bind_assoc, pure_bind, serve_seq]
  rw [mean_lawWith_seq]
  refine mean_le _ fun r hr => ?_
  have two := two_steps (H := H) (tests := tests) (hides := hides) (bad := (· ∈ C)) (Qa := Qa) (Qs := Qs) (Qr := Qr)
    (st := fun i => if i ∈ C then some (fun _ => (none, {}), fun _ => none, fun _ => none) else none)
    (z := (⟨⟨(), C.toList.map .corrupt⟩, fun _ => (fun _ => (none, {}), fun _ => none, fun _ => none), {}⟩, s, fun _ => none)) pos
    (fun i => by simp [Log.Corrupt]) (funext fun i => by simp [Log.Corrupt]) (fun i => by simp only [full]; split <;> rfl)
    (fun _ _ _ _ _ m => by simp at m) (fun _ _ m => m) rfl fun _ _ => rfl
  obtain ⟨e₁, e₂, sec, o, fresh⟩ := (sat_serve (P := fun a t => ∃ e₁ e₂ sec, Opened (· ∈ C) e₁ e₂ sec a.1 (a.2, t) ∧ Fresh t.2)).2 two r hr
  refine (early_base _ H (ahead e₁ e₂) _ φ r.2.1 r.2.2).trans_le (law_ahead fresh _ _ fun salt a T k holds => ?_)
  have o' : Opened (· ∈ C) e₁ e₂ sec r.1.1 (r.1.2, r.2.1, T) :=
    ⟨⟨o.stage.tied, o.stage.corrupt, o.stage.said, o.stage.run, o.stage.dead, o.stage.stored, o.stage.unsigned, o.stage.keys, o.stage.logged⟩,
      fun i => k _ _ (o.coins i), o.signed⟩
  rw [mean_lawWith_seq, mean_lawWith_serve]
  refine third_step (H := H) (runs := runs) (Qa := Qa) (Qs := Qs) (Qr := Qr) o' holds _ _ fun d y c => ?_
  rw [mean_lawWith_seq, mean_lawWith_serve]
  exact h salt a d _ _ c

end Glaze.Game.RimeKeys.Runs

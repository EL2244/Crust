import RobustTables.Proof.Blame.Tools
import RobustTables.Proof.Luck.Flat
import RobustTables.Proof.Sworn.Join

/-! # Blame with accounts as messages: whole runs under fixed functions -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {g : Fns Y C} {Z : Y.Cheats C} {b : Keys Y} {H : Bytes → Out} {next : Books p → Turn p}

/-- A sound end of the ideal run is a sound end of the simulated one. -/
theorem sound_of_tied {σ : Left' Z} {τ : Right' C' g Z b} (h : Tied C' key g Z b none 0 σ τ) {B : Books p} {m}
    (s : Firm.Sound C next H key B τ.1 τ.2.2 m) :
    Firm.Sound C next H key B σ.1.toNet (σ.2.state.1, { toCore := σ.2.state.2.1.toCore }, σ.2.state.2.2) m := by
  have e := h.near.state
  have core : σ.2.state.2.1.toCore = τ.2.2.2.1.toCore := congrArg (·.2.1.toCore) e
  have vault : σ.2.state.2.2 = τ.2.2.2.2 := congrArg (·.2.2) e
  refine ⟨s.blame, ?_, s.joined, ?_, s.listed, fun y hy c => s.clean y hy fun j hj => ?_, s.events⟩
  · simpa only [core] using s.batches
  · simpa only [vault] using s.lists
  · obtain ⟨l, t, d, r, a₁, a₂, a₃, a₄, a₅⟩ := c j hj
    have own := h.own.roots (X.batch (.attempt y.attempt))
    rw [h.held] at own
    exact ⟨l, t, d, r, (congrFun own.1 j).trans a₁, own.2 _ _ a₂, a₃, a₄, own.2 _ _ a₅⟩
theorem sound_empty {σ : Type} (N : X.Net σ) (s m) : Firm.Sound C next H key {} N s m :=
  ⟨by simp, ⟨nofun, nofun, nofun⟩, nofun, nofun, nofun, nofun, Nat.zero_le _⟩
theorem within_of_tied {σ : Left' Z} {τ : Right' C' g Z b} (h : Tied C' key g Z b none 0 σ τ) {h₀ h' m : ℕ} (c : σ.2.count ≤ (h₀, h', m)) :
    τ.2.1 ≤ (h₀, h' + m, (Y.most + 2) * m) := by
  obtain ⟨c₁, c₂, c₃⟩ : σ.2.count.1 ≤ h₀ ∧ σ.2.count.2.1 ≤ h' ∧ σ.2.count.2.2 ≤ m := c
  refine ⟨h.near.hash.trans c₁, h.near.tries.trans (add_le_add c₂ c₃), ?_⟩
  have := h.near.others
  have e : τ.2.1.2.2 ≤ (Y.most + 2) * σ.2.count.2.2 := by zify; push_cast at this; linarith
  exact e.trans (Nat.mul_le_mul_left _ c₃)
theorem under_counting (C' : Finset p.Party) (Q : ℕ) (key : Key) (g : Fns Y C) :
    under (fun x s => fixed (low g) (Firm.host C C' Q key x s)) (counting moveFee) = onMove C' Q key g := by
  funext x v
  simp only [under, counting, lawWith_map, lawWith_call, PMF.map_comp, onMove]; rfl

/-- **The two runs under fixed functions.** -/
theorem fixed_le (recorded : Recorded) (counted : Counted) (first : First) (walk : Walk) {ε : ℝ} (fine : X.Fine C C' ε) (ok : Y.Ok C)
    (hb : b ∈ (Y.Γ.start p.N).support) {n h h' m : ℕ} (calls : (Ledger.together Z Q next n).Calls h h' m) :
    mean (fixed g (watchedFrom C' Q key (Ledger.together Z Q next n) (fails C C' H key next) b)) (fun r => ind (r.1 ∧ ¬ r.2.Bad)) ≤
      mean (fixed (low g) (idealRun C C' Q key H (cheats C' Z (extras g) b) next n)) fun r => ind (r.1 ∧ r.2 ≤ (h, h' + m, (Y.most + 2) * m)) := by
  have stays (x σ) (e : Sim.Bad σ.2) : ∀ r ∈ (simOrder C' Q key Z g x σ).support, r.2.2.Bad :=
    under_inv (P := Sim.Bad) (fun x u e r hr => (recorded p X Y C C' Q ε key g fine ok x u r.1 r.2 hr).2.1 e) _ x σ e
  have both := until_bind (B := fun σ : Left' Z => σ.2.Bad) stays (f := fun k : Option Public => k.elim (pure {}) fun k => session k Q next n {})
    (f' := fun k : Option Public => k.elim (pure {}) fun k => session k Q next n {})
    (R' := fun r r' => r.1 = r'.1 ∧ ((r.1 = {} ∧ r.2.1.off ⊆ C) ∨ Tied C' key g Z b none 0 r.2 r'.2))
    (first p X Y C C' Q ε key g fine ok Z b hb _ _ ⟨rfl, rfl⟩) (by
      rintro ⟨k, σ⟩ ⟨_, τ⟩ ⟨rfl, off, tied⟩
      cases k with
      | none => exact .pure (.inr ⟨rfl, .inl ⟨rfl, off⟩⟩)
      | some k =>
        exact Coupled.mono (walk p X Y C C' Q ε key g fine ok Z b k next n {} σ τ (tied nofun))
          (fun _ _ e => e.imp_right fun e => ⟨e.1, .inr e.2⟩) le_rfl le_rfl)
  have count : ∀ r ∈ (lawWith (simOrder C' Q key Z g) (coordinator X Q next n) ({ own := Z.start }, .start b)).support, r.2.2.count ≤ (h, h', m) := fun r hr => by
    refine counted p X Y C C' Q ε key g fine ok _ _ (fun _ _ _ _ => pure True) h h' m b calls (True, r.2.2) ?_
    refine mem_fixed_bind.2 ⟨((r.1, r.2.1), r.2.2), ?_, mem_fixed_map.2 ⟨True, (PMF.mem_support_pure_iff _ _).2 rfl, rfl⟩⟩
    rw [Pairs.fixed_serve]
    exact Luck.mem_under.1 hr
  simp only [watchedFrom, idealRun, Luck.played_eq, fixed_bind, mean_bind, Pairs.fixed_serve, Ledger.together, Firm.together, ← bind_pure_comp, fixed_lift, fails]
  have one {Z' α : Type} {V : Z' → Type} (f : (z : Z') → V z) (a : α) (φ : α → ℝ≥0∞) : mean (fixed f (pure a)) φ = φ a := mean_pure _ _
  simp only [one]
  rw [mean_lawWith_serve, mean_lawWith_serve, under_counting, mean_lawWith_serve]
  refine ((coupled_supp both) _ _ (fun _ => mean_ind_le_one _ _) ?_).trans_eq ((add_zero _).trans (one_mul _))
  rintro ⟨B, N, u⟩ ⟨_, τ⟩ ⟨bad | ⟨rfl, ⟨rfl, off⟩ | tied⟩, hr, -⟩
  · exact (mean_le _ fun _ _ => (ind_neg fun e => e.2 bad).le).trans zero_le
  · exact (mean_le _ fun _ _ => (ind_neg fun e => e.1 ⟨sound_empty .., off⟩).le).trans zero_le
  · have e := tied.near.state
    have front : u.state.1 = τ.2.2.1 := congrArg (·.1) e
    have vault : u.state.2.2 = τ.2.2.2.2 := congrArg (·.2.2) e
    dsimp only
    rw [← front, ← vault]
    exact mean_mono _ fun y _ => ind_mono fun f => ⟨fun s => f.1 ⟨sound_of_tied tied s, tied.off⟩, within_of_tied tied (count _ hr)⟩

end RobustTables.Blame

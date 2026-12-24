import Pingo.Game.Inner.Masking.State

/-! # Pingo: the calls that mask nothing cost nothing -/
noncomputable section
namespace Pingo.Game.Masking
open Classical Finset Function Real
open Common Common.Threshold Relation
open Coin (Row rows Score)
open scoped ENNReal
variable {Γ : Family}
variable {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {a : ℝ}

/-- The call `x` costs the factor `k` from the states `i`. -/
def Costs (key : KeyOnly.Public) (a : ℝ) (x : Bytes ⊕ Inner Γ) (i : Sides C part) (k : ℝ≥0∞) : Prop :=
  ∀ (F G : Reply Γ x × Whole Γ → ℝ≥0∞) (c : ℝ≥0∞), (∀ r, r.2.1.2.2.lost → F r = 0) →
    (∀ y (j : Sides C part), mean j.one (fun s => F (y, s)) ≤ c * mean j.two (fun t => G (y, t)) ^ (1 - 1 / a)) →
    mean i.one (fun s => mean (hostAt 11 C key part x s) F) ≤
      k * c * mean i.two (fun t => mean (hostAt 12 C key part x t) G) ^ (1 - 1 / a)
theorem Costs.mono {x} {i : Sides C part} {k k' : ℝ≥0∞} (h : Costs key a x i k) (e : k ≤ k') : Costs key a x i k' :=
  fun F G c z ih => (h F G c z ih).trans (by gcongr)
theorem power_pos (a2 : 2 ≤ a) : 0 < 1 - 1 / a := by rw [sub_pos, div_lt_one] <;> linarith
theorem power_le (a2 : 2 ≤ a) : 1 - 1 / a ≤ 1 := sub_le_self _ (by positivity)

theorem costs_hash (a2 : 2 ≤ a) (y : Bytes) (i : Sides C part) : Costs key a (.inl y) i 1 := fun F G c _ ih => by
  have e n w (φ : Reply Γ (.inl y) × Whole Γ → ℝ≥0∞) : mean (hostAt n C key part (.inl y) w) φ =
      mean (fipsRo y w.2) fun r => φ (r.1, w.1, r.2) := mean_hostAt_hash y w φ
  simp only [Sides.one, Sides.two, mean_map, e] at ih ⊢
  rw [mean_comm, mean_comm (unif (Rows Γ)), one_mul]
  exact mean_pow _ (power_pos a2) (power_le a2) fun r _ => ih r.1 { i with t := r.2 }
theorem costs_refused {x : Inner Γ} (i : Sides C part) (h : ¬ i.l.Allows C i.s.tapes i.s.pick x) : Costs key a (.inr x) i 1 :=
  fun F G c _ ih => by
  have e n Z v φ := mean_hostAt_refused (n := n) (key := key) (part := part) (s := i.s.lay Z v i.P) (f := i.f) (t := i.t) h φ
  simp only [Sides.one, Sides.two, mean_map, e] at ih ⊢
  rw [one_mul]
  exact ih _ { i with f := True }
theorem costs_plain (a2 : 2 ≤ a) {x : Inner Γ} (hx : ¬ Hides x) (i : Sides C part) (h : i.l.Allows C i.s.tapes i.s.pick x) :
    Costs key a (.inr x) i 1 := fun F G c _ ih => by
  have e n Z v φ := mean_hostAt_allowed (n := n) (key := key) (part := part) (s := i.s.lay Z v i.P) (f := i.f) (t := i.t) h φ
  simp only [Sides.one, Sides.two, mean_map, e, stage_lay (.inl rfl) C key part _ x hx, stage_lay (.inr rfl) C key part _ x hx,
    mean_lawWith_map] at ih ⊢
  rw [mean_comm, mean_comm (unif (Rows Γ)), one_mul]
  refine mean_pow _ (power_pos a2) (power_le a2) fun r hr => ?_
  have k := (stage_retains (C := C) (key := key) (part := part) i.l x hx i.s).law _ r hr
  refine ih r.1.1 { i with
    l := ⟨x, r.1.1⟩ :: i.l, s := r.1.2, t := r.2, legal := .cons _ i.legal h
    late := fun _ _ _ _ m => k.2 _ _ _ _ ((Ledger.has_cons.1 m).symm.imp (i.late _ _ _ _) Eq.symm)
    was := fun y m => (i.was y m).cons h
    kappa := fun pid n j b m => ?_ }
  rcases List.mem_cons.1 m with m | m
  · cases m; exact absurd trivial hx
  · obtain ⟨L, e, u⟩ := i.kappa pid n j b m
    exact ⟨L, h.layout e, k.1 ▸ u⟩

/-- A lost game stays lost. -/
theorem lost_stays (x : Bytes ⊕ Inner Γ) (w : Whole Γ) (hw : w.1.2.2.lost) :
    ∀ r ∈ (hostAt 11 C key part x w).support, r.2.1.2.2.lost := by
  refine hostAt_keeps (I := fun _ s => s.lost) (fun l s t x hs _ => ?_) x w hw
  by_cases hx : Hides x
  · refine Ends.law (P := fun r : x.Ans × St Γ => r.2.lost) ?_ t
    cases x <;> try exact hx.elim
    · exact .map_all _ fun _ => hs
    · simp only [stage, proves, Nat.reduceLT, if_true, if_false]
      refine .elim (fun _ => hs) fun (pid, b, L, a, w, c, o) _ => .seq _ fun _ => .seq _ fun (x, ϱ) => .pure ?_
      dsimp only
      split_ifs
      · trivial
      · generalize Squares.Secrets.entries _ _ _ = e
        cases e
        · exact hs
        · simp only [Option.elim]; split_ifs <;> exact hs
  · have e : s = s.lay (rowsOf s.hid) s.vals s.lost := by simp only [St.lay, lay_rowsOf]
    intro r hr
    rw [e, stage_lay (.inl rfl) C key part _ x hx, mem_lawWith_map] at hr
    obtain ⟨_, -, rfl⟩ := hr
    exact hs
theorem verdict_lost (r : (Bytes × Sig) × Whole Γ) (h : r.2.1.2.2.lost) : verdict 11 key r = 0 :=
  le_zero_iff.1 (mean_le _ fun _ _ => (ind_neg fun u => u.2.2 h).le)
theorem verdict_sides (a2 : 2 ≤ a) (y : Bytes × Sig) (i : Sides C part) :
    mean i.one (fun s => verdict 11 key (y, s)) ≤ mean i.two (fun s => verdict 12 key (y, s)) ^ (1 - 1 / a) := by
  have e : mean i.one (fun s => verdict 11 key (y, s)) = mean i.two fun s => verdict 12 key (y, s) := by
    simp only [Sides.one, Sides.two, mean_map, verdict, Nat.reduceLeDiff]; rfl
  rw [e]
  exact (ENNReal.rpow_one _).ge.trans (ENNReal.rpow_le_rpow_of_exponent_ge (mean_le_one _ fun _ => verdict_le ..) (power_le a2))
end Pingo.Game.Masking

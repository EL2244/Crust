import Refine.GyreHelpedBatch.Proof.Play.Hashed.Relabel
import Refine.GyreHelpedBatch.Proof.Play.Hashed.Counts
/-! # From the steps to the claims -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open _root_.GyreHelped.Engine.Lazy (Cost)
open scoped ENNReal
variable {c : Scene} {α : Type}

/-! ## Counts of moves -/
theorem aside_calls {o : Move c.p lock → Bool} {p : Steps c α} {m : ℕ} (h : p.Calls (Sum.elim o fun _ => false) m) :
    (aside Own.law p).Calls o m := by
  refine Prog.Calls.map ?_
  rw [← one_mul m]
  refine Prog.Calls.serve (fun x T => ?_) h _
  rcases x with x | z
  · rw [one_mul]; exact (Prog.Calls.call x).map
  · simp only [keeps]
    split
    · trivial
    · exact (Prog.Calls.sample _ _).map
theorem count_three {o : Move c.p lock → Bool} {A C G S : ℕ} (named : Keys c) {B : Forger c} (hA : ∀ mv, loud mv = false → (o mv).toNat ≤ A)
    (hC : ∀ x, (o (.coin x)).toNat ≤ C) (hG : ∀ x, (o (.oracle x)).toNat ≤ G) (hS : ∀ j r t, (o (.start j r t)).toNat ≤ S)
    (h3 : ∀ a j u v, (o (.round3 a j u v)).toNat ≤ A) {o₁ o₂ o₃ : Query c → Bool} {m₁ m₂ m₃ : ℕ} (k₁ k₂ k₃ : ℕ) (h₁ : B.Calls o₁ m₁)
    (h₂ : B.Calls o₂ m₂) (h₃ : B.Calls o₃ m₃)
    (h : ∀ q, price (fun mv => (o mv).toNat) 0 A C G S q ≤ k₁ * (o₁ q).toNat + k₂ * (o₂ q).toNat + k₃ * (o₃ q).toNat) :
    (toModel named B).Calls o (k₁ * m₁ + k₂ * m₂ + k₃ * m₃) := by
  refine Prog.Calls.bind_le (b := 0) (aside_calls ?_) (fun _ => trivial) le_rfl
  have := Prog.Calls.serve_sum (o' := Sum.elim o fun _ => false) (univ : Finset (Fin 3)) ![o₁, o₂, o₃] ![k₁, k₂, k₃]
    (h := shim (keysOf named 0)) (fun q k => by
      rw [Fin.sum_univ_three]
      refine (cost_calls ?_).mono (h q)
      convert cost_shim (ρ := 0) (keysOf named 0) k hA hC hG hS h3 (.inl rfl) q using 2 with x
      cases x <;> rfl) (p := B) (m := ![m₁, m₂, m₃]) (fun i _ => by fin_cases i <;> assumption) ⟨.empty, 0, 0, [], [], [], [], [], []⟩
  rwa [Fin.sum_univ_three] at this
theorem quiet_zero {o : Move c.p lock → Bool} (ho : ∀ mv, o mv → loud mv) (mv) (h : loud mv = false) : (o mv).toNat ≤ 0 := by
  rw [off ho h]; rfl
theorem bounded_lift (named : Keys c) {B : Forger c} {Q Qc Qb Rk E a : ℕ} (h : Bounds B Q Qc Qb Rk E a) :
    Bounded (toModel named B) (Qc + 2 * Q + a) Q (Qb + E) Rk := by
  refine ⟨(count_three (A := 0) (C := 1) (G := 0) (S := 0) named (quiet_zero ?_) ?_ ?_ ?_ ?_ 1 2 1 h.coin h.hash h.code ?_).mono (by omega),
    (count_three (A := 0) (C := 0) (G := 1) (S := 0) named (quiet_zero ?_) ?_ ?_ ?_ ?_ 1 0 0 h.hash h.hash h.hash ?_).mono (by omega),
    (count_three (A := 0) (C := 0) (G := 0) (S := 1) named (quiet_zero ?_) ?_ ?_ ?_ ?_ 1 1 0 h.start h.enrol h.hash ?_).mono (by omega),
    (count_three (A := 0) (C := 0) (G := 0) (S := 0) named (quiet_zero ?_) ?_ ?_ ?_ ?_ 1 0 0 h.keygen h.hash h.hash ?_).mono (by omega)⟩
  any_goals (intro mv h; cases mv <;> first | rfl | cases h)
  any_goals (intros; first | exact le_rfl | exact Bool.toNat_le _)
  all_goals
    rintro (⟨a, ha⟩ | z)
    · cases a with
      | model mv =>
        obtain ⟨mv, free⟩ := mv
        have := ha _ rfl
        cases mv <;> first | exact free.elim | exact this.2.elim | exact le_rfl | (rename_i x _; cases x <;> simp [price]) | simp [price]
      | _ => simp [price]
    · simp [price]

/-! ## Results of the lazy game are runs -/
theorem runs_of_two {p : Reads c α} {T} {r} (hr : r ∈ (lawOf (p.serve byDraw T)).support) :
    (∀ s v, T s = some v → r.2 s = some v) ∧ ∀ u : (s : Spot c) → s.V, (∀ s v, r.2 s = some v → u s = v) → Runs u false p r.1 := by
  induction p generalizing T with
  | ret a =>
    rw [show lawOf (Prog.serve byDraw (.ret a) T) = PMF.pure (a, T) from Env.law_pure _ _, PMF.mem_support_pure_iff] at hr
    subst hr; exact ⟨fun _ _ h => h, fun _ _ => rfl⟩
  | draw l k ih =>
    rw [show lawOf (Prog.serve byDraw (.draw l k) T) = l.bind fun b => lawOf ((k b).serve byDraw T) from Env.law_sample_seq _ _ _,
      PMF.mem_support_bind_iff] at hr
    obtain ⟨b, -, hr⟩ := hr
    exact ⟨(ih b hr).1, fun u hu => ⟨b, (ih b hr).2 u hu⟩⟩
  | ask x k ih =>
    rw [show lawOf (Prog.serve byDraw (.ask x k) T) = (lawOf (byDraw x T)).bind fun y => lawOf ((k y.1).serve byDraw y.2) from law_seq _ _,
      PMF.mem_support_bind_iff] at hr
    obtain ⟨y, hy, hr⟩ := hr
    obtain ⟨le, run⟩ := ih y.1 hr
    obtain ⟨s, _ | _⟩ := x
    · replace hy : y ∈ (lawOf (peek Spot.law s T)).support := hy
      have key : y.2 s = some y.1 ∧ ∀ z v, T z = some v → y.2 z = some v := by
        rcases hT : T s with _ | v
        · rw [peek_none _ hT, lawOf, Env.law_sample_seq, PMF.mem_support_bind_iff] at hy
          obtain ⟨v, -, hy⟩ := hy
          rw [Env.law_pure, PMF.mem_support_pure_iff] at hy
          subst hy
          refine ⟨by simp only [update_self], fun z v h => ?_⟩
          by_cases e : z = s
          · subst e; rw [hT] at h; cases h
          · exact (update_of_ne e ..).trans h
        · rw [peek_some _ hT, lawOf, Env.law_pure, PMF.mem_support_pure_iff] at hy
          subst hy; exact ⟨hT, fun _ _ h => h⟩
      exact ⟨fun z v h => le z v (key.2 z v h), fun u hu => ⟨y.1, fun _ => (hu _ _ (le _ _ key.1)).symm, run u hu⟩⟩
    · replace hy : y ∈ (lawOf ((·, T) <$> sample s.law : Pg _)).support := hy
      rw [lawOf, Env.law_map, PMF.mem_support_map_iff] at hy
      obtain ⟨v, -, rfl⟩ := hy
      exact ⟨le, fun u hu => ⟨v, fun h => by simp at h, run u hu⟩⟩
theorem two_split [Wide] (once : OnlyOnce) (named : Keys c) (count n : ℕ) (B : Forger c) : odds (lazyTwo (mid named count n B)) Flagged ≤
    odds (lazyTwo (mid named count n B)) (·.1) + odds (lazyTwo (mid named count n B)) (·.2.bad) := by
  rw [odds, odds, odds, ← mean_add]
  refine mean_mono _ fun y hy => ?_
  rw [lazyTwo, lawOf, Env.law_map, PMF.mem_support_map_iff] at hy
  obtain ⟨r, hr, rfl⟩ := hy
  have run := (runs_of_two hr).2 (fun s => (r.2 s).getD s.law.support_nonempty.some) fun s v h => by rw [h]; rfl
  by_cases f : Flagged r.1
  · rcases f with w | b | t
    · rw [ind_pos w]; exact (ind_le_one _).trans le_self_add
    · rw [ind_pos b]; exact (ind_le_one _).trans le_add_self
    · rw [ind_pos (once c named count n B _ _ run t)]; exact (ind_le_one _).trans le_add_self
  · rw [ind_neg f]; exact bot_le

theorem lifts_of (keys : KeysApart) (relabel : Relabels) (once : OnlyOnce) (model : MidModel) (rare : Rare) : Lifts := by
  intro _ c named B count n Q Qc Qb Rk E a h
  refine ⟨?_, bounded_lift named h⟩
  have all := (keys c named count n B Q Qc Qb Rk E a h).trans (add_le_add_left ((relabel c named count n B).trans
    ((two_split once named count n B).trans (add_le_add (model c named count n B) (rare c named count n B Q Qc Qb Rk E a h)))) _)
  have hq : (q : ℝ≥0∞) ^ 11 ≠ 0 := by simp [q]
  have pr : odds (Engine.game H GyreHelped.expand slots count n (toModel named B)) id =
      ENNReal.ofReal (W.Pr (Engine.game H GyreHelped.expand slots count n (toModel named B))) := by
    exact (mean_ind_true _).trans (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm
  rw [pr] at all
  have pos : 0 ≤ W.Pr (Engine.game H GyreHelped.expand slots count n (toModel named B)) := ENNReal.toReal_nonneg
  have cost : (a : ℝ≥0∞) * (2 ^ 256)⁻¹ + (Q + 3 * a : ℕ) * (2 ^ 11 * (Q + a) : ℕ) * (2 ^ 512)⁻¹ + Q * ((q : ℝ≥0∞) ^ 11)⁻¹ +
      Q * c.runs * (2 ^ 256)⁻¹ = ENNReal.ofReal (liftCost c.runs Q a) := by
    rw [← ENNReal.ofReal_toReal (a := _ + _ + _ + _) (by finiteness)]
    congr 1
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [liftCost, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
    push_cast
    ring
  have lc : 0 ≤ liftCost c.runs Q a := by unfold liftCost; positivity
  rw [add_assoc, cost, ← ENNReal.ofReal_add pos lc, ENNReal.ofReal_le_ofReal_iff (add_nonneg pos lc)] at all
  exact all

theorem unforgeable_of (h : Lifts) : Unforgeable := by
  intro w c named B count n Q Qc Qb Rk E a L hB hL
  obtain ⟨h1, h2⟩ := h w c named B count n Q Qc Qb Rk E a hB
  have := cellsUnforgeable65' c.p lock slots H GyreHelped.expand (toModel named B) count n _ _ _ _ L c.ok le_rfl h2 hL
  have e : ((@Fintype.card lock.F lock.fin : ℕ) : ℝ) = (q : ℝ) ^ 11 := (congrArg Nat.cast card_F11).trans (Nat.cast_pow _ _)
  rw [e] at this
  exact h1.trans (add_le_add_left this _)
end Refine.GyreHelpedBatch.Play.Hashed

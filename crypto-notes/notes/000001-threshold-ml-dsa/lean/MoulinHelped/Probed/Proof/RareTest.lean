import MoulinHelped.Probed.Proof.Plan
import MoulinHelped.Probed.Proof.RareStep
/-! # A test of a verdict is one guess -/
open Common.Hop MoulinMajority MoulinHelped.Brief.Hid MoulinHelped.MacField
noncomputable section
namespace MoulinHelped.Brief.Hid
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common.Hop (val_ret val_draw val_ask)
open scoped ENNReal
variable {G : Setup} {α : Type} {l : Trail G} {c : Call G} {t : St G}

/-- The answer to a test does not read the hidden values, or the test passes at one value of them alone. -/
theorem test_cases (I : Inv l t) (o : Ok l (.inr c)) : (∀ δ, c.holds ((t.lift δ).last c) ↔ c.holds (t.b.last c)) ∨
    ∃ no τ v, ∀ δ : Noise G, c.holds ((t.lift δ).last c) → δ no τ = v := by
  by_cases k : stage c.step = 3
  swap
  · have low : stage c.step < 3 := by have := o.1.stage.1; omega
    exact .inl fun _ => iff_of_true (holds_low o low _) (holds_low o low _)
  by_cases L : Lead c.dg c.seat
  swap
  · exact .inl fun δ => by rw [St.lift, shift_last (.inl L)]
  obtain ⟨x, hx, Fx⟩ := o.2.2.2 (by omega)
  have kx : stage x.step = 2 := by have := Fx.2.2.2.1; omega
  obtain ⟨y, e⟩ := I.all x hx kx (by rw [Fx.1, Fx.2.2.1]; exact L)
  obtain ⟨h1, h2, h3, -, -, h6, -⟩ := I.act _ y e
  have sm := I.good.same h1 hx h2
  have lv : y.1.live = c.live := (true_same (b := t.b) (τ := 0) ⟨h2, sm.2⟩).2.1.trans (Fx.2.2.2.2.1 (by omega))
  rw [Fx.2.2.1] at e
  by_cases hid : ∃ τ ∈ c.live, y.2.1 τ
  · obtain ⟨τ, hτ, hA⟩ := hid
    have g : Good ((.inr c, false) :: l) := ⟨o, I.good⟩
    exact .inr ⟨_, _, pinned I o k L e lv (sm.1.trans Fx.2.1) hτ hA (g.lt List.mem_cons_self) (o.1.ts.2 τ (live_ts hτ))⟩
  refine .inl fun δ => ?_
  rw [St.lift, shift_last (.inr ?_)]
  rw [St.sh, e]
  funext n
  exact Prod.ext rfl (vec_off fun h => hid ⟨_, lv ▸ tryAt_mem h.1, h.2⟩)
theorem test_step (I : Inv l t) (o : Ok l (.inr c)) {F : Option Vals → Box G × Bool → ℝ≥0∞} {e : ℝ≥0∞} (one : ∀ r s, F r s ≤ 1)
    (H : ∀ r, avg t.K (F r) ≤ e) : avg t.K (fun s => F (if c.holds (s.1.last c) then some 0 else none) s) ≤
      e + (Fintype.card MacField.Kq : ℝ≥0∞)⁻¹ := by
  rw [avg_K]
  rcases test_cases I o with h | ⟨no, τ, v, h⟩
  · have := H (if c.holds (t.b.last c) then some 0 else none)
    rw [avg_K] at this
    exact (Up.mean_congr _ fun δ _ => by rw [if_congr (h δ) rfl rfl]).trans_le (this.trans le_self_add)
  have := H none
  rw [avg_K] at this
  refine le_trans (Up.mean_mono _ fun δ _ => ?_) ((Up.mean_add ..).trans_le (add_le_add this (guess no τ v).le))
  by_cases p : c.holds ((t.lift δ).last c)
  · rw [if_pos (h δ p)]; exact (one ..).trans le_add_self
  · rw [if_neg p]; exact le_self_add
/-- The chance of a lie that passes, under a host that answers tests from the last padded message. -/
theorem tested_le {h : (x : Ask G ⊕ Call G) → Box G × Bool → PMF (Option Vals × Box G × Bool)} (h₁ : ∀ x z, h (.inl x) z = flagged x z)
    (h₂ : ∀ c z, h (.inr c) z = pure (if c.holds (z.1.last c) then some 0 else none, z)) (A : CallerP G α) :
    ∀ (m : ℕ) l (t : St G), RuledP Ok A l → Inv l t → Law.Calls Sum.isRight A m →
      avg t.K (Hop.val h (fun _ z => if z.2 then 1 else 0) A) ≤ t.Φ + m * (Fintype.card MacField.Kq : ℝ≥0∞)⁻¹ := by
  have one (A : CallerP G α) (s) : Hop.val h (fun _ z => if z.2 then 1 else 0) A s ≤ 1 :=
    val_le_falls (fun _ => 1) (fun _ _ => by split_ifs; exacts [le_rfl, zero_le]) (fun _ _ => (Up.mean_const _ _).le) A s
  induction A with
  | ret a =>
    intro m l t _ _ _; simp only [funext (val_ret h _ a)]; rw [avg_K]
    exact (Up.mean_le _ fun _ _ => (if_neg Bool.false_ne_true).le).trans zero_le
  | draw q k ih =>
    intro m l t R I C; simp only [funext (val_draw h _ q k)]
    rw [Up.mean_comm]; exact Up.mean_le _ fun b hb => ih b m l t (R b hb) I (C b hb)
  | ask x k ih =>
    intro m l t R I C; simp only [funext (val_ask h _ x k)]
    rcases x with x | c
    · simp only [h₁]
      exact stepC (F := fun r => Hop.val h _ (k r.1) r.2) I R.1 (fun _ => one ..) fun r t' f I' =>
        ih r m _ t' (R.2 r f) I' (by simpa using C.2 r)
    · obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := C.1; simp at this; omega⟩
      simp only [h₂, Up.mean_pure']
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact test_step (F := fun r => Hop.val h _ (k r)) I R.1 (fun _ _ => one ..) fun r => ih r m l t (R.2 r) I (by simpa using C.2 r)
theorem tested_start {h : (x : Ask G ⊕ Call G) → Box G × Bool → PMF (Option Vals × Box G × Bool)} (h₁ : ∀ x z, h (.inl x) z = flagged x z)
    (h₂ : ∀ c z, h (.inr c) z = pure (if c.holds (z.1.last c) then some 0 else none, z)) (A : CallerP G α) (M : ℕ) (R : RuledP Ok A [])
    (C : Law.Calls Sum.isRight A M) : Hop.val h (fun _ z => if z.2 then 1 else 0) A ({}, false) ≤
      (G.maxRuns * 32 : ℕ) * (Fintype.card MacField.Kq : ℝ≥0∞)⁻¹ + M * (Fintype.card MacField.Kq : ℝ≥0∞)⁻¹ := by
  let t : St G := ⟨{}, fun _ => none, ∅⟩
  have I : Inv [] t := ⟨trivial, fun j d => ⟨nofun, fun ⟨_, h, _⟩ => nomatch h⟩, nofun, nofun, nofun, nofun⟩
  have := tested_le h₁ h₂ A M [] t R I C
  rw [avg_K] at this
  have e (δ : Noise G) : t.lift δ = {} := shift_zero
  simp only [e, Moulin.Proof.Up.mean_const] at this
  exact this
end MoulinHelped.Brief.Hid

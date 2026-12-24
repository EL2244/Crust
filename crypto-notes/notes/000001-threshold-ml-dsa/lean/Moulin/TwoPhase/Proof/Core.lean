import Common.Tools.Law
import Common.Hops.Statement.Layers
/-! # A challenge that is asked for, against a challenge that is given at the start

Under one key, the two games answer alike until the caller decapsulates the challenge before it has asked for it. -/
noncomputable section
namespace Moulin.TwoPhase
open Classical Common Common.Hop
open scoped ENNReal
variable {D CT K C : Type} [DecidableEq CT] {R : Option CT → Type} (tell : CT × K → R none) (give : (ct : CT) → Option K → R (some ct)) (dec : D → CT → K)

/-- The game in two phases, on the secret key, the challenge and the mark that it was asked for. -/
def late : (x : Option CT) → D × (CT × K) × Bool → PMF (R x × D × (CT × K) × Bool)
  | none, s => .pure (tell s.2.1, s.1, s.2.1, true)
  | some ct, s => .pure (give ct (if s.2.2 ∧ ct = s.2.1.1 then none else some (dec s.1 ct)), s)
/-- The solver over the usual game, on the challenge, the same mark and the mark of an early hit. -/
def early (sk : D) : (x : Option CT) → (CT × K) × Bool × Bool → PMF (R x × (CT × K) × Bool × Bool)
  | none, s => .pure (tell s.1, s.1, true, s.2.2)
  | some ct, s => .pure (give ct (if ct = s.1.1 then none else some (dec sk ct)), s.1, s.2.1, s.2.2 || decide (¬ s.2.1 ∧ ct = s.1.1))
/-- The chance that the caller decapsulates c before it asks for the challenge. -/
def hit (sk : D) (c : CT) : Prog (Option CT) R Bool → ℝ≥0∞
  | .ret _ => 0
  | .draw p k => mean p fun b => hit sk c (k b)
  | .ask none _ => 0
  | .ask (some ct) k => if ct = c then 1 else hit sk c (k (give ct (some (dec sk ct))))
abbrev won (b : Bool) (s : (CT × K) × Bool × Bool) : ℝ≥0∞ := ind (b = true ∧ ¬ s.2.2 = true)
variable (sk : D) (y : CT × K)
theorem val_ask' {Q σ α : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {f : α → σ → ℝ≥0∞} {x k s r} (e : h x s = .pure r) :
    val h f (.ask x k) s = val h f (k r.1) r.2 := by
  simp only [val, lawWith, e, PMF.pure_bind]
theorem val_ret' {Q σ α : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {f : α → σ → ℝ≥0∞} {a s} : val h f (.ret a) s = f a s :=
  mean_pure ..
theorem val_draw' {Q σ α β : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {f : α → σ → ℝ≥0∞} {p : PMF β} {k s} :
    val h f (.draw p k) s = mean p fun b => val h f (k b) s := mean_bind ..
theorem val_le_one' {Q σ α : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {f : α → σ → ℝ≥0∞} (u : ∀ a s, f a s ≤ 1) (p s) :
    val h f p s ≤ 1 := mean_le_one _ fun _ => u _ _
theorem indB_le (b : Bool) : indB b ≤ 1 := by cases b <;> simp [indB]
theorem lost (p : Prog (Option CT) R Bool) (a : Bool) : val (early tell give dec sk) won p (y, a, true) = 0 := by
  induction p generalizing a with
  | ret b => exact (mean_pure ..).trans (ind_neg fun e => e.2 rfl)
  | draw q k ih => simp only [val_draw', ih, mean_const]
  | ask x k ih => rcases x with _ | ct <;> exact (val_ask' rfl).trans (ih ..)
theorem ends (b : Bool) (a) : indB b = won b (y, a, false) := by cases b <;> simp [indB, won]
theorem asked (p : Prog (Option CT) R Bool) :
    val (late tell give dec) (fun b _ => indB b) p (sk, y, true) = val (early tell give dec sk) won p (y, true, false) := by
  induction p with
  | ret b => rw [val_ret', val_ret']; exact ends y b true
  | draw q k ih => simp only [val_draw', ih]
  | ask x k ih =>
    rcases x with _ | ct
    · rw [val_ask' rfl, val_ask' rfl]; exact ih _
    · rw [val_ask' rfl, val_ask' rfl]; simpa using ih _
theorem between (p : Prog (Option CT) R Bool) :
    val (early tell give dec sk) won p (y, false, false) ≤ val (late tell give dec) (fun b _ => indB b) p (sk, y, false) ∧
    val (late tell give dec) (fun b _ => indB b) p (sk, y, false) ≤ val (early tell give dec sk) won p (y, false, false) + hit give dec sk y.1 p := by
  induction p with
  | ret b => rw [val_ret', val_ret', ends y b false]; exact ⟨le_rfl, le_self_add⟩
  | draw q k ih =>
    simp only [val_draw', hit, ← mean_add]
    exact ⟨mean_mono _ fun b _ => (ih b).1, mean_mono _ fun b _ => (ih b).2⟩
  | ask x k ih =>
    rcases x with _ | ct
    · rw [val_ask' rfl, val_ask' rfl, asked]; exact ⟨le_rfl, le_self_add⟩
    rw [val_ask' rfl, val_ask' rfl, hit]
    by_cases e : ct = y.1
    · simp only [e, Bool.false_eq_true, not_false_eq_true, and_self, decide_true, Bool.or_true, lost, if_true, zero_add]
      exact ⟨zero_le, val_le_one' (fun _ _ => indB_le _) _ _⟩
    · simpa [e] using ih _
theorem hit_le (μ : PMF C) (f : C → CT) {g : ℝ≥0∞} (hg : ∀ ct, mean μ (fun c => ind (f c = ct)) ≤ g) (p : Prog (Option CT) R Bool) (e : ℕ)
    (hp : Law.Calls Option.isSome p e) : mean μ (fun c => hit give dec sk (f c) p) ≤ e * g := by
  induction p generalizing e with
  | ret b => simp [hit]
  | draw q k ih => simp only [hit]; rw [mean_comm]; exact mean_le _ fun b hb => ih b e (hp b hb)
  | ask x k ih =>
    rcases x with _ | ct
    · simp [hit]
    obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by have := hp.1; simp at this; omega⟩
    refine (mean_mono _ (g' := fun c => ind (f c = ct) + hit give dec sk (f c) (k (give ct (some (dec sk ct))))) fun c _ => ?_).trans ?_
    · rw [hit]; split_ifs with u
      · rw [ind_pos u.symm]; exact le_self_add
      · exact le_add_self
    rw [mean_add, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact add_le_add (ih _ n (hp.2 _)) (hg ct)
theorem hit_le_one (c : CT) (p : Prog (Option CT) R Bool) : hit give dec sk c p ≤ 1 := by
  induction p with
  | ret b => exact zero_le
  | draw q k ih => exact mean_le_one _ ih
  | ask x k ih =>
    rcases x with _ | ct
    · exact zero_le
    · rw [hit]; split_ifs; exacts [le_rfl, ih _]
/-- Two gaps whose ends lie within one distance, on the same side. -/
theorem gap_le {a b a' b' H : ℝ≥0∞} {c : ℝ} (fa : a ≠ ⊤) (fb : b ≠ ⊤) (fH : H ≠ ⊤) (u : a' ≤ a ∧ a ≤ a' + H) (v : b' ≤ b ∧ b ≤ b' + H)
    (hc : H.toReal ≤ c) : |a.toReal - b.toReal| ≤ |a'.toReal - b'.toReal| + c := by
  have a1 := ENNReal.toReal_mono fa u.1; have b1 := ENNReal.toReal_mono fb v.1
  have a2 := toReal_le_add (ne_top_of_le_ne_top fa u.1) fH u.2; have b2 := toReal_le_add (ne_top_of_le_ne_top fb v.1) fH v.2
  have := le_abs_self (a'.toReal - b'.toReal); have := neg_abs_le (a'.toReal - b'.toReal)
  exact abs_le.2 ⟨by linarith, by linarith⟩
end Moulin.TwoPhase

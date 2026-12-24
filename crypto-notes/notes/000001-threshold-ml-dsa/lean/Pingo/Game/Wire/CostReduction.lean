import Pingo.Game.Wire.CostWire
import Pingo.Game.Wire.CostLedger

/-! # Pingo: the calls of the reduction

The simulator calls the hash when it closes a block, and the game on attempts for tosses, openings, scores and releases. A pool pays
for the openings of its blocks, and a view for its release. -/
noncomputable section
namespace Pingo.Game.Cost
open Classical Finset Function
open Common Common.Threshold Ledger
open scoped ENNReal
variable {Γ : Family} {α : Type} {C : Finset (Party Γ)} {h : Handed Γ} {some' : 0 < Γ.row.active} (f a : ℕ)

/-- The weight `f` for a call of the hash, and `a` for a call of the game. -/
def sides {X Y : Type} : X ⊕ Y → ℕ := Sum.elim (fun _ => f) fun _ => a
def unset {ι β : Type} [Fintype ι] (P : ι → Prop) (k : ι → Option β) : ℕ := ∑ x, if P x ∧ k x = none then 1 else 0
theorem unset_update {ι β : Type} [Fintype ι] [DecidableEq ι] {P : ι → Prop} (k : ι → Option β) (y : ι) (u : β) (e : P y) :
    unset P (update k y (some u)) + (k y).elim 1 (fun _ => 0) ≤ unset P k := by
  unfold unset
  rw [← sum_erase_add univ _ (mem_univ y), ← sum_erase_add univ (fun x => if P x ∧ k x = none then 1 else 0) (mem_univ y),
    if_neg (by simp), add_zero]
  exact add_le_add (sum_le_sum fun x hx => by rw [update_of_ne (ne_of_mem_erase hx)]) (by cases k y <;> simp [e])
theorem unset_add {ι β : Type} [Fintype ι] {P P' : ι → Prop} (k : ι → Option β) (y : ι) (e : ∀ x ≠ y, P' x → P x) :
    unset P' k ≤ 1 + unset P k := by
  rw [unset, unset, ← sum_ite_eq_of_mem univ y (fun _ => 1) (mem_univ _), ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have := e x
  split_ifs <;> simp_all [eq_comm]
/-- The views that were not released. -/
def unlocked (l : Ledger Γ) (k : Dig → Option (Place Γ → Vec 5 Fq)) : ℕ := unset (l.scene · ≠ none) k
def fees : Fees := ⟨f, 0, 17 * (130 * f + 2 * a), 0, 2 * a, 2 * a, 0, 0, 2 * a⟩
/-- The fees apart from that of a pool. -/
def plain : Inner Γ → ℕ | .toss .. | .score .. | .view .. => 2 * a | _ => 0
theorem steered_calls (ρ : JointTest.Rules) (k : KeyOnly.Public) (m : Bytes) (x : Pad 10) :
    (do steer ρ k (← digest call k.pk m) x : P _).Calls (fun _ => true) 130 :=
  .bind (a := 2 * 1) (.digest (fun _ => .call_one _) _ _) fun _ => steer_calls ..
theorem c_attempt (s : Sim Γ) (L pid b k) (x : (test Γ C h some').Act) : Costs (sides f a) (onAttempt s L pid b k x) (2 * a) := by
  unfold onAttempt
  exact .dite (fun _ => .mono (.bind (a := a) (.call _ le_rfl) (b := a) fun _ =>
    .call (R := Two _ (test Γ C h some').Reply) (.inr (.inr (_, x))) le_rfl) (by omega)) fun _ => .zero
theorem c_fake (o : h.Open) (key) (l : Ledger Γ) (x : Inner Γ) (s : Sim Γ) :
    Ends (sides f a) (fun r => 2 * a * unlocked (⟨x, r.1⟩ :: l) r.2.lock) (fake (C := C) (some' := some') o key l x s)
      (opens l x * (130 * f + 2 * a) + plain a x + 2 * a * unlocked l s.lock) := by
  cases x <;> unfold fake <;> dsimp only [opens, plain]
  case view vw y =>
    refine .pure (le_trans (Nat.mul_le_mul_left _ (?_ : _ ≤ 1 + unlocked l s.lock)) (by ring_nf; omega))
    exact unset_add _ vw fun x e t => by rwa [scene_hit, if_neg e.symm] at t
  case coins => exact .map (.top (.elim (.cmap (.sample _)) fun _ => .zero) fun _ => le_rfl)
  case kappa => exact .map (.top (.elim .zero fun _ => .mono (.every (a := 0) le_rfl fun _ => .sample _) (by simp)) fun _ => le_rfl)
  case toss => exact .map (.top (.elim .zero fun _ => .mono (.cmap (c_attempt ..)) (by omega)) fun _ => le_rfl)
  case opens ct j last =>
    rcases l.place ct with _ | ⟨pid, b, L⟩
    · exact .pure (Nat.le_add_left ..)
    refine .bind (.below fun k => .elim .zero fun _ => .mono (.bind (a := 2 * a) (.elim (c_attempt f a _ _ _ _ _ (.draw ..))
      fun _ => c_attempt f a _ _ _ _ _ (.last ..)) fun _ =>
      .bind (a := 130 * f) (.elim .zero fun _ => Ends.via (w := fun _ => f) (fun _ => .call _ le_rfl)
        (.all (steered_calls ..) fun _ => le_rfl)) (b := 0) fun _ => .zero) (by omega)) fun _ => .pure ?_
    split <;> exact le_rfl
  case score =>
    exact .map (.top (.elim .zero fun _ => .mono (.bind (c_attempt ..) (b := 0) fun _ => .elim (.sample _) fun _ => .zero) (by omega))
      fun _ => le_rfl)
  case prove =>
    exact .map (.top (.elim .zero fun _ => .mono (.bind (a := 0) (.sample _) fun _ => .bind (.every (a := 0) le_rfl fun _ => .sample _) fun _ =>
      .bind (.every (a := 0) le_rfl fun _ => .cmap (.sample _)) (b := 0) fun _ => .zero) (by simp)) fun _ => le_rfl)
  case coin => exact .map (.top (.ite (fun _ => .cmap (.sample _)) fun _ => .cmap (.sample _)) fun _ => le_rfl)
  case part vw j p =>
    rcases e : l.scene vw with _ | y
    · exact .pure (Nat.le_add_left ..)
    rw [Option.bind_some]
    rcases l.place y.ct with _ | ⟨pid, b, L⟩
    · exact .pure (Nat.le_add_left ..)
    rw [Option.map_some, Option.elim_some]
    have k (u) : 2 * a * (unlocked l (update s.lock vw (some u)) + (s.lock vw).elim 1 fun _ => 0) ≤ 2 * a * unlocked l s.lock :=
      Nat.mul_le_mul_left (2 * a) (unset_update (P := (l.scene · ≠ none)) s.lock vw u (e ▸ Option.some_ne_none _))
    refine .ite (fun _ => ?_) fun _ => .map (.top (.sample _) fun _ => le_rfl)
    dsimp only
    refine .ite (fun _ => .seq (a := 0) .zero (Nat.zero_le _) fun _ => ?_) fun _ => .seq (a := 0) (.sample _) (Nat.zero_le _) fun _ => ?_ <;>
    · rcases e' : s.lock vw with _ | u
      · simp only [e', Option.elim_none, mul_add, mul_one] at k
        unfold release
        refine .seq (a := 2 * a + (0 + 0)) (.bind (c_attempt ..) fun _ => .bind (.sample _) fun _ => .zero)
          (by have := k 0; omega) fun u => .pure ?_
        have := k u
        show 2 * a * unlocked l (update s.lock vw (some u)) ≤ _
        omega
      · refine .seq (a := 0) .zero (Nat.zero_le _) fun u => .pure ?_
        have := k u
        show 2 * a * unlocked l (update s.lock vw (some u)) ≤ _
        rw [mul_add] at this; omega
  all_goals first | exact .pure (Nat.le_add_left ..) | exact .map (.top (.sample _) fun _ => le_rfl)
theorem simulated_costs (s : Small Γ) {D : h.Open → KeyOnly.Public → Outer Γ α} {n : ℕ} (hD : ∀ o key, Costs (fees f a).of (D o key) n) (o) :
    Costs (sides f a) (simulated C h some' D o) (a + n) := by
  unfold simulated
  refine .bind (.call _ le_rfl) fun key => .seq (a := 0) (.sample _) (Nat.zero_le _) fun T => .seq (a := 0) (.sample _) (Nat.zero_le _)
    fun H => .cmap (.intro ?_)
  let Φ (z : Ledger Γ × Prop × Sim Γ) : ℝ≥0∞ := (130 * f + 2 * a : ℕ) * owed z.1 + (2 * a * unlocked z.1 z.2.2.lock : ℕ)
  refine le_trans (worst_mono _ fun _ => by simp) ((worst_serve (w := (fees f a).of) (Φ := Φ) ?_ _ (fun _ => (0 : ℕ)) _).trans
    (add_le_add (hD o key).out (le_of_eq (b := 0) ?_) |>.trans (by simp)))
  · rintro (y | x) ⟨l, foul, z⟩ <;> unfold guarded
    · rw [worst_map]
      exact (worst_le (c := Φ (l, foul, z)) (ψ := fun _ => (0 : ℕ)) _ fun _ => le_self_add).trans
        ((add_le_add le_rfl (Ends.call (c := f) _ le_rfl).out).trans (add_comm ..).le)
    dsimp only
    split
    swap; · exact le_add_self
    rename_i t
    rw [worst_map]
    have k : (fees f a).of (.inr x) = 17 * pooled x * (130 * f + 2 * a) + plain a x := by
      cases x <;> simp only [fees, Fees.of, pooled, plain] <;> ring
    obtain ⟨c, c1, c2⟩ := owed_split s t
    refine (worst_le (c := (130 * f + 2 * a : ℕ) * c) _ fun r => add_le_add (mul_le_mul_right (c1 _) _) le_rfl).trans
      ((add_le_add le_rfl (c_fake f a o key l x z).out).trans ?_)
    have := add_le_add (mul_le_mul_right c2 ((130 * f + 2 * a : ℕ) : ℝ≥0∞)) (le_refl ((plain a x + 2 * a * unlocked l z.lock : ℕ) : ℝ≥0∞))
    simp only [k, Φ]
    exact (le_of_eq (by push_cast; ring)).trans (this.trans (le_of_eq (by push_cast; ring)))
  · simp only [Φ, owed_nil, unlocked, unset, scene_nil, ne_eq, not_true, false_and, if_false, sum_const_zero, mul_zero, Nat.cast_zero, add_zero]

theorem _root_.Pingo.Game.reductionCalls_on (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
    (A : Adversary (scheme Γ) (Forgery (types Γ))) (N : Budget) (hr : Lasting.OnLine Γ.row) (hA : N.Holds A) :
    (reduction C h some A).Calls N.calls N.acts := fun o => by
  have k (f a : ℕ) {w : Bytes ⊕ (test Γ C h some).Call → Bool} {n : ℕ} (e : ∀ x, (w x).toNat ≤ 1 * sides f a x)
      (l : a + (((fees f a).price Γ.row.active).total N + (fees f a).pool * N.a) ≤ n) : Law.Calls w (reduction C h some A o) n :=
    (calls_iff ..).2 ((costs_iff ..).1 (.mono (.scale (simulated_costs f a (small hr)
      (fun o key => .cmap (wire_weighs _ (small hr) C h hA o key)) o) e) (by omega)))
  refine ⟨k 1 0 ?_ ?_, k 0 1 ?_ ?_⟩
  any_goals (rintro (y | y) <;> simp [sides])
  all_goals simp only [Price.total, Fees.price, Fees.o, fees, Budget.calls, Budget.acts]; omega
theorem _root_.Pingo.Game.reductionCalls : ReductionCalls := fun Γ C h some A N hr => reductionCalls_on Γ C h some A N hr
end Pingo.Game.Cost

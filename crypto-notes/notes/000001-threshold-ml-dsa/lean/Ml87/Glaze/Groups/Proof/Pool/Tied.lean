import Ml87.Glaze.Groups.Proof.Pool.Flags
import Ml87.Glaze.Centred.Game.Statement.Relation
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.Tied` for keys on small groups.
/-! # A false tie seldom passes -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Glaze.Game.Hybrid (Paid Ends odds)
open Finset hiding image
open scoped ENNReal
open Glaze.Game.Hybrid (odds_le mem_under)
variable {Γ : Setting} {α : Type} {s : TossSt Γ}

/-- The blocks of a member that can hold a false tie. -/
def TossSt.risk (s : TossSt Γ) (id : Sid) (l : Party Γ.ρ) : ℕ := if s.off id l = fun _ => none then 0 else (s.order id).blocks
/-- These blocks, for the members whose matrix was read. -/
def TossSt.spent (s : TossSt Γ) : ℕ := ∑ y : Sid × Party Γ.ρ, if ∃ t ∈ s.tags y.1, s.table (.tie t y.2) ≠ none then s.risk y.1 y.2 else 0
theorem spent_read {z : Ora₂ Γ} {v t} {id : Sid} {l} (h : ∃ t ∈ s.tags id, s.table (.tie t l) ≠ none) :
    ∃ u ∈ s.tags id, TossSt.table { s with table := update s.table z (some v), tied := t } (.tie u l) ≠ none := by
  obtain ⟨u, a, b⟩ := h
  refine ⟨u, a, ?_⟩
  by_cases c : Ora₂.tie u l = z
  · subst c; simp
  · simpa only [update_of_ne c] using b
theorem spent_mono {x : TossOp Γ} {r} (hr : r ∈ (tossHost true x s).support) : s.spent ≤ r.2.spent := by
  obtain ⟨z, v, -, -, e⟩ | ⟨seed, id, n, w, -, o, e⟩ | ⟨id, tr, B, L, sd, off, y, rfl, o, e⟩ | e := toss_cases hr <;> rw [e]
  · refine sum_le_sum fun id _ => ?_
    split
    · exact le_of_eq (if_pos (spent_read ‹_›)).symm
    · exact Nat.zero_le _
  · rfl
  · refine sum_le_sum fun id' _ => ?_
    by_cases c : id'.1 = id
    · simp [c, o]
    · simp [TossSt.fixed, TossSt.risk, c]
theorem spent_tie (h : s.Tidy) {seed id l} (new : s.table (.tie seed l) = none) (o : s.tossed seed = some id) (v t) :
    s.spent + s.risk id l ≤ TossSt.spent { s with table := update s.table (.tie seed l) (some v), tied := t } := by
  rw [TossSt.spent, ← (sum_ite_eq' univ (id, l) fun y => s.risk y.1 y.2).trans (if_pos (mem_univ _)), ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  by_cases c : y = (id, l)
  · subst c; simp [h.1 _ _ o, new, TossSt.risk]
  · rw [if_neg c, add_zero]; split
    · exact le_of_eq (if_pos (spent_read ‹_›)).symm
    · exact Nat.zero_le _
theorem mean_one {F : Type} [Field F] [Fintype F] {n : ℕ} {v : Fin n → F} (ne : v ≠ 0) (c : Fin 4 → F) :
    mean (Common.unif (Fin 4 → Fin n → F)) (fun Υ => ind (c + Matrix.of Υ *ᵥ v = 0)) = 1 / Fintype.card F ^ 4 := by
  obtain ⟨j, hj⟩ := ne_iff.1 ne
  have e (x : Fin 4 → F) : mean (Common.unif (Fin 4 → Fin n → F)) (fun Υ => ind (c + Matrix.of Υ *ᵥ v = 0)) =
      mean (Common.unif (Fin 4 → Fin n → F)) fun Υ => ind (x = -(c + Matrix.of Υ *ᵥ v)) := by
    rw [← mean_unif_equiv (Equiv.addRight fun i t => if t = j then x i / v j else 0)]
    refine mean_congr _ fun Υ _ => ind_congr ?_
    have : Matrix.of (Υ + fun i t => if t = j then x i / v j else 0) *ᵥ v = Matrix.of Υ *ᵥ v + x := by
      funext i; simp [mulVec, dotProduct, add_mul, sum_add_distrib, div_mul_cancel₀ _ hj]
    rw [Equiv.coe_addRight, this, ← add_assoc, eq_neg_iff_add_eq_zero, add_comm x]
  rw [← mean_const (Common.unif (Fin 4 → F)) (mean _ _), mean_congr _ fun x _ => e x, mean_comm]
  simp only [mean_ind_eq, unif_apply, mean_const, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, one_div]
theorem mean_fits (id l) : mean (Common.unif (Fin 4 → Fin 128 → Score)) (fun Υ => ind (s.Fits id l Υ)) ≤ s.risk id l * (1 / prime ^ 4) := by
  unfold TossSt.risk; split
  · exact (mean_le _ fun _ _ => (ind_neg fun ⟨b, _, d, hd, _⟩ => by simp_all).le).trans zero_le
  · refine (mean_ind_mono _ (E' := fun Υ => ∃ b ∈ range (s.order id).blocks, ∃ d ∈ s.off id l b, d.1 ≠ 0 ∧ d.2 + Matrix.of Υ *ᵥ d.1 = 0)
      fun Υ _ ⟨b, lt, h⟩ => ⟨b, mem_range.2 lt, h⟩).trans ((mean_ind_exists_le ..).trans ?_)
    refine (sum_le_card_nsmul _ _ (1 / (prime : ℝ≥0∞) ^ 4) fun b _ => ?_).trans (by simp)
    rcases s.off id l b with _ | d
    · simp
    · by_cases z : d.1 = 0
      · simp [z]
      · have := mean_one z d.2
        rw [ZMod.card] at this
        simpa [z] using this.le
theorem tied_le (M : ℕ) (P : Prog (TossOp Γ) TossOp.Ans α) :
    mean (lawWith (tossHost true) P {}) (fun r => ind (r.2.tied ∧ r.2.spent ≤ M)) ≤ M * (1 / prime ^ 4) := by
  have fits := @mean_fits Γ
  generalize (1 / prime ^ 4 : ℝ≥0∞) = γ at fits ⊢
  refine (Paid.potential (Inv := fun _ s => s.Tidy) (Ψ := fun _ s => if s.spent ≤ M then ind s.tied + (M - s.spent : ℕ) * γ else 0)
    (fun _ _ _ _ i _ hr => i.step hr) (fun x s _ _ i => ?_) (fun a _ s _ => ?_) (Paid.zero P) ⟨fun _ _ e => (by cases e), fun _ _ _ => rfl⟩).trans ?_
  · by_cases f : ∃ seed l id, x = .ask (.tie seed l) ∧ s.table (.tie seed l) = none ∧ s.tossed seed = some id
    · obtain ⟨seed, l, id, rfl, new, o⟩ := f
      rw [toss_plain (z := .tie seed l) fun n => n, ro_none _ new, mean_map, mean_map]
      by_cases le : s.spent + s.risk id l ≤ M
      · refine (mean_mono (g' := fun v => ind s.tied + ind (s.Fits id l v) + (M - (s.spent + s.risk id l) : ℕ) * γ) _ fun v _ => ?_).trans ?_
        · have := spent_tie i new o v (s.tie (.tie seed l) v)
          dsimp only; split
          · gcongr
            exact (ind_mono fun h => h.imp_right fun ⟨_, _, a, b⟩ => by cases o.symm.trans a; exact b).trans (ind_or_le ..)
          · exact zero_le
        · rw [mean_add_const, mean_add, mean_const, if_pos (le_self_add.trans le), add_assoc]
          gcongr
          refine (add_le_add_left (fits id l) _).trans (le_of_eq ?_)
          rw [← add_mul, ← Nat.cast_add, Nat.sub_add_eq, Nat.add_sub_cancel' (Nat.le_sub_of_add_le' le)]
      · exact mean_le _ fun v _ => (if_neg fun c => le ((spent_tie i new o v _).trans c)).le.trans zero_le
    · refine mean_le _ fun r hr => ?_
      have mono := spent_mono hr
      have same : r.2.tied → s.tied := by
        obtain ⟨z, v, rfl, -, e⟩ | ⟨seed, id, n, w, -, o, e⟩ | ⟨id, tr, B, L, sd, off, y, rfl, o, e⟩ | e := toss_cases hr <;> rw [e]
        · cases z with
          | tie seed l => exact fun h => h.resolve_right fun ⟨a, id, b, _⟩ => f ⟨_, _, id, rfl, a, b⟩
          | _ => exact id
        all_goals exact fun h => h
      split
      · rw [if_pos (mono.trans ‹_›)]; gcongr; exact ind_mono same
      · exact zero_le
  · dsimp only; split
    · exact (ind_mono (·.1)).trans le_self_add
    · exact (ind_neg fun h => ‹¬ _› h.2).le
  · simp [TossSt.spent]
/-- Each toss names gaps of cheaters alone, for an order that meets `ok`. -/
def TossSt.Within (s : TossSt Γ) (ok : Sid → Order Γ → Gaps Γ → Prop) : Prop := ∀ id, (s.off id = fun _ _ => none) ∨ ok id (s.order id) (s.off id)
theorem within_kept (C : Finset (Party Γ.ρ)) {ok} {P : Low Γ α} (hP : Paid (feeBelow (fee 0 ok)) P 0) {t : CoinSt Γ × BaseSt Γ} (ht : t.2.2.2.Within ok) :
    ∀ r ∈ (lawWith (lower C true true true) P t).support, r.2.2.2.2.Within ok := by
  refine hP.keeps (Inv := fun t : CoinSt Γ × BaseSt Γ => t.2.2.2.Within ok) (fun y t z i r hr => ?_) ht
  obtain ⟨w, hw, -, e⟩ := mem_under hr
  rw [← e]
  refine (z ▸ paid_coins C true y t.1).keeps (Inv := fun t : BaseSt Γ => t.2.2.Within ok) (fun x b z i r hr => ?_) i w hw
  rcases x with x | x | x | x <;> obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exacts [i, i, i, by
    dsimp only
    obtain ⟨_, v, -, -, e⟩ | ⟨seed, id, n, w, -, o, e⟩ | ⟨id, tr, B, L, sd, off, y, rfl, o, e⟩ | e := toss_cases ha <;> rw [e]
    exacts [i, i, fun id' => by
      by_cases c : id' = id
      · simpa [TossSt.fixed, c] using .inr (by simpa [feeBelow, fee] using z)
      · simpa [TossSt.fixed, c] using i id', i]]
def Up.Allows (C : Finset (Party Γ.ρ)) (u : Up Γ) (id : Sid) (B : Order Γ) (off : Gaps Γ) : Prop := (id, B) ∈ u.joins ∧ ∀ l ∉ C, off l = fun _ => none
theorem spent_le (row : Γ.OnLines) {C : Finset (Party Γ.ρ)} (few : #C < Γ.ρ.T) {Qa} {u : Up Γ} (h : Capped Qa u) (w : s.Within (u.Allows C)) : s.spent ≤ Γ.ρ.T * Qa / 2 := by
  have one (l) : ∑ id, 2 * s.risk id l ≤ if l ∈ C then Qa else 0 := by
    split_ifs with hl
    · refine h.sum_le fun id => (w id).imp (fun z => by simp [TossSt.risk, z]) fun a => ⟨_, a.1, ?_⟩
      refine le_trans (b := 2 * (s.order id).blocks) (by unfold TossSt.risk; split <;> simp) ?_
      rw [mul_comm]; exact Nat.mul_le_mul_left _ (K_pos row _)
    · refine (sum_eq_zero fun id _ => ?_).le
      rcases w id with z | a
      exacts [by simp [TossSt.risk, z], by rw [TossSt.risk, if_pos (a.2 l hl), mul_zero]]
  rw [Nat.le_div_iff_mul_le (by norm_num), mul_comm]
  calc _ ≤ ∑ l, ∑ id, 2 * s.risk id l := by
        rw [sum_comm, ← Fintype.sum_prod_type', TossSt.spent, mul_sum]
        exact sum_le_sum fun y _ => by split <;> simp
    _ ≤ ∑ l, if l ∈ C then Qa else 0 := sum_le_sum fun l _ => one l
    _ ≤ _ := by simpa using Nat.mul_le_mul_right _ few.le
theorem tied : Tied := fun Γ ν C Qa D m row few _ => by
  refine odds_le (Γ.ρ.T * Qa / 2) 1 prime 4 (by norm_num) (le_trans (b := mean (run ν C Qa true true true D)
    fun e => ind (e.2.2.2.tied ∧ e.2.2.2.spent ≤ Γ.ρ.T * Qa / 2)) ?_ ?_) ?_
  · rw [mean_run, mean_run]
    refine mean_mono _ fun K _ => mean_mono _ fun r hr => ind_mono fun h => ⟨h, ?_⟩
    have := lawWith_inv (Inv := fun s : Up Γ × CoinSt Γ × BaseSt Γ => Capped Qa s.1 ∧ s.2.2.2.2.Within (s.1.Allows C)) (fun x s h r hr => by
      obtain ⟨w, hw, e, e'⟩ := mem_under hr
      have mv := h.1.step (e ▸ (ends_upper ν C x).law _ w hw)
      have kept := within_kept C ((paid_upper ν C (ok := s.1.Allows C) row Qa x s.1 fun i id p hp off a => ⟨h.1.2 _ _ _ hp, a⟩).mono (zero_mul _).le) h.2 w hw
      rw [e'] at kept
      exact ⟨mv.1, fun id => (kept id).imp_right fun a => ⟨mv.2 a.1, a.2⟩⟩) D ⟨⟨by simp, by simp⟩, fun _ => .inl rfl⟩ r hr
    exact spent_le row few this.1 this.2
  · rw [mean_above ν C Qa true true true D fun _ t => ind (t.tied ∧ t.spent ≤ Γ.ρ.T * Qa / 2), Nat.cast_one]
    exact mean_le _ fun K _ => tied_le ..
  · rw [Nat.cast_one, mul_one_div, ← div_div]; gcongr
    exact Nat.cast_div_le.trans (by push_cast; rfl)

end Glaze.Game.Joined.Hybrid

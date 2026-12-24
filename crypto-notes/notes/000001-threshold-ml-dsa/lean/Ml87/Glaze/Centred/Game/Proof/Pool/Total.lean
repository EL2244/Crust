import Ml87.Glaze.Centred.Game.Proof.Pool.Flags
import Ml87.Glaze.Centred.Game.Proof.Pool.Field
-- A copy of `Glaze.Centred.Game.Proof.Pool.Total` at the constants of ML-DSA-87.
/-! # A false total seldom passes -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Classical Function
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α : Type} {s : TossSt Γ}

/-- The attempts of the pools whose challenge of links was read. -/
def TossSt.spent (s : TossSt Γ) : ℕ := ∑ id, if ∃ t ∈ s.tags id, s.table (.link t) ≠ none then s.size id else 0
theorem spent_read {z : Ora₂ Γ} {v t} {id : B32} (h : ∃ t ∈ s.tags id, s.table (.link t) ≠ none) :
    ∃ u ∈ s.tags id, TossSt.table { s with table := update s.table z (some v), total := t } (.link u) ≠ none := by
  obtain ⟨u, a, b⟩ := h
  refine ⟨u, a, ?_⟩
  by_cases c : Ora₂.link u = z
  · subst c; simp
  · simpa only [update_of_ne c] using b
theorem spent_mono {x : TossOp Γ} {r} (hr : r ∈ (tossHost true x s).support) : s.spent ≤ r.2.spent := by
  obtain ⟨z, v, -, e⟩ | ⟨seed, l, n, id, w, -, o, e⟩ | ⟨id, tr, sn, l, size, off, tag, rfl, o, e⟩ | ⟨u, e⟩ := toss_cases hr <;> rw [e]
  · refine sum_le_sum fun id _ => ?_
    split
    · exact le_of_eq (if_pos (spent_read ‹_›)).symm
    · exact Nat.zero_le _
  · rfl
  · refine sum_le_sum fun id' _ => ?_
    by_cases c : id' = id
    · simp [c, o]
    · simp [TossSt.fixed, c]
  · rfl
theorem spent_link (h : s.Tidy) {seed id} (new : s.table (.link seed) = none) (o : s.tossed seed = some id) (v t) :
    s.spent + s.size id ≤ TossSt.spent { s with table := update s.table (.link seed) (some v), total := t } := by
  rw [TossSt.spent, ← (sum_ite_eq' univ id s.size).trans (if_pos (mem_univ _)), ← sum_add_distrib]
  refine sum_le_sum fun id' _ => ?_
  by_cases c : id' = id
  · simp [c, h.1 _ _ o, new]
  · rw [if_neg c, add_zero]; split
    · exact le_of_eq (if_pos (spent_read ‹_›)).symm
    · exact Nat.zero_le _
theorem mean_fits {F : Type} [Field F] [Fintype F] (k : ℕ) (off : ℕ → F × (Fin 4 → F)) : mean (Common.unif (Fin 4 → F))
    (fun v => ind (∃ n < k, (off n).1 ≠ 0 ∧ ∀ j, (off n).2 j + v j * (off n).1 = 0)) ≤ k * (1 / Fintype.card F ^ 4) := by
  refine (mean_unif_set {v : Fin 4 → F | ∃ n < k, (off n).1 ≠ 0 ∧ ∀ j, (off n).2 j + v j * (off n).1 = 0} k ?_).trans (le_of_eq ?_)
  · refine (Set.encard_le_encard (t := (fun n j => -(off n).2 j / (off n).1) '' (range k : Finset ℕ)) ?_).trans
      ((Set.encard_image_le ..).trans (by rw [Set.encard_coe_eq_coe_finsetCard, card_range]))
    rintro v ⟨n, lt, ne, e⟩
    exact ⟨n, by simpa using lt, funext fun j => by rw [div_eq_iff ne]; linear_combination - e j⟩
  · rw [mul_one_div, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
theorem total_le (Qa : ℕ) (P : Prog (TossOp Γ) TossOp.Ans α) :
    mean (lawWith (tossHost true) P {}) (fun r => ind (r.2.total ∧ r.2.spent ≤ Qa)) ≤ Qa * (1 / prime ^ 4) := by
  generalize hγ : (1 / prime ^ 4 : ℝ≥0∞) = γ
  refine (Paid.potential (Inv := fun _ s => s.Tidy) (Ψ := fun _ s => if s.spent ≤ Qa then ind s.total + (Qa - s.spent : ℕ) * γ else 0)
    (fun _ _ _ _ i _ hr => i.step hr) (fun x s _ _ i => ?_) (fun a _ s _ => ?_) (Paid.zero P) ⟨fun _ _ e => (by cases e), fun _ _ _ => rfl⟩).trans ?_
  · by_cases f : ∃ seed id, x = .ask (.link seed) ∧ s.table (.link seed) = none ∧ s.tossed seed = some id
    · obtain ⟨seed, id, rfl, new, o⟩ := f
      rw [toss_plain fun ⟨_, _, _, _, e, _⟩ => (by cases e), ro_none _ new, mean_map, mean_map]
      by_cases le : s.spent + s.size id ≤ Qa
      · refine (mean_mono (g' := fun v => ind s.total + ind (∃ n < s.size id, (s.off id n).1 ≠ 0 ∧
          ∀ j, (s.off id n).2 j + v j * (s.off id n).1 = 0) + (Qa - (s.spent + s.size id) : ℕ) * γ) _ fun v _ => ?_).trans ?_
        · have := spent_link i new o v (s.tot (.link seed) v)
          dsimp only; split
          · gcongr
            exact (ind_mono fun h => h.imp_right fun ⟨_, _, a, b⟩ => by cases o.symm.trans a; exact b).trans (ind_or_le ..)
          · exact zero_le
        · rw [mean_add_const, mean_add, mean_const, if_pos (le_self_add.trans le), add_assoc]
          gcongr
          have fits := mean_fits (s.size id) (s.off id)
          rw [ZMod.card, hγ] at fits
          refine (add_le_add_left fits _).trans (le_of_eq ?_)
          rw [← add_mul, ← Nat.cast_add, Nat.sub_add_eq, Nat.add_sub_cancel' (Nat.le_sub_of_add_le' le)]
      · exact mean_le _ fun v _ => (if_neg fun c => le ((spent_link i new o v _).trans c)).le.trans zero_le
    · refine mean_le _ fun r hr => ?_
      have mono := spent_mono hr
      have same : r.2.total → s.total := by
        obtain ⟨z, v, rfl, e⟩ | ⟨seed, l, n, id, w, -, o, e⟩ | ⟨id, tr, sn, l, size, off, tag, rfl, o, e⟩ | ⟨u, e⟩ := toss_cases hr <;> rw [e]
        · cases z with
          | link seed => exact fun h => h.resolve_right fun ⟨a, id, b, _⟩ => f ⟨_, id, rfl, a, b⟩
          | _ => exact id
        all_goals exact fun h => h
      split
      · rw [if_pos (mono.trans ‹_›)]; gcongr; exact ind_mono same
      · exact zero_le
  · dsimp only; split
    · exact (ind_mono (·.1)).trans le_self_add
    · exact (ind_neg fun h => ‹¬ _› h.2).le
  · simp [TossSt.spent]
/-- The size is that of a pool that an honest party joined. -/
def Up.Joined (u : Up Γ) (id : B32) (z : ℕ) : Prop := ∃ B, (id, B) ∈ u.joins ∧ z = B.size
theorem sizes_kept (C : Finset (Party Γ.ρ)) {ok : B32 → ℕ → Prop} {P : Low Γ α} (hP : Paid (feeBelow (fee 0 ok)) P 0) {t}
    (ht : ∀ id, t.2.2.2.size id = 0 ∨ ok id (t.2.2.2.size id)) :
    ∀ r ∈ (lawWith (lower C true true true) P t).support, ∀ id, r.2.2.2.2.size id = 0 ∨ ok id (r.2.2.2.2.size id) := by
  refine hP.keeps (Inv := fun t : CoinSt Γ × BaseSt Γ => ∀ id, t.2.2.2.size id = 0 ∨ ok id (t.2.2.2.size id))
    (fun y t z i r hr => ?_) ht
  obtain ⟨w, hw, -, e⟩ := mem_under hr
  rw [← e]
  refine (z ▸ paid_coins C true y t.1).keeps (Inv := fun t : BaseSt Γ => ∀ id, t.2.2.size id = 0 ∨ ok id (t.2.2.size id))
    (fun x b z i r hr => ?_) i w hw
  rcases x with x | x | x | x <;> obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exacts [i, i, i, by
    dsimp only
    obtain ⟨_, v, -, e⟩ | ⟨seed, l, n, id, w, -, o, e⟩ | ⟨id, tr, sn, l, size, off, tag, rfl, o, e⟩ | ⟨u, e⟩ := toss_cases ha <;> rw [e]
    exacts [i, i, fun id' => by
      by_cases c : id' = id
      · simpa [TossSt.fixed, c] using .inr (by simpa [feeBelow, fee] using z)
      · simpa [TossSt.fixed, c] using i id', i]]
/-- The caps bound the pools that were joined, and each seat and each toss has the size of one of them. -/
def Capped (Qa : ℕ) (s : Up Γ × CoinSt Γ × BaseSt Γ) : Prop := ∑ p ∈ s.1.joins.toFinset, p.2.size ≤ Qa ∧
  (∀ i id p, s.1.seats i id = some p → s.1.Joined id p.size) ∧ ∀ id, s.2.2.2.2.size id = 0 ∨ s.1.Joined id (s.2.2.2.2.size id)
theorem Capped.step (C : Finset (Party Γ.ρ)) (Qa Qr : ℕ) (x s) (h : Capped Qa s) :
    ∀ r ∈ (flat C Qa Qr true true true x s).support, Capped Qa r.2 := fun r hr => by
  obtain ⟨cap, seats, sizes⟩ := h
  obtain ⟨w, hw, e, e'⟩ := mem_under hr
  have mv := e ▸ (ends_upper C x).law _ w hw
  have keep {id z} : s.1.Joined id z → r.2.1.Joined id z := fun ⟨B, hB, h⟩ => ⟨B, by
    obtain j | ⟨y, j, -⟩ := mv.joins <;> simp [j, hB], h⟩
  refine ⟨?_, fun i id p hp => (mv.seats i id p hp).elim (fun ⟨q, a, b⟩ => b ▸ keep (seats _ _ _ a)) fun a => a, fun id => ?_⟩
  · obtain j | ⟨y, j, c⟩ := mv.joins <;> rw [j]
    exacts [cap, by rwa [List.toFinset_cons]]
  · exact (e' ▸ sizes_kept C ((paid_upper C Qa Qr x s.1 seats).mono (zero_mul _).le) sizes w hw id).imp_right keep
theorem Capped.spent_le {Qa : ℕ} {s : Up Γ × CoinSt Γ × BaseSt Γ} (h : Capped Qa s) : s.2.2.2.2.spent ≤ Qa := by
  refine le_trans (sum_le_sum (g := fun id => ∑ p ∈ s.1.joins.toFinset, if p.1 = id then p.2.size else 0) fun id _ => ?_)
    (by rw [sum_comm]; simpa using h.1)
  refine le_trans (b := s.2.2.2.2.size id) (by split <;> simp) ?_
  obtain z | ⟨B, hB, z⟩ := h.2.2 id
  · exact z.le.trans (Nat.zero_le _)
  · exact le_trans (by simp [z]) (single_le_sum (f := fun p : B32 × Order Γ => if p.1 = id then p.2.size else 0)
      (fun _ _ => Nat.zero_le _) (List.mem_toFinset.2 hB))
theorem total : Total := fun Γ C Qa Qr D m _ _ _ => by
  refine odds_le Qa 1 prime 4 (by norm_num) (le_trans (b := mean (run C Qa Qr true true true D)
    fun e => ind (e.2.2.2.total ∧ e.2.2.2.spent ≤ Qa)) ?_ ?_) (by rw [Nat.cast_one, mul_one_div])
  · rw [mean_run, mean_run]
    exact mean_mono _ fun K _ => mean_mono _ fun r hr => ind_mono fun h =>
      ⟨h, (lawWith_inv (Capped.step C Qa Qr) D ⟨by simp, by simp, fun _ => .inl rfl⟩ r hr).spent_le⟩
  · rw [mean_above C Qa Qr true true true D fun _ t => ind (t.total ∧ t.spent ≤ Qa), Nat.cast_one]
    exact mean_le _ fun K _ => total_le ..

end Glaze.Game.Hybrid

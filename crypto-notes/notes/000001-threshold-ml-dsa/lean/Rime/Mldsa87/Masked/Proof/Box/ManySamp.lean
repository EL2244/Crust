import Rime.Mldsa87.Masked.Proof.Box.Base
import Rime.Mldsa87.Masked.Proof.Box.ManySpec
import Rime.Mldsa87.Masked.Proof.Box.OneLawBase
import Rime.Mldsa87.Masked.Proof.Box.OneLawSamp
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core.Many
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)}
abbrev WithNonces (ρ : Row) (W : World ρ.n) := State ρ W (Sums.Content ρ W)
def binders (c : Sums.Content ρ W) : ℕ := #(c.honest.filter fun i => (c.x i).isSome)
def binds (s : WithNonces ρ W) : ℕ := (s.contents.map binders).sum
theorem binders_le (c : Sums.Content ρ W) : binders c ≤ most ρ W := by
  refine (card_filter_le ..).trans (le_min ((card_le_card sdiff_subset).trans c.S.2.le) ?_)
  exact (card_le_card (sdiff_subset_sdiff (subset_univ _) le_rfl)).trans (by rw [card_univ_sdiff, Fintype.card_fin])
theorem binds_le (s : WithNonces ρ W) : binds s ≤ s.contents.length * most ρ W := by
  simpa [binds] using List.sum_le_card_nsmul (s.contents.map binders) _ fun x hx => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx; exact binders_le c
theorem sum_put {κ : Type} (f : κ → ℕ) : ∀ {l : List κ} {m : ℕ} {c : κ}, l[m]? = some c → ∀ c',
    ((l.set m c').map f).sum + f c = (l.map f).sum + f c'
  | _ :: _, 0, _, h, _ => by obtain rfl := Option.some.inj h; simp; omega
  | _ :: l, m + 1, _, h, c' => by have := sum_put f (l := l) (m := m) h c'; simp at this ⊢; omega
theorem binders_put {c c' : Sums.Content ρ W} {i : Fin ρ.n} {x} (hi : i ∈ c.honest) (h : c.x i = none) (hS : c'.S = c.S)
    (hx : c'.x = update c.x i (some x)) : binders c' = binders c + 1 := by
  have : c'.honest.filter (fun j => (c'.x j).isSome) = insert i (c.honest.filter fun j => (c.x j).isSome) := by
    ext j
    simp only [Sums.Content.honest, hS, hx, mem_filter, mem_insert] at hi ⊢
    by_cases e : j = i
    · simp [e, hi]
    · simp [e]
  rw [binders, this, card_insert_of_notMem (by simp [h]), binders]
abbrev hashLaw : (y : Bytes) → PMF Out := fun _ => unif Out
def Grows (s t : WithNonces ρ W) (n : ℕ) : Prop := (s.contents.length ≤ W.qS → t.contents.length ≤ W.qS) ∧ binds s + n ≤ binds t
theorem grows_put {s t : WithNonces ρ W} {m : ℕ} {c c' : Sums.Content ρ W} {n : ℕ} (h : s.contents[m]? = some c)
    (ht : t.contents = s.contents.set m c') (hn : binders c' = binders c + n) : Grows s t n := by
  have := sum_put binders h c'
  exact ⟨by simp [ht], by unfold binds; rw [ht]; omega⟩
theorem held_after (st : Stage) (x : Sums.Call ρ W) (s : WithNonces ρ W) : Lands hashLaw (fun r => Grows s r.2 0) (held C' st x s) := by
  have same : Grows s s 0 := ⟨id, le_rfl⟩
  cases x with
  | f y => exact .map (.all _ fun _ => same)
  | tries => exact .pure same
  | deal img => refine .pure ?_; unfold deal; split_ifs <;> exact same
  | load i E => refine .pure ?_; unfold load; split; dsimp only; split_ifs; all_goals exact same
  | start S mu =>
    refine .pure ?_; unfold start; split_ifs with h
    · exact ⟨fun _ => by simpa using h.1, by simp [binds]⟩
    · exact same
  | bind m i off =>
    simp only [held]
    split
    · rename_i img c _ hc
      have e (a : ¬ s.lost ∧ i ∈ c.honest ∧ c.x i = none) {t : WithNonces ρ W} {c' x} (ht : t.contents = s.contents.set m c')
          (hS : c'.S = c.S) (hx : c'.x = update c.x i (some x)) : Grows s t 0 :=
        (grows_put hc ht (binders_put a.2.1 a.2.2 hS hx)).imp id Nat.le_of_succ_le
      split_ifs with a
      all_goals first
        | exact .pure same
        | refine .bind (.all (P := fun _ => True) _ fun _ => trivial) fun x _ => ?_
      all_goals
        split_ifs
        all_goals first
          | exact .bind (.all (P := fun _ => True) _ fun _ => trivial) fun o _ => .pure (e a rfl rfl rfl)
          | exact .pure (e a rfl rfl rfl)
    · exact .pure same
  | sign m i c₀ =>
    simp only [held]
    split
    · rename_i c hc
      split
      · exact .bind (.all (P := fun _ => True) _ fun _ => trivial) fun u _ => .pure (grows_put hc rfl rfl)
      · exact .pure same
    · exact .pure same
theorem samples (T : Tools) : Samples := fun ρ W C' φ y top B weak _ _ H => by
  obtain ⟨-, -, -, n0, p0, -⟩ := H.common.signs
  have h0 := H.common.piece; have h1 := H.common.nonce _ rfl
  rw [fig_moment] at h0 h1
  set c := ρ.K * (16383 * φ.nonce) with hc
  have c0 : 0 ≤ c := by positivity
  have pays {s t : WithNonces ρ W} {n : ℕ} (h : Grows s t n) : xp (binds s * c - binds t * c) ≤ xp (-(n * c)) :=
    xp_mono (by have : ((binds s + n : ℕ) : ℝ) ≤ binds t := Nat.cast_le.2 h.2
                push_cast at this; nlinarith)
  have still (x s) : Mom hashLaw 16384 (held C' .exact x s) (held C' .exact x s) (fun r => xp (binds s * c - binds r.2 * c)) 1 :=
    .same order_one ((held_after .exact x s).mono fun r h => (pays h).trans (by simp [xp_zero]))
  refine (renyi_on T order_one _ (fun s => binds s * c) (·.contents.length ≤ W.qS) (16383 * φ.piece) (W.qS * most ρ W * c)
    (.bind order_one (u := 1) (.sample order_one (start_moment order_one _ _ _ (by rw [if_neg (by simp), if_pos (by simp)]; exact h0)))
      fun _ => .same order_one (.all _ fun _ => le_rfl))
    (.bind (.all (P := fun _ => True) _ fun _ => trivial) fun k _ => .pure ⟨Nat.zero_le _, by positivity⟩)
    (fun x s i => (held_after .exact x s).mono fun _ h => h.1 i) (fun x s i => ?_)
    (fun t i => mul_le_mul_of_nonneg_right (by exact_mod_cast (binds_le t).trans (Nat.mul_le_mul_right _ i)) c0) B).trans
    (mul_le_mul_of_nonneg_right (exp_order (le_of_eq (by unfold lamS; rw [hc]; ring)) (by unfold lamS; positivity))
      (Real.rpow_nonneg (chance_nonneg _ _) _))
  cases x with
  | bind m j off =>
    simp only [held, reduceCtorEq, if_false, if_true]
    split
    · rename_i img d _ hd
      by_cases a : ¬ s.lost ∧ j ∈ d.honest ∧ d.x j = none
      · simp only [if_pos a]
        refine .bind order_one (u := fun _ => xp (-c)) (.sample order_one (moment_xp (moment_each_xp order_one fun _ => h1) (by linarith)))
          fun x => .same order_one ?_
        have e {t : WithNonces ρ W} {d'} (ht : t.contents = s.contents.set m d') (hS : d'.S = d.S) (hx : d'.x = update d.x j (some x)) :
            xp (binds s * c - binds t * c) ≤ xp (-c) := by simpa using pays (grows_put hd ht (binders_put a.2.1 a.2.2 hS hx))
        split_ifs
        · exact .bind (.all (P := fun _ => True) _ fun _ => trivial) fun o _ => .pure (e rfl rfl rfl)
        · exact .pure (e rfl rfl rfl)
      · simp only [if_neg a]; exact .same order_one (.pure (by simp [xp_zero]))
    · exact .same order_one (.pure (by simp [xp_zero]))
  | _ => exact still _ s
end Rime.Mldsa87.MaskedForm.Core.Many

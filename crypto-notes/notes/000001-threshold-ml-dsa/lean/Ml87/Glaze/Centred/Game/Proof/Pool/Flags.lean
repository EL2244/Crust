import Ml87.Glaze.Centred.Game.Proof.Pool.Tossed
import Ml87.Glaze.Centred.Game.Proof.Pool.Moves
-- A copy of `Glaze.Centred.Game.Proof.Pool.Flags` at the constants of ML-DSA-87.
/-! # Two flags are seldom up: a tag that was in use, and a root that was bound -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Classical Function
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α σ : Type}

section
variable {Q : Type} {R : Q → Type} {c : Q → ℕ} {h : (x : Q) → σ → PMF (R x × σ)} {p : Prog Q R α}
/-- A value that rises by at most `δ` in the mean for each unit of cost. -/
theorem Paid.rate {Inv : ℕ → σ → Prop} {Φ : σ → ℝ≥0∞} {δ : ℝ≥0∞}
    (hi : ∀ x s n, c x ≤ n → Inv n s → ∀ r ∈ (h x s).support, Inv (n - c x) r.2)
    (hh : ∀ x s n, Inv n s → mean (h x s) (fun r => Φ r.2) ≤ Φ s + c x * δ) {n : ℕ} (hp : Paid c p n) {s : σ} (hs : Inv n s) :
    mean (lawWith h p s) (fun r => Φ r.2) ≤ Φ s + n * δ := by
  refine Paid.potential (Ψ := fun n s => Φ s + n * δ) hi (fun x s n le i => ?_) (fun _ _ _ _ => le_self_add) hp hs
  rw [mean_add_const]
  refine (add_le_add_left (hh x s n i) _).trans (le_of_eq ?_)
  rw [add_assoc, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' le]
/-- What free calls keep holds after a free program. -/
theorem Paid.keeps {Inv : σ → Prop} (hi : ∀ x s, c x = 0 → Inv s → ∀ r ∈ (h x s).support, Inv r.2) (hp : Paid c p 0) {s : σ}
    (hs : Inv s) : ∀ r ∈ (lawWith h p s).support, Inv r.2 := fun r hr =>
  let ⟨_, a⟩ := Paid.inv (Inv := fun n s => n = 0 ∧ Inv s)
    (fun x s n le i r hr => ⟨by omega, hi x s (by omega) i.2 r hr⟩) hp ⟨rfl, hs⟩ r hr
  a.2
theorem Paid.zero (p : Prog Q R α) : Paid (fun _ => 0) p 0 := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
end
theorem budget {A B : Set Dig} {c n m : ℕ} (le : c ≤ n) (h : A.encard + n ≤ m) (g : B ⊆ A ∨ 0 < c ∧ ∃ t, B ⊆ insert t A) :
    B.encard + (n - c : ℕ) ≤ m := by
  refine le_trans ?_ h
  obtain g | ⟨pos, t, g⟩ := g
  · gcongr; exact Nat.sub_le ..
  · refine (add_le_add_left ((Set.encard_le_encard g).trans (Set.encard_insert_le ..)) _).trans ?_
    rw [add_assoc]; gcongr; norm_cast; omega
theorem mean_fresh (P : Prop) {A : Set Dig} {n m : ℕ} (h : A.encard + n ≤ m) :
    mean (Common.unif Dig) (fun t => ind (P ∨ t ∈ A)) ≤ ind P + m / 2 ^ 512 := by
  refine (mean_ind_or_le ..).trans ?_
  rw [mean_const, ← card_Dig]; gcongr
  exact mean_unif_set A m (le_self_add.trans h)
theorem odds_le {β : Type} {p : PMF β} {E : β → Prop} (a b c k : ℕ) {x : ℝ} (pos : c ≠ 0)
    (h : mean p (fun y => ind (E y)) ≤ a * (b / c ^ k)) (le : a * (b / c ^ k) ≤ x) : odds p E ≤ x := by
  refine le_trans (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (ENNReal.div_ne_top (by simp) (by simp [pos]))) h) ?_
  simpa using le
theorem le_calls (N Qa m : ℕ) : (m : ℝ) ^ 2 ≤ calls N Qa m ^ 2 := by
  unfold calls; gcongr; rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)

/-! ## A tag that was in use -/
variable {s : TossSt Γ}
def TossSt.used (s : TossSt Γ) : Set Dig := {t | s.tossed t ≠ none ∨ s.table (.link t) ≠ none ∨ ∃ i n, s.table (.tossOut t i n) ≠ none}
theorem used_step {x : TossOp Γ} {r} (hr : r ∈ (tossHost true x s).support) :
    r.2.used ⊆ s.used ∨ 0 < fee 1 (fun _ _ => True) x ∧ ∃ t, r.2.used ⊆ insert t s.used := by
  obtain ⟨z, v, rfl, e⟩ | ⟨seed, l, n, id, w, -, o, e⟩ | ⟨id, tr, sn, l, size, off, tag, rfl, o, e⟩ | ⟨u, e⟩ := toss_cases hr <;> rw [e]
  · cases z with
    | link seed =>
      refine .inr ⟨one_pos, seed, fun t ht => (Classical.em (t = seed)).imp_right fun c => ?_⟩
      simpa [TossSt.used, c] using ht
    | tossOut seed l n =>
      refine .inr ⟨one_pos, seed, fun t ht => (Classical.em (t = seed)).imp_right fun c => ?_⟩
      simpa [TossSt.used, c] using ht
    | _ => exact .inl fun t ht => by simpa [TossSt.used] using ht
  · exact .inl fun _ ht => ht
  · refine .inr ⟨by simp [fee], tag, fun t ht => (Classical.em (t = tag)).imp_right fun c => ?_⟩
    simpa [TossSt.used, TossSt.fixed, c] using ht
  · exact .inl fun _ ht => ht
theorem reused : Reused := fun Γ C Qa Qr D m _ _ paid => by
  refine odds_le m m 2 512 two_ne_zero ?_ ?_
  · rw [mean_above C Qa Qr true true true D fun _ t => ind t.reused]
    refine mean_le _ fun K _ => le_trans (Paid.rate (c := fee 1 fun _ _ => True) (Φ := fun s => ind s.reused) (δ := m / 2 ^ 512) (n := m)
      (Inv := fun (n : ℕ) s => s.used.encard + (n : ℕ∞) ≤ m) (fun x s n le i r hr => budget le i (used_step hr)) (fun x s n i => ?_)
      (((paid.serve (fun x s => ?_) _).serve (paid_coins C true) _).serve (paid_others C true) _) (by simp [TossSt.used])) ?_
    · by_cases f : ∃ id tr sn l size off, x = .fix id tr sn l size off ∧ s.tags id = none
      · obtain ⟨id, tr, sn, l, size, off, rfl, o⟩ := f
        rw [toss_fix, if_pos o, mean_map]
        exact (mean_fresh s.reused i).trans (by simp [fee])
      · refine mean_le _ fun r hr => le_trans (le_of_eq ?_) le_self_add
        obtain ⟨z, v, -, e⟩ | ⟨seed, l, n, id, w, -, o, e⟩ | ⟨id, tr, sn, l, size, off, tag, rfl, o, e⟩ | ⟨u, e⟩ := toss_cases hr
        exacts [by rw [e], by rw [e], (f ⟨_, _, _, _, _, _, rfl, o⟩).elim, by rw [e]]
    · exact (paid_upper C Qa Qr x s fun _ _ _ _ => trivial).mono (one_mul _).le
    · simp
  · have := le_calls Γ.ρ.N Qa m
    rw [pow_succ' 2 512, mul_div_mul_left _ _ two_ne_zero, ← mul_div_assoc, ← sq, Nat.cast_ofNat]; gcongr

/-! ## A root that was bound -/
theorem mem_under {Q Q' τ : Type} {R : Q → Type} {R' : Q' → Type} {g : (y : Q') → τ → PMF (R' y × τ)}
    {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {x u r} (h : r ∈ (under g k x u).support) :
    ∃ w ∈ (lawWith g (k x u.1) u.2).support, w.1.2 = r.2.1 ∧ w.2 = r.2.2 :=
  let ⟨w, hw, e⟩ := (PMF.mem_support_map_iff ..).1 h; ⟨w, hw, e ▸ ⟨rfl, rfl⟩⟩
theorem clash : Clash := fun Γ C Qa Qr D m _ _ paid => by
  refine odds_le m m 2 513 two_ne_zero ?_ ?_
  · rw [mean_run]
    refine mean_le _ fun K _ => le_trans (Paid.rate (h := flat C Qa Qr true true true) (Φ := fun s => ind s.1.clash) (δ := m / 2 ^ 513)
      (Inv := fun (n : ℕ) s => ∀ id i, {root | s.1.board.bound (id, i, root) ≠ none}.encard + (n : ℕ∞) ≤ m) (fun x s n le inv r hr id i => ?_)
      (fun x s n inv => ?_) paid (by simp)) (by simp)
    · obtain ⟨w, hw, e, -⟩ := mem_under hr
      obtain ⟨t, ht⟩ := (e ▸ (ends_upper C x).law _ w hw).roots id i
      refine budget le (inv id i) ((Nat.eq_zero_or_pos (cost x)).imp (fun z a ha => (ht a ha).resolve_right (by omega)) fun z =>
        ⟨z, t, fun a ha => (ht a ha).symm.imp_left (·.1)⟩)
    by_cases f : x.Enters
    · obtain ⟨i, sent, id, e, rfl⟩ : ∃ i sent id e, x = .ask i sent (.enter id e) := by
        unfold Mid.Enters at f; split at f; exacts [⟨_, _, _, _, rfl⟩, f.elim]
      have still : mean (lawWith (lower C true true true) (pure ((), s.1)) s.2) (fun r => ind r.1.2.clash) ≤
          ind s.1.clash + (32 : ℕ) * (m / 2 ^ 513) := (mean_pure ..).le.trans le_self_add
      rw [flat, under, mean_map]
      simp only [upper, asking, Ask.pool, cost]
      split
      · rcases s.1.seats i id with _ | p
        · exact still
        dsimp only; split
        · rw [mean_lawWith_sample_seq, ideal₂, Option.elim_some, mean_map]
          refine (mean_mono _ fun t _ => mean_le _ fun r hr => ?_).trans ((mean_fresh s.1.clash (inv id i)).trans ?_)
          · refine Ends.law (P := fun a => ind a.2.clash ≤ _) ?_ _ r hr
            exact Ends.skip fun _ => Ends.skip fun _ => le_rfl
          · gcongr
            rw [pow_succ' 2 512, ← ENNReal.mul_div_mul_left (c := 2) m _ (by simp) (by simp), mul_div_assoc]
            gcongr; norm_num
        · exact still
      · exact still
    · refine mean_le _ fun r hr => le_trans (le_of_eq ?_) le_self_add
      obtain ⟨w, hw, e, -⟩ := mem_under hr
      rw [← e, ((ends_upper C x).law _ w hw).clash.resolve_right f]
  · have := le_calls Γ.ρ.N Qa m
    rw [← mul_div_assoc, ← sq, Nat.cast_ofNat]; gcongr

end Glaze.Game.Hybrid

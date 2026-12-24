import Ml87.Glaze.Common.Tools.GaussTail
import Ml87.Glaze.Groups.Proof.Pool.Tossed
import Ml87.Glaze.Groups.Proof.Pool.Moves
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.Flags` for keys on small groups.
/-! # Two flags are seldom up: a tag that was in use, and a node that was in use -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Glaze.Game.Hybrid (Paid Ends odds)
open Finset hiding image
open scoped ENNReal
open Glaze.Game.Hybrid (odds_le mem_under)
variable {Γ : Setting} {α σ : Type}

theorem budget {β : Type} {A B : Set β} {c n m : ℕ} (le : c ≤ n) (h : A.encard + n ≤ m) (g : B ⊆ A ∨ 0 < c ∧ ∃ t, B ⊆ insert t A) :
    B.encard + (n - c : ℕ) ≤ m := by
  refine le_trans ?_ h
  obtain g | ⟨pos, t, g⟩ := g
  · gcongr; exact Nat.sub_le ..
  · refine (add_le_add_left ((Set.encard_le_encard g).trans (Set.encard_insert_le ..)) _).trans ?_
    rw [add_assoc]; gcongr; norm_cast; omega
theorem le_calls (N Qa m : ℕ) : (m : ℝ) ≤ calls N Qa m := by
  unfold calls; rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)

/-! ## A tag that was in use -/
variable {s : TossSt Γ}
theorem used_step {x : TossOp Γ} {r} (hr : r ∈ (tossHost true x s).support) :
    r.2.used ⊆ s.used ∨ 0 < fee 1 (fun _ _ _ => True) x ∧ ∃ t, r.2.used ⊆ insert t s.used := by
  obtain ⟨z, v, rfl, -, e⟩ | ⟨seed, id, n, w, -, o, e⟩ | ⟨id, tr, B, L, sd, off, y, rfl, o, e⟩ | e := toss_cases hr <;> rw [e]
  · cases z
    case link seed | tie seed _ | turn seed _ _ | shifts seed _ _ =>
      refine .inr ⟨one_pos, seed, fun t ht => (Classical.em (t = seed)).imp_right fun c => ?_⟩
      simpa [TossSt.used, c] using ht
    all_goals exact .inl fun t ht => by simpa [TossSt.used] using ht
  · exact .inl fun _ ht => ht
  · refine .inr ⟨by simp [fee], y.1, fun t ht => (Classical.em (t = y.1)).imp_right fun c => ?_⟩
    simpa [TossSt.used, TossSt.fixed, c] using ht
  · exact .inl fun _ ht => ht
theorem reused : Reused := fun Γ ν C Qa D m row _ paid => by
  refine odds_le m m 2 512 two_ne_zero ?_ ?_
  · rw [mean_above ν C Qa true true true D fun _ t => ind t.reused]
    refine mean_le _ fun K _ => le_trans (Paid.rate (c := fee 1 fun _ _ _ => True) (Φ := fun s => ind s.reused) (δ := m / 2 ^ 512) (n := m)
      (Inv := fun (n : ℕ) s => s.used.encard + (n : ℕ∞) ≤ m) (fun x s n le i r hr => budget le i (used_step hr)) (fun x s n i => ?_)
      (((paid.serve (fun x s => ?_) _).serve (paid_coins C true) _).serve (paid_others C true) _) (by simp [TossSt.used])) ?_
    · by_cases f : ∃ id tr B L sd off, x = .fix id tr B L sd off ∧ s.tags id = none
      · obtain ⟨id, tr, B, L, sd, off, rfl, o⟩ := f
        rw [toss_fix, if_pos o, mean_map, mean_unif_prod]
        simp only [TossSt.fixed, mean_const]
        exact (Hybrid.mean_fresh s.reused i).trans (by simp [fee])
      · refine mean_le _ fun r hr => le_trans (le_of_eq ?_) le_self_add
        obtain ⟨z, v, -, -, e⟩ | ⟨seed, id, n, w, -, o, e⟩ | ⟨id, tr, B, L, sd, off, y, rfl, o, e⟩ | e := toss_cases hr
        exacts [by rw [e], by rw [e], (f ⟨_, _, _, _, _, _, rfl, o⟩).elim, by rw [e]]
    · exact (paid_upper ν C row Qa x s fun _ _ _ _ _ _ => trivial).mono (one_mul _).le
    · simp
  · have := le_calls Γ.ρ.N Qa m
    rw [pow_succ' 2 512, mul_div_mul_left _ _ two_ne_zero, ← mul_div_assoc, ← sq, Nat.cast_ofNat]; gcongr

/-! ## The caps -/
/-- The cap bounds the pools that were joined, and each seat has the order of one of them. -/
def Capped (Qa : ℕ) (u : Up Γ) : Prop := ∑ p ∈ u.joins.toFinset, p.2.size ≤ Qa ∧ ∀ i id p, u.seats i id = some p → (id, p.order) ∈ u.joins
theorem Capped.step {Qa n e} {u u' : Up Γ} (h : Capped Qa u) (mv : u.Moved Qa n e u') : Capped Qa u' ∧ u.joins ⊆ u'.joins := by
  have keep : u.joins ⊆ u'.joins := by obtain j | ⟨y, j, -⟩ := mv.joins <;> simp [j]
  refine ⟨⟨?_, fun i id p hp => (mv.seats i id p hp).elim (fun ⟨q, a, b, _⟩ => b ▸ keep (h.2 _ _ _ a)) fun a => by simp [a]⟩, keep⟩
  obtain j | ⟨y, j, c⟩ := mv.joins <;> rw [j]
  exacts [h.1, by rwa [List.toFinset_cons]]
/-- Values that are at most the size of a joined order under each name sum to at most the cap. -/
theorem Capped.sum_le {Qa : ℕ} {u : Up Γ} (h : Capped Qa u) {f : Sid → ℕ} (hf : ∀ id, f id = 0 ∨ ∃ B, (id, B) ∈ u.joins ∧ f id ≤ B.size) : ∑ id, f id ≤ Qa := by
  refine le_trans (sum_le_sum (g := fun id => ∑ p ∈ u.joins.toFinset, if p.1 = id then p.2.size else 0) fun id _ => ?_) (by rw [sum_comm]; simpa using h.1)
  obtain z | ⟨B, hB, z⟩ := hf id
  · exact z.le.trans (Nat.zero_le _)
  · exact le_trans (by simpa using z) (single_le_sum (f := fun p : Sid × Order Γ => if p.1 = id then p.2.size else 0)
      (fun _ _ => Nat.zero_le _) (List.mem_toFinset.2 hB))

/-! ## A node that was in use -/
/-- The nodes that honest members have drawn. -/
def Up.drawn (u : Up Γ) : ℕ := ∑ i, ∑ id, (u.seats i id).elim 0 fun p => if p.step = 0 then 0 else p.order.blocks
theorem drawn_le (row : Γ.OnLines) {Qa} {u : Up Γ} (h : Capped Qa u) : u.drawn ≤ Γ.ρ.N * Qa := by
  refine (sum_le_card_nsmul _ _ Qa fun i _ => h.sum_le fun id => ?_).trans (by simp)
  rcases e : u.seats i id with _ | p
  · exact .inl rfl
  · refine .inr ⟨_, h.2 _ _ _ e, le_trans (b := p.order.blocks) (by dsimp only [Option.elim_some]; split <;> simp) ?_⟩
    exact Nat.le_mul_of_pos_right _ (by have := K_pos row p.order; omega)
theorem drawn_mono {Qa n e} {u u' : Up Γ} (mv : u.Moved Qa n e u') : u.drawn ≤ u'.drawn := by
  refine sum_le_sum fun i _ => sum_le_sum fun id _ => ?_
  rcases e : u.seats i id with _ | p
  · exact Nat.zero_le _
  · obtain ⟨p', e', a, b⟩ := mv.keeps _ _ _ e
    simp only [e', Option.elim_some, a]
    split_ifs with c d
    exacts [le_rfl, Nat.zero_le _, (c (b ‹_›)).elim, le_rfl]
theorem drawn_sit {u u' : Up Γ} {i id} {p p' : Seat Γ} (e : u.seats i id = some p) (z : p.step = 0) (z' : p'.step ≠ 0) (t : u'.seats = (u.sit i id p').seats) :
    u'.drawn = u.drawn + p'.order.blocks := by
  have : p'.order.blocks = ∑ j : Party Γ.ρ, ∑ id' : Sid, if j = i ∧ id' = id then p'.order.blocks else 0 := by simp [ite_and]
  rw [this, Up.drawn, Up.drawn, ← sum_add_distrib, t]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun id' _ => ?_
  by_cases c : j = i ∧ id' = id
  · obtain ⟨rfl, rfl⟩ := c; simp [seat_self, e, z, z']
  · rw [seat_other _ _ c, if_neg c, add_zero]
theorem mean_nodes (P : Prop) (B m : ℕ) (A : ℕ → Set Seed) (h : ∀ b, (A b).encard ≤ m) : mean (Common.unif ((Fin B → Seed) × Seed))
    (fun x => ind (P ∨ ∃ b, ∃ d ∈ (List.ofFn x.1)[b]?, d ∈ A b)) ≤ ind P + B * (m / 2 ^ 384) := by
  refine (mean_ind_or_le ..).trans ?_
  rw [mean_const, mean_unif_prod]; gcongr
  simp only [mean_const]
  refine (mean_ind_mono _ (E' := fun x => ∃ b ∈ (univ : Finset (Fin B)), x b ∈ A b) ?_).trans ((mean_ind_exists_le ..).trans ?_)
  · rintro x - ⟨b, d, e, a⟩
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
    exact ⟨⟨b, by simpa using lt⟩, mem_univ _, by simpa using a⟩
  · refine (sum_le_card_nsmul _ _ ((m : ℝ≥0∞) / 2 ^ 384) fun b _ => ?_).trans (by simp)
    rw [unif_pi, Gauss.mean_each_coord (fun _ => Common.unif Seed) b fun d => ind (d ∈ A b), ← card_Seed]
    exact mean_unif_set _ m (h b)
theorem clash : Clash := fun Γ ν C Qa D m row _ paid => by
  refine odds_le (Γ.ρ.N * Qa) m 2 384 two_ne_zero ?_ ?_
  · rw [mean_run]
    refine mean_le _ fun K _ => le_trans (Paid.potential (h := flat ν C Qa true true true)
      (Ψ := fun _ s => ind s.1.clash + (Γ.ρ.N * Qa - s.1.drawn : ℕ) * (m / 2 ^ 384))
      (Inv := fun (n : ℕ) s => Capped Qa s.1 ∧ ∀ id i b, {d | Used s.1.board (id, i, b, d)}.encard + (n : ℕ∞) ≤ m) (fun x s n le inv r hr => ?_)
      (fun x s n _ inv => ?_) (fun _ _ _ _ => le_self_add) paid ⟨⟨by simp, by simp⟩, by simp [Used]⟩) (by simp [Up.drawn])
    · obtain ⟨w, hw, e, -⟩ := mem_under hr
      have mv := e ▸ (ends_upper ν C x).law _ w hw
      refine ⟨(inv.1.step mv).1, fun id i b => ?_⟩
      obtain ⟨t, ht⟩ := mv.roots id i b
      exact budget le (inv.2 id i b) ((Nat.eq_zero_or_pos (cost x)).imp (fun z a ha => (ht a ha).resolve_right (by omega)) fun z =>
        ⟨z, t, fun a ha => (ht a ha).symm.imp_left (·.1)⟩)
    have other (f : ∀ r ∈ (flat ν C Qa true true true x s).support, r.2.1.clash = s.1.clash) : mean (flat ν C Qa true true true x s)
        (fun r => ind r.2.1.clash + (Γ.ρ.N * Qa - r.2.1.drawn : ℕ) * (m / 2 ^ 384)) ≤ ind s.1.clash + (Γ.ρ.N * Qa - s.1.drawn : ℕ) * (m / 2 ^ 384) := by
      refine mean_le _ fun r hr => ?_
      obtain ⟨w, hw, e, -⟩ := mem_under hr
      have := drawn_mono (e ▸ (ends_upper ν C x).law _ w hw)
      rw [f r hr]; gcongr
    by_cases f : ∃ i marked id e p, x = .ask i marked (.enter id e) ∧ i ∉ C ∧ s.1.seats i id = some p ∧ p.step = 0
    · obtain ⟨i, marked, id, e, p, rfl, hi, hp, z⟩ := f
      have cap (r) (hr : r ∈ (flat ν C Qa true true true (.ask i marked (.enter id e)) s).support) : r.2.1.drawn ≤ Γ.ρ.N * Qa := by
        obtain ⟨w, hw, e, -⟩ := mem_under hr
        exact drawn_le row (inv.1.step (e ▸ (ends_upper ν C _).law _ w hw)).1
      have now (r) (hr : r ∈ (flat ν C Qa true true true (.ask i marked (.enter id e)) s).support) : r.2.1.drawn = s.1.drawn + p.order.blocks := by
        obtain ⟨w, hw, e, -⟩ := mem_under hr
        simp only [upper, asking, Ask.pool, hi, not_false_iff, if_true, hp, z] at hw
        rw [← e]
        refine Ends.law (P := fun a => a.2.drawn = _) ?_ _ w hw
        refine Ends.skip fun _ => (ends_posting ν C _ _).bind fun r ⟨b, _, hr⟩ => Ends.skip fun _ => ?_
        obtain ⟨r, _⟩ := r; obtain rfl := hr
        exact drawn_sit (p' := { p with step := 1, own := _, entries := _, key := _ }) hp z one_ne_zero rfl
      obtain ⟨r₀, h₀⟩ := (flat ν C Qa true true true (.ask i marked (.enter id e)) s).support_nonempty
      have le := now r₀ h₀ ▸ cap r₀ h₀
      rw [mean_congr _ fun r hr => by rw [now r hr], mean_add_const, show Γ.ρ.N * Qa - s.1.drawn = p.order.blocks + (Γ.ρ.N * Qa - (s.1.drawn + p.order.blocks)) by omega,
        Nat.cast_add p.order.blocks, add_mul, ← add_assoc]
      gcongr
      rw [flat, under, mean_map]
      simp only [upper, asking, Ask.pool, hi, not_false_iff, if_true, hp, z, posting, board, Option.elim_some, lawWith_seq, mean_bind, bind_map_left,
        lawWith_sample, mean_map]
      refine mean_le _ fun _ _ => (mean_mono _ fun t _ => mean_le _ fun r hr => ?_).trans
        (mean_nodes s.1.clash p.order.blocks m _ fun b => le_self_add.trans (inv.2 id i b))
      exact (mean_pure ..).le
    · refine other fun r hr => ?_
      obtain ⟨w, hw, e, -⟩ := mem_under hr
      rw [← e]
      refine ((ends_upper ν C x).law _ w hw).clash.elim id fun g => ?_
      obtain ⟨i, marked, id, e, rfl⟩ : ∃ i marked id e, x = .ask i marked (.enter id e) := by
        unfold Mid.Enters at g; split at g; exacts [⟨_, _, _, _, rfl⟩, g.elim]
      simp only [upper, asking, Ask.pool] at hw
      split at hw
      · rcases hp : s.1.seats i id with _ | p <;> simp only [hp] at hw
        · rw [mem_lawWith_pure.1 hw]
        · rw [if_neg fun z => f ⟨_, _, _, _, _, rfl, ‹_›, hp, z⟩] at hw; rw [mem_lawWith_pure.1 hw]
      · rw [mem_lawWith_pure.1 hw]
  · have := le_calls Γ.ρ.N Qa m
    have : ((Γ.ρ.N * Qa : ℕ) : ℝ) ≤ calls Γ.ρ.N Qa m := by
      have : (1 : ℝ) ≤ Γ.ρ.N := by exact_mod_cast (N_ge row).trans' (by norm_num)
      unfold calls; push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) Qa) (mul_nonneg (sub_nonneg.2 this) (Nat.cast_nonneg (α := ℝ) Γ.ρ.N)), Nat.cast_nonneg (α := ℝ) m]
    rw [← mul_div_assoc, sq, Nat.cast_ofNat]; gcongr
    exact (Nat.cast_nonneg _).trans this

end Glaze.Game.Joined.Hybrid

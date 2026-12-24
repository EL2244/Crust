import Ml87.Glaze.Centred.Game.Proof.Pool.UnreadyGood
import Ml87.Glaze.Centred.Game.Proof.Pool.UnreadyRisk
import Ml87.Glaze.Centred.Game.Proof.Pool.Flags
-- A copy of `Glaze.Centred.Game.Proof.Pool.UnreadyWeak` at the constants of ML-DSA-87.
/-! # The weights rarely hide a false link -/
noncomputable section
namespace Glaze.Game.Hybrid.Links
open _root_.Common hiding Vec
open _root_.Common.Threshold Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α β : Type} (C : Finset (Party Γ.ρ))
variable {C} {Qr : ℕ} {x : Mid Γ} {s s₁ s' : St Γ} {id : B32} {τ τ' : Target Γ}

theorem Aims.unique {u c} (h : Aims C u c id τ) (h' : Aims C u c id τ') : τ = τ' := by
  obtain ⟨P, hP, q, hq, -, -, rfl⟩ := h
  obtain ⟨P', hP', q', hq', -, -, rfl⟩ := h'
  cases hP.symm.trans hP'; cases hq.symm.trans hq'; rfl
theorem Aims.facts (hs : Seated C s) (h : Aims C s.1 s.2.1 id τ) : τ.gap ≠ 0 ∧ (∀ l ∈ τ.set, τ.commits l ∈ Listed s.1) ∧
    Settled s.2 id τ ∧ id ∈ (s.1.joins.map (·.1)).toFinset ∧ ∀ l ∈ τ.set \ C, s.2.sec.made (1, id, l) = some (0, τ.commits l) ∧
      s.2.sec.names (1, id, l) ≠ none := by
  obtain ⟨P, hP, q, hq, all, ex, rfl⟩ := h
  have D := hs.coins id P hP
  obtain ⟨q₀, hq₀, st, -⟩ := all _ (mem_sdiff.2 ⟨D.last, D.honest⟩)
  cases hq.symm.trans hq₀
  obtain ⟨P₁, -, S⟩ := hs.seat _ id q hq
  have own (l) (hl : l ∈ P.set \ C) : s.2.sec.made (1, id, l) = some (0, (q.lines l).2.2) ∧ s.2.sec.names (1, id, l) ≠ none := by
    obtain ⟨r, hr, a, b⟩ := all l hl
    obtain ⟨_, -, S⟩ := hs.seat l id r hr
    exact ⟨b ▸ S.made₁.trans (if_pos (by omega)), fun n => by have := S.names₁.1 n; omega⟩
  refine ⟨(epsilon_spec ex).2, fun l _ => ⟨_, id, q, hq, l, .inl ⟨by omega, .inr rfl⟩⟩, fun l hl n y e => ?_,
    List.mem_toFinset.2 (List.mem_map.2 ⟨_, S.joined, rfl⟩), own⟩
  refine (own l (mem_sdiff.2 ⟨hl, fun c => ?_⟩)).2 n
  rcases e' : s.1.seats l id with _ | r
  · cases ((hs.empty l id e').1 1).1.symm.trans e
  · obtain ⟨_, -, S⟩ := hs.seat l id r e'; exact S.honest c
theorem Aims.earlier (hs : Seated C s) (h : Step C Qr x s s₁) (k : Aims C s₁.1 s₁.2.1 id τ)
    (shown : ∀ l ∈ τ.set \ C, s.2.sec.names (1, id, l) ≠ none) : Aims C s.1 s.2.1 id τ := by
  obtain ⟨P', hP', q', hq', all, ex, rfl⟩ := k
  have back (l) (hl : l ∈ P'.set \ C) {r'} (hr' : s₁.1.seats l id = some r') (st : 4 ≤ r'.step) :
      ∃ r ∈ s.1.seats l id, 4 ≤ r.step ∧ Ages r r' := by
    obtain ⟨r, hr, a⟩ := h.back hs hr' (by omega)
    obtain ⟨_, -, S⟩ := hs.seat l id r hr
    exact ⟨r, hr, not_lt.1 fun c => shown l hl (S.names₁.2 c), a.toAges⟩
  have D := (hs.step h).coins id P' hP'
  obtain ⟨q₀, hq₀, st, -⟩ := all _ (mem_sdiff.2 ⟨D.last, D.honest⟩)
  cases hq'.symm.trans hq₀
  obtain ⟨q, hq, st, a⟩ := back _ (mem_sdiff.2 ⟨D.last, D.honest⟩) hq' st
  obtain ⟨P, hP, S⟩ := hs.seat _ id q hq
  obtain ⟨P₁, hP₁, l⟩ := h.grows.coins id P hP
  cases hP'.symm.trans hP₁
  refine ⟨P, hP, q, l.last ▸ hq, fun m hm => ?_, ?_⟩
  · obtain ⟨r', hr', b, c⟩ := all m (l.set ▸ hm)
    obtain ⟨r, hr, b, d⟩ := back m (l.set ▸ hm) hr' b
    exact ⟨r, hr, b, by rw [← d.own (by omega), ← a.lines (by omega), c]⟩
  · rw [← gap_eq l S.dealt a st, ← a.size, ← a.seed (by omega), ← a.lines (by omega), ← l.set]; exact ⟨ex, rfl⟩
theorem Step.quiet (h : Step C Qr x s s₁) : s₁.2.sec.names = s.2.sec.names ∨ s₁.2.toss = s.2.toss := by
  cases h
  case idle b | join b _ | pool3 b _ _ _ _ | pool5 b _ _ _ _ | pool7 b _ => exact .inl b.names
  all_goals exact .inr rfl
theorem Step.joins (h : Step C Qr x s s₁) : s₁.1.joins = s.1.joins ∨ s.1.joins.length < Qr ∧ ∃ j, s₁.1.joins = j :: s.1.joins := by
  cases h
  case join b _ _ => exact .inr ⟨b, _, rfl⟩
  case make | take => exact .inl rfl
  case idle a _ | enter a | pool2 a | pool4 a | pool6 a | pool3 a _ _ _ _ _ | pool5 a _ _ _ _ _ | pool7 a _ _ => exact .inl a.joins
theorem Closes.quiet (h : Closes C x s₁ s') : s'.1.joins = s₁.1.joins ∧
    ∀ id seed L, s'.2.toss.table (.checkSeed id seed L) = s₁.2.toss.table (.checkSeed id seed L) := by
  cases h
  case met a _ _ => exact ⟨rfl, fun _ _ _ => (congrFun a _).trans (update_of_ne (by simp) ..)⟩
  all_goals exact ⟨rfl, fun _ _ _ => rfl⟩
theorem Closes.aims (h : Closes C x s₁ s') : Aims C s'.1 s'.2.1 id τ ↔ Aims C s₁.1 s₁.2.1 id τ := by
  simp only [Aims, h.same.1, h.same.2.2.1]
/-- A new target is not reached yet. -/
theorem Aims.new (hs : Seated C s) (h : Step C Qr x s s₁) (c : Closes C x s₁ s') {K} (ap : Apart s'.2) (av : Avoids K s.2 s'.2)
    (k : Aims C s'.1 s'.2.1 id τ) (new : ¬ Aims C s.1 s.2.1 id τ) : ¬ ∃ r, Reached s'.2 id τ r := fun ⟨r, sd, seed, a, b, _⟩ => by
  refine new ((c.aims.1 k).earlier hs h fun l hl n => ?_)
  obtain ⟨m, n'⟩ := (k.facts ((hs.step h).closes c)).2.2.2.2 l hl
  have e := h.quiet.resolve_left fun e => n' (by rw [c.same.2.2.2.1, e, n])
  refine av.tried _ _ n (ap.made _ _ _ _ _ m (a l (mem_sdiff.1 hl).1)).2
    (.inr ⟨rfl, τ.seed, onSet τ.set fun l => (τ.commits l, sd l), _, if_pos (mem_sdiff.1 hl).1, ?_⟩)
  rw [← e, ← c.quiet.2, b]; nofun
variable (C) in
/-- The risk of the pool `id` in the tables of `t`, for the target that it has in `s`. -/
def risks (s : St Γ) (t : LowSt Γ) (id : B32) : ℝ≥0∞ := if h : ∃ τ, Aims C s.1 s.2.1 id τ then risk t id h.choose else chance
theorem risks_eq (h : Aims C s.1 s.2.1 id τ) (t : LowSt Γ) : risks C s t id = risk t id τ := by
  rw [risks, dif_pos ⟨τ, h⟩, (Exists.choose_spec ⟨τ, h⟩).unique h]
theorem risks_step (hs : Seated C s) (h : Step C Qr x s s₁) (c : Closes C x s₁ s') {K} (ap : Apart s'.2) (av : Avoids K s.2 s'.2) :
    risks C s' s'.2 id = risks C s s'.2 id := by
  by_cases k : ∃ τ, Aims C s.1 s.2.1 id τ
  · obtain ⟨τ, k⟩ := k
    rw [risks_eq k, risks_eq (c.aims.2 (k.later hs h))]
  · rw [risks, risks, dif_neg k]; split
    · rename_i k'; exact if_neg (k'.choose_spec.new hs h c ap av fun n => k ⟨_, n⟩)
    · rfl
variable (C) in
/-- The risks of the pools that were joined, and of those that may still come. -/
def ahead (Qr : ℕ) (s : St Γ) (t : LowSt Γ) : ℝ≥0∞ :=
  ∑ id ∈ (s.1.joins.map (·.1)).toFinset, risks C s t id + (Qr - s.1.joins.length : ℕ) * chance
theorem ahead_step (hs : Seated C s) (h : Step C Qr x s s₁) (c : Closes C x s₁ s') {K} (ap : Apart s'.2) (av : Avoids K s.2 s'.2) :
    ahead C Qr s' s'.2 ≤ ahead C Qr s s'.2 := by
  simp only [ahead, risks_step hs h c ap av, c.quiet.1]
  rcases h.joins with e | ⟨lt, j, e⟩ <;> rw [e]
  rw [List.map_cons, List.toFinset_cons, List.length_cons, show Qr - s.1.joins.length = 1 + (Qr - (s.1.joins.length + 1)) by omega,
    Nat.cast_add, add_mul, Nat.cast_one, one_mul, ← add_assoc]
  refine add_le_add_left ?_ _
  by_cases m : j.1 ∈ (s.1.joins.map (·.1)).toFinset
  · rw [insert_eq_of_mem m]; exact le_self_add
  · rw [sum_insert m, add_comm, risks, dif_neg fun ⟨τ, k⟩ => m (k.facts hs).2.2.2.1]
variable (C)
theorem weak_le (N : Γ.ρ.N ≤ 25) (Qa Qr : ℕ) (D : Prog (Mid Γ) Mid.Ans α) (K : Party Γ.ρ → Party Γ.ρ → B32) :
    mean (lawWith (full C Qa Qr) D ((start K, {}), False)) (fun r => ind (¬ r.2.2 ∧ Weak C r.2.1.1)) ≤ Qr / (prime : ℝ≥0∞) ^ 3 := by
  refine (Paid.potential (h := full C Qa Qr) (Inv := fun _ s => Seated C s.1.1 ∧ (¬ s.2 → Apart s.1.1.2))
    (Ψ := fun _ s => ind (¬ s.2) * ahead C Qr s.1.1 s.1.1.2) (fun x s _ _ ⟨hs, a⟩ r hr => ?_) (fun x s _ _ ⟨hs, a⟩ => ?_)
    (fun _ _ s ⟨hs, _⟩ => ?_) (Paid.zero D) ⟨seated_start C K, fun _ =>
      ⟨fun _ _ _ _ _ _ e => (by cases e), fun _ _ _ _ _ e => (by cases e), fun _ _ _ _ _ e => (by cases e)⟩⟩).trans ?_
  · exact ⟨hs.late (mem_full hr), fun new => let ⟨b, c⟩ := full_avoids C N hs hr new; (c (a b)).1⟩
  · by_cases f : s.2
    · exact mean_le _ fun r hr => by rw [ind_neg fun new => (full_avoids C N hs hr new).1 f, zero_mul]; exact zero_le
    refine (mean_mono (g' := fun r => ∑ id ∈ (s.1.1.1.joins.map (·.1)).toFinset, ind (¬ r.2.2) * risks C s.1.1 r.2.1.1.2 id +
      (Qr - s.1.1.1.joins.length : ℕ) * chance) _ fun r hr => ?_).trans ?_
    · by_cases new : r.2.2
      · rw [ind_neg (not_not.2 new), zero_mul]; exact zero_le
      obtain ⟨s₁, h, c⟩ := step_of_mem C hs (mem_full hr)
      obtain ⟨ap, av⟩ := (full_avoids C N hs hr new).2 (a f)
      simp only [ind_pos new, one_mul]
      exact ahead_step hs h c ap av
    rw [mean_add_const, mean_sum, ind_pos f, one_mul]
    refine add_le_add_left (sum_le_sum fun id _ => ?_) _
    by_cases k : ∃ τ, Aims C s.1.1.1 s.1.1.2.1 id τ
    · obtain ⟨τ, k⟩ := k
      obtain ⟨gap, listed, settled, -⟩ := k.facts hs
      simp only [risks_eq k, full, mean_map]
      exact (ok_upper C N Qa Qr x hs).risk (a f) settled listed gap
    · simp only [risks, dif_neg k]
      exact mean_le _ fun r _ => mul_le_of_le_one_left' (ind_le_one _)
  · rw [ind_and]
    refine mul_le_mul_right ?_ _
    by_cases w : Weak C s.1.1
    · obtain ⟨id, τ, r, k, b, c⟩ := w
      refine (ind_le_one _).trans (le_trans ?_ ((single_le_sum (fun _ _ => zero_le) (k.facts hs).2.2.2.1).trans le_self_add))
      rw [risks_eq k, risk, if_pos ⟨r, b⟩, ind_pos ⟨r, b, c⟩]
    · rw [ind_neg w]; exact zero_le
  · rw [div_eq_mul_inv, show ((prime : ℝ≥0∞) ^ 3)⁻¹ = chance by unfold chance; rfl]
    simp [ahead, start]

end Glaze.Game.Hybrid.Links

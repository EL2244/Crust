import MoulinUnaided.Statement.Tosses
import Ml87.Glaze.Common.Tools.Mean
-- A copy of `MoulinUnaided.Proof.EngineWire.MidToss`, cut to what is used here, with no constant changed.
/-! # What the calls of the ideal tosses leave as it is -/
noncomputable section
namespace MoulinUnaided.EngineWire.Tosses
open Common Classical Function
variable {P : Plan} {z z' : State P}

def Keeps (z z' : State P) : Prop := z'.vowed = z.vowed ∧ z'.opened = z.opened ∧ z'.done = z.done
theorem Keeps.trans {z'' : State P} (h : Keeps z z') (h' : Keeps z' z'') : Keeps z z'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩
theorem keeps_hash {x : Hash P} {r} (h : r ∈ (hash x z).support) : Keeps z r.2 := by
  cases x <;> obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h <;> exact ⟨rfl, rfl, rfl⟩
theorem keeps_total {s k o} : ∀ {l m} {z : State P} {r}, r ∈ (total s k o l m z).support → Keeps z r.2
  | [], _, _, _, h => by cases (PMF.mem_support_pure_iff ..).1 h; exact ⟨rfl, rfl, rfl⟩
  | j :: l, m, z, r, h => by
    obtain ⟨y, hy, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    dsimp only at h
    split_ifs at h
    · exact (keeps_hash hy).trans (keeps_total h)
    · cases (PMF.mem_support_pure_iff ..).1 h; exact keeps_hash hy
theorem keeps_expand {s m r} (h : r ∈ (expand s m z).support) : Keeps z r.2 := by
  obtain ⟨y, hy, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  split_ifs at h
  · obtain ⟨y', hy', rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    exact (keeps_hash hy).trans (keeps_hash hy')
  · cases (PMF.mem_support_pure_iff ..).1 h; exact keeps_hash hy
theorem mem_reading {s k o r} (h : r ∈ (host false (.read s k o) z).support) :
    Keeps z r.2 ∧ ∀ v, z.done s = some (k, v) → ∀ v' ∈ r.1, v' = v := by
  obtain ⟨⟨m, y⟩, hy, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  have ky := keeps_total hy
  dsimp only at h ky
  rcases m with _ | m
  · cases (PMF.mem_support_pure_iff ..).1 h; exact ⟨ky, fun _ _ => nofun⟩
  rcases e : y.done s with _ | ⟨k', v⟩ <;> simp only [e] at h
  · exact ⟨ky.trans (keeps_expand h), fun v e' => by rw [← ky.2.2, e] at e'; cases e'⟩
  split_ifs at h with c
  · cases (PMF.mem_support_pure_iff ..).1 h
    exact ⟨ky, fun v e' v' h => by rw [← ky.2.2, e] at e'; cases e'; cases h; rfl⟩
  · exact ⟨ky.trans (keeps_expand h), fun v e' => by rw [← ky.2.2, e] at e'; cases e'; exact absurd rfl c⟩
theorem mem_commit {s j r} (h : r ∈ (host false (.commit s j) z).support) : r.2.opened = z.opened ∧ r.2.done = z.done ∧
    (∀ x v, z.vowed x = some v → r.2.vowed x = some v) ∧ (∃ o, r.2.vowed (s, j) = some (r.1, o)) ∧
    ∀ x c o, r.2.vowed x = some (c, o) → z.vowed x = some (c, o) ∨ (o = none ↔ x.2 ∈ P.late x.1) := by
  rcases e : z.vowed (s, j) with _ | v <;> simp only [host, e] at h
  swap
  · cases (PMF.mem_support_pure_iff ..).1 h
    exact ⟨rfl, rfl, fun _ _ => id, ⟨_, e⟩, fun _ _ _ => .inl⟩
  have key (c o) (ho : o = none ↔ j ∈ P.late s) : (∀ x v, z.vowed x = some v → update z.vowed (s, j) (some (c, o)) x = some v) ∧
      (∃ o', update z.vowed (s, j) (some (c, o)) (s, j) = some (c, o')) ∧ ∀ x c' o', update z.vowed (s, j) (some (c, o)) x = some (c', o') →
        z.vowed x = some (c', o') ∨ (o' = none ↔ x.2 ∈ P.late x.1) := by
    refine ⟨fun x v h => by rw [update_of_ne fun c => by simp [c, e] at h, h], ⟨o, by simp⟩, fun x c' o' h => ?_⟩
    by_cases c : x = (s, j)
    · subst c; simp only [update_self, Option.some.injEq, Prod.mk.injEq] at h; exact .inr (h.2 ▸ ho)
    · exact .inl (by rwa [update_of_ne c] at h)
  by_cases c : j ∈ P.late s <;> simp only [c, not_true, not_false_eq_true, or_true, or_false, if_true, if_false] at h
  swap
  · simp only [vow, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    obtain ⟨_, -, _, -, y, hy, rfl⟩ := h
    exact ⟨(keeps_hash hy).2.1, (keeps_hash hy).2.2, key _ _ (by simpa using c)⟩
  · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    exact ⟨rfl, rfl, key _ _ (by simpa using c)⟩
theorem mem_reveal {s j k r} (hz : ∀ c, z.vowed (s, j) ≠ some (c, none)) (h : r ∈ (host false (.reveal s j k) z).support) : r.2 = z := by
  rcases e : z.vowed (s, j) with _ | ⟨c, _ | o⟩ <;> simp only [host, e] at h
  exacts [by cases (PMF.mem_support_pure_iff ..).1 h; rfl, absurd e (hz c), by cases (PMF.mem_support_pure_iff ..).1 h; rfl]
/-- This opening is the last one on the view `k`. -/
def IsLast (z : State P) (s : P.S) (j : P.Id) (k : P.κ) (c : P.Fp × P.W) : Prop :=
  ∀ i ∈ P.late s, if i = j then c = P.list s k i else z.opened (s, i) = some k ∧ (z.vowed (s, i)).map (·.1) = some (P.list s k i)
theorem mem_opening {s j k c v u r} (h : r ∈ (opening s j k c v u z).support) :
    r.2.vowed = update z.vowed (s, j) (some (c, some r.1)) ∧ r.2.opened = update z.opened (s, j) (some k) ∧
    r.2.done = if IsLast z s j k c then update z.done s (some (k, v, if P.seeded s then u else default)) else z.done := by
  simp only [opening, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
  obtain ⟨o, -, pad, -, rfl⟩ := h
  have : (∀ i ∈ P.late s, update z.opened (s, j) (some k) (s, i) = some k ∧
      (update z.vowed (s, j) (some (c, some o)) (s, i)).map (·.1) = some (P.list s k i)) ↔ IsLast z s j k c :=
    forall₂_congr fun i _ => by by_cases e : i = j <;> simp [e]
  dsimp only
  by_cases l : IsLast z s j k c
  · rw [if_pos (this.2 l), if_pos l]; exact ⟨rfl, rfl, rfl⟩
  · rw [if_neg (mt this.1 l), if_neg l]; exact ⟨rfl, rfl, rfl⟩
theorem mem_opening' {s j k c v u r} (h : r ∈ (opening s j k c v u z).support) :
    (r.2.vowed (s, j) = some (c, some r.1) ∧ ∀ p ≠ (s, j), r.2.vowed p = z.vowed p) ∧
    (r.2.opened (s, j) = some k ∧ ∀ p ≠ (s, j), r.2.opened p = z.opened p) ∧
    (IsLast z s j k c → r.2.done s = some (k, v, if P.seeded s then u else default)) ∧
    ∀ p, (IsLast z s j k c → p ≠ s) → r.2.done p = z.done p := by
  obtain ⟨h1, h2, h3⟩ := mem_opening h
  rw [h1, h2, h3]
  refine ⟨⟨by simp, fun p e => by simp [e]⟩, ⟨by simp, fun p e => by simp [e]⟩, fun l => by simp [l], fun p e => ?_⟩
  split_ifs with l
  exacts [by simp [e l], by simp [e l], rfl]
end MoulinUnaided.EngineWire.Tosses

import Graupel.Keygen.Quantum.Statement.Tosses
import MoulinUnaided.Proof.EngineWire.MidToss
import Common.Tools.Prog
/-! # What the calls of the ideal tosses leave as it is, at fixed private functions -/
noncomputable section
namespace MoulinUnaided.EngineWire.Tosses.Lifted
open Common Classical Function
section
variable {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z)
theorem fixed_seq (p : Prog Z V α) (f : α → Prog Z V β) : fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact ih _
theorem fixed_sampled (μ : PMF α) (f : α → Prog Z V β) : fixed g (sample μ >>= f) = μ.bind fun a => fixed g (f a) := rfl
variable {g}
theorem mem_seq {p : Prog Z V α} {f : α → Prog Z V β} {r} (h : r ∈ (fixed g (p >>= f)).support) : ∃ a, r ∈ (fixed g (f a)).support := by
  rw [fixed_seq] at h
  obtain ⟨a, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  exact ⟨a, h⟩
theorem mem_pure {a r : α} (h : r ∈ (fixed g (pure a : Prog Z V α)).support) : r = a := (PMF.mem_support_pure_iff ..).1 h
theorem mem_map {p : Prog Z V α} {f : α → β} {r} (h : r ∈ (fixed g (f <$> p)).support) : ∃ a, r = f a :=
  let ⟨a, h⟩ := mem_seq (f := fun a => pure (f a)) h; ⟨a, mem_pure h⟩
end
variable {P : Plan} (g : (c : Cell P) → c.Ans) {z : State P}
/-- The ideal host and the late opening, as distributions. -/
def hostAt (x : Call P) (z : State P) : PMF (x.Ans × State P) := fixed g (ideal x z)
def openAt (s : P.S) (j : P.Id) (k : P.κ) (c : P.Fp × P.W) (v : P.V) (u : P.U) (z : State P) : PMF (P.Rnd × State P) :=
  fixed g (opening s j k c v u z)
variable {g}
theorem hostAt_late {s j k c} (hv : z.vowed (s, j) = some (c, none)) :
    hostAt g (.reveal s j k) z = P.μ.bind fun v => P.ν.bind fun u => openAt g s j k c v u z := by
  simp only [hostAt, ideal, hv]; rfl
theorem openAt_unseeded {s : P.S} (h : ¬ P.seeded s) (j k c v u u' z) : openAt g s j k c v u z = openAt g s j k c v u' z := by
  simp only [openAt, opening, if_neg h]
theorem keeps_G {x r} (h : r ∈ (hostAt g (.G x) z).support) : Keeps z r.2 := by
  obtain ⟨a, rfl⟩ := mem_map h; exact ⟨rfl, rfl, rfl⟩
theorem mem_reading {s k o r} (h : r ∈ (hostAt g (.read s k o) z).support) :
    Keeps z r.2 ∧ ∀ v, z.done s = some (k, v) → ∀ v' ∈ r.1, v' = v := by
  obtain ⟨m, h⟩ := mem_seq h
  rcases m with _ | m
  · cases mem_pure h; exact ⟨⟨rfl, rfl, rfl⟩, fun _ _ => nofun⟩
  rcases e : z.done s with _ | ⟨k', v⟩ <;> simp only [e] at h
  · obtain ⟨a, rfl⟩ := mem_map h; exact ⟨⟨rfl, rfl, rfl⟩, nofun⟩
  split_ifs at h with c
  · cases mem_pure h
    exact ⟨⟨rfl, rfl, rfl⟩, fun v e' v' h => by cases e'; cases h; rfl⟩
  · obtain ⟨a, rfl⟩ := mem_map h
    exact ⟨⟨rfl, rfl, rfl⟩, fun v e' => by cases e'; exact absurd rfl c⟩
theorem mem_commit {s j r} (h : r ∈ (hostAt g (.commit s j) z).support) : r.2.opened = z.opened ∧ r.2.done = z.done ∧
    (∀ x v, z.vowed x = some v → r.2.vowed x = some v) ∧ (∃ o, r.2.vowed (s, j) = some (r.1, o)) ∧
    ∀ x c o, r.2.vowed x = some (c, o) → z.vowed x = some (c, o) ∨ (o = none ↔ x.2 ∈ P.late x.1) := by
  rcases e : z.vowed (s, j) with _ | v <;> simp only [hostAt, ideal, e] at h
  swap
  · cases mem_pure h
    exact ⟨rfl, rfl, fun _ _ => id, ⟨_, e⟩, fun _ _ _ => .inl⟩
  have key (c o) (ho : o = none ↔ j ∈ P.late s) : (∀ x v, z.vowed x = some v → update z.vowed (s, j) (some (c, o)) x = some v) ∧
      (∃ o', update z.vowed (s, j) (some (c, o)) (s, j) = some (c, o')) ∧ ∀ x c' o', update z.vowed (s, j) (some (c, o)) x = some (c', o') →
        z.vowed x = some (c', o') ∨ (o' = none ↔ x.2 ∈ P.late x.1) := by
    refine ⟨fun x v h => by rw [update_of_ne fun c => by simp [c, e] at h, h], ⟨o, by simp⟩, fun x c' o' h => ?_⟩
    by_cases c : x = (s, j)
    · subst c; simp only [update_self, Option.some.injEq, Prod.mk.injEq] at h; exact .inr (h.2 ▸ ho)
    · exact .inl (by rwa [update_of_ne c] at h)
  split_ifs at h with c
  · obtain ⟨_, rfl⟩ := mem_map h
    exact ⟨rfl, rfl, key _ _ (by simpa using c)⟩
  · obtain ⟨_, h⟩ := mem_seq h
    obtain ⟨_, h⟩ := mem_seq h
    obtain ⟨_, h⟩ := mem_seq h
    cases mem_pure h
    exact ⟨rfl, rfl, key _ _ (by simpa using c)⟩
theorem mem_reveal {s j k r} (hz : ∀ c, z.vowed (s, j) ≠ some (c, none)) (h : r ∈ (hostAt g (.reveal s j k) z).support) : r.2 = z := by
  rcases e : z.vowed (s, j) with _ | ⟨c, _ | o⟩ <;> simp only [hostAt, ideal, e] at h
  exacts [by cases mem_pure h; rfl, absurd e (hz c), by cases mem_pure h; rfl]
theorem mem_opening {s j k c v u r} (h : r ∈ (openAt g s j k c v u z).support) :
    r.2.vowed = update z.vowed (s, j) (some (c, some r.1)) ∧ r.2.opened = update z.opened (s, j) (some k) ∧
    r.2.done = if IsLast z s j k c then update z.done s (some (k, v, if P.seeded s then u else default)) else z.done := by
  obtain ⟨o, h⟩ := mem_seq h
  obtain ⟨pad, h⟩ := mem_seq h
  have : (∀ i ∈ P.late s, update z.opened (s, j) (some k) (s, i) = some k ∧
      (update z.vowed (s, j) (some (c, some o)) (s, i)).map (·.1) = some (P.list s k i)) ↔ IsLast z s j k c :=
    forall₂_congr fun i _ => by by_cases e : i = j <;> simp [e]
  dsimp only at h
  by_cases l : IsLast z s j k c
  · rw [if_pos (this.2 l)] at h
    obtain ⟨m, h⟩ := mem_seq h
    cases mem_pure h
    rw [if_pos l]; exact ⟨rfl, rfl, rfl⟩
  · rw [if_neg (mt this.1 l)] at h
    cases mem_pure h
    rw [if_neg l]; exact ⟨rfl, rfl, rfl⟩
theorem mem_opening' {s j k c v u r} (h : r ∈ (openAt g s j k c v u z).support) :
    (r.2.vowed (s, j) = some (c, some r.1) ∧ ∀ p ≠ (s, j), r.2.vowed p = z.vowed p) ∧
    (r.2.opened (s, j) = some k ∧ ∀ p ≠ (s, j), r.2.opened p = z.opened p) ∧
    (IsLast z s j k c → r.2.done s = some (k, v, if P.seeded s then u else default)) ∧
    ∀ p, (IsLast z s j k c → p ≠ s) → r.2.done p = z.done p := by
  obtain ⟨h1, h2, h3⟩ := mem_opening h
  rw [h1, h2, h3]
  refine ⟨⟨by simp, fun p e => by simp [e]⟩, ⟨by simp, fun p e => by simp [e]⟩, fun l => by simp [l], fun p e => ?_⟩
  split_ifs with l
  exacts [by simp [e l], by simp [e l], rfl]
end MoulinUnaided.EngineWire.Tosses.Lifted

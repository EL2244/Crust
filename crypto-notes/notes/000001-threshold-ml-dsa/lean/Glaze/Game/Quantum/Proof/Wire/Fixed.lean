import Glaze.Game.Quantum.Proof.Wire.Plan
/-! # At fixed tables, the ideal host on a source has what the later steps read -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing
open Common Common.Hop Classical Function
open MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses
variable {P : Plan} {Z β γ : Type} {V : Z → Type} {σ : Source P V} {g : (z : Z) → V z}

namespace AtTables
theorem mem_bind {p : Prog Z V β} {f : β → Prog Z V γ} {r} (h : r ∈ (fixed g (p >>= f)).support) :
    ∃ a ∈ (fixed g p).support, r ∈ (fixed g (f a)).support := by
  rw [fixed_bind] at h; exact (PMF.mem_support_bind_iff ..).1 h
theorem mem_pure {a r : β} (h : r ∈ (fixed g (pure a : Prog Z V β)).support) : r = a := (PMF.mem_support_pure_iff ..).1 h
theorem mem_map {p : Prog Z V β} {f : β → γ} {r} (h : r ∈ (fixed g (f <$> p)).support) : ∃ a ∈ (fixed g p).support, r = f a := by
  rw [← bind_pure_comp] at h
  obtain ⟨a, ha, h⟩ := mem_bind h
  exact ⟨a, ha, mem_pure h⟩
theorem settles_iff (z : State P) (s j k c r pad) : Settles (shown z s j k c r pad) s k ↔ IsLast z s j k c :=
  forall₂_congr fun i _ => by by_cases e : i = j <;> simp [shown, e]
theorem reading {s k o} {z : State P} {r} (h : r ∈ (fixed g (host σ false (.read s k o) z)).support) :
    Tosses.Keeps z r.2 ∧ ∀ v, z.done s = some (k, v) → ∀ v' ∈ r.1, v' = v := by
  obtain ⟨a, ha, rfl⟩ := mem_map h
  refine ⟨⟨rfl, rfl, rfl⟩, fun v e v' hv => ?_⟩
  obtain ⟨m, -, ha⟩ := mem_bind ha
  rw [e] at ha
  rcases m with _ | m
  · cases mem_pure ha; cases hv
  · dsimp only at ha
    rw [if_pos rfl] at ha
    cases mem_pure ha; cases hv; rfl
theorem commit {s j} {z : State P} {r} (h : r ∈ (fixed g (host σ false (.commit s j) z)).support) : r.2.opened = z.opened ∧ r.2.done = z.done ∧
    (∀ x v, z.vowed x = some v → r.2.vowed x = some v) ∧ (∃ o, r.2.vowed (s, j) = some (r.1, o)) ∧
    ∀ x c o, r.2.vowed x = some (c, o) → z.vowed x = some (c, o) ∨ (o = none ↔ x.2 ∈ P.late x.1) := by
  rcases e : z.vowed (s, j) with _ | v <;> simp only [host, e] at h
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
  by_cases c : j ∈ P.late s
  · rw [if_neg (by simpa using c)] at h
    obtain ⟨_, -, rfl⟩ := mem_map h
    exact ⟨rfl, rfl, key _ _ (by simpa using c)⟩
  · rw [if_pos (.inr c)] at h
    obtain ⟨_, -, h⟩ := mem_bind h
    obtain ⟨_, -, h⟩ := mem_bind h
    obtain ⟨_, -, h⟩ := mem_bind h
    cases mem_pure h
    exact ⟨rfl, rfl, key _ _ (by simpa using c)⟩
theorem reveal {s j k} {z : State P} {r} (hz : ∀ c, z.vowed (s, j) ≠ some (c, none))
    (h : r ∈ (fixed g (host σ false (.reveal s j k) z)).support) : r.2 = z := by
  rcases e : z.vowed (s, j) with _ | ⟨c, _ | o⟩ <;> simp only [host, e] at h
  exacts [by cases mem_pure h; rfl, absurd e (hz c), by cases mem_pure h; rfl]
theorem opens {s j k c v u} {z : State P} {r} (h : r ∈ (fixed g (opening σ s j k c v u z)).support) :
    r.2.vowed = update z.vowed (s, j) (some (c, some r.1)) ∧ r.2.opened = update z.opened (s, j) (some k) ∧
    r.2.done = if IsLast z s j k c then update z.done s (some (k, v, if P.seeded s then u else default)) else z.done := by
  obtain ⟨o, -, h⟩ := mem_bind h
  obtain ⟨pad, -, h⟩ := mem_bind h
  dsimp only at h
  by_cases l : IsLast z s j k c
  · rw [if_pos ((settles_iff ..).2 l)] at h
    obtain ⟨m, -, h⟩ := mem_bind h
    cases mem_pure h
    rw [if_pos l]; exact ⟨rfl, rfl, rfl⟩
  · rw [if_neg (mt (settles_iff ..).1 l)] at h
    cases mem_pure h
    rw [if_neg l]; exact ⟨rfl, rfl, rfl⟩
/-- The ideal host at the tables g. -/
@[reducible] def tosserAt (σ : Source P V) (g : (z : Z) → V z) : Anew.Tosser P where
  host x z := fixed g (host σ false x z)
  opening s j k c v u z := fixed g (opening σ s j k c v u z)
  late e := by simp only [host, e]; rfl
  hash h := by obtain ⟨a, -, rfl⟩ := mem_map h; exact ⟨rfl, rfl, rfl⟩
  reading := reading
  commit := commit
  reveal := reveal
  opens := opens
  unseeded h j k c v u u' z := by simp only [opening, h, false_and, if_false]
end AtTables
theorem fixesHost : Fixes := fun _ _ _ σ g => ⟨AtTables.tosserAt σ g, fun _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
end Glaze.Game.Quantum.Tossing

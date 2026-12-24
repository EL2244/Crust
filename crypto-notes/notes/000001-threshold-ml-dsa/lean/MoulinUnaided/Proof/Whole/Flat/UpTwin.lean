import Common.Hops.Proof.LawVia
import MoulinUnaided.Proof.Whole.Flat.UpBase
open Common.Hop MoulinUnaided.Box
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
variable {G : Setup} {β γ : Type} {O : (z : Ora) → z.Ans}

def Sure (O : (z : Ora) → z.Ans) (p : X β) : Prop := ∃ a, fixed O p = .pure a
theorem Sure.bind {p : X β} {f : β → X γ} (h : Sure O p) (hf : ∀ a, Sure O (f a)) : Sure O (p >>= f) :=
  let ⟨a, e⟩ := h; let ⟨b, e'⟩ := hf a; ⟨b, by rw [fixed_bind, e, PMF.pure_bind, e']⟩
theorem sure_pure (a : β) : Sure O (pure a) := ⟨a, rfl⟩
theorem Sure.map {p : X β} (h : Sure O p) (f : β → γ) : Sure O (f <$> p) := h.bind fun _ => sure_pure _
theorem sure_call (z : Ora) : Sure O (call z) := ⟨_, rfl⟩
theorem sure_each {n : ℕ} {p : Fin n → X β} (h : ∀ i, Sure O (p i)) : Sure O (each n p) := by
  induction n with
  | zero => exact sure_pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => sure_pure _
theorem sure_digest (k m) : Sure O (digest Box.hash k m) := (sure_call _).bind fun _ => (sure_call _).bind fun _ => sure_pure _
theorem sure_steer (r A mu wt) : Sure O (Moulin.Proof.pickOffset r Box.hash A mu wt) :=
  (sure_each fun _ => (sure_call _).map _).bind fun _ => (sure_each fun _ => (sure_call _).map _).bind fun _ => sure_pure _

def Twin (O : (z : Ora) → z.Ans) (p p' : X (Option (Msg × State G))) (P : Msg → State G → State G → Prop) : Prop :=
  (fixed O p = .pure none ∧ fixed O p' = .pure none) ∨
    ∃ m a b, fixed O p = .pure (some (m, a)) ∧ fixed O p' = .pure (some (m, b)) ∧ P m a b
variable {P : Msg → State G → State G → Prop}
theorem twin_none : Twin O (pure none) (pure none) P := .inl ⟨rfl, rfl⟩
theorem twin_some {m a b} (h : P m a b) : Twin O (pure (some (m, a))) (pure (some (m, b))) P := .inr ⟨m, a, b, rfl, rfl, h⟩
theorem twin_if {c c' : Prop} {d : Decidable c} {d' : Decidable c'} {p p'} (e : c' ↔ c) (h : c → Twin O p p' P) :
    Twin O (@ite _ c d p (pure none)) (@ite _ c' d' p' (pure none)) P := by
  by_cases hc : c
  exacts [by rw [if_pos hc, if_pos (e.2 hc)]; exact h hc, by rw [if_neg hc, if_neg (mt e.1 hc)]; exact twin_none]
theorem twin_test {c c' : Prop} {d : Decidable c} {d' : Decidable c'} {m a b} (e : c' ↔ c) (h : c → P m a b) :
    Twin O (pure (@ite _ c d (some (m, a)) none)) (pure (@ite _ c' d' (some (m, b)) none)) P := by
  by_cases hc : c
  exacts [by rw [if_pos hc, if_pos (e.2 hc)]; exact twin_some (h hc), by rw [if_neg hc, if_neg (mt e.1 hc)]; exact twin_none]
theorem twin_bind {p : X β} {f f' : β → X (Option (Msg × State G))} (h : Sure O p) (k : ∀ a, Twin O (f a) (f' a) P) :
    Twin O (p >>= f) (p >>= f') P := by
  obtain ⟨a, e⟩ := h
  simpa only [Twin, fixed_bind, e, PMF.pure_bind] using k a
theorem Twin.tried {p p'} (h : Twin O p p' P) (z z' : State G) : (fixed O (z.tried p) = .pure (none, z) ∧ fixed O (z'.tried p') = .pure (none, z')) ∨
    ∃ m a b, fixed O (z.tried p) = .pure (some m, a) ∧ fixed O (z'.tried p') = .pure (some m, b) ∧ P m a b := by
  simp only [State.tried, fixed_map]
  rcases h with ⟨e, e'⟩ | ⟨m, a, b, e, e', h⟩
  · exact .inl ⟨by rw [e, PMF.pure_map]; rfl, by rw [e', PMF.pure_map]; rfl⟩
  · exact .inr ⟨m, a, b, by rw [e, PMF.pure_map]; rfl, by rw [e', PMF.pure_map]; rfl, h⟩

variable {gs : Gates G} {r : ℕ} {g : Passed G} {relay : Bool} {must : Prop} {z z₁ : State G}
theorem grew_none (e : z₁.tags = z.tags) (e' : z₁.stored = z.stored) (h : ¬ must) : Grew gs r relay must z z₁ :=
  ⟨[], e, fun m => (h m).elim, nofun, by simp [e']⟩
theorem grew_tag (hg : gs[r]? = some g) {j L v} (e : z₁.tags = (j, r, L, v) :: z.tags) (e' : z₁.stored = z.stored)
    (h : g.makes → L.length ≠ 7) : Grew gs r false must z z₁ :=
  ⟨[(j, r, L, v)], e, fun _ => nofun, by simp, by rw [e', if_neg]; simpa [hg] using h⟩
theorem grew_store (hg : gs[r]? = some g) {j L v key} (e : z₁.tags = (j, r, L, v) :: z.tags) (e' : z₁.stored = (j, key) :: z.stored)
    (k : key.run = r) (h : relay ∨ g.makes ∧ L.length = 7) : Grew gs r relay must z z₁ :=
  ⟨[(j, r, L, v)], e, fun _ => nofun, by simp, by rw [e', if_pos (by simpa [hg] using h), List.map_cons, k]⟩
theorem waved_none (e : z₁.requests.map (·.run) = z.requests.map (·.run)) (e' : z₁.met = z.met) : Waved r none z z₁ := ⟨by simp [e], by simp [e']⟩
end MoulinUnaided.Whole.Marking.Spot

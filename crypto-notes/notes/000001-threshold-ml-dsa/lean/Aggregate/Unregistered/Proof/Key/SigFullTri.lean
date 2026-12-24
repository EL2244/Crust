import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Statement.Bits
import Aggregate.Circuit.Statement.Nibbles
import Aggregate.Outer.Statement.Rounds

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.SigFull

abbrev Bits := ℕ → ℕ → Prop

def Agree (K : Bits) (z z' : ℕ → W) : Prop := ∀ j s, K j s → (z j).getLsbD s = (z' j).getLsbD s

theorem Agree.mono {K K' : Bits} (h : ∀ j s, K j s → K' j s) {z z' : ℕ → W} (a : Agree K' z z') : Agree K z z' :=
  fun j s k => a j s (h j s k)

structure Tri (K K' : Bits) (P : (ℕ → W) → Prop) : Prop where
  le : ∀ j s, K j s → K' j s
  ext : ∀ z, ∃ z', Agree (fun j s => K j s ∨ ¬ K' j s) z z' ∧ P z'
  dep : ∀ z z', Agree K' z z' → P z → P z'
  uniq : ∀ z z', Agree K z z' → P z → P z' → Agree K' z z'

theorem Tri.refl (K : Bits) : Tri K K fun _ => True :=
  ⟨fun _ _ h => h, fun z => ⟨z, fun _ _ _ => rfl, trivial⟩, fun _ _ _ h => h, fun _ _ h _ _ => h⟩

theorem Tri.comp {K K' K'' : Bits} {P Q : (ℕ → W) → Prop} (h : Tri K K' P) (g : Tri K' K'' Q) :
    Tri K K'' fun z => P z ∧ Q z where
  le j s k := g.le j s (h.le j s k)
  ext z := by
    obtain ⟨z1, a1, p1⟩ := h.ext z
    obtain ⟨z2, a2, q2⟩ := g.ext z1
    refine ⟨z2, fun j s k => ?_, h.dep z1 z2 (fun j s k => a2 j s (Or.inl k)) p1, q2⟩
    rcases k with k | k
    · rw [a1 j s (Or.inl k), a2 j s (Or.inl (h.le j s k))]
    · rw [a1 j s (Or.inr fun k' => k (g.le j s k')), a2 j s (Or.inr k)]
  dep z z' a p := ⟨h.dep z z' (a.mono g.le) p.1, g.dep z z' a p.2⟩
  uniq z z' a p p' := g.uniq z z' (h.uniq z z' a p.1 p'.1) p.2 p'.2

theorem Tri.congr {K K' : Bits} {P Q : (ℕ → W) → Prop} (h : Tri K K' P) (e : ∀ z, P z ↔ Q z) : Tri K K' Q := by
  rw [← show P = Q from funext fun z => propext (e z)]; exact h

theorem Tri.cast {K K' L L' : Bits} {P : (ℕ → W) → Prop} (h : Tri K K' P) (e : ∀ j s, K j s ↔ L j s)
    (e' : ∀ j s, K' j s ↔ L' j s) : Tri L L' P := by
  rw [← show K = L from funext fun j => funext fun s => propext (e j s),
    ← show K' = L' from funext fun j => funext fun s => propext (e' j s)]
  exact h

open Classical in
theorem tri_def (K T : Bits) (F : (ℕ → W) → ℕ → W) (hT : ∀ j s, T j s → ¬ K j s)
    (hF : ∀ z z', Agree K z z' → Agree T (F z) (F z')) :
    Tri K (fun j s => K j s ∨ T j s) fun z => Agree T z (F z) where
  le j s k := Or.inl k
  ext z := by
    let z' : ℕ → W := fun j => BitVec.ofFnLE fun s : Fin 64 => if T j s then (F z j).getLsbD s else (z j).getLsbD s
    have hb : ∀ j s, (z' j).getLsbD s = if T j s then (F z j).getLsbD s else (z j).getLsbD s := by
      intro j s
      by_cases hs : s < 64
      · simp only [z']; rw [BitVec.getLsbD_ofFnLE, dif_pos hs]
      · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge (F z j) _ (by omega),
          BitVec.getLsbD_of_ge (z j) _ (by omega), ite_self]
    have hn : ∀ j s, ¬ T j s → (z j).getLsbD s = (z' j).getLsbD s := fun j s t => by rw [hb, if_neg t]
    refine ⟨z', fun j s k => hn j s fun t => ?_, fun j s t => ?_⟩
    · rcases k with k | k
      · exact hT j s t k
      · exact k (Or.inr t)
    · rw [hb, if_pos t]
      exact hF z z' (fun j s k => hn j s fun t => hT j s t k) j s t
  dep z z' a p j s t := by
    rw [← a j s (Or.inr t), p j s t]
    exact hF z z' (a.mono fun _ _ k => Or.inl k) j s t
  uniq z z' a p p' j s k := by
    rcases k with k | t
    · exact a j s k
    · rw [p j s t, p' j s t]; exact hF z z' a j s t

end Aggregate.Circuit.Unregistered.SigFull

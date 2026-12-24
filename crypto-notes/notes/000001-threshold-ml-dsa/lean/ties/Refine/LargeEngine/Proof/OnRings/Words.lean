import Refine.LargeEngine.Proof.Chk
/-! # Planes that change in some lanes -/
noncomputable section
namespace Refine.LargeEngine.Proof.OnRings
open Aeneas Aeneas.Std Rust Finset Refine.SeedEngine
open large_engine.base (Ring Planes)
variable {ρ : Ring} {ty : UScalarTy} {l r : List (UScalar ty)}

theorem le_words (ρ : Ring) (n : ℕ) : n ≤ per ρ * wordsFor ρ n := by cases ρ <;> simp only [per, wordsFor] <;> omega
theorem lane_past {i : ℕ} (h : per ρ * l.length ≤ i) : lane ρ l i = 0 := by
  have z (k : ℕ) (hk : l.length ≤ k) : (nats l).getD k 0 = 0 := List.getD_eq_default _ _ (by simpa [nats] using hk)
  cases ρ <;> simp only [per] at h <;> simp only [lane]
  · rw [z _ (by omega)]; simp
  all_goals exact z _ (by omega)
theorem lane_zero (h : Reduced ρ l) {i : ℕ} (e : see ρ l i = 0) : lane ρ l i = 0 := by
  have := lane_of_see h (x := 0) (e.trans Int.cast_zero.symm)
  simpa using this
theorem room {count : ℕ} {f : ℕ → ℤ} (p : Plane ρ count l f) : count ≤ per ρ * l.length := p.length ▸ le_words ρ count
theorem see_outside {count : ℕ} {f : ℕ → ℤ} (p : Plane ρ count l f) {i : ℕ} (h : count ≤ i) : see ρ l i = 0 := by
  rw [see, p.outside i h, Nat.cast_zero]
/-- A plane to which d is added. -/
theorem plane_add {count : ℕ} {f g : ℕ → ℤ} {d : ℕ → ZMod (size ρ)} (p : Plane ρ count l f) (b : Became ρ l r fun i => see ρ l i + d i)
    (inside : ∀ i < count, (f i : ZMod (size ρ)) + d i = g i) (outside : ∀ i, count ≤ i → d i = 0) : Plane ρ count r g := by
  refine ⟨b.1.trans p.length, b.2.1, fun i hi => ?_, fun i hi => ?_⟩
  · exact (b.2.2 i (hi.trans_le (room p))).trans (by dsimp only; rw [p.inside i hi, inside i hi])
  · by_cases c : i < per ρ * l.length
    · exact lane_zero b.2.1 ((b.2.2 i c).trans (by dsimp only; rw [see_outside p hi, outside i hi, add_zero]))
    · exact lane_past (by rw [b.1]; omega)
theorem plane_congr {count : ℕ} {f g : ℕ → ℤ} (p : Plane ρ count l f) (e : ∀ i < count, (f i : ZMod (size ρ)) = g i) : Plane ρ count l g :=
  ⟨p.length, p.reduced, fun i hi => (p.inside i hi).trans (e i hi), p.outside⟩
theorem holds_congr {Self : Type} {x : Planes Self (UScalar ty)} {g k : Grid} (h : Holds ρ x g) (p : g.planes = k.planes) (c : g.count = k.count)
    (e : ∀ a < g.planes, ∀ i < g.count, (g.val a i : ZMod (size ρ)) = k.val a i) : Holds ρ x k :=
  ⟨h.planes.trans p, h.count.trans c, p ▸ c ▸ h.caps, p ▸ c ▸ h.length, fun a ha => c ▸ plane_congr (h.plane a (p ▸ ha)) (e a (p ▸ ha))⟩
theorem one_plane {Self : Type} {x : Planes Self (UScalar ty)} {g : Grid} (h : Holds ρ x g) (p : g.planes = 1) :
    Plane ρ g.count x.data.val (g.val 0) := by
  have := h.plane 0 (by omega)
  rwa [zero_mul, List.drop_zero, List.take_of_length_le (by rw [h.length, p, one_mul])] at this

/-- The list holds the elements f 0, ..., f (n - 1). -/
def Lists {L R : Type} (one : L → R → Prop) (l : List L) (n : ℕ) (f : ℕ → R) : Prop := l.length = n ∧ ∀ j (h : j < l.length), one l[j] (f j)
section
variable {L R : Type} {one : L → R → Prop} {l : List L} {n : ℕ} {f g : ℕ → R}
theorem Lists.get (h : Lists one l n f) {j : ℕ} {a : L} {p : j < l.length} (e : a = l[j]) : one a (f j) := e ▸ h.2 j p
theorem Lists.congr (h : Lists one l n f) (e : ∀ j < n, f j = g j) : Lists one l n g := ⟨h.1, fun j hj => e j (h.1 ▸ hj) ▸ h.2 j hj⟩
theorem Lists.set (h : Lists one l n f) (i : ℕ) {a : L} {x : R} (ha : one a x) : Lists one (l.set i a) n fun j => if j = i then x else f j := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  rw [List.getElem_set]
  by_cases c : i = j
  · simpa [c] using ha
  · simpa [c, Ne.symm c] using h.2 j (by simpa using hj)
theorem Lists.push (h : Lists one l n f) {a : L} (ha : one a (f n)) : Lists one (l ++ [a]) (n + 1) f := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  by_cases c : j < l.length
  · rw [List.getElem_append_left c]; exact h.2 j c
  · obtain rfl : j = n := by have := h.1; simp at hj; omega
    rw [List.getElem_append_right (by omega)]
    simpa using ha
theorem Lists.same {a : L} {x : R} (ha : one a x) (n : ℕ) : Lists one (List.replicate n a) n fun _ => x := ⟨by simp, fun j hj => by simpa using ha⟩
theorem Lists.forall₂ (h : Lists one l n f) : List.Forall₂ one l ((List.range n).map f) :=
  List.forall₂_of_length_eq_of_get (by simp [h.1]) fun j h1 h2 => by simpa using h.2 j h1
end

end Refine.LargeEngine.Proof.OnRings

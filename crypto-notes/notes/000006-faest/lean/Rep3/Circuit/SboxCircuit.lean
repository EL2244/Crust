import Rep3.Spec.SboxCircuit
import Rep3.Circuit.Sboxes
import Rep3.Circuit.TwoLayers
/-! The gadgets compose, in any layered circuit and with any choice for each layer. -/
namespace Faest.Rep3
variable {κ : Type} [DecidableEq κ] {Γ : Frame} {t t₀ n : Nat}

namespace Sbox
variable {c : Nat → Layer κ} {l : Layer κ} {x : Sec (κ → B8)} {h : κ → Held B8} {v : κ → B8}

theorem holds_directLayer (hl : l.Affine) (ht : t + 4 ≤ Γ.last) (hx : Aff (Γ.At t) x) :
    Holds Γ (directLayer t l x) fun y => Aff (Γ.At (t + 4)) y ∧ y Γ.s = l.eval (x Γ.s) := by
  have a := Aff.mix hl hx.app
  refine (Holds.each fun i _ => holds_direct ht (a i)).bind fun y ⟨yes, no⟩ => .pure ⟨.pi fun i => ?_, funext fun i => ?_⟩
  · by_cases m : i ∈ l.boxes
    · exact (yes i m).1.mono
    · rw [no i m]; exact (a i).mono
  · unfold Layer.eval; split
    next m => exact (yes i m).2
    next m => exact congrFun (no i m) _

theorem holds_maskedLayer (hl : l.Affine) (h₀ : t₀ + 2 ≤ t) (ht : t < Γ.last) (hh : HoldsBytes Γ t₀ t h v) :
    Holds Γ (maskedLayer t₀ t l h) fun h' => HoldsBytes Γ t₀ (t + 1) h' (l.eval v) := by
  have k := hh.onHeld hl
  refine (Holds.each fun i _ => holds_oneRound h₀ ht (k i).1).imp fun y ⟨yes, no⟩ i => ?_
  unfold Layer.eval; split
  next m => exact ⟨(yes i m).1.mono, by rw [(yes i m).2, (k i).2]⟩
  next m => rw [no i m]; exact ⟨(k i).1.mono, (k i).2⟩

theorem holds_maskedLayers (hc : ∀ n, (c n).Affine) (p : List Bool) (h₂ : t₀ + 2 ≤ t) (h₃ : true ∈ p → t₀ + 3 ≤ t)
    (ht : t + p.length ≤ Γ.last) (hh : HoldsBytes Γ t₀ t h (evalLayers c v n)) : Holds Γ (maskedLayers c t₀ p n t h) fun h' =>
      HoldsBytes Γ t₀ (t + p.length) h' (evalLayers c v (n + (p.length + p.count true))) := by
  induction p generalizing n t h with
  | nil => exact .pure hh
  | cons b p ih =>
    rw [List.length_cons] at ht ⊢
    rw [show t + (p.length + 1) = t + 1 + p.length by omega]
    cases b
    · rw [show n + (p.length + 1 + (false :: p).count true) = n + 1 + (p.length + p.count true) by simp; omega]
      exact (holds_maskedLayer (hc n) h₂ (by omega) hh).bind fun _ k => ih (by omega) (by omega) (by omega) k
    · rw [show n + (p.length + 1 + (true :: p).count true) = n + 2 + (p.length + p.count true) by simp; omega]
      exact (Holds.twoLayers (hc n) (hc (n + 1)) (h₃ (.head _)) (by omega) hh).bind fun _ k => ih (by omega) (by omega) (by omega) k

theorem holds_stretch (hc : ∀ n, (c n).Affine) (p : Stretch) (ht : t + p.rounds ≤ Γ.last) (hx : Aff (Γ.At t) x)
    (e : x Γ.s = evalLayers c v n) :
    Holds Γ (stretch c n t x p) fun y => Aff (Γ.At (t + p.rounds)) y ∧ y Γ.s = evalLayers c v (n + p.depth) := by
  cases p with
  | direct => exact (holds_directLayer (hc n) ht hx).imp fun y k => ⟨k.1, by rw [k.2, e]; rfl⟩
  | masked p =>
    simp only [Stretch.rounds, stretch] at ht ⊢
    have hd : 2 ≤ (if true ∈ p then 3 else 2) ∧ (true ∈ p → 3 ≤ if true ∈ p then 3 else 2) := by split <;> simp [*]
    generalize (if true ∈ p then 3 else 2) = d at ht hd
    refine (holds_maskedLayers (v := v) hc p (by omega) (fun m => by have := hd.2 m; omega) (by omega) fun i => ?_).bind fun h k =>
      .pure ⟨.pi fun i => Aff.add (k i).1.m.aff.mono (k i).1.r.mono, funext fun i => (k i).2⟩
    exact ⟨⟨.const _, (hx.app i).mono⟩, by rw [← e]; exact Lean.Grind.AddCommMonoid.zero_add _⟩

theorem holds_stretches (hc : ∀ n, (c n).Affine) (plan : List Stretch) (ht : t + (plan.map Stretch.rounds).sum ≤ Γ.last)
    (hx : Aff (Γ.At t) x) (e : x Γ.s = evalLayers c v n) : Holds Γ (stretches c plan n t x) fun y =>
      Aff (Γ.At (t + (plan.map Stretch.rounds).sum)) y ∧ y Γ.s = evalLayers c v (n + (plan.map Stretch.depth).sum) := by
  induction plan generalizing n t x with
  | nil => exact .pure ⟨hx, e⟩
  | cons p plan ih =>
    simp only [List.map_cons, List.sum_cons, ← Nat.add_assoc] at ht ⊢
    exact (holds_stretch hc p (by omega) hx e).bind fun _ k => ih ht k.1 k.2

end Sbox

theorem Holds.sboxCircuit {c : Nat → Layer κ} {plan : List Stretch} {x : Sec (κ → B8)} (hc : ∀ n, (c n).Affine)
    (ht : t + (plan.map Stretch.rounds).sum ≤ Γ.last) (hx : Aff (Γ.At t) x) : Holds Γ (sboxCircuit c plan t x) fun y =>
      Aff (Γ.At (t + (plan.map Stretch.rounds).sum)) y ∧ y Γ.s = evalLayers c (x Γ.s) (plan.map Stretch.depth).sum :=
  (Sbox.holds_stretches (n := 0) (v := x Γ.s) hc plan ht hx rfl).imp fun _ k => by rwa [Nat.zero_add] at k

end Faest.Rep3

import MoulinMajority.Proof.ByteAudit
import MoulinMajority.Proof.ByteFill
open Common
noncomputable section
namespace MoulinMajority.Byte
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open Moulin.Engine (nth)
variable {h : Bool} {u : Stream} {v : Drawn}

def swap (h : Bool) (u : Stream) (v : Drawn) : Stream :=
  if ¬ u.Spent (modulus h) ∧ ∀ n, v n < modulus h then u.fill (modulus h) v else u
theorem swap_eq (full : ¬ u.Spent (modulus h)) (r : ∀ n, v n < modulus h) : swap h u v = u.fill (modulus h) v := if_pos ⟨full, r⟩
theorem refused_swap (h : Bool) (u : Stream) (v : Drawn) : (swap h u v).refused (modulus h) = u.refused (modulus h) := by
  by_cases c : ¬ u.Spent (modulus h) ∧ ∀ n, v n < modulus h
  · rw [swap_eq c.1 c.2]; exact refused_fill c.1 c.2
  · rw [swap, if_neg c]
theorem fill_swap (_full : ¬ u.Spent (modulus h)) (v v' : Drawn) : (swap h u v).fill (modulus h) v' = u.fill (modulus h) v' := by
  by_cases c : ¬ u.Spent (modulus h) ∧ ∀ n, v n < modulus h
  · rw [swap_eq c.1 c.2]; exact fill_fill c.1 c.2 v'
  · rw [swap, if_neg c]
theorem flat_lt {h : Bool} {v : Drawn} (m : v ∈ (HiddenStore.flat h).support) (n : Fin (2 ^ 21)) : v n < modulus h := by
  cases h <;> obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m <;> exact ZMod.val_lt _

section
variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
theorem unif_perm (e : A ≃ A) : (unif A).map e = unif A := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b) fun a ha => if_neg fun h => ha (by simp [h])]
  simp [PMF.uniformOfFintype_apply]
theorem unif_both : unif (A × B) = (unif A).bind fun a => (unif B).map (a, ·) := by
  ext x
  rw [PMF.bind_apply, tsum_eq_single x.1 fun a ha => by
    rw [PMF.map_apply]; simp [show ∀ b, x ≠ (a, b) from fun b h => ha (by simp [h])]]
  rw [PMF.map_apply, tsum_eq_single x.2 fun b hb => by rw [if_neg fun h => hb (congrArg Prod.snd h).symm]]
  simp [PMF.uniformOfFintype_apply, ENNReal.mul_inv]
theorem unif_turn (φ : A × B → A × B) (inv : Function.Involutive φ) :
    (unif A).bind (fun a => (unif B).map fun b => (φ (a, b)).1) = unif A := by
  have one : (unif (A × B)).map Prod.fst = unif A := by
    rw [unif_both, PMF.map_bind]; simp only [PMF.map_comp]
    exact (congrArg _ (funext fun a => PMF.map_const ..)).trans (PMF.bind_pure _)
  conv_rhs => rw [← one, ← unif_perm inv.toPerm, PMF.map_comp, unif_both, PMF.map_bind]
  exact congrArg _ (funext fun a => by rw [PMF.map_comp]; rfl)
end
theorem first_lt {L : List (ℕ × ℕ)} {m : ℕ} (a : ∀ y ∈ L, y.1 < m) (pos : 0 < m) (i : ℕ) : (L.getD i 0).1 < m := by
  rw [List.getD_eq_getElem?_getD]
  rcases e : L[i]? with _ | y
  exacts [pos, a y (List.mem_of_getElem? e)]
theorem drawn_lt (h : Bool) (u : Stream) (i : ℕ) : u.draw (modulus h) i < modulus h := by
  rw [Fill.draw_is]; exact first_lt (kept_lt u _ 0) (modulus_pos h) i
def turn (h : Bool) (m : ℕ) (x : Stream × (Fin (2 ^ 21) → ZMod m)) : Stream × (Fin (2 ^ 21) → ZMod m) :=
  if x.1.Spent (modulus h) then x else (x.1.fill (modulus h) fun n => (x.2 n).val, fun n => (x.1.draw (modulus h) n : ZMod m))
theorem turn_spent {m : ℕ} {w} (c : u.Spent (modulus h)) : turn h m (u, w) = (u, w) := if_pos c
theorem turn_full {m : ℕ} {w} (c : ¬ u.Spent (modulus h)) : turn h m (u, w) =
    (u.fill (modulus h) fun n => (w n).val, fun n : Fin (2 ^ 21) => ((u.draw (modulus h) n : ℕ) : ZMod m)) := if_neg c
theorem turn_turn {m : ℕ} [NeZero m] (e : modulus h = m) : Function.Involutive (turn h m) := by
  subst e
  rintro ⟨u, w⟩
  by_cases c : u.Spent (modulus h)
  · rw [turn_spent c, turn_spent c]
  · have r (n) : (w n).val < modulus h := ZMod.val_lt _
    rw [turn_full c, turn_full (full_fill c r)]
    have e₁ : (fun n : Fin (2 ^ 21) => ((u.draw (modulus h) n : ℕ) : ZMod (modulus h)).val) = fun n : Fin (2 ^ 21) => u.draw (modulus h) n :=
      funext fun n => ZMod.val_cast_of_lt (drawn_lt h u n)
    have e₂ : (fun n : Fin (2 ^ 21) => (((u.fill (modulus h) fun n => (w n).val).draw (modulus h) n : ℕ) : ZMod (modulus h))) = w :=
      funext fun n => by rw [fill_draw u r n, ZMod.natCast_zmod_val]
    rw [fill_fill c r, e₁, e₂, fill_self c]
theorem swap_on {m : ℕ} [NeZero m] [Fintype (Fin (2 ^ 21) → ZMod m)] (e : modulus h = m) :
    (unif Stream).bind (fun u => ((unif (Fin (2 ^ 21) → ZMod m)).map fun w n => (w n).val).map (swap h u)) = unif Stream := by
  refine Eq.trans (congrArg _ (funext fun u => ?_)) (unif_turn (turn h m) (turn_turn e))
  rw [PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun w => ?_)
  by_cases c : u.Spent (modulus h)
  · rw [turn_spent c, Function.comp_apply, swap, if_neg fun a => a.1 c]
  · rw [turn_full c, Function.comp_apply, swap_eq c fun n => (ZMod.val_lt (w n)).trans_eq e.symm]
theorem swap_law (h : Bool) : (unif Stream).bind (fun u => (HiddenStore.flat h).map (swap h u)) = unif Stream := by
  cases h
  · rw [show HiddenStore.flat false = _ from if_neg Bool.false_ne_true]; exact swap_on (m := Moulin.P) rfl
  · rw [show HiddenStore.flat true = _ from if_pos rfl]; exact swap_on (m := q) rfl
end MoulinMajority.Byte

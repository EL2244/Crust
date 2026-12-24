import MoulinProg.SReadD
/-! The forms of replies to an Echo and to a Spread. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)
open Rd

theorem mem_span_succ {R : Par} {a k : Nat} (h : a + k < R.places.length) (j : Place) :
    j ∈ span R a (k + 1) ↔ j ∈ span R a k ∨ j = R.places[a + k] := by
  rw [span, span, List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem h]; simp
/-- The array after the first k places. -/
def Formed (R : Par) (i : Place) (a k np nq base : Nat) (v : Vec) : Prop := ∀ x,
  rd v x = if ∃ j ∈ span R a k, j ≠ i ∧ x = 2064 + j.val then 1
    else if ∃ j ∈ span R a k, (j ≠ i ∨ base = 16) ∧ x = base + 2 * j.val then np
    else if ∃ j ∈ span R a k, (j ≠ i ∨ base = 16) ∧ x = base + 2 * j.val + 1 then nq else 0
theorem form_run (R : Par) (i : Place) (pl hd : Vec) (a n np nq base key rc : Nat) (h : Params R i hd)
    (hz : pl = Lang.zeros 2320) (ha : a + n ≤ R.places.length) (hb : base = 16 ∨ base = 1552) :
    j_form.Does O [a, n, np, nq, base, key, rc] [pl, hd] fun _ out => ∃ v, v.size = 2320 ∧ Formed R i a n np nq base v ∧ out 0 = wr (wr v 8 key) 9 rc := by
  have sp : pl.size = 2320 := by rw [hz, size_zeros]
  have sh := h.size; have bh := h.bnd
  have me : rd hd 2 = i.val := h.par.2.1
  have lp : 16 + R.places.length ≤ 608 := by have := h.places.1; rwa [List.length_map, sh] at this
  vc_start
  vc_for Formed R i a k np nq base pl
  · intro x; rw [hz, rd_zeros]; simp [span]
  · have hk : a + k < R.places.length := by omega
    have e := h.at hk
    have m := mem_span_succ hk
    generalize R.places[a + k] = y at e m
    have yl := y.isLt
    rw [← Nat.add_assoc] at e
    vc_step 1
    rw [e] at hj
    subst hj
    have ne : y ≠ i ↔ y.val ≠ i.val := ⟨fun c d => c (Fin.ext d), fun c d => c (congrArg _ d)⟩
    have ex : ∀ P : Place → Prop, (∃ j ∈ span R a (k + 1), P j) ↔ (∃ j ∈ span R a k, P j) ∨ P y := fun P =>
      ⟨fun ⟨j, u, v⟩ => ((m j).1 u).elim (fun u => .inl ⟨j, u, v⟩) fun u => .inr (u ▸ v),
        fun u => u.elim (fun ⟨j, u, v⟩ => ⟨j, (m j).2 (.inl u), v⟩) fun v => ⟨y, (m y).2 (.inr rfl), v⟩⟩
    vc_cut pl.size = 2320 ∧ ∀ x, rd pl x = if y ≠ i ∧ x = 2064 + y.val then 1 else rd pl₀ x
    · vc_split
      · vc
        exact ⟨by simp [sz_pl, sp], fun x => by rw [rd_wr]; exact ite_congr (propext ⟨fun u => ⟨ne.2 (by omega), u.1⟩, fun u => ⟨u.2, by omega⟩⟩) (fun _ => rfl) fun _ => rfl⟩
      · vc
        exact ⟨by omega, fun x => (if_neg fun u => ne.1 u.1 (by omega)).symm⟩
    have c1 := hcut.1
    vc_split
    · vc
      have c : y ≠ i ∨ base = 16 := hc.imp (fun u => ne.2 (by omega)) id
      intro x
      rw [rd_wr, rd_wr, hcut.2, inv x, size_wr]
      simp only [ex]
      have q1 : (∃ j ∈ span R a k, j ≠ i ∧ x = 2064 + j.val) → 2064 ≤ x := fun ⟨_, _, _, u⟩ => by omega
      have q2 : (∃ j ∈ span R a k, (j ≠ i ∨ base = 16) ∧ x = base + 2 * j.val) → x % 2 = 0 := fun ⟨_, _, _, u⟩ => by omega
      by_cases u1 : x = base + 2 * y.val + 1
      · rw [if_pos ⟨u1, by omega⟩, if_neg (fun u => u.elim (fun u => by have := q1 u; omega) fun u => by omega),
          if_neg (fun u => u.elim (fun u => by have := q2 u; omega) fun u => by omega), if_pos (.inr ⟨c, u1⟩)]
      · rw [if_neg fun u => u1 u.1]
        by_cases u2 : x = base + 2 * y.val
        · rw [if_pos ⟨u2, by omega⟩, if_neg (fun u => u.elim (fun u => by have := q1 u; omega) fun u => by omega), if_pos (.inr ⟨c, u2⟩)]
        · rw [if_neg fun u => u2 u.1]
          by_cases u3 : y ≠ i ∧ x = 2064 + y.val
          · rw [if_pos u3, if_pos (.inr u3)]
          · simp only [u1, u2, u3, and_false, or_false, if_false]
    · vc
      have c : ¬ (y ≠ i ∨ base = 16) := fun u => hc (u.imp (fun u => by have := ne.1 u; omega) id)
      have c' : ¬ y ≠ i := fun u => c (.inl u)
      intro x
      rw [hcut.2, inv x]
      have c2 : ¬ base = 16 := fun u => c (.inr u)
      simp only [ex, c', c2, false_and, or_false, if_false, or_self]
  · vc
    exact ⟨_, by omega, inv, rfl⟩
end Threshold.JPf

import Model.AW.Keep
import Model.PF2.BlkCodes
/-! The relation of step L1, and that it gives what the move needs. -/
namespace E2E.AW
open Lean.Grind MM Fields Classical Skel PF2 PW PB PB.Alg
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT tab Sig.sumTo phNo HBat.v HBat.z bShare vShare
variable {E : Env} {k : FKey} {r : StS} {s : SL}

theorem ne_sub {F : Type} [Field F] {a b : F} (h : a - b ≠ 0) : a ≠ 0 ∨ b ≠ 0 := by grind
theorem inside_K (w) : Inside (mskS true) ((hidK k w).sub (fakeK s)) ∧ Inside (mskS false) ((hk k).sub .zero) := by
  refine ⟨⟨fun n h => ?_, fun n h => ?_⟩, fun n h => ?_, fun n h => ?_⟩ <;> have := ne_sub h <;>
    simp only [hidK, fakeK, hk, Sec.zero, mskS] at this ⊢ <;> grind
theorem inside_B {b ws V} {B : HBat} (K : B.K = 32) (ok : V.Ok B) (t : Tidy s b V) (lv : ∀ g ∈ s.chalIxs b V, V.live (g.2.1 / 2) = true)
    (ph : ∀ p ∈ s.phs, p.b = b → phNo p.I < nPh ∧ p.ψ.length = 10) :
    Inside (mskB V) ((hidB k B.f B.K V.live V.ins B.xk B.d).sub (fakeB E s b ws V)) := by
  have hi : ∀ n, V.ins n = true → n < 673664 := fun n h => Nat.lt_of_not_le fun c => by rw [ok.ins.2 n c] at h; cases h
  refine ⟨fun n h => ?_, fun n h => ?_⟩ <;> rcases ne_sub h with c | c
  · have := hi n
    simp only [hidB, newB, mskB, K] at c ⊢
    have x : xb = 411520 := rfl
    by_cases c1 : n < 2816
    · exact ⟨by simp [c1], by omega⟩
    rw [if_neg c1, if_neg c1] at c
    by_cases c2 : xb ≤ n
    · rw [if_pos c2] at c ⊢
      have i : V.ins n = true := Classical.byContradiction fun z => c (if_neg z)
      rw [i]; exact ⟨Bool.or_true _, this i⟩
    rw [if_neg c2] at c ⊢
    refine ⟨?_, by omega⟩
    split
    · next c3 => rw [if_pos c3] at c; rw [decide_eq_true (Classical.byContradiction fun z => c (if_pos z)), Bool.or_true]
    · next c3 => rw [if_neg c3] at c; rw [(Classical.byContradiction fun z => c (if_pos z) : V.live _ = true), Bool.or_true]
  · simp only [fakeB, mskB] at c ⊢
    split at c
    · next x =>
      cases e : s.phs.find? fun φ => φ.b = b ∧ phNo φ.I = (n - xb) / 8192 with
      | none => rw [e] at c; exact absurd rfl c
      | some p =>
        rw [e] at c
        have y := _root_.of_decide_eq_true (List.find?_some (p := fun φ : Ph => decide (φ.b = b ∧ phNo φ.I = (n - xb) / 8192)) e)
        have z := ph p (List.mem_of_find?_eq_some e) y.1
        have l : (n - xb) % 8192 < 10 := Nat.lt_of_not_le fun q => c (by
          rw [Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)
        have i := ok.ins.1 _ _ z.1 l
        rw [y.2, show xb + (8192 * ((n - xb) / 8192) + (n - xb) % 8192) = n by omega] at i
        rw [if_pos x, i]; exact ⟨Bool.or_true _, hi n i⟩
    · next x =>
      split at c
      · next g e =>
        have m := List.mem_of_find?_eq_some e
        have y := _root_.of_decide_eq_true (List.find?_some (p := fun g : Nat × Nat × FP × Option (List Fq) =>
          decide (side g.2.1 ≤ n ∧ n < side g.2.1 + 123)) e)
        unfold side base at y
        have u := PW.Fm.cut (m := n - 2816) (d := 3710) (q := g.2.1 / 2) (r := n - 2816 - 3710 * (g.2.1 / 2)) (by omega) (by omega)
        rw [if_neg x, if_neg (by omega), u.2, lv g m]
        exact ⟨Bool.or_true _, by unfold xb at x; omega⟩
      · exact absurd rfl c
  · simp only [hidB, newB, mskB, K] at c ⊢; grind
  · simp only [fakeB, mskB] at c ⊢; grind
/-- A nonce has one response: the item at an open challenge never returns. -/
theorem one_zed {phs : List P3} {ret} (h : Bk.Codes phs ret) {u u' : Nat} {φ φ' : P3} (a : phs[u]? = some φ) (a' : phs[u']? = some φ') (e : φ.b = φ'.b)
    {r g c c'} (hr : φ.rows = some r) (hg : firstChalIx (Bk.bits r) = some g) (hc : φ.I.dropLast[g / 2]? = some c) (hc' : c' ∈ φ'.I.dropLast)
    (q : c % 32 = c' % 32) (le : c ≤ c') : u = u' := by
  have m := List.mem_of_getElem? a; have m' := List.mem_of_getElem? a'
  have i := List.dropLast_subset _ (List.mem_of_getElem? hc)
  by_cases x : c = c'
  · exact h.apart u u' φ φ' a a' e c i (x ▸ List.dropLast_subset _ hc')
  have l := (h.shape φ' m').2.2.2.2.2.1 c' hc'
  obtain ⟨ψ, p1, p2, p3⟩ := Bk.used_le h (c' := c + 32) ⟨φ', m', rfl, List.dropLast_subset _ hc'⟩ l (by omega) (by omega)
  obtain ⟨χ, y1, y2, r', g', y3, y4, y5⟩ := h.went _ _ (h.came ψ p1 _ (Bk.shape_low (h.shape ψ p1) p3 (by omega)) (by omega))
  obtain ⟨-, n, d, z1, z2, z3⟩ := Bk.mem_back y5
  obtain ⟨v, hv⟩ := List.getElem?_of_mem y1
  obtain rfl : c = d := by omega
  obtain rfl := h.apart u v φ χ a hv (by rw [e, y2, p2]) c i (List.dropLast_subset _ (List.mem_of_getElem? z2))
  obtain rfl : φ = χ := Option.some.inj (a.symm.trans hv)
  obtain rfl : r = r' := Option.some.inj (hr.symm.trans y3)
  obtain rfl : g = g' := Option.some.inj (hg.symm.trans y4)
  have nd : φ.I.dropLast.Pairwise (· < ·) := (h.shape φ m).1.sublist (List.dropLast_sublist _)
  obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.1 hc; obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.1 z2
  have := List.pairwise_iff_getElem.1 nd _ _ l1 l2 z1
  omega

end E2E.AW

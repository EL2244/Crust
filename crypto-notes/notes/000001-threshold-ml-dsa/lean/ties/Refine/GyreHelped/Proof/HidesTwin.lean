import Refine.GyreHelped.Statement.Hides
import Refine.GyreHelped.Proof.Exists
import Refine.GyreHelped.Proof.HandRun
import Refine.GyreHelped.Proof.SignParts
import Mathlib.LinearAlgebra.Lagrange
/-! # A second batch with any values in the lanes -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

open Hand
attribute [-simp] List.ofFn_succ

/-- A polynomial with `n` coefficients takes any values at `n` distinct points or fewer. -/
theorem exists_evalAt {ι M : Type} [AddCommGroup M] [Module Fq M] {n : ℕ} (s : Finset ι) {x : ι → Fq} (hx : Function.Injective x)
    (hn : s.card ≤ n) (y : ι → M) : ∃ c : Fin n → M, ∀ i ∈ s, evalAt c (x i) = y i := by
  refine ⟨fun t => ∑ i ∈ s, (Lagrange.basis s x i).coeff t • y i, fun j hj => ?_⟩
  have one (i) (hi : i ∈ s) : ∑ t : Fin n, x j ^ t.val * (Lagrange.basis s x i).coeff t = if i = j then 1 else 0 := by
    have lt : (Lagrange.basis s x i).natDegree < n := by
      rw [Lagrange.natDegree_basis hx.injOn hi]; have := card_pos.2 ⟨i, hi⟩; omega
    have : (Lagrange.basis s x i).eval (x j) = if i = j then 1 else 0 := by
      split_ifs with e
      · rw [← e]; exact Lagrange.eval_basis_self hx.injOn hi
      · exact Lagrange.eval_basis_of_ne e hj
    rw [← this, Polynomial.eval_eq_sum_range' lt, sum_range]
    exact sum_congr rfl fun t _ => mul_comm _ _
  simp only [evalAt, smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← sum_smul]
  rw [sum_congr rfl fun i hi => by rw [one i hi]]
  simp [hj]

variable {P : Setting}
/-- It keeps given points at `h` helpers or fewer, and takes any values at the lanes. -/
theorem exists_move {M : Type} [AddCommGroup M] [Module Fq M] {n : ℕ} {Hc : Finset (Fin P.m)} (hh : Hc.card ≤ P.h) (hn : P.h + P.k ≤ n)
    (c : Fin n → M) (v : Fin P.k → M) : ∃ c' : Fin n → M, (∀ a ∈ Hc, evalAt c' (P.points.helper a) = evalAt c (P.points.helper a)) ∧
      ∀ s, evalAt c' (P.points.lane s) = v s := by
  obtain ⟨c', h⟩ := exists_evalAt (n := n) (Hc.disjSum univ) (x := Sum.elim P.points.helper P.points.lane)
    (P.points.helper_inj.sumElim P.points.lane_inj P.points.apart) (by simp; omega)
    (Sum.elim (fun a => evalAt c (P.points.helper a)) v)
  exact ⟨c', fun a ha => h (.inl a) (by simpa using ha), fun s => h (.inr s) (by simp)⟩

theorem Strings.length_at {n : Usize} {m : ℕ} {l : List (Array U8 n)} {f : Fin m → Bytes} (h : Strings l (ofFn f)) (i) :
    (f i).length = n.val := by
  obtain ⟨h1, h2⟩ := h.get
  rw [← h2 i (h1 ▸ i.2)]; simp

theorem exists_twin [Wide] {B : Batch P} {C : Code P} {Hc : Finset (Fin P.m)} (hB : B.Honest) (hC : C.Holds B) (hh : Hc.card ≤ P.h)
    (K : Fin P.N → Fin 284 → F11) (V : Fq → Fin P.k → (Vec 5 Fq × Vec 6 Fq × Vec 6 Fq) × Vec 5 Fq) :
    ∃ (D : Batch P) (sender : Fin P.m → hand_off.Sender), (B.twin D).Honest ∧ Code.Holds (B.twin D) { C with sender := sender } ∧
      (∀ a ∈ Hc, sender a = C.sender a) ∧ D.lane = B.lane ∧ D.K = K ∧
      (∀ n s, (evalAt (D.c n) (P.points.lane s), evalAt (D.cm n) (P.points.lane s)) = V n s) ∧
      ∀ g c, ∀ a ∈ Hc, (B.twin D).point g c a = B.point g c a := by
  have hm := P.helpers
  choose c c1 c2 using fun n => exists_move hh le_rfl (B.c n) fun s => (V n s).1
  choose cm m1 m2 using fun n => exists_move hh (by omega) (B.cm n) fun s => (V n s).2
  choose cK k1 k2 using fun i => exists_move hh (by omega) (B.cK i) fun _ => K i
  let E : Batch P := { B with K := K, cK := cK, c := c, cm := cm }
  have same (n) {a} (ha : a ∈ Hc) : E.group n (P.points.helper a) = B.group n (P.points.helper a) := by
    simp only [Batch.group, E, c1 n a ha, m1 n a ha]
  let new (a : Fin P.m) : Sender P := { B.sender a with
    key := { (B.sender a).key with K := fun i => evalAt (cK i) (P.points.helper a) }
    groups := (List.range q).map fun i : ℕ => (E.group i (P.points.helper a), false) }
  let D : Batch P := { E with sender := fun a => if a ∈ Hc then B.sender a else new a }
  have made (a : Fin P.m) : ∃ x, (a ∈ B.r.A P → IsSender x (D.sender a)) ∧ (a ∈ Hc → x = C.sender a) := by
    by_cases h : a ∈ Hc
    · exact ⟨C.sender a, fun ha => by simp only [D, if_pos h]; exact hC.sender a ha, fun _ => rfl⟩
    by_cases ha : a ∈ B.r.A P
    · have s := hC.sender a ha
      obtain ⟨x, hx⟩ := exists_sender (new a) s.key.holder.length_at s.key.peer.length_at (by rw [← s.rid]; simp)
        (by simp only [new, Small, List.length_map, List.length_range]; norm_num [q]) (by rw [← s.kid]; simp)
      exact ⟨x, fun _ => by simp only [D, if_neg h]; exact hx, fun t => absurd t h⟩
    · exact ⟨C.sender a, fun t => absurd t ha, fun t => absurd t h⟩
  choose sender s1 s2 using made
  refine ⟨D, sender, ⟨hB.fits, hB.rules, hB.rid, k2, fun a ha => ?_, hB.signers, fun a ha => ?_⟩,
    ⟨hC.p, s1, hC.signer, hC.request, ?_, hC.rid⟩, s2, rfl, rfl, fun n s => Prod.ext (c2 n s) (m2 n s), fun g x a ha => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hB.senders a ha
    by_cases h : a ∈ Hc
    · simp only [D, if_pos h]
      exact ⟨h1, h2, fun i => (h3 i).trans (k1 i a h).symm, fun n hn => (h4 n hn).trans (congrArg (fun g => some (g, false)) (same n h).symm), h5⟩
    · simp only [D, if_neg h]
      refine ⟨h1, h2, fun _ => rfl, fun n _ => ?_, h5⟩
      rw [List.getElem?_map, List.getElem?_range n.val_lt, Option.map_some, ZMod.natCast_zmod_val]; rfl
  · have := hB.kid a ha
    by_cases h : a ∈ Hc <;> simp only [D, h, if_true, if_false] <;> exact this
  · exact hC.shown.trans rfl
  · have k : (fun i => evalAt (cK i) (P.points.helper a)) = fun i => evalAt (B.cK i) (P.points.helper a) := funext fun i => k1 i a ha
    exact congrArg₂ (fun (G : Ready P.k) κ => ((G.outputs κ).flat (B.r.S P)).getD x 0) (same _ ha) k
end Refine.GyreHelped

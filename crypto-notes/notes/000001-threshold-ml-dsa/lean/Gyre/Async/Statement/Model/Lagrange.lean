import Gyre.Async.Statement.Model.Values
/-! # Common tools for the hiding lemmas

The closure `Knows` (Gyre.Async.Statement.Model.Knowledge) reads no value from the following:

* a prescribed opening;
* a part, sum, check, vector, proof or end of boxes K, M and P;
* the proof of an honest dealer;
* a padded fragment;
* a commitment;
* an encrypted share.

The hiding modules of Gyre.Async.Proof.Model show for the parts, checks and zeros of boxes K and M that they hide what
the closure does not grant. They use exact algebra, with no
probability and no hard problem.

These lemmas say that a view hides a secret. One change of the honest choices keeps the view and moves the
secret by any wanted amount. So each value of the secret has as many choices behind one view as any other value.

This module defines the common tools:

* lists of positions;
* the polynomial that is 1 at 0 and 0 at given positions.

It builds them on the model's own interpolation. -/

set_option linter.unusedSectionVars false

namespace Gyre.Async.Hiding

variable {K V : Type} [CommRing K] [AddCommGroup V] [Module K V]

structure Positions (n : ℕ) (S : List ℕ) : Prop where
  nodup : S.Nodup
  pos : ∀ j ∈ S, 1 ≤ j
  le : ∀ j ∈ S, j ≤ n

/-- The Lagrange polynomial on the points `0 :: C`, taken at `x`, that has the value 1 at 0 and the value 0 at each
position in `C`. It equals L(x)/L(0) for the polynomial L that vanishes at the positions in `C`. -/
def lag (I : Nodes K) (C : List ℕ) (x : ℕ) : K := I.w (0 :: C) 0 x

def restr (T : List ℕ) (g : ℕ → V) (j : ℕ) : V := if j ∈ T then g j else 0

variable {n f d : ℕ} {C S T Q : List ℕ}

theorem Positions.mono {n' : ℕ} (h : Positions n S) (hn : n ≤ n') : Positions n' S :=
  ⟨h.nodup, h.pos, fun j hj => (h.le j hj).trans hn⟩

theorem Positions.sublist (h : Positions n S) (hT : T.Sublist S) : Positions n T :=
  ⟨h.nodup.sublist hT, fun j hj => h.pos j (hT.subset hj), fun j hj => h.le j (hT.subset hj)⟩

theorem Positions.zero_notMem (h : Positions n S) : 0 ∉ S := fun h0 => absurd (h.pos 0 h0) (by omega)

theorem Positions.le_zero (h : Positions n S) : ∀ l ∈ 0 :: S, l ≤ n := by
  intro l hl
  rcases List.mem_cons.1 hl with rfl | hl
  · exact Nat.zero_le _
  · exact h.le l hl

variable (I : Nodes K)

theorem w_cons {m : ℕ} {L : List ℕ} (hm : m ∉ L) (x : ℕ) :
    I.w (m :: L) m x = (L.map fun l : ℕ => ((x : K) - (l : K)) * I.invDiff m l).prod := by
  unfold Nodes.w
  rw [List.filter_cons_of_neg (by simp), List.filter_eq_self.2]
  intro l hl
  simpa using fun e : l = m => hm (e ▸ hl)

theorem lag_zero (hC : Positions I.N C) : lag I C 0 = 1 := Alg.w_self I hC.le_zero (Nat.zero_le _)

theorem lag_mem (hC : Positions I.N C) {c : ℕ} (hc : c ∈ C) : lag I C c = 0 :=
  Alg.w_other I (List.mem_cons_of_mem _ hc) (by have := hC.pos c hc; omega)

theorem lag_isPoly (hC : Positions I.N C) (hf : C.length ≤ f) (v : V) :
    IsPoly K f fun x => lag I C x • v := by
  simp only [lag, w_cons I hC.zero_notMem]
  exact (Alg.isPoly_prod_smul C (I.invDiff 0) v).mono hf

theorem interp_eq (hnd : S.Nodup) (hN : ∀ l ∈ S, l ≤ I.N) (hl : d < S.length) {g v : ℕ → V}
    (hg : IsPoly K d g) (hv : ∀ j ∈ S, v j = g j) : I.interp S v = g := by
  rw [interp_congr I hv]
  exact funext (interp_of_isPoly I hnd hN hg hl)

theorem restr_eq (g : ℕ → V) {j : ℕ} (hj : j ∈ T) : restr T g j = g j := if_pos hj

theorem restr_zero {g : ℕ → V} {j : ℕ} (hj : g j = 0) : restr T g j = 0 := by
  unfold restr
  split_ifs
  exacts [hj, rfl]

theorem factor_zeros (I : Nodes K) : ∀ (Ns : List ℕ) {d : ℕ} {F : ℕ → V}, Ns.Nodup → (∀ l ∈ Ns, l ≤ I.N) →
    IsPoly K (d + Ns.length) F → (∀ l ∈ Ns, F l = 0) →
    ∃ G : ℕ → V, IsPoly K d G ∧ ∀ x : ℕ, F x = (Ns.map fun l : ℕ => (x : K) - (l : K)).prod • G x
  | [], d, F, _, _, hF, _ => ⟨F, by simpa using hF, fun x => by simp⟩
  | n :: Ns, d, F, hnd, hN, hF, h0 => by
    have hF' : IsPoly K (d + Ns.length + 1) F := by simpa [Nat.add_assoc] using hF
    obtain ⟨G1, hG1, hFG⟩ := Alg.exists_quot hF' n
    have hn : F n = 0 := h0 n (List.mem_cons_self ..)
    have hnd' := List.nodup_cons.1 hnd
    have hG0 : ∀ l ∈ Ns, G1 l = 0 := by
      intro l hl
      have hln : l ≠ n := fun e => hnd'.1 (e ▸ hl)
      have h1 := hFG l
      rw [h0 l (List.mem_cons_of_mem _ hl), hn, zero_add] at h1
      have h2 := Alg.invDiff_spec I (hN l (List.mem_cons_of_mem _ hl)) (hN n (List.mem_cons_self ..)) hln
      calc G1 l = (((l : K) - (n : K)) * I.invDiff l n) • G1 l := by rw [h2, one_smul]
        _ = I.invDiff l n • (((l : K) - (n : K)) • G1 l) := by rw [smul_smul, mul_comm]
        _ = 0 := by rw [← h1, smul_zero]
    obtain ⟨G, hG, hGe⟩ := factor_zeros I Ns hnd'.2 (fun l hl => hN l (List.mem_cons_of_mem _ hl)) hG1 hG0
    refine ⟨G, hG, fun x => ?_⟩
    rw [hFG x, hn, zero_add, hGe x, smul_smul, List.map_cons, List.prod_cons]

end Gyre.Async.Hiding

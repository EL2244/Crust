import Refine.GyreHelped.Proof.GameSim
import Refine.GyreHelped.Proof.Wire
/-! # The oracles during one call -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

variable {P : Setting} {O : Oracles} {C : Finset (Fin P.N)} {y : HolderKey P} {d : Bytes} {u : Pairs P.N (List Fq)} {g : F11}
  {G : Fin 640 → Fq}

theorem getD_fin {n : ℕ} (v : Fin n → Fq) (i : Fin n) : (ofFn v).getD i.val 0 = v i := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]
theorem getD_left {n : ℕ} (v : Fin n → Fq) (l : List Fq) (i : Fin n) : (ofFn v ++ l).getD i.val 0 = v i := by
  rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact i.2), getD_fin]
theorem getD_right {n : ℕ} (v : Fin n → Fq) (l : List Fq) (i : ℕ) : (ofFn v ++ l).getD (n + i) 0 = l.getD i 0 := by
  rw [List.getD_append_right _ _ _ _ (by rw [List.length_ofFn]; omega), List.length_ofFn, Nat.add_sub_cancel_left]
theorem le4_fin {a b : Fin P.N} (h : le 4 a.val = le 4 b.val) : a = b := by
  have := P.signers.2.2
  have := a.2
  have := b.2
  exact Fin.ext (le4_append_inj (a := []) (b := []) (by omega) (by omega) (by simpa using h)).1

theorem during_pair {i} (hi : i ≠ y.me) (c : ℕ) :
    (during O C y.me y.holder d u g G).values (label "pad") [y.holder i, le 4 (min y.me i : Fin P.N), le 4 (max y.me i : Fin P.N), d] c =
      if i ∈ C then O.values (label "pad") [y.holder i, le 4 (min y.me i : Fin P.N), le 4 (max y.me i : Fin P.N), d] c
      else (u (min y.me i) (max y.me i)).getD c 0 := by
  simp only [during]
  rw [if_neg fun t => absurd t.1 (by decide), if_neg fun t => absurd t.1 (by decide)]
  split
  · rename_i i' e
    have := List.find?_some e
    simp only [true_and, List.cons.injEq, and_true, decide_eq_true_eq] at this
    obtain ⟨hc, -, h1, h2⟩ := this
    have h1 := le4_fin h1
    have h2 := le4_fin h2
    have : i = i' := by
      rcases le_total y.me i with a | a <;> rcases le_total y.me i' with b | b <;> simp only [min_def, max_def] at h1 h2 <;> grind
    rw [if_neg (this ▸ hc), h1, h2]
  · rename_i e
    have := List.find?_eq_none.1 e i (List.mem_finRange i)
    rw [if_pos (by simpa using this)]

theorem during_pad {Γ : Type} [AddCommGroup Γ] {S : List (Fin P.N)} (hj : y.me ∈ S) (hC : y.me ∉ C) (v : Pairs P.N Γ) (ev : Γ →+ Fq)
    (c : ℕ) (h : ∀ a b, (u a b).getD c 0 = ev (v a b)) : y.pad (during O C y.me y.holder d u g G) S d c =
      ev (padsOf (S.toFinset \ C) v y.me) + y.pad O (S.filter (· ∈ C)) d c := by
  rw [← padsOf_read (mem_sdiff.2 ⟨List.mem_toFinset.2 hj, hC⟩), HolderKey.pad, HolderKey.pad,
    ← sum_filter_add_sum_filter_not _ (· ∉ C)]
  congr 1
  · refine sum_congr (by ext; simp; try tauto) fun i hi => ?_
    obtain ⟨h1, h2⟩ := mem_erase.1 hi
    rw [during_pair h1, if_neg (mem_sdiff.1 h2).2, h]
  · refine sum_congr (by ext; simp; try tauto) fun i hi => ?_
    obtain ⟨h1, h2⟩ := mem_erase.1 hi
    rw [during_pair h1, if_pos (c := i ∈ C) (by simpa using h2 : i ∈ S ∧ i ∈ C).2]

theorem during_seed : y.seed (during O C y.me y.holder d u g G) d = g := by
  refine Eq.trans ?_ (elem_coords g)
  rw [HolderKey.seed]
  congr 1; funext b
  simp only [during]
  rw [if_pos ⟨trivial, trivial⟩, getD_fin]
theorem during_lock : unlocking (during O C y.me y.holder d u g G) d y.me g = G := by
  funext c
  simp only [unlocking, during]
  rw [if_neg fun t => absurd t.1 (by decide), if_pos ⟨trivial, trivial⟩, getD_fin]

variable {S : List (Fin P.N)} (hj : y.me ∈ S) (hC : y.me ∉ C)
include hj hC
theorem pad_one (v : Pairs P.N (Fin 308 → Fq)) :
    (fun c : Fin 308 => y.pad (during O C y.me y.holder d (fun a b => ofFn (v a b)) g G) S d c) =
      padsOf (S.toFinset \ C) v y.me + fun c : Fin 308 => y.pad O (S.filter (· ∈ C)) d c := by
  funext c
  exact during_pad hj hC v (Pi.evalAddMonoidHom _ c) c fun a b => getD_fin _ _
theorem pad_two (v : Pairs P.N (Vec 5 Fq × Vec 6 Fq)) :
    let pad := y.pad (during O C y.me y.holder d (fun a b => ofFn (v a b).1 ++ ofFn (v a b).2) g G) S d
    let rest := y.pad O (S.filter (· ∈ C)) d
    ((fun i => pad i, fun i => pad (1280 + i)) : Vec 5 Fq × Vec 6 Fq) =
      padsOf (S.toFinset \ C) v y.me + (fun i : Fin (5 * 256) => rest i, fun i : Fin (6 * 256) => rest (1280 + i)) := by
  refine Prod.ext (funext fun c => ?_) (funext fun c => ?_)
  · exact during_pad hj hC v ((Pi.evalAddMonoidHom _ c).comp (AddMonoidHom.fst _ _)) c fun a b => getD_left _ _ _
  · exact during_pad hj hC v ((Pi.evalAddMonoidHom _ c).comp (AddMonoidHom.snd _ _)) _ fun a b =>
      (getD_right (n := 5 * 256) _ _ _).trans (getD_fin _ _)
theorem pad_three (v : Pairs P.N (Third P.N)) (x : Third P.N) :
    Third.flat S (x + .of S (y.pad (during O C y.me y.holder d (fun a b => Third.flat S (v a b)) g G) S d)) =
      Third.flat S (x + padsOf (S.toFinset \ C) v y.me + .of S (y.pad O (S.filter (· ∈ C)) d)) := by
  refine congrArg₂ (· ++ ·) (congrArg ofFn (funext fun c => ?_)) ?_
  · simp only [Third.of, Prod.fst_add, Pi.add_apply, add_assoc]
    congr 1
    exact during_pad hj hC v ((Pi.evalAddMonoidHom _ c).comp (AddMonoidHom.fst _ _)) c fun a b => getD_left _ _ _
  · refine List.flatMap_congr fun i hi => ?_
    refine congrArg (fun z => ofFn (coords z)) ?_
    simp only [Third.of, Prod.snd_add, Pi.add_apply, add_assoc, elemsAt, if_pos hi]
    congr 1
    rw [← elem_coords ((padsOf (S.toFinset \ C) v y.me).2 i), ← elem_add]
    congr 1; funext b
    let ev : Third P.N →+ Fq := ⟨⟨fun x => coords (x.2 i) b, by simpa using congrFun (coords_smul 0 0) b⟩, fun x z => by
      simp only [Prod.snd_add, Pi.add_apply, coords_add]⟩
    exact during_pad hj hC v ev _ fun a a' => by
      have := flatF_get S (v a a').2 ⟨S.idxOf i, List.idxOf_lt_length_of_mem hi⟩ b
      simp only [Fin.getElem_fin, List.getElem_idxOf] at this
      exact (getD_right _ _ _).trans this
end Refine.GyreHelped

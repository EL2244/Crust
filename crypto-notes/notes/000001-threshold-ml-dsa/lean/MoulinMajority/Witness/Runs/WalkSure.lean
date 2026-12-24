import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinMajority.Proof.Findings.GoodCoins
import MoulinMajority.Proof.PostPut
import MoulinMajority.Witness.Runs.Pass
open Moulin Moulin.Proof
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset MoulinMajority.Find
open Moulin (Fp)
variable {v : Dealt}

theorem gate_one (x : Num Affine) (hg : x.g = 22) (hbits : ∀ j < 44, read v (x.bits j) = 0)
    (hpairs : ∀ i < 22, read v (x.pairs i) = read v (x.bits (2 * i + 1)) * read v (x.bits (2 * i))) :
    SureW v (fun z => read v z = 1) (x.less Moulin.P) := by
  refine SureW.mono (fun z hz => ?_) (less_post x Moulin.P)
  rw [hz, segments_eval]
  have hseg : (Num.mk x.g (fun j => read v (x.bits j)) fun i => read v (x.pairs i)).segments Moulin.P = (Num.ofNat 22 0).segments Moulin.P :=
    segments_congr _ _ hg
      (fun j hj => by
        have hj' : j < 2 * x.g := hj
        rw [hg] at hj'
        show read v (x.bits j) = ((Nat.testBit 0 j).toNat : Fp)
        rw [hbits j (by omega)]; simp)
      (fun i hi => by
        have hi' : i < x.g := hi
        rw [hg] at hi'
        show read v (x.pairs i) = ((Nat.testBit 0 (2 * i + 1)).toNat : Fp) * ((Nat.testBit 0 (2 * i)).toNat : Fp)
        rw [hpairs i hi', hbits _ (by omega), hbits _ (by omega)]; simp) Moulin.P
  rw [hseg, less_value (r := 5) (by norm_num) (by norm_num) (by norm_num)]
  simp [show (0 : ℕ) < Moulin.P by norm_num]

theorem good_val {n : ℕ} {lt : ℕ → Affine} (h : ∀ i < n, read v (lt i) = 0 ∨ read v (lt i) = 1) :
    SureW v (fun y => ∀ i < n, y i = read v (lt i)) (revealBits n lt) := by
  unfold revealBits
  refine SureW.bind (fun y hy => ?_) sureW_tell
  have hy' : ∀ i < n, y i = read v (lt i) := fun i hi => by
    rw [hy i hi]; simp [claimOf, Relation.truth, onPoints]
  have hp : ∀ i < n, y i = 0 ∨ y i = 1 := fun i hi => by rw [hy' i hi]; exact h i hi
  unfold need
  rw [if_pos hp]
  exact hy'

theorem gram_sure (r : Row) (s : ℕ → Affine) : SureW v (fun _ => True) (gram r s) := by
  unfold gram
  exact SureW.bind (fun _ _ => SureW.bind (fun _ _ => SureW.pure' trivial) (SureW.mono (fun _ _ => trivial) sureW_masked))
    (SureW.mono (fun _ _ => trivial) sureW_masked)

theorem keyTest_sure (r : Row) (c : ℕ → Num Affine) (x : ℕ → Affine) : SureW v (fun _ => True) (keyTest r c x) := by
  unfold keyTest
  exact SureW.bind (fun _ _ => SureW.bind (fun _ _ => SureW.mono (fun _ _ => trivial) sureW_masked)
    (SureW.all (Q := fun _ _ => True) fun _ _ => SureW.map (fun _ _ => trivial) (sure_rounds 4 _)))
    (SureW.mono (fun _ _ => trivial) sureW_tell)

theorem need_sure {β : Type} {R : β → Prop} {P : Prop} {f : Unit → Program Affine β} (h : P) (hf : SureW v R (f ())) :
    SureW v R (need P >>= f) := by
  unfold need; rw [if_pos h]; exact hf

theorem tail_sure {β : Type} (r : Row) (c : ℕ → Num Affine) (x : ℕ → Affine) {P : Prop} (hP : P) (f : (ℕ → Affine) → β) :
    SureW v (fun _ => True) (need P >>= fun _ => keyTest r c x >>= fun bits => pure (f bits)) :=
  need_sure hP (SureW.bind (fun _ _ => SureW.pure' trivial) (keyTest_sure r c x))

theorem sureW_all_at {α : Type} (z : Zero α) {n : ℕ} {p : ℕ → Program Affine α} {Q : ℕ → α → Prop}
    (h : ∀ i < n, SureW v (Q i) (p i)) : SureW v (fun f => ∀ i < n, Q i (f i)) (@all Affine α n p z) := by
  let _ := z
  exact SureW.all h

attribute [local irreducible] Num.less in
theorem gate_sure (b : ℕ → Affine) (c : ℕ) (hb : ∀ j < 44, read v (b (30720 + 44 * c + j)) = 0) :
    SureW v (fun x : (ℕ → Affine) × Fp => x.2 = 1)
      (do let p ← paired 22 (MoulinMajority.after (30720 + 44 * c) b)
          let lt ← Num.less ⟨22, MoulinMajority.after (30720 + 44 * c) b, p⟩ Moulin.P
          pure (p, (← revealBits 1 fun _ => lt) 0)) := by
  have hpair : SureW v (fun p : ℕ → Affine => ∀ i < 22, read v (p i) =
      read v (MoulinMajority.after (30720 + 44 * c) b (2 * i + 1)) * read v (MoulinMajority.after (30720 + 44 * c) b (2 * i)))
      (paired 22 (MoulinMajority.after (30720 + 44 * c) b)) := sureW_times
  refine SureW.bind (Q := fun p : ℕ → Affine => ∀ i < 22, read v (p i) =
    read v (MoulinMajority.after (30720 + 44 * c) b (2 * i + 1)) * read v (MoulinMajority.after (30720 + 44 * c) b (2 * i))) (fun p hp => ?_) hpair
  refine SureW.bind (Q := fun lt => read v lt = 1) (fun lt hlt => ?_)
    (gate_one ⟨22, MoulinMajority.after (30720 + 44 * c) b, p⟩ rfl (fun j hj => hb j hj) hp)
  refine SureW.bind (Q := fun y : ℕ → Fp => ∀ i < 1, y i = read v lt) (fun y hy => ?_)
    (good_val fun i _ => .inr hlt)
  show (y 0) = 1
  rw [hy 0 (by norm_num), hlt]

theorem trits_sure {n : ℕ} {a : ℕ → Affine} (h : ∀ i < n, read v (a i) ≠ 0) : SureW v (fun _ => True) (trits n a) := by
  unfold trits
  refine SureW.bind (fun sq hsq => SureW.bind (fun y hy => ?_) sureW_tell) sureW_times
  have nz : ∀ i < n, y i ≠ 0 := fun i hi => by
    have e : y i = read v (a i) * read v (sq i) := by rw [hy i hi]; simp [claimOf, Relation.truth, onPoints, read]
    rw [e, hsq i hi]
    exact mul_ne_zero (h i hi) (mul_ne_zero (h i hi) (h i hi))
  unfold need
  rw [if_pos nz]
  exact SureW.pure' trivial

attribute [local irreducible] Num.less keyTest trits in
theorem making_sure (r : Row) (e : ℕ → Affine)
    (hb : ∀ c < 6, ∀ j < 44, read v (bit (e (30720 + 44 * c + j))) = 0) (ha : ∀ j < 5632, v true (33 + j) ≠ 0) :
    SureW v (fun _ => True) (keygenProgram r (cell true) e) := by
  unfold keygenProgram
  refine SureW.bind (Q := fun x => ∀ c < 6, (x.2 c).2 = 1) (fun x hx => ?_) ?_
  · obtain ⟨⟨tied, gm, x1⟩, gates⟩ := x
    have hf : ((List.range 6).filter fun c => (gates c).2 = 1) = List.range 6 :=
      List.filter_eq_self.2 fun c hc => by simpa using hx c (List.mem_range.1 hc)
    exact tail_sure r _ _ (by simp only [hf, List.length_range]; omega) _
  · exact SureW.mono (fun x hx => hx.2) (SureW.par (Q := fun _ => True) (SureW.bind (fun _ _ => SureW.mono (fun _ _ => trivial)
      (SureW.par (SureW.mono (fun _ _ => trivial) sureW_masked) (gram_sure r _))) (trits_sure ha))
      (sureW_all_at _ fun c hc => gate_sure _ c (hb c hc)))
end MoulinMajority.Witness

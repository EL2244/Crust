import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.Slots
open Moulin moulin_majority_full.program
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Node
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull
open moulin_majority_full.program (Program Wire)
variable {c : program.Program}

theorem apply_spec (p : program.Mapping) (x : Slice field.Fp) (n : ℕ) (f : ℕ → Fp) (h : Fps x.val n f) :
    program.Mapping.apply p x ⦃ r => Fps r.val n ((mapOf p).apply n f) ⦄ := by
  cases p <;> unfold program.Mapping.apply
  · exact Circ.forward_each_spec x n f h
  · exact Circ.inverse_each_spec x n f h
  · exact Circ.on_blocks_spec x n f h
  · exact Circ.one_hot_spec x n f h

def PointIs (c : program.Program) (w : ℕ) (a : Fp) : Prop := ∃ x, (pts c)[w]? = some x ∧ FpOk x ∧ fpOf x = a
def Fills (c c' : program.Program) (out len : ℕ) (g : ℕ → Fp) : Prop :=
  ∃ p, c' = { c with points := p } ∧ (p : alloc.vec.Vec field.Fp).val.length = (pts c).length ∧
    (∀ w, (w < out ∨ out + len ≤ w) → (p : alloc.vec.Vec field.Fp).val[w]? = (pts c)[w]?) ∧ ∀ i < len, PointIs c' (out + i) (g i)
theorem evaluate_follower (c : program.Program) (n : program.Node) (hf : c.follows.val = 1) :
    c.evaluate n ⦃ c' => c' = c ⦄ := by
  unfold program.Program.evaluate
  rw [if_pos (UScalar.eq_of_val_eq (by simp [hf]))]
  exact (spec_ok _).2 rfl

theorem take_succ_drop {α : Type} (l : List α) (a j : ℕ) (h : a + j < l.length) :
    (l.drop a).take (j + 1) = (l.drop a).take j ++ [l[a + j]] := by
  rw [List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem h]; rfl

theorem evaluate_loop0_spec (s : secret.Secret (alloc.vec.Vec field.Fp)) (v : alloc.vec.Vec program.Term)
    (out a b : Usize) (val : ℕ → Fp) (hab : a.val ≤ b.val) (hb : b.val ≤ v.val.length)
    (hr : ∀ z ∈ (v.val.drop a.val).take (b.val - a.val), z.1.val < out.val ∧ FpOk z.2 ∧
      ∃ x, (s : alloc.vec.Vec field.Fp).val[z.1.val]? = some x ∧ FpOk x ∧ fpOf x = val z.1.val) :
    Program.evaluate_loop0 ⟨a, b⟩ s v out field.Fp.ZERO ⦃ r => FpOk r ∧
      fpOf r = (((v.val.drop a.val).take (b.val - a.val)).map fun z => (termOf z).2 * val (termOf z).1).sum ⦄ := by
  unfold Program.evaluate_loop0
  refine Loop.range_loop _ b.val (fun j r => a.val ≤ j ∧ FpOk r ∧
      fpOf r = (((v.val.drop a.val).take (j - a.val)).map fun z => (termOf z).2 * val (termOf z).1).sum) _ _ _ rfl hab
    ⟨le_rfl, Circ.zero_fp.1, by have := Circ.zero_fp.2; simpa [fpOf] using this⟩ ?_ ?_
  · intro i it it' acc hi e ⟨h0, h1, h2⟩
    unfold Program.evaluate_loop0.body
    simp only [e, bind_tc_ok]
    have hib : i.val < v.val.length := by omega
    have hz : v.val[i.val] ∈ (v.val.drop a.val).take (b.val - a.val) := by
      rw [List.mem_iff_getElem]
      exact ⟨i.val - a.val, by simp; omega, by simp only [List.getElem_take, List.getElem_drop]; congr 1; omega⟩
    obtain ⟨hz1, hz2, x, hx, hx1, hx2⟩ := hr _ hz
    step as ⟨t1, et⟩
    rw [← et] at hz1 hz2 hx hx2
    obtain ⟨wire, factor⟩ := t1
    dsimp only at hz1 hz2 hx hx2 ⊢
    step as ⟨w1, ew⟩
    have ew : w1.val = wire.val := by rw [ew, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    step as ⟨hlt⟩
    simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    step as ⟨w2, ew2⟩
    have ew2 : w2.val = wire.val := by rw [ew2, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    have hxl : w2.val < (s : alloc.vec.Vec field.Fp).val.length := by
      rw [ew2]; exact (List.getElem?_eq_some_iff.1 hx).1
    step as ⟨f, ef⟩
    have ef : f = x := by
      rw [ef]; have := (List.getElem?_eq_some_iff.1 hx).2; rw [← this]; simp [ew2]
    subst ef
    step with fp_mul_spec f factor hx1 hz2 as ⟨f1, hf1, ef1⟩
    step with fp_add_spec acc f1 h1 hf1 as ⟨s2, hs2, es2⟩
    refine ⟨s2, rfl, by omega, hs2, ?_⟩
    rw [es2, h2, ef1, show i.val + 1 - a.val = (i.val - a.val) + 1 by omega, take_succ_drop _ _ _ (by omega)]
    have hv : v.val[a.val + (i.val - a.val)]'(by omega) = v.val[i.val] := by congr 1; omega
    have e1 : (v.val[i.val]).1 = wire := (congrArg Prod.fst et).symm
    have e2 : (v.val[i.val]).2 = factor := (congrArg Prod.snd et).symm
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hv]
    congr 1
    simp only [termOf, e1, e2, hx2, mul_comm]
  · intro it r e ⟨h0, h1, h2⟩
    unfold Program.evaluate_loop0.body
    simp only [e, bind_tc_ok]
    exact ⟨r, rfl, h1, h2⟩

theorem evaluate_terms_spec (c : program.Program) (n : program.Node) (val : ℕ → Fp) (hf : c.follows.val = 0) (hk : n.kind.val = 0)
    (hd : n.first.val + n.count.val ≤ c.terms.val.length) (ho : n.out.val < (pts c).length)
    (hr : ∀ z ∈ nodeTerms c n, z.1.val < n.out.val ∧ FpOk z.2 ∧ PointIs c z.1.val (val z.1.val)) :
    c.evaluate n ⦃ c' => Fills c c' n.out.val 1 fun _ => ((nodeTerms c n).map fun z => (termOf z).2 * val (termOf z).1).sum ⦄ := by
  unfold program.Program.evaluate
  have hf1 : ¬ c.follows = 1#usize := fun e => by rw [e] at hf; simp at hf
  rw [if_neg hf1]
  step as ⟨out, eo⟩
  have eo : out.val = n.out.val := by rw [eo, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
  step as ⟨len, el⟩
  have hk0 : n.kind = program.TERMS := by unfold program.TERMS; exact UScalar.eq_of_val_eq (by simp [hk])
  rw [if_pos hk0]
  step as ⟨b, eb⟩
  have hb : b.val - n.first.val = n.count.val := by omega
  step with evaluate_loop0_spec c.points c.terms out n.first b val (by omega) (by omega) (by
      rw [hb]; intro z hz; obtain ⟨h1, h2, h3⟩ := hr z hz; exact ⟨eo ▸ h1, h2, h3⟩) as ⟨sum, hs1, hs2⟩
  simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
  have hol : out.val < (c.points : alloc.vec.Vec field.Fp).val.length := by rw [eo]; exact ho
  step as ⟨x, back, ex, eback⟩
  have hv : (back sum : alloc.vec.Vec field.Fp).val = (pts c).set n.out.val sum := by
    rw [eback, alloc.vec.Vec.set_val_eq, eo]; rfl
  refine ⟨back sum, rfl, by rw [hv, List.length_set], fun w hw => ?_, fun i hi => ?_⟩
  · rw [hv, List.getElem?_set_ne (by omega)]
  · have hi : i = 0 := by omega
    subst hi
    refine ⟨sum, ?_, hs1, by rw [hs2, hb]; rfl⟩
    show (back sum : alloc.vec.Vec field.Fp).val[n.out.val + 0]? = some sum
    rw [hv, add_zero, List.getElem?_set_self (by rw [← eo]; exact hol)]
end Refine.MoulinMajorityFull.Prog.Node

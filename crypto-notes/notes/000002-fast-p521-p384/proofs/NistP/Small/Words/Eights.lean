import NistP.Small.Words.Bridge
import NistP.Small.Judge
/-! # Look-ups in tables of halves in groups of eight -/
namespace NistP.Small
variable [rt : Routines]
open Isa Isa.Sym NistP.Word NistP.SmallBase.Trace
variable [rt : Routines]

theorem eightFn_eval {F : Calls} {s : Seek} {L k e : ℕ} (h : ∀ i ∈ s.table, i < k) (wf : wfBody k (s.eightFn L k e).body) (hw : ∀ j < L, eightAt L e j + 4 < s.table.length) (x : List W) :
    (s.eightFn L k e).eval F x = eighth L (words x s.table) e := by
  have m (k') (hk : k' < s.table.length) : s.table.getD k' 0 < k := h _ (by simp [hk])
  have g (k) (hk : k < s.table.length) : (words x s.table).getD k 0 = x.getD (s.table.getD k 0) 0 := by simp [words, hk]
  have t := SmallBase.Asm.ops_sat _ (fun _ => rfl) _ _ ((s.eightFn L k e).nodes_sat F x wf)
  have i := (s.eightFn L k e).nodes_in F x
  simp only [Fn.eval, eighth]
  generalize Fn.nodes _ _ _ = σ at t i
  simp only [Seek.eightFn, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.1 hj
  have t := t j (by simpa using hj)
  simp only [List.getElem_range, Stmt.Sat] at t
  rw [g _ (hw j hj), g _ (by have := hw j hj; omega), ← i _ (m _ (hw j hj)), ← i _ (m _ (by have := hw j hj; omega))]
  simp only [Seek.eightFn] at t
  simp [t, catEval, catNat, Isa.Atom.eval, Nat.shiftRight_eq_div_pow]

theorem look_eights {C : Curve} {R} {F : Calls} {X : Format C.p} {T : Scans} (is : X.is = Tabled T.limbs (X.rep T.plain)) (f : Fn) (s : Seek) (x : List W) (h : s.eightOk T.limbs f = true) :
    (s.lane T).Holds X (ideal C R) x ((List.range f.outs.length).map ((f.eval F x).getD · 0)) := by
  simp only [Seek.eightOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, ht⟩, ne⟩, eight⟩, len⟩, wd⟩, hg⟩, hb⟩, h1⟩ := h
  replace hb : s.bias.isSome = false := by simpa using hb
  split at h1
  case h_2 => cases h1
  rename_i g eg
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  rename' h1 => all
  refine Lane.named (by split <;> decide) ?_
  rintro _ (_ | ⟨h1, _ | ⟨h2, ⟨⟩⟩⟩) pre _ (_ | ⟨_, ⟨⟩⟩)
  rename_i t u
  have h2 : u.2 = [_] := h2
  generalize hd : (x.getD s.digit 0).toNat / 2 ^ s.lo % 2 ^ s.wide = d at h2
  have lt : d / 2 < t.2.length := by simp only [List.map, h2] at pre; split at pre <;> exact pre
  simp only [Arg.Holds, Format.has, ne.ne', if_false, is] at h1
  have lt' := lt.trans_le h1.1
  have k := Bool.and_eq_true_iff.1 (allBelow_spec all.2 d (by omega))
  have e := sameBut_sound (F := F) k.2 all.1.1 rfl all.1.2 hg wd hd
  rw [flattenBytes_sound eg, pick_eval, eightFn_eval ht k.1 fun j hj => by
    have a : T.limbs * (d / 2 / 8 + 1) ≤ T.limbs * (s.size / 8) := Nat.mul_le_mul_left _ (by omega)
    have b : T.limbs * s.size = 8 * (T.limbs * (s.size / 8)) := by rw [← Nat.mul_left_comm, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero eight)]
    rw [len, eightAt, Nat.mul_comm _ T.limbs]; rw [Nat.mul_succ] at a; omega] at e
  simp only [Out.Holds, hb, Expr.value, List.map, h2, Bool.false_eq_true, if_false]
  rw [words_range fun i hi => by simp at hi; omega, words, e]
  exact h1.2 _ lt

end NistP.Small

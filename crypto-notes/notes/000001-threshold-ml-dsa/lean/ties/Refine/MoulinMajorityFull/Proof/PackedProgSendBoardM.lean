import Rust.MoulinMajorityFull.Funs.PackedReveal
import Rust.MoulinMajorityFull.Types.PackedProgram
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
import MoulinMajority.Proof.Packed.SizeForms
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority

def absS (s : Reveal) : Kind × List ℕ := (s.kind, s.covers.val.map (·.val))
def absF (x : Usize × Reveal × packed.program.Ends) :
    ℕ × (Kind × List ℕ) × packed.program.Ends := (x.1.val, absS x.2.1, x.2.2)

abbrev BSt := ℕ × ℕ × List (ℕ × (Kind × List ℕ) × packed.program.Ends) × ℕ
def isNamed (N : List (Usize × Reveal × packed.program.Ends)) (nx pl : ℕ) : Bool :=
  decide (nx < N.length) && (N[nx]?.map (·.1.val)) == some pl
def bstep (N : List (Usize × Reveal × packed.program.Ends)) (fz : ℕ) (s : BSt) (f : ℕ × ℕ) : BSt :=
  let (nx, z, fl, pl) := s
  if isNamed N nx pl then
    match N[nx]? with
    | some e => (nx + 1, z, fl ++ [(pl, absS e.2.1, e.2.2)], pl + f.1)
    | none => s
  else
    (nx, z + f.1, fl ++ [(pl, (if 0 < f.2 then .Masked else .Good, (List.range f.1).map (fz + z + ·)),
      if 0 < f.2 then .Receives else .Bits)], pl + f.1)
def bfold (N : List (Usize × Reveal × packed.program.Ends)) (fz : ℕ) (s0 : BSt)
    (F : List (ℕ × ℕ)) (j : ℕ) : BSt := (F.take j).foldl (bstep N fz) s0

def stOf (cc : packed.program.Packed) (sh : alloc.vec.Vec Reveal) (pl : Usize) :=
  (cc.wide, cc.summed, cc.layout, cc.covers, cc.kept_q, cc.kept, cc.zeros, cc.ties, cc.served, cc.named, cc.next,
    cc.in_transit, cc.places, cc.reveals, cc.given, cc.given_kept, cc.delta, cc.clear, cc.outs, cc.reads, cc.outputs, cc.closed,
    sh, pl)
def outOf (cc : packed.program.Packed) (sh : alloc.vec.Vec Reveal) :=
  (cc.wide, cc.summed, cc.layout, cc.covers, cc.kept_q, cc.kept, cc.zeros, cc.ties, cc.served, cc.named, cc.next,
    cc.in_transit, cc.places, cc.reveals, cc.given, cc.given_kept, cc.delta, cc.clear, cc.outs, cc.reads, cc.outputs, cc.closed,
    sh)

theorem bfold_succ (N : List (Usize × Reveal × packed.program.Ends)) (fz : ℕ) (s0 : BSt)
    (F : List (ℕ × ℕ)) {j : ℕ} (hj : j < F.length) : bfold N fz s0 F (j + 1) = bstep N fz (bfold N fz s0 F j) F[j] := by
  unfold bfold
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
theorem u32_vec_clone (v : alloc.vec.Vec U32) : alloc.vec.CloneVec.clone core.clone.CloneU32 v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem show_clone (s : Reveal) : Reveal.Insts.CoreCloneClone.clone s = ok s := by
  simp [Reveal.Insts.CoreCloneClone.clone, Kind.Insts.CoreCloneClone.clone, u32_vec_clone]
theorem named_test_spec (named : alloc.vec.Vec (Usize × Reveal × packed.program.Ends)) (nx pl : Usize) :
    (if nx < named.len then do
        let (i4, _, _) ← alloc.vec.Vec.index_usize named nx
        ok (decide (i4 = pl))
      else ok false) ⦃ b => b = isNamed named.val nx.val pl.val ⦄ := by
  by_cases h : nx.val < named.val.length
  · have h' : nx < named.len := by show nx.val < (alloc.vec.Vec.len named).val; simpa using h
    rw [if_pos h']
    step*
    simp only [isNamed, decide_eq_true h, Bool.true_and, List.getElem?_eq_getElem h, Option.map_some]
    rw [← i4_post]
    by_cases e : i4 = pl
    · subst e; simp
    · have : i4.val ≠ pl.val := fun e' => e (UScalar.eq_of_val_eq e')
      simp [e, this]
  · have h' : ¬ nx < named.len := by show ¬ nx.val < (alloc.vec.Vec.len named).val; simpa using h
    rw [if_neg h']
    simp [isNamed, h]

theorem bstep_counts (N : List (Usize × Reveal × packed.program.Ends)) (fz : ℕ) (s : BSt)
    (f : ℕ × ℕ) : (bstep N fz s f).1 ≤ s.1 + 1 ∧ (bstep N fz s f).2.1 ≤ s.2.1 + f.1 ∧
      (bstep N fz s f).2.2.2 = s.2.2.2 + f.1 ∧ (bstep N fz s f).2.2.1.length = s.2.2.1.length + 1 := by
  obtain ⟨nx, z, fl, p⟩ := s
  unfold bstep
  dsimp only
  split_ifs with hn
  · rcases hN : N[nx]? with _ | e
    · simp [isNamed, hN] at hn
    · simp
  all_goals simp
theorem bfold_counts (N : List (Usize × Reveal × packed.program.Ends)) (fz : ℕ) (s0 : BSt)
    (F : List (ℕ × ℕ)) {j : ℕ} (hj : j ≤ F.length) :
    (bfold N fz s0 F j).1 ≤ s0.1 + j ∧ (bfold N fz s0 F j).2.1 ≤ s0.2.1 + ((F.take j).map (·.1)).sum ∧
      (bfold N fz s0 F j).2.2.2 = s0.2.2.2 + ((F.take j).map (·.1)).sum ∧
      (bfold N fz s0 F j).2.2.1.length = s0.2.2.1.length + j := by
  induction j with
  | zero => simp [bfold]
  | succ j ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    obtain ⟨g1, g2, g3, g4⟩ := bstep_counts N fz (bfold N fz s0 F j) F[j]
    rw [bfold_succ N fz s0 F (by omega), List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
      List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton]
    omega

theorem bstep_unnamed {N : List (Usize × Reveal × packed.program.Ends)} {fz : ℕ} {s : BSt} (f : ℕ × ℕ)
    (h : isNamed N s.1 s.2.2.2 = false) : bstep N fz s f = (s.1, s.2.1 + f.1, s.2.2.1 ++
      [(s.2.2.2, (if 0 < f.2 then .Masked else .Good, (List.range f.1).map (fz + s.2.1 + ·)),
        if 0 < f.2 then .Receives else .Bits)], s.2.2.2 + f.1) := by
  obtain ⟨nx, z, fl, p⟩ := s
  simp only at h
  simp [bstep, h]
theorem bstep_named {N : List (Usize × Reveal × packed.program.Ends)} {fz : ℕ} {s : BSt} (f : ℕ × ℕ)
    (h : isNamed N s.1 s.2.2.2 = true) {e : Usize × Reveal × packed.program.Ends} (he : N[s.1]? = some e) :
    bstep N fz s f = (s.1 + 1, s.2.1, s.2.2.1 ++ [(s.2.2.2, absS e.2.1, e.2.2)], s.2.2.2 + f.1) := by
  obtain ⟨nx, z, fl, p⟩ := s
  simp only at h he
  simp [bstep, h, he]

structure Rel (c0 : packed.program.Packed) (F : List (ℕ × ℕ)) (j : ℕ) (cc : packed.program.Packed)
    (sh : alloc.vec.Vec Reveal) (pl : ℕ) : Prop where
  same : cc = { c0 with next := cc.next, zeros := cc.zeros, in_transit := cc.in_transit, closed := false }
  next : cc.next.val = (bfold c0.named.val (c0.layout.width.val * (c0.layout.mixing.val + c0.layout.tied.val))
    (c0.next.val, c0.zeros.val, [], c0.places.val) F j).1
  zeros : cc.zeros.val = (bfold c0.named.val (c0.layout.width.val * (c0.layout.mixing.val + c0.layout.tied.val))
    (c0.next.val, c0.zeros.val, [], c0.places.val) F j).2.1
  flying : cc.in_transit.val.map absF = (bfold c0.named.val (c0.layout.width.val * (c0.layout.mixing.val + c0.layout.tied.val))
    (c0.next.val, c0.zeros.val, [], c0.places.val) F j).2.2.1
  shows : sh.val.map absS = ((bfold c0.named.val (c0.layout.width.val * (c0.layout.mixing.val + c0.layout.tied.val))
    (c0.next.val, c0.zeros.val, [], c0.places.val) F j).2.2.1).map (·.2.1)
  place : pl = (bfold c0.named.val (c0.layout.width.val * (c0.layout.mixing.val + c0.layout.tied.val))
    (c0.next.val, c0.zeros.val, [], c0.places.val) F j).2.2.2

def StepOk (c0 : packed.program.Packed) (F : List (ℕ × ℕ)) (j : ℕ) : Prop :=
  let fz := c0.layout.width.val * (c0.layout.mixing.val + c0.layout.tied.val)
  let s := bfold c0.named.val fz (c0.next.val, c0.zeros.val, [], c0.places.val) F j
  let f := F.getD j (0, 0)
  if isNamed c0.named.val s.1 s.2.2.2 then ((c0.named.val[s.1]?).map (·.2.1.covers.val.length)) = some f.1
  else fz + s.2.1 + f.1 ≤ c0.layout.covers.val

end Refine.MoulinMajorityFull.Packed

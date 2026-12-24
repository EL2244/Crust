import Refine.MoulinMajorityFull.Proof.ProgramNodeIs
import Refine.MoulinMajorityFull.Proof.ProgramNodeLanes
import Refine.MoulinMajorityFull.Proof.ProgramVecGrow
open moulin_majority_full.program
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Node
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull
open moulin_majority_full.program (Program Wire)
variable {c : program.Program} {m : Prog}

def NodeAt (m : Prog) (M₁ : alloc.vec.Vec program.Mapping) (len kind first count : Usize) (nd : program.Node) : Prop :=
  nd.out.val = m.wires ∧ nd.len.val = len.val ∧ nd.kind = kind ∧ nd.first = first ∧ nd.count = count ∧
    nd.map.val = (if M₁.val.length = 0 then 0 else M₁.val.length - 1)

theorem fp_clone (x : field.Fp) : field.Fp.Insts.CoreCloneClone.clone x = ok x := by
  unfold field.Fp.Insts.CoreCloneClone.clone; rfl
theorem none_usize : (UScalar.cast UScalarTy.Usize program.NONE).val = 2 ^ 32 - 1 := by
  rw [UScalar.cast_val_eq, none_val]; exact Nat.mod_eq_of_lt (by scalar_tac)
theorem zero_val : field.Fp.ZERO.val = 0 := by unfold field.Fp.ZERO; rfl
theorem zero_ok : FpOk field.Fp.ZERO := by show field.Fp.ZERO.val < _; rw [zero_val]; decide
theorem getD_zeros (p : List field.Fp) {n i : ℕ} (hi : i < n) :
    (p ++ List.replicate n field.Fp.ZERO).getD (p.length + i) 0#u64 = field.Fp.ZERO := by
  simp [List.getD_eq_getElem?_getD, hi]
theorem node_spec (h : Is c m) (T₁ : alloc.vec.Vec program.Term) (I₁ : alloc.vec.Vec (program.Wires × program.By))
    (M₁ : alloc.vec.Vec program.Mapping) (ht : c.terms.val <+: T₁.val) (hi : c.inputs.val <+: I₁.val)
    (hm : c.maps.val <+: M₁.val) (len kind first count : Usize) (waits : Bool) (f : Ys → ℕ → Moulin.Fp)
    (hroom : m.wires + len.val < 2 ^ 32 - 1)
    (hsz : T₁.val.length ≤ 2 ^ 32 * (c.nodes.val.length + 1) ∧ I₁.val.length ≤ 2 ^ 32 * (c.nodes.val.length + 1) ∧
      M₁.val.length ≤ c.nodes.val.length + 1)
    (hwait : waits = true → 0 < len.val ∧ ∀ nd, NodeAt m M₁ len kind first count nd → ∀ c' : program.Program, c'.terms = T₁ →
      c'.inputs = I₁ → c'.maps = M₁ → c'.lists = c.lists → c'.bounds = c.bounds → c'.kept = c.kept → c'.values = c.values →
      NodeIs c' (m.node len.val f waits).2 nd)
    (hform : waits = false →
      ((kind = program.TERMS ∧ first.val = c.terms.val.length ∧ I₁ = c.inputs ∧ M₁ = c.maps) ∨
        (kind ≠ program.TERMS ∧ first.val = c.inputs.val.length ∧ T₁ = c.terms ∧
          (kind = program.MAP → M₁.val.length = c.maps.val.length + 1) ∧ (kind ≠ program.MAP → M₁ = c.maps))) ∧
      ∀ nd, NodeAt m M₁ len kind first count nd → ∀ (P₁ : secret.Secret (alloc.vec.Vec field.Fp)) (W₁ : Usize),
        W₁.val = m.wires + len.val →
        (m.follows = false → (P₁ : alloc.vec.Vec field.Fp).val = pts c ++ List.replicate len.val field.Fp.ZERO) →
        (m.follows = true → P₁ = c.points) →
        Program.evaluate { c with terms := T₁, inputs := I₁, maps := M₁, points := P₁, wires := W₁ } nd ⦃ c₃ =>
          ∃ P₃, c₃ = { c with terms := T₁, inputs := I₁, maps := M₁, points := P₃, wires := W₁ } ∧
          (m.follows = false → (P₃ : alloc.vec.Vec field.Fp).val.length = m.wires + len.val ∧
            (∀ x < m.wires, (P₃ : alloc.vec.Vec field.Fp).val[x]? = (pts c)[x]?) ∧
            ∀ i < len.val, FpOk ((P₃ : alloc.vec.Vec field.Fp).val.getD (m.wires + i) 0#u64) ∧
              ∀ v, fpOf ((P₃ : alloc.vec.Vec field.Fp).val.getD (m.wires + i) 0#u64) = f (m.path v) i) ∧
          (m.follows = true → P₃ = P₁) ⦄) :
    Program.node { c with terms := T₁, inputs := I₁, maps := M₁ } len kind first count waits ⦃ r =>
      Is r.2 (m.node len.val f waits).2 ∧ IsW r.2 r.1 (Wv.run m.wires len.val) ∧ Ext c r.2 ⦄ := by
  have hwires := h.wires
  have hr := h.room.1.1
  have hfol := h.follows
  unfold Program.node
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
  obtain ⟨mp, hmp, emp⟩ : ∃ mp : Usize, (if M₁.val.isEmpty = true then ok 0#usize else M₁.len - 1#usize) = ok mp ∧
      mp.val = (if M₁.val.length = 0 then 0 else M₁.val.length - 1) := by
    by_cases e : M₁.val.length = 0
    · have e' : M₁.val.isEmpty = true := by rw [List.isEmpty_iff, ← List.length_eq_zero_iff]; exact e
      exact ⟨0#usize, by simp [e'], by simp [e]⟩
    · have e' : M₁.val.isEmpty = false := by
        rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff, ← List.length_eq_zero_iff]; exact e
      obtain ⟨r, hr', er⟩ := spec_imp_exists (show M₁.len - 1#usize ⦃ r => r.val = M₁.val.length - 1 ⦄ by step*)
      exact ⟨r, by simp [e', hr'], by simp [e, er]⟩
  rw [hmp]; simp only [bind_tc_ok]
  step as ⟨out, eout⟩
  have eout : out.val = m.wires := by rw [eout, Vec.cast32 _ (by omega), hwires.1]
  step as ⟨il, eil⟩
  have eil : il.val = len.val := by rw [eil, Vec.cast32 _ (by omega)]
  step as ⟨i1, ei1⟩
  step as ⟨i2, ei2⟩
  have hlt : i1 < i2 := by have := none_usize; rw [← ei2] at this; scalar_tac
  step
  refine spec_bind (?_ : _ ⦃ fun (s : secret.Secret (alloc.vec.Vec field.Fp)) =>
      (m.follows = false → (s : alloc.vec.Vec field.Fp).val = pts c ++ List.replicate len.val field.Fp.ZERO) ∧
      (m.follows = true → s = c.points) ⦄) fun s hs => ?_
  · split
    · next e =>
      have e' : m.follows = false := by
        cases hm' : m.follows
        · rfl
        · rw [hm'] at hfol; rw [e] at hfol; simp at hfol
      step with alloc.vec.from_elem_spec field.Fp.Insts.CoreCloneClone field.Fp.ZERO len (fp_clone _) as ⟨v, ev1, ev2⟩
      unfold secret.SecretVec.extend_from_slice
      simp only [secret.SecretVec.room, bind_tc_ok]
      have hl0 := (h.points e').1
      step with Vec.extend_spec field.Fp.Insts.CoreCloneClone fp_clone c.points (alloc.vec.Vec.deref v)
        (by rw [deref_val, ev1, List.length_replicate]; change (pts c).length + _ ≤ _; rw [hl0]; scalar_tac) as ⟨s', es'⟩
      exact ⟨fun _ => by rw [es', deref_val, ev1]; rfl, fun e2 => by rw [e'] at e2; cases e2⟩
    · next e =>
      rw [spec_ok]
      refine ⟨fun e' => ?_, fun _ => rfl⟩
      exfalso; apply e; apply UScalar.eq_of_val_eq; rw [hfol, e']; rfl
  · obtain ⟨hs1, hs2⟩ := hs
    have hmax : m.wires + len.val ≤ Usize.max := by scalar_tac
    have hW : i1.val = m.wires + len.val := by rw [ei1, hwires.1]
    have hPs : m.follows = false → (s : alloc.vec.Vec field.Fp).val.length = m.wires + len.val ∧
        ∀ x < m.wires, (s : alloc.vec.Vec field.Fp).val[x]? = (pts c)[x]? := fun e' => by
      have hl0 := (h.points e').1
      rw [hs1 e']; exact ⟨by simp [hl0], fun x hx => List.getElem?_append_left (by omega)⟩
    have hFs : m.follows = true → (s : alloc.vec.Vec field.Fp).val = [] := fun e' => by rw [hs2 e']; exact (h.follower e').1
    split
    · next hw =>
      have hw' : waits = true := by simpa using hw
      obtain ⟨hl0, hnd⟩ := hwait hw'
      have hpush : c.nodes.val.length < Usize.max := by have := h.sizes.2.1; scalar_tac
      step as ⟨N, eN⟩
      step as ⟨o2, eo2⟩
      have eo2 : o2.val = m.wires := by rw [eo2, UScalar.cast_val_eq, eout]; exact Nat.mod_eq_of_lt (by scalar_tac)
      step as ⟨fl, efl⟩
      have efl : fl.val = min c.floor.val m.wires := by
        rw [efl]; simp only [core.cmp.impls.OrdUsize.min]; split_ifs <;> scalar_tac
      step with Vec.Wires.run_spec c out len (by omega) as ⟨w, hw1⟩
      subst hw'
      have e : Ext c { c with points := s, wires := i1, nodes := N, terms := T₁, inputs := I₁, maps := M₁, floor := fl } :=
        ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, id⟩
      have hnd' := hnd ⟨out, il, kind, first, count, mp⟩ ⟨eout, eil, rfl, rfl, rfl, emp⟩
        { c with points := s, wires := i1, nodes := N, terms := T₁, inputs := I₁, maps := M₁, floor := fl } rfl rfl rfl rfl rfl rfl rfl
      have hNl : N.val.length = c.nodes.val.length + 1 := by rw [eN]; simp
      have hsn := h.sizes.2.1
      refine ⟨Is.node h len.val f true s i1 N T₁ I₁ M₁ fl hroom hW ht hi hm ⟨by omega, by omega, by rw [hNl]; exact hsz.1,
          by rw [hNl]; exact hsz.2.1⟩ (.inl ⟨rfl, hl0, _, eN, eout, eil, efl, hnd'⟩) (fun e' => ⟨(hPs e').1, (hPs e').2,
          fun i hi' => ?_⟩) hFs, by rw [← eout]; exact hw1.ext ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, id⟩, ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, id⟩⟩
      have hl1 := (h.points e').1
      have hz : (s : alloc.vec.Vec field.Fp).val.getD (m.wires + i) 0#u64 = field.Fp.ZERO := by
        rw [hs1 e', ← hl1]; exact getD_zeros _ hi'
      rw [hz]
      exact ⟨zero_ok, fun _ => zero_val, fun e2 => by cases e2⟩
    · next hw =>
      have hw' : waits = false := by simpa using hw
      subst hw'
      obtain ⟨hk, hev⟩ := hform rfl
      simp only [bind_assoc]
      refine spec_bind (hev ⟨out, il, kind, first, count, mp⟩ ⟨eout, eil, rfl, rfl, rfl, emp⟩ s i1 hW hs1 hs2) ?_
      rintro c₃ ⟨P₃, rfl, hP3, hF3⟩
      have hP3' : m.follows = false → (P₃ : alloc.vec.Vec field.Fp).val.length = m.wires + len.val ∧
          (∀ x < m.wires, (P₃ : alloc.vec.Vec field.Fp).val[x]? = (pts c)[x]?) ∧
          ∀ i < len.val, FpOk ((P₃ : alloc.vec.Vec field.Fp).val.getD (m.wires + i) 0#u64) ∧
            (false = true → ((P₃ : alloc.vec.Vec field.Fp).val.getD (m.wires + i) 0#u64).val = 0) ∧
            (false = false → ∀ v, fpOf ((P₃ : alloc.vec.Vec field.Fp).val.getD (m.wires + i) 0#u64) = f (m.path v) i) :=
        fun e' => by
          obtain ⟨a1, a2, a3⟩ := hP3 e'
          exact ⟨a1, a2, fun i hi' => ⟨(a3 i hi').1, (fun e2 => nomatch e2), fun _ => (a3 i hi').2⟩⟩
      have hF3' : m.follows = true → (P₃ : alloc.vec.Vec field.Fp).val = [] := fun e' => by rw [hF3 e']; exact hFs e'
      have hsn := h.sizes
      rcases hk with ⟨hkT, hf1, hI, hM⟩ | ⟨hkT, hf1, hT, hkM1, hkM2⟩
      · rw [if_pos hkT]
        simp only [alloc.vec.Vec.truncate, bind_tc_ok]
        have hkM : ¬ kind = program.MAP := by
          rw [hkT]; unfold program.TERMS program.MAP; decide
        rw [if_neg hkM]
        simp only [bind_tc_ok]
        step with Vec.Wires.run_spec c out len (by omega) as ⟨w, hw1⟩
        subst hI hM
        have htk : T₁.val.take first.val = c.terms.val := by rw [hf1]; exact (List.prefix_iff_eq_take.1 ht).symm
        refine ⟨Is.node h len.val f false P₃ i1 c.nodes _ c.inputs c.maps c.floor hroom hW
          (by rw [alloc.vec.Vec.from_val, htk]) hi hm ⟨by omega, hsn.2.2.1, by rw [alloc.vec.Vec.from_val, htk]; exact hsn.2.2.2.1,
            hsn.2.2.2.2⟩ (.inr ⟨rfl, rfl, rfl⟩) hP3' hF3', by rw [← eout]; exact hw1.ext ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, id⟩, ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, id⟩⟩
      · rw [if_neg hkT]
        simp only [alloc.vec.Vec.truncate, bind_tc_ok]
        subst hT
        have hik : I₁.val.take first.val = c.inputs.val := by rw [hf1]; exact (List.prefix_iff_eq_take.1 hi).symm
        by_cases hkm : kind = program.MAP
        · rw [if_pos hkm]
          have hM1 := hkM1 hkm
          step as ⟨q, eq⟩
          step with Vec.Wires.run_spec c out len (by omega) as ⟨w, hw1⟩
          have hmk : M₁.val.take q.val = c.maps.val := by
            rw [show q.val = c.maps.val.length by scalar_tac]; exact (List.prefix_iff_eq_take.1 hm).symm
          refine ⟨Is.node h len.val f false P₃ i1 c.nodes c.terms _ _ c.floor hroom hW List.prefix_rfl
            (by rw [alloc.vec.Vec.from_val, hik]) (by rw [alloc.vec.Vec.from_val, hmk])
            ⟨by omega, by rw [alloc.vec.Vec.from_val, hmk]; exact hsn.2.2.1, hsn.2.2.2.1,
              by rw [alloc.vec.Vec.from_val, hik]; exact hsn.2.2.2.2⟩ (.inr ⟨rfl, rfl, rfl⟩) hP3' hF3', by rw [← eout]; exact hw1.ext ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, id⟩, ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, id⟩⟩
        · rw [if_neg hkm]
          simp only [bind_tc_ok]
          have hM2 := hkM2 hkm
          subst hM2
          step with Vec.Wires.run_spec c out len (by omega) as ⟨w, hw1⟩
          refine ⟨Is.node h len.val f false P₃ i1 c.nodes c.terms _ c.maps c.floor hroom hW List.prefix_rfl
            (by rw [alloc.vec.Vec.from_val, hik]) List.prefix_rfl
            ⟨by omega, hsn.2.2.1, hsn.2.2.2.1, by rw [alloc.vec.Vec.from_val, hik]; exact hsn.2.2.2.2⟩ (.inr ⟨rfl, rfl, rfl⟩)
            hP3' hF3', by rw [← eout]; exact hw1.ext ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, id⟩, ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, id⟩⟩
end Refine.MoulinMajorityFull.Prog.Node

import NistP.Word.Subst
import NistP.Word.NormSound
/-! # Soundness of the replacement of nodes -/
namespace NistP.Word
open Isa Isa.Sym

theorem setFront_rel {σ τ} : ∀ (front : List Nat) (l : List SV) (e : SEnv), e.Rel σ τ → Vals σ l (front.map τ) →
    (setFront e front l).Rel σ τ
  | [], _, _, h, _ => by simpa [setFront] using h
  | _ :: _, [], _, h, _ => h
  | i :: r, v :: l, e, h, hv =>
    setFront_rel r l _ (h.set (hv 0 v rfl)) fun j w hw => by simpa using hv (j + 1) w (by simpa using hw)

theorem substFn_sound {F f front g h} (hn : f.nIn = g.nIn) (hg : ∀ x, (f.withOuts front).eval F x = g.eval F x)
    (e : substFn f front g = some h) (x : List W) : h.eval F x = f.eval F x := by
  unfold substFn at e
  dsimp only at e
  split at e
  · cases e
  rename_i outs b h1
  rw [Bool.cond_eq_ite] at e
  split at e
  case isFalse => cases e
  rename_i c
  simp only [Bool.and_eq_true] at c
  rw [flatten_sound (Inlines.nil F) e]
  have hc := keepCall_ok (total F)
  obtain ⟨l1, s1⟩ := symFn_sound (kb := false) hc g (deadOf g) ((idArgs f.nIn).map ofSlices) (Bld.init f.nIn)
  generalize symFn false keepCall g (deadOf g) ((idArgs f.nIn).map ofSlices) (Bld.init f.nIn) = r at *
  generalize deadStop _ _ _ _ = dead at *
  obtain ⟨l2, s2⟩ := symBody_sound (kb := false) hc f.body dead f.nIn
    (setFront (SEnv.setAll .nil 0 f.nIn ((idArgs f.nIn).map ofSlices)) front r.1) r.2
  obtain ⟨l3, _, _⟩ := toAtoms_sound h1
  have base : b.base = f.nIn := l3.1.trans (l2.1.trans l1.1)
  have hb := finish_holds (F := F) c.1.2 outs x
  rw [base] at hb
  have hx := args_vals (F := F) (body := b.body) (outs := outs) c.2 x
  have h3 := hb.mono l3
  have v1 := s1 _ _ (h3.mono l2) hx
  have e1 : g.eval (total F) ((idArgs f.nIn).map (·.val x)) = front.map (f.nodes F.fn x) := by
    rw [hn, eval_idArgs]
    exact (hg x).symm.trans (by simp [Fn.withOuts, Fn.eval, Fn.nodes, Atom.eval])
  rw [e1] at v1
  refine toAtoms_vals h1 hb (by simp [Fn.eval]) (Vals.map (s2 _ _ h3 (setFront_rel _ _ _ ?_ v1)
    (f.nodes_sat (total F) x c.1.1)) f.outs)
  refine SEnv.Rel.setAll _ _ _ _ (fun i v h => by simp at h) fun j v hj h => ?_
  have := hx j v h
  rw [Nat.zero_add, f.nodes_in F x j hj]
  simpa [idArgs, List.getD, hj, Arg.val, catEval_whole, Atom.eval] using this

/-- STATUS: replacing nodes by a function that is shown, by cases, to compute them keeps the value of a word function. -/
theorem plainOf_sound {F f front g groups h} (e : plainOf f front g groups = some h) (x : List W) :
    h.eval F x = f.eval F x := by
  unfold plainOf at e
  rw [Bool.cond_eq_ite] at e
  split at e
  case isFalse => cases e
  rename_i c
  simp only [Bool.and_eq_true, beq_eq, decide_eq_true_eq] at c
  exact substFn_sound c.1 (sameByCases_sound c.2) e x

theorem narrow_sound {F g l h} (e : narrow g l = some h) (x : List W)
    (hx : ∀ p ∈ l, (x.getD p.1 0).toNat < 2 ^ p.2) : h.eval F x = g.eval F x := by
  unfold narrow at e
  split at e
  · cases e
  rename_i h1 e1
  rw [flatten_sound (Inlines.nil F) e, normAt_sound (Inlines.nil F) e1, ← eval_idArgs F g x]
  congr 1
  simp only [narrowArgs, idArgs, List.map_map]
  apply List.map_congr_left
  intro i _
  have : (x.getD i 0).toNat < 2 ^ (l.lookup i).getD 64 := by
    cases hl : l.lookup i with
    | none => exact (x.getD i 0).isLt
    | some k =>
      obtain ⟨l1, l2, rfl, _⟩ := List.lookup_eq_some_iff.1 hl
      exact hx (i, k) (by simp)
  simp only [Function.comp, Arg.val, catEval_whole, Atom.eval]
  simp only [catEval, catNat, Atom.eval, Nat.shiftRight_zero, Nat.mod_eq_of_lt this, Nat.mul_zero, Nat.add_zero,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

end NistP.Word

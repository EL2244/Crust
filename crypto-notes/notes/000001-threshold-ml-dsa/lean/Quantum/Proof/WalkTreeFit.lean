import Quantum.Proof.WalkTreeDefs
import Quantum.Proof.WalkUnroll
import Common.Oracle
import Common.Prog
/-! # The run of a tree is sound and keeps the counts -/
noncomputable section
set_option linter.unusedSectionVars false
open Classical Finset
namespace Common.Walk
open Quantum Compressed
open scoped ENNReal
variable {X V A α : Type} {Y : X → Type} {S : Regs}

variable [Fintype V] [Nonempty V] {F : Finset X} {m : (x : X) → V → Y x} {t : Tree S (Bit X) (Bit.Reply Y) α}
  {a : Bit X → Bool} {pt : X → Bool} {J q d h n n' : ℕ}
theorem sub_shift (K a b h : ℕ) (hb : b ≤ a) : K * a + h - K * b = K * (a - b) + h := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [Nat.add_sub_cancel_left, Nat.mul_add, Nat.add_assoc, Nat.add_sub_cancel_left]

theorem fit_aux (t : Tree S (Bit X) (Bit.Reply Y) α) : ∀ (q d h n n' : ℕ) (Ψ : St S.Basis F V),
    t.Caps (fun _ => false) (Law.Plain a · J) q d 0 → Law.Calls (fun c => !c.2) t.skel h →
    Law.Calls (fun c => c.2) t.skel n → Law.Calls (fun c => c.2 && pt c.1.point) t.skel n' →
    (toRun F m J t).Fit (fun c => pt c.1) Ψ ((2 * J - 1) * q + h) ((2 * J - 1) * d + h) n n' := by
  induction t with
  | ret x => intros; simp [toRun, Run.Fit]
  | draw p k ih =>
    intro q d h n n' Ψ hc hh hn hn'
    simp only [Tree.Caps] at hc
    simp only [Tree.skel, Law.Calls] at hh hn hn'
    simp only [toRun]
    split_ifs with hfin
    · refine Or.inr ⟨by simp, by simp, fun o => ?_⟩
      have hm := hfin.mem_toFinset.1 (hfin.toFinset.equivFin.symm o).2
      simpa using ih _ q d h n n' _ (hc _ hm) (hh _ hm) (hn _ hm) (hn' _ hm)
    · simp [Run.Fit]
  | ask c k ih =>
    intro q d h n n' Ψ hc hh hn hn'
    simp only [Tree.Caps] at hc
    simp only [Tree.skel, Law.Calls] at hh hn hn'
    simp only [toRun]
    split_ifs with hF hb
    · simp only [hb, Bool.not_true, Bool.toNat_false, Bool.true_and, Bool.toNat_true, Nat.sub_zero] at hh hn hn'
      refine Or.inr ⟨hn.1, hn'.1, fun v => ?_⟩
      exact ih _ q d h (n - 1) (n' - (pt c.1.point).toNat) _ (by simpa using hc.2 _) (hh.2 _) (hn.2 _) (hn'.2 _)
    · have hb' : c.2 = false := by simpa using hb
      simp only [hb', Bool.not_false, Bool.toNat_true, Bool.toNat_false, Bool.false_and, Nat.sub_zero] at hh hn hn'
      refine Or.inr ⟨by simp; omega, by omega, fun o => ?_⟩
      have e1 : (2 * J - 1) * q + h - 1 * 1 = (2 * J - 1) * q + (h - 1) := by omega
      have e2 : (2 * J - 1) * d + h - 1 = (2 * J - 1) * d + (h - 1) := by omega
      rw [e1, e2]
      exact ih _ q d (h - 1) n n' _ (by simpa using hc.2 _) (hh.2 _) (hn.2 _) (hn'.2 _)
    · simp [Run.Fit]
  | act r op k ih =>
    intro q d h n n' Ψ hc hh hn hn'
    simp only [Tree.Caps] at hc
    simp only [Tree.skel, Law.Calls] at hh hn hn'
    simp only [toRun]
    refine Or.inr ⟨by simp, by simp, fun o => ?_⟩
    simpa using ih o q d h n n' _ (hc.2 o) (hh o (by simp)) (hn o (by simp)) (hn' o (by simp))
  | layer l f k ih =>
    intro q d h n n' Ψ hc hh hn hn'
    simp only [Tree.Caps] at hc
    simp only [Tree.skel] at hh hn hn'
    obtain ⟨-, hl, hd, hk⟩ := hc
    simp only [toRun]
    refine Or.inr ⟨?_, ?_, fun _ => ?_⟩
    · exact (Nat.mul_le_mul_left _ hl).trans (Nat.le_add_right _ _)
    · exact (Nat.le_mul_of_pos_right _ hd).trans (Nat.le_add_right _ _)
    · have e2 : (2 * J - 1) * d + h - (2 * J - 1) = (2 * J - 1) * (d - 1) + h := by
        have := sub_shift (2 * J - 1) d 1 h hd; simpa using this
      rw [sub_shift _ _ _ _ hl, e2]
      exact ih _ _ h n n' _ hk hh hn hn'

theorem toRun_fit (H : Counts t a pt J q d h n n') (Ψ : St S.Basis F V) :
    (toRun F m J t).Fit (fun c => pt c.1) Ψ ((2 * J - 1) * q + h) ((2 * J - 1) * d + h) n n' :=
  fit_aux t q d h n n' Ψ H.caps H.peeks H.own H.part
theorem value_map {C B' : Type} [Zero A] [Zero B'] (g : A → B') (g0 : g 0 = 0) (h : C → V)
    (p : Prog C (fun _ => V) A) : value h (g <$> p) = g (value h p) := by
  induction p with
  | ret x => rfl
  | draw p k _ => exact g0.symm
  | ask c k ih => exact ih _
theorem plain_map' {Q B' : Type} {R : Q → Type} {o : Q → Bool} (g : A → B') {p : Prog Q R A} {j : ℕ}
    (hp : Law.Plain o p j) : Law.Plain o (g <$> p) j := by
  induction p generalizing j with
  | ret x => trivial
  | draw p k _ => exact hp.elim
  | ask c k ih => exact ⟨hp.1, hp.2.1, fun r => ih r (hp.2.2 r)⟩
theorem plain_down [Zero A] {op : X → Prop} (ho : ∀ c, a c → op c.1.point) {p : Prog (Bit X) (Bit.Reply Y) A} {j : ℕ}
    (hp : Law.Plain a p j) : Law.Plain (fun c : F => decide (op c.1)) (down F m p) j := by
  induction p generalizing j with
  | ret x => trivial
  | draw p k _ => trivial
  | ask c k ih =>
    simp only [down]
    split_ifs with hF
    · exact ⟨decide_eq_true (ho c hp.1), hp.2.1, fun v => ih _ (hp.2.2 _)⟩
    · trivial
/-- Steps may be listed under other names. -/
theorem moves_stack {C B ι ι' : Type} [Fintype C] [Fintype B] [Fintype ι] [Fintype ι'] {op : C → Prop} {r k : ℕ}
    (e : ι' ≃ ι) {f : ι → St B C V → St B C V} (hf : Moves op r k (stack f)) : Moves op r k (stack fun o => f (e o)) :=
  hf.comp (moves_equiv ((Equiv.refl B).prodCongr e))
theorem moves_draw {C B β : Type} [Fintype C] [Fintype B] {op : C → Prop} (p : PMF β) (hp : p.support.Finite) :
    Moves op 0 0 (stack fun (o : Fin hp.toFinset.card) (Ψ : St B C V) =>
      ((√(p (hp.toFinset.equivFin.symm o)).toReal : ℝ) : ℂ) • Ψ) := by
  have one : ∑ o : Fin hp.toFinset.card, (p (hp.toFinset.equivFin.symm o)).toReal = 1 := by
    rw [Equiv.sum_comp hp.toFinset.equivFin.symm fun b : hp.toFinset => (p b).toReal,
      Finset.sum_coe_sort hp.toFinset fun b => (p b).toReal, ← ENNReal.toReal_sum fun b _ => p.apply_ne_top b,
      ← tsum_eq_sum (L := .unconditional β) fun b hb => by simpa [PMF.mem_support_iff] using hb, p.tsum_coe]
    rfl
  have := moves_act (op := op) (k := 0) (C := C) (V := V) (fun o : Fin hp.toFinset.card =>
    (((√(p (hp.toFinset.equivFin.symm o)).toReal : ℝ) : ℂ) • (1 : Matrix B B ℂ))) (by
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        smul_smul, ← Finset.sum_smul, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt ENNReal.toReal_nonneg, ← Complex.ofReal_sum, one, Complex.ofReal_one, one_smul])
  convert this using 2
  funext o Ψ b h
  simp [app, Matrix.smul_mulVec]
theorem moves_layer {op : X → Prop} (ho : ∀ c, a c → op c.1.point) (l : Finset (Fin S.K))
    (f : S.X → Prog (Bit X) (Bit.Reply Y) S.V) (hf : ∀ x, Law.Plain a (f x) J) :
    Moves (fun c : F => op c.1) (2 * J - 1) l.card fun (Ψ : St S.Basis F V) z h =>
      Quantum.shift l (fun x => value h (down F m (f x))) (fun z' => Ψ z' h) z := by
  let e : S.Basis ≃ ((Fin S.K → S.X) × S.W) × (Fin S.K → S.V) :=
    ⟨fun z => ((z.1, z.2.2), z.2.1), fun y => (y.1.1, y.2, y.1.2), fun _ => rfl, fun _ => rfl⟩
  have u := moves_unroll (C := F) (V := V) (S := (Fin S.K → S.X) × S.W) (A := Fin S.K → S.V) (ι := l)
    (fun c => decide (op c.1)) J (fun s i => (fun y => (Pi.single i.1 y : Fin S.K → S.V)) <$> down F m (f (s.1 i.1)))
    fun s i => plain_map' _ (plain_down ho (hf _))
  have v := ((moves_equiv (op := fun c : F => decide (op c.1) = true) (V := V) e.symm).comp u).comp (moves_equiv e)
  simp only [decide_eq_true_eq, Fintype.card_coe, Nat.zero_add, Nat.add_zero] at v
  convert v using 1
  funext Ψ z h
  have vm (i : Fin S.K) (p) := value_map (fun y => (Pi.single i y : Fin S.K → S.V)) (Pi.single_zero _) h p
  simp only [Function.comp, Quantum.shift, vm, e, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  congr 3
  funext i
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.single_apply]
  split_ifs with hi
  · rw [Finset.sum_eq_single (⟨i, hi⟩ : l) (fun b _ hb => if_neg fun h => hb (Subtype.ext h.symm)) (by simp), if_pos rfl]
  · rw [Finset.sum_eq_zero fun b _ => if_neg fun h : i = b.1 => hi (h ▸ b.2), sub_zero]
theorem sound_aux {op : X → Prop} (ho : ∀ c, a c → op c.1.point) (t : Tree S (Bit X) (Bit.Reply Y) α) : ∀ q d : ℕ,
    t.Caps (fun _ => false) (Law.Plain a · J) q d 0 → Law.Calls (fun c => !c.2 && !a c) t.skel 0 →
    (toRun F m J t).Sound fun c => op c.1 := by
  induction t with
  | ret x => intros; trivial
  | draw p k ih =>
    intro q d hc hh
    simp only [toRun]
    split_ifs with hfin
    · refine ⟨moves_draw p hfin, fun o => ?_⟩
      have hm := hfin.mem_toFinset.1 (hfin.toFinset.equivFin.symm o).2
      exact ih _ q d (hc _ hm) (hh _ hm)
    · trivial
  | ask c k ih =>
    intro q d hc hh
    have next (r) := ih r q d (by simpa using hc.2 r) (by simpa using hh.2 r)
    simp only [toRun]
    split_ifs with hF hb
    · exact fun v => next _
    · have ha : a c := by have := hh.1; cases h1 : c.2 <;> cases h2 : a c <;> simp_all
      exact ⟨moves_stack (Fintype.equivFin V).symm (moves_peek (⟨_, hF⟩ : F) (ho c ha)), fun o => next _⟩
    · trivial
  | act r K k ih =>
    intro q d hc hh
    exact ⟨moves_act K hc.1, fun o => ih o q d (hc.2 o) (hh o (by simp))⟩
  | layer l f k ih =>
    intro q d hc hh
    exact ⟨(moves_layer ho l f hc.1).comp (moves_equiv (Equiv.prodUnique S.Basis (Fin 1))),
      fun _ => ih _ _ hc.2.2.2 hh⟩

theorem toRun_sound (H : Counts t a pt J q d h n n') (op : X → Prop) (ho : ∀ c, a c → op c.1.point) :
    (toRun F m J t).Sound fun c => op c.1 := sound_aux ho t q d H.caps H.only
end Common.Walk

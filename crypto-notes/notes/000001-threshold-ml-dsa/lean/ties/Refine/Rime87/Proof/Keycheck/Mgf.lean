import Refine.Rime87.Proof.Keycheck.Step
/-! # keycheck.rs: the bound on the logarithm of the moment generating function -/
namespace Rime.Mldsa87.MaskedForm.Tie
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset Common Rust rime Rime.Mldsa87.MaskedForm.Tie.Kern

def vec128 (a : Array I64 128#usize) : Vector ℤ 128 := .ofFn fun m => (a.val[m.val]!).val
namespace Mgf
/-- The model's state after i steps. -/
def turns (v : Vector ℤ 128) (i : ℕ) : Vector ℤ 128 × ℤ × Bool := ((List.range i).map (60 - ·)).foldl mgfStep (v, 0, true)
theorem turns_succ (v : Vector ℤ 128) (i : ℕ) : turns v (i + 1) = mgfStep (turns v i) (60 - i) := by
  simp only [turns, List.range_succ, List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
theorem logMgf_eq (v : Vector ℤ 128) : logMgf v = (turns v 59).2 := by rw [logMgf, turns]
theorem turns_zero (v : Vector ℤ 128) : turns v 0 = (v, 0, true) := rfl
theorem clear_ext (e : Array I32 512#usize) :
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes) e ⦃ _ => True ⦄ := by
  have aux : ∀ l : List I32, zeroize.each (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes).zeroize l ⦃ _ => True ⦄ := by
    intro l
    induction l with
    | nil => simp [zeroize.each]
    | cons x l ih =>
      unfold zeroize.each
      exact spec_bind (Pₘ := fun _ => True) ((spec_ok _).2 trivial) fun _ _ => spec_bind ih fun _ _ => by simp
  unfold Array.Insts.ZeroizeZeroize.zeroize
  exact spec_bind (aux _) fun _ _ => by simp
def Meets (v : Vector ℤ 128) (i : ℕ) (x : Array I64 128#usize × Array I32 512#usize × I64 × I64) : Prop :=
  Zeros x.2.1 ∧ (∀ m : Fin 128, m ≠ 0 → at' x.1 m = (turns v i).1[m]) ∧ (∀ m, 1 ≤ m → m < 128 → (at' x.1 m).natAbs ≤ 2 ^ 50) ∧
    (turns v i).2.1 = x.2.2.1.val ∧ x.2.2.1.val.natAbs ≤ i * 2 ^ 40 ∧ ((turns v i).2.2 = true ↔ 0 ≤ x.2.2.2.val)
theorem loop_spec (tau n : Usize) (ht : tau.val = 60) (hn : n.val = 59) (v : Vector ℤ 128) (a : Array I64 128#usize)
    (e : Array I32 512#usize) (h : Meets v 0 (a, e, 0#i64, 0#i64)) :
    keycheck.log_mgf_loop { start := 0#usize, «end» := n } tau a e 0#i64 0#i64 ⦃ Meets v 59 ⦄ := by
  unfold keycheck.log_mgf_loop
  refine range_loop _ 59 (Meets v) _ _ _ hn (by simp) h ?_ ?_
  · rintro i it it' ⟨a, e, b, o⟩ hi en ⟨h1, h2, h3, h4, h5, h6⟩
    unfold keycheck.log_mgf_loop.body
    dsimp only at *; rw [en]; simp only [bind_tc_ok, Std.lift]
    refine spec_bind (Usize.sub_spec (by omega)) fun k hk => ?_
    replace hk : k.val = 60 - i.val := by scalar_tac
    refine spec_bind (step_spec a e k _ (turns v i.val).2.1 (turns v i.val).2.2 h2 h3 h1 (by omega) (by omega)) ?_
    rintro ⟨⟨t, f⟩, a1, e1⟩ ⟨g1, g2, g3, g4, g5, g6⟩
    dsimp only at g1 g2 g3 g4 g5 g6 ⊢
    rw [hk, show ((turns v i.val).1, (turns v i.val).2.1, (turns v i.val).2.2) = turns v i.val from rfl, ← turns_succ] at g2 g4 g6
    refine spec_bind (add64 rfl rfl (by omega)) fun b1 hb => (spec_ok _).2 ⟨_, rfl, g1, g2, g3, ?_, ?_, ?_⟩
    · rw [g4, h4, hb]
    · dsimp only; omega
    · rw [g6, h6, or_nonneg]
  · rintro it ⟨a, e, b, o⟩ en h
    unfold keycheck.log_mgf_loop.body
    dsimp only; rw [en]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
end Mgf
/-- Entry 0 of a is not read. -/
theorem log_mgf_spec (tau : Usize) (ht : tau.val = 60) (a : Array I64 128#usize) (v : Vector ℤ 128) (h : ∀ m : Fin 128, m ≠ 0 → (vec128 a)[m] = v[m])
    (ha : ∀ m : Fin 128, ((vec128 a)[m]).natAbs ≤ 2 ^ 50) :
    keycheck.log_mgf tau a ⦃ r => (r.1.1.val, r.1.2) = logMgf v ∧ r.1.1.val.natAbs ≤ 2 ^ 50 ⦄ := by
  have e (m : Fin 128) : (vec128 a)[m] = Mgf.at' a m := by simp only [vec128, Fin.getElem_fin, Vector.getElem_ofFn]; rfl
  have z (n : ℕ) (hn : n < 512) : Mgf.at' (Array.repeat 512#usize 0#i32) n = 0 := by
    rw [Mgf.at', Array.repeat_val, getElem!_pos _ n (by rw [List.length_replicate]; exact hn), List.getElem_replicate]; rfl
  unfold keycheck.log_mgf
  refine spec_bind (Usize.sub_spec (by scalar_tac)) fun n hn => ?_
  refine spec_bind (Mgf.loop_spec tau n ht (by scalar_tac) v a _ ?_) ?_
  · rw [Mgf.Meets, Mgf.turns_zero]
    refine ⟨⟨z _ (by omega), z _ (by omega), z _ (by omega), z _ (by omega)⟩, fun m hm => ?_, fun m _ m1 => ?_, rfl, by simp, by simp⟩
    · exact (e m).symm.trans (h m hm)
    · have := ha ⟨m, m1⟩
      rwa [e] at this
  rintro ⟨a1, e1, b, o⟩ hm
  unfold Mgf.Meets at hm
  obtain ⟨-, -, -, h4, h5, h6⟩ := hm
  dsimp only at h4 h5 h6 ⊢
  refine spec_bind (Mgf.clear_ext e1) fun _ _ => (spec_ok _).2 ⟨?_, by dsimp only; omega⟩
  rw [Mgf.logMgf_eq]
  generalize Mgf.turns v 59 = s at h4 h6
  refine Prod.ext h4.symm (Bool.eq_iff_iff.2 ?_)
  rw [h6]; simp
end Rime.Mldsa87.MaskedForm.Tie

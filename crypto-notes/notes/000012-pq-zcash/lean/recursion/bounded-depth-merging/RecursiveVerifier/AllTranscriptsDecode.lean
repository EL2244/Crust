import RecursiveVerifier.NamedExtractorStep
open Finset Classical
set_option maxRecDepth 8000
set_option linter.deprecated false
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace RecursiveVerifier.Tag.Lay
open TowerProofs TowerField Rows
open TowerProofs.BlakeCipher hiding Cell sig own prim ideal bun wt own_inj Path Agree Ex Inv step Wf wf_density own_wf
open ChildLayoutSteps (Cell)
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
variable (N : Lay) {α : Type} (p : N.X → IOP (List K) Cell (List K) α) (Φ : N.X → List (Tab (List K)) → α → Prop)
/-- no collision in a class (so tabs = all openings, tab_iff), and EVERY accepted transcript decodes -/
def KnowA (D : Finset (In × Cell)) : Prop := ¬ N.sig.Col (· ∈ D) ∧ ∀ x tr a, N.fmt.Acc (· ∈ D) x (ver (p x)) [] tr a → Φ x (N.fmt.tabs (· ∈ D) x tr) a
variable {N p Φ}
theorem rareA {ε : ℝ} (s : ∀ x, (p x).Safe ε (Φ x) []) (e0 : 1 / 2 ^ 152 ≤ ε) {Q : ℕ} (q0 : Q ≤ 2 ^ 131) : (bun N.xo).ideal.Rare (¬ N.KnowA p Φ ·) ∅ Q (ρ * (Q * ε + 1 / 2 * Q ^ 2 / 2 ^ 256)) := Ideal.rare _ (fun _ => id) fun A hQ => by
  rw [Ideal.PrC_empty]
  have e1 : 0 ≤ ε := le_trans (by positivity) e0
  have r0 := zero_le_one.trans rho1
  have ro : 2 ^ 131 * 257 < Fintype.card Out ∧ (Fintype.card Out : ℝ) ≤ ρ * (Fintype.card Out - (2 ^ 131 : ℕ) * (257 : ℕ) * (257 : ℕ) : ℝ) := by
    rw [card_O]; set_option exponentiation.threshold 600 in norm_num [ρ]
  have rp := rho_pow ro.1 (by omega) ro.2 r0
  have st := (bun N.xo).step (R := N.sig.Rb (N.fmt.Bad ε (fun x => ver (p x)) Φ)) (u := ε) (v := 1 / 2 ^ 256) e1 (by positivity) ro.1 rp.1 rp.2
    (fun D x n => by have := N.wt.fwd (fun B x => N.fmt.bad_density _ _ e1 B x) D x n; rw [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at this; exact this) fun D k y _ n => by
      refine le_trans (Nat.cast_le.2 (card_le_card fun v m => mf.2 ⟨mem_univ _, ?_⟩)) (wf_density.trans (mul_le_mul_of_nonneg_right (e0.trans (le_add_of_nonneg_right (by positivity))) (by positivity)))
      obtain ⟨f, c, -, b⟩ := (mf.1 m).2
      have : N.Sl ((bun N.xo).own (k, v)).1.ct := by
        by_contra g
        refine ((Sig.flip fun u => ?_).1 b).elim n fun ⟨_, _, _, ⟨_, t, _⟩, _⟩ => g t.sl
        simp only [Sig.L1, Sig.forb, if_neg g, Sum.elim_inr, mem_union, mem_biUnion, notMem_empty, false_or, or_false] at u
        obtain ⟨e, me, u⟩ := u; split_ifs at u with a b b; cases b; cases u; exact f e me (Sum.inr.inj b); cases u
      exact own_wf (N.wf _ this)
  exact ((bun N.xo).ideal.bound0 (by positivity) (by positivity) st Sig.not_rb_empty q0 A hQ fun ω c => by_contra fun n => c ⟨fun k => n (.inl k), fun x tr a k =>
    N.fmt.readout (ver := fun x => ver (p x)) (fun _ _ => id) n (fun _ => norm_safe _ _ (s x)) k⟩).trans (le_of_eq (by ring))
end RecursiveVerifier.Tag.Lay
namespace RecursiveVerifier
open TowerProofs TowerField TowerProofs.Rows Tag
theorem step_all {kl : ℕ → ℕ → List ℕ} (dm : Fin 3 → Fin 256) (i : Function.Injective dm) {r : ℕ} (hr : r < 256) (key : D) (G : Fin 3 → List K → ℕ → ℕ → Lc) (hk : ∀ q r, ∀ c ∈ kl q r, c < 16384)
    (hG : ∀ y x q r, ∀ e ∈ G y x q r, e.1 + 256 * (sp y).zb < 2 ^ ((sp y).nb + 8)) {Q : ℕ} (q : Q ≤ 2 ^ 131) :
    (bun (xo r)).ideal.Rare (¬ (lay dm i hr key).KnowA (fun y => (sp y).VN kl (G y)) (fun y => (sp y).DecN kl (G y)) ·) ∅ Q (BlakeCipher.ρ * (Q * (1 / 2 ^ 132) + 1 / 2 * Q ^ 2 / 2 ^ 256)) :=
  @Lay.rareA (lay dm i hr key) _ _ _ _ (fun y => Shp.know_rows (sp_ok y) hk (hG y)) (by norm_num) _ q
/-- Dec can fail: a first table with fewer than a opened places has no Dec -/
theorem dec_few (s : Shp) (kl G U o) (S : Finset ℕ) (h : ∀ x, x ∉ S → U.headD (fun _ => none) x = none) (l : #S < s.a) : ¬ s.Dec kl G U o := fun ⟨f, a, _⟩ => by
  refine absurd (a.2.trans ?_) (not_le.2 l)
  refine card_le_card_of_injOn (fun x => x.1) (fun x m => ?_) (fun _ _ _ _ e => Fin.ext e)
  by_contra c; obtain ⟨_, e, _⟩ := (mem_filter.1 m).2; dsimp only at e c; rw [h _ c] at e; cases e
/-- the rows can fail: one linear row 'word 168 = 0' against x0 = 1 -/
theorem rows_no (s : Shp) (kl v) : ¬ RowsW s kl (fun q _ => if q = 3 then [(168, ⟨1, 0, 0⟩)] else []) [1] v := fun h => by
  have a := h.1 0 (by omega); have b := (h.2.2 0 (by positivity)).2.1
  simp only [if_true, TowerField.lcv, Nat.add_zero] at a b; rw [a] at b; revert b; decide +kernel
/-- trivial at x = 0: the rows are homogeneous -/
theorem lcv0 : ∀ l : Lc, iF (TowerField.lcv (fun _ => 0#64) l) = 0
  | [] => iF_zero
  | e :: l => by rw [TowerField.lcv, iF_add, iF_mul, lcv0 l, add_zero]; exact mul_eq_zero_of_right _ iF_zero
#print axioms step_all
#print axioms dec_few
#print axioms rows_no
#print axioms lcv0
example := @fold_rare default foSeal foSeal_ok
end RecursiveVerifier

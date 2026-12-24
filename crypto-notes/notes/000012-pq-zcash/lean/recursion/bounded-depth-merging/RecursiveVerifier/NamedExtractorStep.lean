import RecursiveVerifier.CappedGames
/-! The step with a NAMED extractor: unique decoding of tree 1 on the points of g, then interpolation of tree 0. -/
open Finset Classical
set_option maxRecDepth 8000
set_option linter.deprecated false
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace RecursiveVerifier.Tag.Lay
open TowerProofs TowerField Rows
open TowerProofs.BlakeCipher hiding Cell sig own prim ideal bun wt own_inj Path Agree Ex Inv step Wf wf_density own_wf
open ChildLayoutSteps (Cell)
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
variable {N : Lay} {α γ : Type} (f : α → γ)
theorem acc_bind {C x y} {p : IOP (List K) Cell (List K) α} : ∀ {b v pre suf}, N.fmt.Acc C x (norm (p.bind fun a => .ret (f a)) b v) pre suf y → ∃ a, N.fmt.Acc C x (norm p b v) pre suf a ∧ f a = y := by
  induction p with
  | ret a => intro _ _ _ _ h; cases h; exact ⟨a, .ret, rfl⟩
  | rej => intro _ _ _ _ h; cases h
  | send n k ih => exact ih _
  | commit n k ih => intro _ _ _ _ h; cases h with | commit h => exact (ih h).imp fun _ a => ⟨.commit a.1, a.2⟩
  | coin n k ih => intro _ _ _ _ h; cases h with | coin c m h => cases h with | send h => exact (ih _ h).imp fun _ a => ⟨.coin c m (.send a.1), a.2⟩
  | read l i k ih => intro _ _ _ _ h; cases h with | read m o h => exact (ih _ h).imp fun _ a => ⟨.read m o a.1, a.2⟩
variable (N) (p : N.X → IOP (List K) Cell (List K) α) (Φ : N.X → List (Tab (List K)) → α → Prop)
/-- p returns more than the verifier shows (f); the conclusion speaks of all of it -/
def KnowK (D : Finset (In × Cell)) : Prop := ∀ x y, N.Acc (prim N.xo (· ∈ D)) x ((p x).bind fun a => .ret (f a)) y → ∃ tr a, N.fmt.Acc (· ∈ D) x (ver (p x)) [] tr a ∧ f a = y ∧ Φ x (N.fmt.tabs (· ∈ D) x tr) a
variable {N p Φ}
theorem rareK {ε : ℝ} (s : ∀ x, (p x).Safe ε (Φ x) []) (e0 : 1 / 2 ^ 152 ≤ ε) {Q : ℕ} (q0 : Q ≤ 2 ^ 131) : (bun N.xo).ideal.Rare (¬ N.KnowK f p Φ ·) ∅ Q (ρ * (Q * ε + 1 / 2 * Q ^ 2 / 2 ^ 256)) := Ideal.rare _ (fun _ => id) fun A hQ => by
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
  refine ((bun N.xo).ideal.bound0 (by positivity) (by positivity) st Sig.not_rb_empty q0 A hQ fun ω c => by_contra fun n => c fun x a ⟨o, t⟩ => ?_).trans (le_of_eq (by ring))
  have g := (bun N.xo).ideal.log_gr ω A ∅ fun _ m => (notMem_empty _ m).elim
  obtain ⟨suf, k⟩ := t.acc (fun _ _ _ m m' => (g _ m).symm.trans (g _ m')) [] rfl rfl rfl fun _ => .start
  obtain ⟨b, k, e⟩ := acc_bind f k
  exact ⟨_, b, .send k, e, N.fmt.readout (ver := fun x => ver (p x)) (fun _ _ => id) n (fun _ => norm_safe _ _ (s x)) (.send k)⟩
end RecursiveVerifier.Tag.Lay
namespace RecursiveVerifier
open TowerProofs TowerField TowerProofs.Rows Tag
variable (s : Shp) (kl : ℕ → ℕ → List ℕ) (G : List K → ℕ → ℕ → Lc)
/-- fold coins, l3, seeds as a list, g -/
abbrev Ou := (List K × List K) × List FF × FF × (ℕ → KK × KK) × List K
noncomputable def Shp.VN : IOP (List K) HiddenFolds.Cl (List K) Ou := ((s.builtIop fun q r => mbL (kl q r)).VK fun x q r => mgL (256 * s.zb) (G x q r)).bind fun o => .ret (o.1, o.2.1, o.2.2.1, fun j => o.2.2.2.1 (.ofNat _ j), o.2.2.2.2)
theorem Shp.VN_eq : ((s.VN kl G).bind fun o => .ret o.1) = s.VL kl G := by rw [Shp.VN, bind3, Shp.VL, NarrowIop.V_eq]; rfl
/-- THE table that the extractor names (NarrowIop.Dec.one) holds words that satisfy the rows -/
def Shp.DecN (U : List (Tab (List K))) (o : Ou) : Prop := let Z := s.builtIop fun q r => mbL (kl q r)
  ∃ f, Z.Dec U (o.1, o.2.1, o.2.2.1, fun j => o.2.2.2.1 j, o.2.2.2.2) f ∧ ∃ w : ℕ → K, (∀ y, Z.wd f y = HiddenFolds.ek (w y)) ∧ RowsW s kl (G o.1.1) o.1.1 fun i => w (i + 256 * s.zb)
variable {s kl G}
theorem Shp.know_rows [Fintype HiddenFolds.Cl] (h : s.ok) (hk : ∀ q r, ∀ c ∈ kl q r, c < 16384) (hG : ∀ x q r, ∀ e ∈ G x q r, e.1 + 256 * s.zb < 2 ^ (s.nb + 8)) : (s.VN kl G).Safe (1 / 2 ^ 132) (s.DecN kl G) [] :=
  (IOP.safe_bind ..).2 (IOP.Safe.mono le_rfl (fun _ o _ ⟨f, a, b, c⟩ => by
      choose w e using fun y => φ_fix (b y); rw [show NarrowIop.wd _ f = fun y => HiddenFolds.ek (w y) from funext e] at c
      exact ⟨f, by simpa only [Fin.ofNat_val_eq_self] using a, w, e, rows (x := (o.1.1.getD · 0)) hk (hG _) c⟩)
    (NarrowIop.know (Shp.builtIop_ok _ h) _ (fun _ => Shp.fr_ok _ h _) (Shp.list_ok h) φ64 φ_io s.φ_dc φ_sum))
/-- THE STEP AT RANK r with the named extractor (VN_eq: the verifier is VL) -/
theorem step_named (dm : Fin 3 → Fin 256) (i : Function.Injective dm) {r : ℕ} (hr : r < 256) (key : D) (G : Fin 3 → List K → ℕ → ℕ → Lc) (hk : ∀ q r, ∀ c ∈ kl q r, c < 16384)
    (hG : ∀ y x q r, ∀ e ∈ G y x q r, e.1 + 256 * (sp y).zb < 2 ^ ((sp y).nb + 8)) {Q : ℕ} (q : Q ≤ 2 ^ 131) :
    (bun (xo r)).ideal.Rare (¬ (lay dm i hr key).KnowK (·.1) (fun y => (sp y).VN kl (G y)) (fun y => (sp y).DecN kl (G y)) ·) ∅ Q (BlakeCipher.ρ * (Q * (1 / 2 ^ 132) + 1 / 2 * Q ^ 2 / 2 ^ 256)) :=
  @Lay.rareK (lay dm i hr key) _ _ _ _ _ _ (fun y => Shp.know_rows (sp_ok y) hk (hG y)) (by norm_num) _ q
#print axioms step_named
end RecursiveVerifier

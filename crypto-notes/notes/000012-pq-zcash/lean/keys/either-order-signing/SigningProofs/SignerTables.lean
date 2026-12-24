import SigningProofs.SignerInstance
import RerandomisableKeys.TablesSigner
/-! The integer tables of the many-message signer meet TabFacts, which leaves one hypothesis on the signer in the bound on theft, the accuracy of its last test. -/
namespace EitherOrderSigning.ManyMessageSet
open Classical Finset NegacyclicNorm Real DecisionTreeGames Tables
open scoped ENNReal
variable {K : Type} [CommRing K] [Algebra ℝ K] (N : NegacyclicNorm.Neg 256 K) (A : Fin 6 → Fin 10 → I → ℤ) (b0 : Fin 6 → I → ℤ)
  {Ca : Type} [Fintype Ca] [Nonempty Ca] (ac : Zs N → Zs N → ℝ≥0∞ → Ca → Bool)
/-- a final test that passes with probability in [x - 33 / 2^173, x], for x = w / W0; coinTest is one -/
def TestOk : Prop := ∀ y z x, let q := eav fun c => if ac y z x c then 1 else 0; q ≤ x ∧ (x ≤ 1 → x ≤ q + 33 / 2 ^ 173)
theorem testOk_coin : TestOk N fun _ _ => coinTest := fun _ _ => coinTest_ok N
variable {ac} (h : TestOk N ac)
/-- the tables alone: tabAt puts in the keys, shifts and Hi -/
noncomputable def tabB : Tab (fPar N A b0) fun _ : Unit => pub N :=
  tab N _ rfl Unit Unit Unit Ca Unit (fun _ => 0) (fun _ => ps_box N _ _ _ fun _ _ => by simp) (fun _ _ => 0) (fun _ _ => False) (fun _ _ => False.elim)
    (fun _ => ac) (fun _ => h) fun _ _ _ => 0
theorem ofCf_el (a : I → ℤ) : ofCf N a = el N a := Subtype.ext (N.b.repr.injective (Finsupp.ext fun i => (ofCf_repr N a i).trans (el_repr N a i).symm))
theorem pub_l : (pub N).l = List.finRange 256 := by simp only [pub]
theorem target_sum : ∑' o, target (pub N) o = ∑' z, if ∀ i, (pub N).co i z ∈ Icc (-8 : ℤ) 7 then (pub N).D z / (pub N).W0 / 2 ^ 256 else 0 := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  refine tsum_congr fun z => ?_
  have f : ∀ c, Fits (pub N) (fun _ => c) (pub N).l z ↔ c = (fun i => decide ((pub N).co i z % 2 = 1)) ∧ ∀ i, (pub N).co i z ∈ Icc (-8 : ℤ) 7 := fun c => by
    have J : ∀ c j, j ∈ (pub N).J c ↔ j ∈ Icc (-8 : ℤ) 7 ∧ j % 2 = if c then 1 else 0 := fun _ _ => Iff.rfl
    simp only [Fits, pub_l, List.mem_finRange, forall_true_left, J, forall_and, funext_iff, and_comm]
    refine and_congr_left fun _ => forall_congr' fun i => ?_
    cases c i <;> simp <;> omega
  simp only [target, f, ite_and, mul_ite, mul_zero, tsum_ite_eq, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_comm, div_eq_mul_inv (_ / _)]
theorem target_le : ∑' o, target (pub N) o ≤ 1 := by
  have d : ∑' z, (pub N).D z = 1 := by simpa [gauss1_one] using marginal N fun _ _ => 1
  have w : 1 ≤ (pub N).W0 * 2 ^ 256 := by
    refine le_trans ?_ (mul_le_mul_left (pub N).W1.2.1 _)
    rw [pub_l, List.length_finRange, ← mul_pow]
    refine one_le_pow₀ ?_
    rw [show (pub N).a = .ofReal ηa from rfl, show (pub N).e = .ofReal (2 ^ 31 / 4278571057) from rfl, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num [ηa]), ← ENNReal.ofReal_mul (by norm_num [ηa])]
    exact ENNReal.one_le_ofReal.2 (by norm_num [ηa])
  rw [target_sum, ← d]
  refine ENNReal.tsum_le_tsum fun z => ?_
  split; swap; · exact zero_le
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← ENNReal.mul_inv (.inl (pub N).W1.2.2.1) (.inl (pub N).W1.2.2.2)]
  exact mul_le_of_le_one_right' (ENNReal.inv_le_one.2 w)
noncomputable def factsB : TabFacts (tabB N A b0 h) β1 where
  all i := pub_l N ▸ List.mem_finRange i
  J _ _ := Iff.rfl
  p := (∑' o, target (pub N) o).toReal
  mass := have t := ne_top_of_le_ne_top ENNReal.one_ne_top (target_le N)
    ⟨(ENNReal.ofReal_toReal t).symm, le_trans (by norm_num) ((ENNReal.ofReal_le_iff_le_toReal t).1 ((pub_p0 N).trans_eq (target_sum N).symm)),
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using target_le N),
      (zero_add _).trans_le ((pub_d N).trans (ENNReal.ofReal_le_ofReal (by norm_num)))⟩
  C := (Fin 256 → B0) × (Fin 6 → Fin 256 → B1)
  e := ⟨fun u => ((u.1, fun k => u.2 (.inr k)), fun p => u.2 (.inl p.1) p.2), fun v => (v.1.1, Sum.elim (fun j i => v.2 (j, i)) v.1.2),
    fun u => Prod.ext rfl (funext fun j => by cases j <;> rfl), fun _ => rfl⟩
  y0 := mask N
  hy _ _ := Option.some.inj
  bd u := fun
    | (none, i) => by
      have := mem_Icc.1 (u.1 i).1.2
      exact (congrArg abs (ofCf_repr N (fun i => β0 (u.1 i)) i)).trans_le
        (show _ ≤ (32 : ℝ) by exact_mod_cast (show |β0 (u.1 i)| ≤ 32 from abs_le.2 ⟨this.1, this.2.trans (by norm_num)⟩))
    | (some j, i) => by
      have := mem_Ioo.1 (u.2 j i).1.2
      exact (congrArg abs (ofCf_repr N (fun i => β1 (u.2 j i)) i)).trans_le
        (show _ ≤ (2 ^ 18 : ℝ) by exact_mod_cast (show |β1 (u.2 j i)| ≤ 2 ^ 18 from abs_le.2 ⟨this.1.le, this.2.le⟩))
  z0 c := ofCf N fun i => β0 (c.1 i)
  z2 c k := ofCf N fun i => β1 (c.2 k i)
  co u := Prod.ext rfl (funext fun | .inl j => ofCf_el N fun i => β1 (u.2 (.inl j) i) | .inr _ => rfl)
theorem β1_point (v : OneMessageSigner.Fq) : Pr (fun b => (β1 b : OneMessageSigner.Fq) = v) ≤ 1 / 2 ^ 14 := by
  have m : ∀ b, (β1 b : OneMessageSigner.Fq) = v → β1 b = v.valMinAbs := fun b e => by
    have := mem_Ioo.1 b.1.2
    exact ((ZMod.valMinAbs_spec v _).2 ⟨e.symm, by show -(8380417 : ℤ) < β1 b * 2; unfold β1; omega, by show β1 b * 2 ≤ (8380417 : ℤ); unfold β1; omega⟩).symm
  refine (Pr_mono m).trans ?_
  have w : wt1 v.valMinAbs ≤ 1786460909 * 2 ^ 18 := Nat.mul_le_mul (by
    unfold mx; split
    · next h => revert h; generalize v.valMinAbs.natAbs / 2 ^ 13 = x; revert x; decide
    · omega) (min_le_right _ _)
  have l := β1_law v.valMinAbs
  have e : ∀ f : B1 → ℝ, (∀ b, 0 ≤ f b) → ENNReal.ofReal (avg f) = eav fun b => .ofReal (f b) := fun f h => by
    rw [avg, eav, ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_sum_of_nonneg fun b _ => h b, ENNReal.ofReal_natCast, ← mul_sum,
      mul_comm, div_eq_mul_inv]
  rw [show (fun b => if β1 b = v.valMinAbs then (1 : ℝ≥0∞) else 0) = fun b => .ofReal (ind (β1 b = v.valMinAbs)) from funext fun b => by
    unfold ind; split <;> simp [*], ← e _ fun _ => ind_nonneg _] at l
  rw [Pr, ← ENNReal.ofReal_le_ofReal_iff (by positivity), l, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast tot1, ← ENNReal.ofReal_div_of_pos (by norm_num [tot1])]
  refine ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right (Nat.cast_le.2 w) (by positivity)).trans (by norm_num [tot1]))
/-- the signer of the scheme's page, on its integer tables -/
noncomputable def signerB (Mu : Type) : Impl (fPar N A b0) fun _ : Shift => pub N := signer ⟨le_rfl, le_rfl⟩ (factsB N A b0 h) Mu
end EitherOrderSigning.ManyMessageSet
namespace EitherOrderSigning
open LedgerRules LedgerRules.Safe DecisionTreeGames Classical ManyMessageSet
/-- The bound for the signer on its integer tables, with any final test within 33 / 2^173 of w / W0. -/
theorem auth_many_signer {W Sd Mu Nu Ca : Type} [DecidableEq W] [Fintype W] [Fintype Sd] [Nonempty Sd] [Fintype Mu] [Nonempty Mu] [Fintype Nu] [Fintype Ca] [Nonempty Ca]
    {n} [NeZero n] (G : Cls W) {ac : _ → _ → _ → Ca → Bool} (h : TestOk (NegacyclicNorm.std 256) ac) :
    let J (a : MatPar) : Impl (parSet a) _ := signerB _ _ _ h Mu
    haveI : ∀ a, Fintype (J a).Mu := fun _ => ‹_›; haveI : ∀ a, Nonempty (J a).Mu := fun _ => ‹_›
    ∀ (κ : ∀ a, HashEnv W (J a).sig n) on' C (A : Fam (fun a => (J a).sig) (fun _ => lay ..) fun a => frontJ (κ a) G Sd on' Nu C) {Q qt q w : ℕ},
    (∀ a x, (A a x).Le Q qt q []) → qt ≤ 2 ^ 94 → ∀ {ee eSIS eLWE : ℝ}, Ee q ee → w = 2 ^ 256 → Fintype.card Sd = w → Fintype.card Mu = w ^ 2 →
    advSIS 512 A q (fun a => (J a).emb) (1.458 * 1595771) ≤ eSIS → (∀ k d, advLWE 512 A q k d ≤ eLWE) →
    let R := 512 * qt; let Q := Q + 1; let M := Q + R + 2
    mean 512 A true ≤ mean 512 A false + ((Q + n) * n / w + 2 * (n + 3 * R) * (Q + n + 3 * R) / w ^ 2) +
      (1 + 1 / 2 ^ 62) * (ee * (q + 2) * (17 * M / w + √(17 * M * eSIS) + 2 * R * (Q + R + 1) * (1 / 2 ^ 167) ^ 32) + 2 * ee * n * eLWE) :=
  auth_many_tables G (fun _ => ⟨le_rfl, le_rfl⟩) (fun _ => factsB _ _ _ h) β1_point
end EitherOrderSigning
#print axioms EitherOrderSigning.ManyMessageSet.testOk_coin
#print axioms EitherOrderSigning.auth_many_signer

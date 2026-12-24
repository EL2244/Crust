import Potluck.Single.Detach
import Potluck.Single.RealTree
import Potluck.Single.Ideal
import Potluck.Single.Flags
import Potluck.Single.Forge
import Potluck.Single.Resources
import Potluck.Single.Numbers
import Faest.Proof.CSMain
import Faest.Proof.SanityAdm
/-! The theorems of `Potluck/Spec/SingleStatement.lean`. -/
namespace Faest
namespace Single
open Prog hiding pure bind
variable {C : Ctx} {A : C.PreForger} {q : Tag → Nat} {qs qp : Nat} {η : Rat}

theorem treeAdv_eq (g : (q : C.TreeQ) → Prog C.O (C.TreeSig.R q)) (hg : ∀ x, g (.ro x) = ask (S := C.O) x) (strong)
    (A : C.PreForger) : probROM ((treeAdv C strong A).lift g) = (C.keyGen (S := Sig.empty)).expect fun kp =>
      wp (treePlay C g strong A kp.1 kp.2) [] fun r => ind (((r.1.1.won = true ∨ r.1.2.1.bad = true) ∨
        collide C r.1.2.2 = true) ∨ kp.1 ∈ r.1.1.guesses ++ C.candidates (gateQueries C r.1.2) r.1.2.2) := by
  rw [probROM_eq]
  simp only [treeAdv, bind_eq, pure_eq, lift_bind, Ctx.keyGen_lift, lift_pure]
  rw [Ctx.wp_keyGen_bind]
  refine congrArg _ (funext fun kp => ?_)
  simp only [wp_bind, wp_pure, Bool.or_eq_true, List.contains_iff_mem]
  unfold treePlay
  refine congrArg (wp · [] _) ?_
  exact Count.simSigner_lift (S := C.TreeSig) g _ _ _ _ _ _ (fun x => (lift_ask (S := C.TreeSig) g (.ro x)).trans (hg x))
    fun l δ => lift_ask (S := C.TreeSig) g (.tree l δ)

theorem real_le (hC : C.OK) (hA : C.PreBounded A q qs qp) (strong) :
    probROM (C.preGame strong A) ≤ probROM ((treeAdv C strong A).lift C.treeReal) + epsIv C q qs := by
  refine Rat.le_trans (detach hC hA strong) (Rat.add_le_add_right.2 ?_)
  rw [treeAdv_eq C.treeReal fun _ => rfl]
  refine expect_mono _ fun kp => Rat.le_trans (realPlay_le hC strong A kp.1 kp.2 fun o => o.won = true ∨ kp.1 ∈ o.guesses)
    (wp_mono _ _ fun r => ind_mono ?_)
  rw [List.mem_append]
  rintro ((h | h) | h | h | h) <;> simp only [h, true_or, or_true]

theorem ideal_le (hC : C.OK) (hA : C.PreBounded A q qs qp) (strong) :
    probROM ((treeAdv C strong A).lift C.treeIdeal) + epsIv C q qs ≤
      C.advOW (inverter C strong A) + binding C strong A + stat C strong q qs qp := by
  have add {a b c d : Rat} (h : a ≤ b) (h' : c ≤ d) : a + c ≤ b + d := by grind
  have split (w b c k m : Prop) : ind (((w ∨ b) ∨ c) ∨ k) ≤ ind (¬ m ∧ (w ∨ k)) + ind b + ind c + ind m := by
    have h1 := ind_mono (p := ((w ∨ b) ∨ c) ∨ k) (q := (((¬ m ∧ (w ∨ k)) ∨ b) ∨ c) ∨ m) (by grind)
    exact Rat.le_trans h1 (Rat.le_trans (ind_or_le ..) (add (Rat.le_trans (ind_or_le ..)
      (add (ind_or_le ..) Rat.le_refl)) Rat.le_refl))
  have h := add (add (add (forge_bound hC hA strong)
    (expect_le (C.keyGen (S := Sig.empty)) fun kp => bad_bound hC hA strong kp.2))
    (expect_le (C.keyGen (S := Sig.empty)) fun kp => collide_bound hC hA strong kp.2))
    (expect_le (C.keyGen (S := Sig.empty)) fun kp => crowded_bound hC hA strong kp.2)
  simp only [← expect_add, ← wp_add] at h
  refine Rat.le_trans (Rat.add_le_add_right.2 (Rat.le_trans ?_ h)) (by simp only [stat, Rat.add_assoc, Rat.le_refl])
  rw [treeAdv_eq C.treeIdeal fun _ => rfl]
  refine expect_mono_on Ctx.keyGen_valid fun kp hk => ?_
  rw [treePlay_ideal hC strong A hk]
  exact wp_mono _ _ fun r => split ..

/-- Any bound on the real world of `treeAdv` in terms of its ideal world gives a bound on the forger. -/
theorem of_tree (hC : C.OK) (hA : C.PreBounded A q qs qp) (strong) {F x y ow : Rat} (hF : 1 ≤ F)
    (how : C.advOW (inverter C strong A) ≤ ow)
    (h : probROM ((treeAdv C strong A).lift C.treeReal) ≤ x + F * (probROM ((treeAdv C strong A).lift C.treeIdeal) + y)) :
    probROM (C.preGame strong A) ≤ x + F * (ow + binding C strong A + stat C strong q qs qp + y) := by
  have h0 : 0 ≤ epsIv C q qs := Ctx.rat_div_nn
    (Rat.mul_nonneg Rat.natCast_nonneg (Rat.add_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)) (Rat.pow_nonneg (by decide))
  have F0 : 0 ≤ F := Rat.le_trans (by decide) hF
  have h1 := real_le hC hA strong
  have h2 := Rat.mul_le_mul_of_nonneg_left (ideal_le hC hA strong) F0
  have h3 := Rat.mul_le_mul_of_nonneg_right hF h0
  have h4 := Rat.mul_le_mul_of_nonneg_left how F0
  grind

private theorem one_le_mul {a b : Rat} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  have := Rat.mul_le_mul_of_nonneg_right ha (Rat.le_trans (by decide) hb : 0 ≤ b); grind

private theorem one_le_power {a : Rat} (ha : 1 ≤ a) (n : Nat) : 1 ≤ a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Rat.pow_succ]; exact one_le_mul ih ha

theorem pre_abstract (hC : C.OK) (hA : C.PreBounded A q qs qp) (hη : 0 ≤ η) (strong) :
    probROM (C.preGame strong A) ≤ C.preBound strong A q qs qp η := by
  have := of_tree hC hA strong (F := 1 + η) (x := C.advTree η (treeAdv C strong A)) (y := 0) (by grind) Rat.le_refl
    (by unfold Ctx.advTree; grind)
  rwa [Rat.add_zero] at this

theorem pre_abstract_mu (hC : C.OK) (hA : C.PreBounded A q qs qp) (hη : 0 ≤ η) (strong) :
    probROM (C.preGame strong A) ≤ C.preBoundMU strong A q qs qp η := by
  have h := Ctx.tree_le_mu hC.params (treeAdv C strong A) hη
  rw [← Rat.zero_add (_ * _)] at h
  have := of_tree hC hA strong (one_le_power (by grind) _) Rat.le_refl h
  rwa [Rat.zero_add] at this

theorem pre_abstract_prp (hC : C.OK) (hA : C.PreBounded A q qs qp) (hη : 0 ≤ η) (strong)
    (hq : C.P.tau * (qs + qp) * C.muBlocks ^ 2 < 2 ^ 128) {ow} (how : C.advOW (inverter C strong A) ≤ ow) :
    probROM (C.preGame strong A) ≤ C.preBoundPRP strong A q qs qp η ow := by
  have h1 : 1 ≤ 1 + η := by grind
  have h := Ctx.tree_le_prp hC.params (treeAdv_trees hA strong) hη hq
  rw [← Rat.zero_add (_ * _)] at h
  have := of_tree hC hA strong (one_le_power (one_le_mul (one_le_power h1 _) (Ctx.one_le_renyi hq hC.params)) _) how h
  rwa [Rat.zero_add] at this

end Single

theorem preUnforgeable : PreUnforgeable := fun s T b strong hT _ _ _ _ hA _ hη =>
  Single.pre_abstract (faest_OK s T b hT) hA hη strong

theorem preUnforgeableMU : PreUnforgeableMU := fun s T b strong hT _ _ _ _ hA _ hη =>
  Single.pre_abstract_mu (faest_OK s T b hT) hA hη strong

theorem preUnforgeablePRP : PreUnforgeablePRP := fun s T b strong hT _ _ _ _ hA _ hη hq =>
  Single.pre_abstract_prp (faest_OK s T b hT) hA hη strong hq Rat.le_refl

theorem preUnforgeableAES : PreUnforgeableAES := fun s T b strong hT _ _ _ _ hA _ hη hs hq _ hη' =>
  Single.pre_abstract_prp (faest_OK s T b hT) hA hη strong hq (faest_ow_le_prp s hs T b _ hη')

open Ctx in
theorem preResources : PreResources := fun s T b strong hT _ _ _ _ hA _ _ =>
  have hP := (faest_OK s T b hT).params
  ⟨Single.treeAdv_trees hA strong, Single.treeAdv_narrow hP (admissible_zero s T b) hA strong, Single.treeAdv_ro hA strong,
    hybrids_of hP (Single.treeAdv_trees hA strong) (Single.treeAdv_ro hA strong),
    fun pk => ⟨Single.tested_QB hA strong pk, (Single.tested_length hA strong pk).always⟩,
    Single.injAdv_QB hA strong, Single.sprAdv_new hA, Single.sprAdv_ro hA, owPrp1_count _ _ _, owPrp2_count _ _ _⟩

end Faest

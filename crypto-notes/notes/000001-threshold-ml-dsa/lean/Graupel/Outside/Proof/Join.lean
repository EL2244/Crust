import Graupel.Outside.Proof.JoinMean
import Graupel.Outside.Proof.TrueTop
import Graupel.Proof.Release.Main
/-! Unforgeability from lifting, true bytes and the bounds on vouchers -/
noncomputable section
namespace Graupel.Outside
open Classical Finset Function Common Common.Threshold Common.Hop Join
open scoped ENNReal
namespace Join
theorem odds_mem (p : Closed Bool) : 0 ≤ odds p ∧ odds p ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)⟩
theorem gap_le {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) : |a - b| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
theorem advantage_mem {Q : Type} {R : Q → Type} (Γ : Bool → Game Unit R Bool) (X : Prog Q R Bool) :
    0 ≤ advantage Γ X ∧ advantage Γ X ≤ 1 := ⟨abs_nonneg _, gap_le (odds_mem _) (odds_mem _)⟩
theorem pr_mem {Q : Type} {R : Q → Type} (E : Env Q R) (p) : 0 ≤ E.Pr p ∧ E.Pr p ≤ 1 := ⟨E.pr_nonneg p, E.pr_le_one p⟩
theorem sum_mem {n : ℕ} {f : Fin n → ℝ} (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) : 0 ≤ ∑ i, f i ∧ ∑ i, f i ≤ n :=
  ⟨sum_nonneg fun i _ => (h i).1, (sum_le_card_nsmul _ _ 1 fun i _ => (h i).2).trans_eq (by simp)⟩
set_option exponentiation.threshold 800 in
theorem generator_mem {x} (h : x ∈ generatorTerms) (X) : 0 ≤ x X ∧ x X ≤ 61 := by
  rcases h with rfl | rfl
  · exact ⟨(advantage_mem _ _).1, (advantage_mem _ _).2.trans (by norm_num)⟩
  · have a := sum_mem (f := fun h => |Generator.lweRamp 769 767 16 (Generator.Blocks.toLwe h X)|) fun _ =>
      ⟨abs_nonneg _, gap_le (pr_mem _ _) (pr_mem _ _)⟩
    have b : (120 : ℝ) / 769 ^ 768 ≤ 1 := by norm_num
    exact ⟨add_nonneg a.1 (by positivity), by unfold advLwe; push_cast at a; linarith [a.2]⟩
set_option exponentiation.threshold 600 in
theorem key_le {y} (h : y ∈ endings) (B) : World.rom.nma65 true B ≤ y B := by
  rcases h with h | ⟨passes, pre, S, low, high, rfl⟩
  exacts [Top.key_term h B, Ending.toStock B passes pre S low high]
theorem key_mem {y} (h : y ∈ endings) (B) : 0 ≤ y B ∧ y B ≤ 2 := by
  refine ⟨le_trans ENNReal.toReal_nonneg (key_le h B), ?_⟩
  rcases h with (rfl | rfl) | ⟨passes, pre, S, -, -, rfl⟩
  · exact (pr_mem _ _).2.trans one_le_two
  · exact (add_le_add ((le_abs_self _).trans (gap_le (pr_mem _ _) (pr_mem _ _))) (pr_mem _ _).2).trans_eq one_add_one_eq_two
  · exact (add_le_add (pr_mem _ _).2 (by norm_num : (1 : ℝ) / 2 ^ 199 ≤ 1)).trans_eq one_add_one_eq_two
theorem factor_le : (2 : ℝ) ^ (1.21 : ℝ) ≤ 4 :=
  (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1.21 : ℝ) ≤ (2 : ℕ))).trans_eq (by rw [Real.rpow_natCast]; norm_num)
variable {x y} (hx : x ∈ generatorTerms) (hy : y ∈ endings) {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
  (B : Adversary F T N) (count : Form.Count)
include hx hy
theorem terms_mem : let t := terms x y F T N C B count
    (0 ≤ t.1 ∧ t.1 ≤ 100) ∧ (0 ≤ t.2.1 ∧ t.2.1 ≤ 100) ∧ 0 ≤ t.2.2 ∧ t.2.2 ≤ 100 := by
  have one {a : ℝ} (h : 0 ≤ a ∧ a ≤ 1) : 0 ≤ a ∧ a ≤ 100 := ⟨h.1, h.2.trans (by norm_num)⟩
  have mid {a b c d : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ (5 : ℕ)) (hd : 0 ≤ d ∧ d ≤ 61) :
      (0 ≤ a + b + c + d ∧ a + b + c + d ≤ 100) ∧ 0 ≤ a + b + d + c ∧ a + b + d + c ≤ 100 := by
    push_cast at hc; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2]
  have last {k : ℝ} (h0 : 0 ≤ k) (h4 : k ≤ 4) (X) : 0 ≤ k * y X ∧ k * y X ≤ 100 :=
    ⟨mul_nonneg h0 (key_mem hy X).1, (mul_le_mul h4 (key_mem hy X).2 (key_mem hy X).1 (by norm_num)).trans (by norm_num)⟩
  cases count
  · exact ⟨one (advantage_mem _ _), (mid (advantage_mem _ _) (advantage_mem _ _) (sum_mem fun _ => advantage_mem _ _)
      (generator_mem hx _)).1, last zero_le_one (by norm_num) _⟩
  · exact ⟨one (advantage_mem _ _), (mid (advantage_mem _ _) (advantage_mem _ _) (sum_mem fun _ => advantage_mem _ _)
      (generator_mem hx _)).1, last (by positivity : (0 : ℝ) ≤ 2 ^ (1.21 : ℝ)) factor_le _⟩
  · exact ⟨one (advantage_mem _ _), (mid (advantage_mem _ _) (advantage_mem _ _) (sum_mem fun _ => advantage_mem _ _)
      (generator_mem hx _)).2, last (by positivity : (0 : ℝ) ≤ 2 ^ (1.21 : ℝ)) factor_le _⟩
theorem base_le {ε : ℝ} {qH M : ℕ} (tn : T ≤ N) (most : N ≤ 128) (few : #C < T) (e : 0 ≤ ε) (ok : E.Correct ε)
    (b : Graupel.Bounded F T N B qH M) : let t := terms x y F T N C B count
    forgeAt F T N C B count ≤ bound (calls qH M) ε (t.1 + advCollision F T N C B) t.2.1 t.2.2 := by
  cases count
  · exact Top.unforgeableWith (Top.generator_term hx) (key_le hy) .opened E F T N C ε B qH M tn most few e ok b
  · exact Top.unforgeableWith (Top.generator_term hx) (key_le hy) .answered E F T N C ε B qH M tn most few e ok b
  · exact Release.unforgeableWith hx (key_le hy) E F T N C ε B qH M tn most few e ok b
omit hx hy
theorem found_of {Λ : Form} {l : List (Truth.In Λ)} {a b} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) (e : Λ.hash a = Λ.hash b) :
    Truth.Found Λ (Λ.search l) := by_contra fun h => ne (Truth.free_of h a ha b hb e)
theorem traced (Λ : Form) (s : Λ.W.Entries) {y y' : HashInput Λ.E} (ne : y ≠ y') (e : (Λ.named s).hash y = (Λ.named s).hash y') :
    Truth.Found Λ (Λ.trace s (some (y, y'))) := by
  by_contra h
  have free := Truth.free_of h
  have o : Λ.outer s y = Λ.outer s y' :=
    free _ (List.mem_append_left _ (List.mem_cons_self ..)) _ (List.mem_append_right _ (List.mem_cons_self ..)) e
  refine ne ?_
  cases y <;> cases y' <;>
    simp only [Form.outer, reduceCtorEq, Hashed.base.injEq, Hashed.group.injEq, Group.mk.injEq, Hashed.block.injEq] at o
  case sharing.sharing => rw [o.1, o.2.1, o.2.2.1]
  case block.block b b' =>
    have a := Truth.mem_parts b
    have a' := Truth.mem_parts b'
    have l {z} (h : z ∈ Λ.parts (.inl b)) := List.mem_append_left (Λ.outer s (.block b') :: Λ.parts (.inl b'))
      (List.mem_cons_of_mem (Λ.outer s (.block b)) h)
    have r {z} (h : z ∈ Λ.parts (.inl b')) := List.mem_append_right (Λ.outer s (.block b) :: Λ.parts (.inl b))
      (List.mem_cons_of_mem (Λ.outer s (.block b')) h)
    refine congrArg _ (Prod.ext (funext fun j => Prod.ext ?_ ?_) (Prod.ext ?_ (congrArg Digests.bounds o)))
    · exact Truth.same_part (.of free) (l (a.1 j)) (r (a'.1 j)) (congrArg (fun d => (d.halves j).1) o)
    · exact Truth.same_part (.of free) (l (a.2.1 j)) (r (a'.2.1 j)) (congrArg (fun d => (d.halves j).2) o)
    · exact Hashed.rest.inj (free _ (l a.2.2) _ (r a'.2.2) (congrArg Digests.rest o))
  all_goals first | exact o | (simp only [reduceCtorEq] at o) | (simp only [o])
theorem collision_le (Λ : Form) (s : Λ.W.Entries) (X : Closed (Option (HashInput Λ.E × HashInput Λ.E))) :
    collision (Λ.named s) X ≤ Λ.collision (Λ.trace s <$> X) := by
  unfold collision Form.collision odds
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [← mean_ind_eq, ← mean_ind_eq, fixed_map, fixed_map, fixed_map, mean_map, mean_map, mean_map]
  refine mean_mono _ fun o _ => ind_mono fun h => ?_
  obtain ⟨z, rfl, ne, e⟩ := of_decide_eq_true h
  exact decide_eq_true (traced Λ s ne e)
end Join
theorem within_of (lifting : Lifting) (truth : TrueBytes) (Λ : Form) (D C) (A : Λ.Adversary D) {εV : ℕ → ℝ}
    (h : ∀ qH M Qe, Bounded Λ D A qH M Qe → Λ.collision (Λ.toCollision D C A) + Λ.W.forged D C (Λ.toVouchers D C A) ≤ εV qH) :
    Within Λ D C A εV := fun x hx y hy count ε qH M Qe tn most few e ok V blind b => by
  refine ((lifting Λ D C A).1 count).trans ((add_comm _ _).trans_le (add_le_add (((truth Λ D C A).1 V blind).trans (h qH M Qe b)) ?_))
  refine average_bound (K := 100) _ (Top.calls_nonneg _ _) e (fun ω => (terms_mem hx hy _ _ _ _ _ _).1)
    (fun ω => ⟨(odds_mem _).1, (odds_mem _).2.trans (by norm_num)⟩) (fun ω => (terms_mem hx hy _ _ _ _ _ _).2.1)
    (fun ω => (terms_mem hx hy _ _ _ _ _ _).2.2) fun ω => ?_
  refine (base_le hx hy _ _ _ C _ count tn most few e ok ((lifting Λ D C A).2 qH M Qe ω b)).trans ?_
  have := collision_le Λ ω.1.1 ((toCollision (Λ.named ω.1.1) Λ.T Λ.N C).run (Λ.lift D C ω A) ())
  unfold bound advCollision
  linarith
theorem withSignatures_of (lifting : Lifting) (truth : TrueBytes) (signatures : Signatures) : WithSignatures :=
  fun _ Γ encode listed _ _ lists _ _ _ D C one own _ => within_of lifting truth _ D C _ fun _ _ _ _ =>
    add_le_add le_rfl (signatures _ Γ lists.members encode listed D C _ one own).1
set_option exponentiation.threshold 600 in
theorem withTags_of (lifting : Lifting) (truth : TrueBytes) (tags : Tags) : WithTags :=
  fun V tag T N lists hash prf light D C A => within_of lifting truth _ D C A fun qH M Qe b => by
    have a := tags _ tag _ D C _ qH _ fun x => let c := (truth _ D C A).2 qH M Qe x b; ⟨c.1, c.2.2⟩
    have f : ((#lists.members * (2 ^ 64 + 2 ^ 68) : ℕ) : ℝ) / 2 ^ 256 ≤ #lists.members * 2 ^ (-187.9 : ℝ) := by
      push_cast
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (le_of_eq_of_le (by norm_num) tests_figure) (Nat.cast_nonneg _)
    linarith
theorem sameShares : SameShares := fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩
end Graupel.Outside

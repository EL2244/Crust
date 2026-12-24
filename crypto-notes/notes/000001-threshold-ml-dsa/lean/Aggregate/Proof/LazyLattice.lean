import Aggregate.Proof.Lazy
import Aggregate.Proof.Family
import Aggregate.Proof.Module
/-! Module-LWE on demand, for the family and for the module digest on streams. -/
noncomputable section
namespace Aggregate.Lazy.Proof
open Classical Common Function Form Digest.Family
open Aggregate.Quantum (via_bind ans)
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {p : Params} {Place I : Type} [Fintype Place] [Fintype I]

theorem family_lawful : (family p Place).Lawful := ⟨rfl, fun a T => funext fun β => by
  change Place → KeyMatrix p at T
  show (T + Pi.single (M := fun _ => KeyMatrix p) a (Matrix.fromRows 0 (p.Λ • 1))) β =
    if β = a then T β + Matrix.fromRows 0 (p.Λ • 1) else T β
  by_cases h : β = a
  · subst h; simp only [Pi.add_apply, Pi.single_eq_same, if_true]
  · simp only [Pi.add_apply, Pi.single_eq_of_ne h, add_zero, h, if_false]⟩

/-- A closed program as a distribution on bits. -/
abbrev bit (q : Closed Prop) : PMF Bool := (fun b => decide b) <$> Env.closed.law q
theorem chance_bit {β : Type} (μ : PMF β) (q : β → Closed Prop) :
    Digest.chance (μ.bind fun x => bit (q x)) = (∑' x, μ x * wp (q x) ind).toReal := by
  rw [Aggregate.Proof.chance_bind, chance_eq]; rfl

theorem lwe_eq [inst : DecidableEq I] (test : Prog I (fun _ => (Fin p.rank → RP p) × RP p) Prop) :
    lwe p test = mlweAdv p fun z => bit (onTable test z) := by
  obtain rfl : inst = fun a b => propDecidable (a = b) := Subsingleton.elim _ _
  simp only [lwe, gap, onDemand_unif, onDemand_eq (S := Secret p), mlweAdv, chance_bit, realSamples, tsum_map, unif_prod]

theorem unif_update' {C V : Type} [Fintype C] [inst : DecidableEq C] [Fintype V] [Nonempty V] (G : (C → V) → ℝ≥0∞)
    (c : C) : ∑' v, unif V v * ∑' g, unif (C → V) g * G (update g c v) = ∑' g, unif (C → V) g * G g := by
  obtain rfl : inst = fun a b => propDecidable (a = b) := Subsingleton.elim _ _
  exact Aggregate.Quantum.unif_update G c
theorem hand_late {E α : Type} [Nonempty E] {m : ℕ} (z : Fin m → E) (j : Fin m) (v : E) (test : Prog I (fun _ => E) α)
    (D n) (h : j.val < n) : test.serve (hand (update z j v)) (D, n) = test.serve (hand z) (D, n) := by
  induction test generalizing D n with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext fun b => ih b D n h)
  | ask i k ih =>
    have : hand (update z j v) i (D, n) = hand z i (D, n) := by
      simp only [hand]
      split_ifs with hn
      · rw [update_of_ne fun e => by simp [← e] at h]
      · rfl
    rw [serve_ask, serve_ask, this]
    simp only [hand, pure_eq, ret_bind]
    cases D i
    · exact ih _ _ _ (by omega)
    · exact ih _ _ _ h
theorem in_order {E C α : Type} [Nonempty E] [Fintype C] [Nonempty C] {m : ℕ} (φ : C → E) (f : α → ℝ≥0∞)
    (test : Prog I (fun _ => E) α) (D : I → Option E) (j n) (hc : test.Calls (fun _ => true) n) (h : j + n ≤ m) :
    ∑' c, unif (I → C) c * wp (onTable test fun i => (D i).getD (φ (c i))) f =
      ∑' z, unif (Fin m → C) z * wp (test.serve (hand fun i => φ (z i)) (D, j)) fun r => f r.1 := by
  induction test generalizing D j n with
  | ret a => simp only [onTable, via_ret, serve_ret, wp_ret, ENNReal.tsum_mul_right, PMF.tsum_coe]
  | draw μ k ih =>
    simp only [onTable, via_draw, serve_draw, wp_draw, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm, ENNReal.tsum_comm (f := fun z b => unif (Fin m → C) z * _)]
    refine tsum_congr fun b => ?_
    simp only [mul_left_comm _ (μ b), ENNReal.tsum_mul_left]
    exact congrArg _ (ih b D j n (hc b) h)
  | ask i k ih =>
    have h1 : 1 ≤ n := hc.1
    cases hD : D i with
    | some x =>
      simp only [serve_ask, hand, hD, pure_eq, ret_bind, Option.elim]
      rw [← ih x D j (n - 1) (hc.2 x) (by omega)]
      refine tsum_congr fun c => congrArg _ ?_
      show wp (onTable (k ((D i).getD _)) _) f = _
      rw [hD]; rfl
    | none =>
      have hj : j < m := by omega
      simp only [serve_ask, hand, hD, pure_eq, ret_bind, Option.elim, hj, dif_pos]
      rw [← unif_update' _ i, ← unif_update' (C := Fin m) _ ⟨j, hj⟩]
      refine tsum_congr fun v => congrArg _ ?_
      have e (z : Fin m → C) : (fun i => φ (update z ⟨j, hj⟩ v i)) = update (fun i => φ (z i)) ⟨j, hj⟩ (φ v) :=
        comp_update φ z _ v
      simp only [update_self, e, hand_late _ ⟨j, hj⟩ _ _ _ _ (Nat.lt_succ_self j)]
      rw [← ih (φ v) _ (j + 1) (n - 1) (hc.2 _) (by omega)]
      refine tsum_congr fun c => congrArg _ ?_
      show wp (onTable (k ((D i).getD (φ (update c i v i)))) _) f = _
      rw [hD, update_self]
      refine congrArg (fun T => wp (onTable _ T) f) (funext fun i' => ?_)
      by_cases hi : i' = i
      · subst hi; simp [hD]
      · simp [hi]
theorem fewSamples : FewSamples p I := fun test m h => by
  have one {C : Type} [Fintype C] [Nonempty C] (φ : C → (Fin p.rank → RP p) × RP p) :=
    in_order (m := m) φ ind test (fun _ => none) 0 m h (by omega)
  simp only [Option.getD_none] at one
  simp only [lwe, gap, onDemand_unif, onDemand_eq (S := Secret p), mlweAdv, chance_bit, realSamples, tsum_map, unif_prod,
    map_eq, wp_bind, wp_ret, fun k => one fun c : (Fin p.rank → RP p) × Coins p p.ηE =>
      (c.1, Digest.Family.lwe p k c.1 c.2), one fun x => x]

/-- The coins of a reduction, by rows or by places. -/
def regroup : (Fin p.width → Secret p) × (Place → Fin p.width → Fin p.width → Coins p p.ηE × RP p) ≃
    (Fin p.width → RowCoins p (Place × Fin p.width)) where
  toFun x r := (x.1 r, fun i => (x.2 i.1 r i.2).1, fun i => (x.2 i.1 r i.2).2)
  invFun y := (fun r => (y r).1, fun a r c => ((y r).2.1 (a, c), (y r).2.2 (a, c)))
  left_inv _ := rfl
  right_inv _ := rfl

theorem bit_ext {μ ν : PMF Bool} (h : Digest.chance μ = Digest.chance ν) : μ = ν := by
  have t : μ true = ν true := (ENNReal.toReal_eq_toReal_iff' (μ.apply_ne_top _) (ν.apply_ne_top _)).1 h
  have s : ∀ ξ : PMF Bool, ξ true + ξ false = 1 := fun ξ => by simpa [tsum_fintype] using ξ.tsum_coe
  ext b
  cases b
  · exact (ENNReal.add_right_inj (ν.apply_ne_top true)).1 (by rw [s ν, ← t, s μ])
  · exact t

theorem mix_eq (r : Fin p.width) (test : Prog Place (fun _ => KeyMatrix p) Prop) (z : Samples p (Place × Fin p.width)) :
    bit (onTable (mix p r test) z) = Digest.Family.mix p r (fun T => bit (onTable test T)) z := by
  refine bit_ext ?_
  rw [Digest.Family.mix, chance_bit, ← unif_equiv regroup, unif_prod, ← PMF.pure_bind () fun _ => bit _, chance_bit]
  simp only [PMF.pure_apply, tsum_fintype (β := Unit), Finset.univ_unique, Finset.sum_singleton, if_true, one_mul, onTable,
    mix, bind_eq, sample_bind, via_draw, wp_draw, aside_via, aside_closed, via_via, via_bind, via_call, via_ret, pure_eq]
  refine congrArg _ (tsum_congr fun k => congrArg _ (tsum_congr fun y => congrArg _ (congrArg (wp · ind)
    (congrArg (Prog.via · test) (funext fun β => ?_)))))
  rw [via_each _ _ (fun c => z (β, c)) fun c => by rw [via_call]; rfl]
  rfl

theorem family_hides (h : Hiding p) (test : Prog Place (fun _ => KeyMatrix p) Prop) :
    gap (family p Place).make test ≤ ∑ r, lwe p (mix p r test) := by
  refine (gap_on (P := family p Place) family_lawful test).symm.trans_le ((Aggregate.Proof.familyHides h _).trans_eq ?_)
  exact Finset.sum_congr rfl fun r _ => ((lwe_eq _).trans (congrArg _ (funext (mix_eq r test)))).symm

theorem mix_calls (r : Fin p.width) (test : Prog Place (fun _ => KeyMatrix p) Prop) (m) (h : test.Calls (fun _ => true) m) :
    (mix p r test).Calls (fun _ => true) (p.width * m) := fun _ => by
  refine calls_aside _ (calls_via (fun _ => calls_mono (calls_bind (b := 0) (calls_each fun _ => ?_) fun _ => ?_) (by simp)) h)
  all_goals exact ⟨le_rfl, fun _ => trivial⟩

theorem familyBounds (h : Hiding p) (U X b) : FamilyBounds Place U p X b :=
  ⟨fun _ _ B => bounds B family_lawful (family_hides h), mix_calls⟩

/-! ## Streams -/
section Pairs
variable {S C X Y Z : Type}
theorem world_pair {i₁ : Fintype (S × (Place → C))} {n₁ : Nonempty (S × (Place → C))} {i₂ : Fintype (Place → X)}
    {n₂ : Nonempty (Place → X)} {i₃ : Fintype (S × (Place → C × X))} {n₃ : Nonempty (S × (Place → C × X))}
    (φ : S × (Place → C) → Y) (ψ : Y → (Place → X) → Z) :
    (((unif (S × (Place → C))).map φ).bind fun y => (unif (Place → X)).bind fun x => PMF.pure (ψ y x)) =
      (unif (S × (Place → C × X))).map fun z => ψ (φ (z.1, fun β => (z.2 β).1)) fun β => (z.2 β).2 := by
  let e : (S × (Place → C)) × (Place → X) ≃ S × (Place → C × X) :=
    ⟨fun x => (x.1.1, fun β => (x.1.2 β, x.2 β)), fun y => ((y.1, fun β => (y.2 β).1), fun β => (y.2 β).2),
      fun _ => rfl, fun _ => rfl⟩
  rw [PMF.bind_map]
  exact (Digest.bind_uniform_pair _).trans (Digest.bind_uniform_equiv e fun z =>
    PMF.pure (ψ (φ (z.1, fun β => (z.2 β).1)) fun β => (z.2 β).2))
theorem mean_pair {i₁ : Fintype (Place → C)} {n₁ : Nonempty (Place → C)} {i₂ : Fintype (Place → X)}
    {n₂ : Nonempty (Place → X)} {i₃ : Fintype (Place → C × X)} {n₃ : Nonempty (Place → C × X)}
    (f : (Place → C) → (Place → X) → ℝ≥0∞) :
    ∑' z, unif (Place → C × X) z * f (fun β => (z β).1) (fun β => (z β).2) =
      ∑' c, unif (Place → C) c * ∑' x, unif (Place → X) x * f c x :=
  (unif_equiv (Equiv.arrowProdEquivProdArrow _ _ _) fun z : (Place → C) × (Place → X) => f z.1 z.2).trans (unif_prod _)
theorem mean_over {i₁ : Fintype C} {n₁ : Nonempty C} {i₂ : Fintype X} {n₂ : Nonempty X} (e : C × X ≃ X × C)
    (f : X → ℝ≥0∞) : ∑' x, unif X x * f x = ∑' c, unif C c * ∑' x, unif X x * f (e (c, x)).1 := by
  have := unif_equiv e fun w => f w.1
  simp only [unif_prod, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul] at this
  exact this.symm
end Pairs
theorem over_on (test : Prog Place (fun _ => Digest.Stream) Prop) (G : Place → KeyMatrix module) :
    wp (onTable (overStreams test) G) ind =
      ∑' x, unif (Place → Digest.Stream) x * wp (onTable test fun β => Digest.plant (x β) (G β)) ind := by
  simp only [onTable, overStreams, aside_via, aside_closed, via_via, via_bind, via_call, via_ret, bind_eq, pure_eq]
  rfl

attribute [local irreducible] Digest.plant stack Digest.Family.lwe small in
theorem streams_lawful (hm : ModuleAgrees) : (streams Place).Lawful := by
  refine ⟨?_, fun a T => funext fun β => ?_⟩
  · have e : (moduleDigest Place).world = (Digest.world Place).bind fun z => (unif (Place → Digest.Stream)).bind fun x =>
        PMF.pure (z.1, fun β => Digest.plant (x β) (z.2 β)) := rfl
    rw [e, ← (hm.2.2.2 Place).1, world]
    exact world_pair _ fun (z : Digest.Trapdoor × (Place → Digest.KeyMatrix)) x => (z.1, fun β => Digest.plant (x β) (z.2 β))
  · refine (shift_apply a β T).trans ?_
    have : Digest.shift a (0 : Place → Digest.KeyMatrix) a = Matrix.fromRows 0 (Digest.Λ • 1) := by
      simp only [Digest.shift, Equiv.coe_addRight, zero_add, Pi.single_eq_same]
    rw [this]; rfl

attribute [local irreducible] Digest.plant in
theorem streams_gap (test : Prog Place (fun _ => Digest.Stream) Prop) :
    gap (streams Place).make test = gap (family module Place).make (overStreams test) := by
  have real : onDemand (streams Place).make test = onDemand (family module Place).make (overStreams test) := by
    refine (onDemand_eq (streams Place).make test).trans (Eq.trans (congrArg ENNReal.toReal (tsum_congr fun k =>
      congrArg (_ * ·) ?_)) (onDemand_eq (family module Place).make (overStreams test)).symm)
    exact (mean_pair fun (c : Place → (family module Place).Coins) (x : Place → Digest.Stream) =>
      wp (onTable test fun β => Digest.plant (x β) ((family module Place).make k (c β))) ind).trans
      (tsum_congr fun c => congrArg (_ * ·) (over_on test _).symm)
  have ideal : onDemand (fun (_ : Unit) (x : Digest.Stream) => x) test =
      onDemand (fun (_ : Unit) (x : KeyMatrix module) => x) (overStreams test) := by
    refine (onDemand_unif test).trans (Eq.trans (congrArg ENNReal.toReal ?_) (onDemand_unif (overStreams test)).symm)
    refine (mean_over (writeOver (Addr := Place)) fun T => wp (onTable test T) ind).trans
      (tsum_congr fun G => congrArg (_ * ·) (Eq.trans (tsum_congr fun x => ?_) (over_on test G).symm))
    rw [writeOver_fst]
  exact congrArg₂ (fun a b => |a - b|) real ideal

theorem shown_local (X b) (addr : Bytes → Place) (S) :
    Local (F := shownForm X b addr S) fun o => o.1.map fun e => (addr e.1 : Place) := by
  intro T T' o h
  have hm : ∀ e ∈ o.1, T (addr e.1) = T' (addr e.1) := fun e he => h _ (List.mem_map_of_mem he)
  refine ⟨fun _ => Prod.ext (List.map_congr_left fun e he => by simp only [matrices, hm e he]) rfl, fun _ => ?_,
    fun K w e _ => ?_⟩
  · exact and_congr_right' (and_congr_right' (forall₂_congr fun e he => by rw [hm e he]))
  · refine congrArg (fun G => signatureOf X e.1 e.2 (Digest.decode K G o.2)) (Finset.sum_congr rfl fun β hβ => ?_)
    simp only [matrices, h β (List.mem_toFinset.1 hβ)]

theorem moduleBounds (h : Hiding module) (hm : ModuleAgrees) (U X b) : ModuleBounds Place U X b :=
  ⟨fun _ _ B => bounds B (streams_lawful hm) fun test => (streams_gap test).trans_le (family_hides h _),
    fun r test m hc => mix_calls r _ m (calls_aside _ (calls_mono (calls_via (c := 1) (fun _ => by
      exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) hc) (by omega))),
    shown_local X b⟩
end Aggregate.Lazy.Proof

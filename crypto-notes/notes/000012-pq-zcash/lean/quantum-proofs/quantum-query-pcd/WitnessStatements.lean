import CallsStatements
/-! What the instances of Theorem 13 show: accepted claims, and where soundness has content. -/
open Finset Classical Matrix Module MvPolynomial LowDegreeOracle QueryPcd
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcdResults
section proto
open CurveInstance Chains
variable {K : Type} [Field K] [Fintype K] (A : Par K)
/-- For every f, the answers at no more than one point and 560,593 cube points make the one-curve protocol accept a claim with a child. -/
theorem curve_accepts (f : Dual K (V K) →ₗ[K] Y K) (Z0 : Pt K) : ∃ J T k, #J ≤ 1 ∧ #T ≤ 560593 ∧ k.1.2.2 = 1 ∧
    (curveSys A).Accepted J T ((curveSys A).tbl f J T) k := by
  have hf := pol_deg (V K) 0 (fun p h => (mem_restrictTotalDegree _ _ _).1 h) (D := 2048) (fun _ => by simp) f
  have pv : ∀ (g : Dual K (V K) →ₗ[K] Y K) z j, LowDegreeOracle.val (pol (V K) 0 g j) z = g (pev (V K) z) j := fun g z j => by
    rw [pol_val]; simp [LowDegreeOracle.val]
  let w0 : W K := (.inr 0, 0, 0, 0)
  let x0 : Sym K := (hh A f w0, f (pev (V K) Z0) 0, 0)
  let x1 : Sym K := (hh A f w0, f (pev (V K) Z0) 0, 1)
  let a0 : Pt K × Y K := (Z0, f (pev (V K) Z0))
  let dP0 := fun p : Polynomial K => seq (eP0 K) (Polynomial.toFn 1 p) 0
  let dP1 := fun p : Polynomial K => seq (eP1 K) (Polynomial.toFn 1361921 p) 0
  let P0 := pts A f x0 (.inl a0) 330 (seq (eZ K) a0 0) 1 dP0
  let a1 : (N → Pt K × Y K) × Pt K := (fun r => r.elim (zz A f x0 (.inl a0) 330 (seq (eZ K) a0 0) 1 dP0)
    fun i => (cube A (P0 i), H A f (P0 i)), 0)
  have t1 : (rows A (.inr a1)).True' (pol (V K) 0 f) := by
    rintro (_ | i) j
    · rfl
    · exact pv _ _ _
  have tb : ∀ i, CurveInstance.tab A (.inr a1) (P0 i) = some (H A f (P0 i)) := fun i => by
    have : (CurveInstance.tab A (.inr a1) (P0 i)).isSome := by
      unfold CurveInstance.tab rowTab; rw [dif_pos ⟨some i, rfl⟩]; rfl
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 this
    rw [e, (tab_true A t1 e).2]; rfl
  have kid : Circ1 A x1 (.inr a1) := .inr ⟨rfl, ⟨_, rfl⟩, fun k hk => by
    obtain rfl := List.mem_singleton.1 hk
    have e : Function.invFun (cube A) (a1.1 (some (.inl 2))).1 = c2 A f x0 (.inl a0) 330 (seq (eZ K) a0 0) 1 dP0 :=
      Function.leftInverse_invFun (cube_inj A) _
    simp only [e]
    refine accept A f x0 (.inl a0) 330 _ 1 dP0 ⟨rfl, a0, rfl, rfl⟩ (fun _ j => pv _ _ j) (by norm_num) (by norm_num)
      (has_opened _ _ _ _) (.inl ⟨_, has_opened _ _ _ _, poly_toFn (Nat.lt_one_iff.2 (Nat.le_zero.1 ?_))⟩) _ tb _
      fun r => by rw [tb]; rfl
    unfold CurveInstance.p1 Rows1.P1
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => (Polynomial.natDegree_C_mul_le _ _).trans
      ((curve_deg (e := 0) _ (hf j) _ fun i => (Polynomial.natDegree_C (Z0 i)).le).trans (Nat.mul_zero _).le)⟩
  let P1 := pts A f x1 (.inr a1) 219778 (seq (eW K) a1 0) 340481 dP1
  let z1 := zz A f x1 (.inr a1) 219778 (seq (eW K) a1 0) 340481 dP1
  obtain ⟨T, hT, m0, m1⟩ : ∃ T : Finset (Fin 1312 → Bool), #T ≤ 560593 ∧ A.bits w0 ∈ T ∧ ∀ i, A.bits (P1 i) ∈ T :=
    ⟨insert (A.bits w0) (univ.image fun i => A.bits (P1 i)), (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans (by
      rw [card_univ, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum]; simp only [Fintype.card_fin]; omega))),
      mem_insert_self _ _, fun i => mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))⟩
  refine ⟨{z1.1}, T, (x1, z1, _, fun w _ => kap (H A f w)), (card_singleton _).le, hT, rfl, accepted_of (curveSys A)
    (accept A f x1 (.inr a1) 219778 (seq (eW K) a1 0) 340481 dP1 kid t1 (by norm_num) le_rfl (has_opened _ _ _ _)
      (.inr ⟨_, has_opened _ _ _ _, poly_toFn ?_⟩) _ (fun i => PCDBlocks.tab_some.2 ⟨⟨id, m1 i⟩, zero_add _⟩) _ fun _ => rfl)
    (.inr fun _ => ⟨w0, PCDBlocks.inv_tab.2 ⟨rfl, ⟨id, m0⟩, congrArg τ (zero_add (H A f w0))⟩, fun _ _ e => nomatch e⟩) fun g e j => ?_⟩
  · exact ((rows A (.inr a1)).P1_deg _ hf _).trans_lt (by rw [ge]; norm_num)
  · exact (pv g z1.1 j).trans ((congrFun (e _ (mem_singleton_self _)) j).trans (pv f z1.1 j).symm)
/-- The one-curve protocol has no gate in App, and every statement that it accepts has a tree of witnesses. So soundness says nothing
of it, and only extraction does. -/
theorem curve_holds {J T a k} (h : (curveSys A).Accepted J T a k) (H) : (curveSys A).Holds H k.1 := by
  obtain ⟨-, -, -, -, -, -, -, -, ⟨-, -, -, -, -, c, -, -, -, -, -, -, hc, -⟩, -⟩ := h.1
  refine .mk c ⟨hc, fun _ _ _ a => a.elim⟩ fun k' hk => ?_
  cases c with
  | inl a => cases hk
  | inr a =>
    obtain rfl := List.mem_singleton.1 hk
    exact .mk (.inl (0, fun _ => k.1.2.1)) ⟨.inl ⟨rfl, _, rfl, rfl⟩, fun _ _ _ a => a.elim⟩ fun _ h => nomatch h
omit [Field K] in
theorem coin_mass [Nonempty K] (r : Co K) : P (fun y : Y K => kap y = r) ≤ 1 / Fintype.card K := by
  rw [← P_equiv (Equiv.funUnique (Fin 1) (Y K))]
  exact le_trans (P_mono fun y h => congrFun h 0) (word_mass 2 (r 0))
/-- A scheme in which no statement has a witness, at the same oracle: the prover commits to a guess at the challenge. It is accepted
with probability at most 2^-20 at weight 2^40. -/
theorem guess_sound (hK : Fintype.card K = 2 ^ 128) (bits : Dig K ⊕ Co K ↪ (Fin 1312 → Bool)) :
    let S := guessSys (proto K) τ kap (locTotal (D := 2048) (dl := 127) (dl' := 23) bits bits.injective (by simp)) bits
      (link_tot K _ _ bits _ _ _) _ coin_mass
    ∀ {M : Type} [Fintype M] {j k0 : ℕ} {t χ}, TrueRun S.π S.cl (S.out ∅) M j t χ → ∀ J T (claims : _ → List _),
      (∀ m, S.π.weight S.cl (S.out ∅) (J m) (T m) ≤ k0) → j + k0 ≤ 2 ^ 40 → t + √k0 ≤ 2 ^ 40 →
      nn (cut (fun x => ∃ k ∈ claims x.2, S.Accepted (J x.2.1) (T x.2.1) x.2.2 k) (S.called J T χ)) ≤ 1 / 2 ^ 20 := by
  intro S M _ j k0 t χ run J T claims last hn ht
  have z : S.π.n0 = 2 ^ 125 := rfl
  have u : S.Z.O.u = 0 := rfl
  have i : S.π.iota = 2 := rfl
  have d : S.Z.O.δ = 0 := rfl
  have k : k0 ≤ 2 ^ 40 := le_trans (Nat.le_add_left _ _) hn
  have t0 : 0 ≤ t := (run.run (S.ok (κ := 0) (id : Dig K → _))).nonneg
  have := soundness S (η := 1 / 2 ^ 256) run J T claims last hn (by rw [u, z, max_eq_right (Nat.zero_le _)]; exact (add_le_add le_rfl k).trans (by norm_num)) (Nat.zero_le _)
    (fun d r => by rw [← cardDig hK]; exact eta d r) (by rw [d]; exact ⟨le_rfl, by positivity⟩) (by rw [u, i]; norm_num)
  have e : S.Z.O.ε ≤ 5447680 / 2 ^ 128 := by
    show 1 / (Fintype.card K : ℝ) ≤ _
    rw [hK]; norm_num
  rw [i, u, show S.Z.O.u' = 0 from rfl] at this
  have b := (bound_mono (ι := 2) (n := 2 ^ 40) (η := 1 / 2 ^ 256) (by positivity) (by positivity) (Nat.zero_le 2723842) (Nat.zero_le 2723842)
    (Nat.zero_le (2 ^ 30)) k ht e).trans curve_num
  have no : ∀ H x, ¬ S.Holds H x := fun H x h => by cases h with | mk _ p => exact p.1
  simp only [no, not_false_eq_true, and_true] at this
  have c := this.trans b
  convert c using 1
  exact nn_inst _
omit [Field K] in
theorem guess_bits (hK : Fintype.card K = 2 ^ 128) : Nonempty (Dig K ⊕ Co K ↪ (Fin 1312 → Bool)) :=
  Function.Embedding.nonempty_of_card_le (by
    have : ∀ c b : ℕ, c = b ^ 128 → b = 2 → c ^ 2 + c ^ 6 ≤ b ^ 1312 := fun c b e h => by
      have p : 0 < b := by rw [h]; exact two_pos
      have m : ∀ y, y * b = y + y := fun y => by rw [h, mul_two]
      rw [e, ← pow_mul, ← pow_mul, show 1312 = 1311 + 1 from rfl, pow_succ _ 1311, m]
      exact add_le_add (Nat.pow_le_pow_right p (by norm_num)) (Nat.pow_le_pow_right p (by norm_num))
    rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    exact this _ _ (hK.trans (by rw [Fintype.card_bool])) Fintype.card_bool)
end proto
/-- The term in ε is needed. With a constant challenge and any digest, three calls make extraction fail for certain. -/
theorem constant_challenge {F Φ Y Pt Dig Co Cu C : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y] [Module F Y] [Fintype Y]
    [Fintype C] [Fintype Dig] [Fintype Co] [Fintype Cu] [Fintype Pt] [Fintype (Φ →ₗ[F] Y)] (π : Pic (Φ →ₗ[F] Y) Cu Y C Pt) (τ : Y → Dig)
    (kap : Y → Co) (Lc bits) (L : Link Lc π bits) (μ hμ) (const : ∀ y, kap y = kap 0) : let S := guessSys π τ kap Lc bits L μ hμ
    ∃ (M : Type) (_ : Fintype M) (χ : _) (T : M → Finset Cu) (claims : _), TrueRun π S.cl (S.out ∅) M 1 1 χ ∧
      (∀ m, π.weight S.cl (S.out ∅) ∅ (T m) ≤ 2) ∧ S.risk (fun _ => ∅) (fun _ => ∅) T claims 3 (π.plain χ) = 1 := by
  intro S
  have r0 : TrueRun S.π S.cl (S.out ∅) Unit 0 0 (Sys.det fun _ => ()) := .start ()
  have r1 := S.ask_point r0 fun _ => .inr (kap 0)
  let T : Unit × Y → Finset Cu := fun m => {bits (.inl (τ m.2)), bits (.inr (kap 0))}
  let k : (Unit × Y) × (Pt → Option Y) × (Cu → Option Y) → Kid Unit Unit (Dig ⊕ Co) Unit Co :=
    fun m => ((), (), .inl (τ m.1.2), fun _ _ => kap 0)
  rw [show (0 + 1 : ℝ) = 1 by norm_num] at r1
  refine ⟨_, inferInstance, _, T, fun m => [k m], r1, fun m => (S.weight_le _ _).trans card_le_two, le_antisymm ?_ ?_⟩
  · exact (cut_le _ _).trans_eq (S.total_det _ _ _)
  refine le_trans (S.sure (fun _ => ∅) T _ k fun f => ?_).ge (cut_mono fun x _ a => .inl ⟨_, List.mem_singleton.2 rfl, a, fun d => ?_⟩)
  swap
  · cases d.holds with | mk c p => exact p.1
  have q : ∀ w, bits w ∈ T ((), f (Lc.e (.inr (kap 0)))) →
      S.q0 (S.tbl f ∅ (T ((), f (Lc.e (.inr (kap 0)))))).2 w = some (f (Lc.e w)) :=
    fun w m => (S.q0_tbl id m).trans (congrArg some (zero_add _))
  have q0 := q (.inl (τ (f (Lc.e (.inr (kap 0)))))) (by simp [T])
  have q1 := q (.inr (kap 0)) (by simp [T])
  refine ⟨⟨.start (.inl (τ (f (Lc.e (.inr (kap 0)))))), .start fun p => if p = [false] then some (.inr (kap 0)) else none,
    .start rfl, rfl, ⟨_, q0⟩, trivial, fun _ => ⟨_, q0, (if_neg id).trans (const _)⟩, .start fun p s e => ?_, rfl, .inl trivial⟩,
    .inl trivial, fun _ _ => trivial⟩
  split_ifs at e with c
  cases e; subst c
  exact ⟨_, .cons ⟨_, rfl, rfl, _, q1, rfl⟩ (.nil _), rfl⟩
/-- What a query counts in Theorem 14: on any state of a run whose record μ does not depend on the value register, so also in
superposition over all points, the usual query adds 2 to n and n', √2 to T_q, 1 to t and nothing to T. -/
theorem curve_query {K : Type} [Field K] [Fintype K] (A : CurveInstance.Par K) {M : Type} [Fintype M] {κ μ n tq N t n' T v}
    (r : CallRun (proto K) (curveSys A).cl (curveSys A).out ∅ ((curveSys A).ok (κ := κ) id)
      (CurveInstance.Pt K × CurveInstance.Y K × M) μ n tq N t n' T v)
    (hμ : ∀ z y y' m, μ.log (z, y', m) = μ.log (z, y, m) ∧ μ.Q (z, y', m) = μ.Q (z, y, m) ∧ μ.S (z, y', m) = μ.S (z, y, m)) :
    CallRun (proto K) (curveSys A).cl (curveSys A).out ∅ ((curveSys A).ok (κ := κ) id) _ μ (n + 2) (tq + √(2 : ℕ)) N (t + 1) (n' + 2) T
      ((proto K).hat (query (M := M)) *ᵥ v) := by
  have q := query_step (M := M) (locator_total K (Fin 1312) (Fin 8 → K) (D := 2048) (δ := 127) (δ' := 23) (n0 := 2 ^ 125)
    (by simp) (by norm_num)).choose_spec.choose_spec ((mem_restrictTotalDegree _ _ _).2 (by simp)) (char_exists K).choose_spec one_le_two
  have r' := CallRun.query (μ' := μ) (query (M := M)) 2 2 r q.1 (fun f => by
      ext a b
      have := congrFun (congrFun (q.2.1 f) a) b
      simp only [mul_apply, one_apply] at this ⊢
      convert this) (fun f x y h => by rw [show x = _ from by_contra fun e => h (if_neg e)]; exact hμ _ _ _ _)
    (fun m => point_weight A m.1 _) fun m => (Nat.le_add_right _ _).trans (one_point m.1)
  convert r'
/-- The spaces of the second locator at m = 1312, D = 2048, δ = 127, δ' = 23 and δ'' = 85, with room for 2^86 - 2 called points. -/
theorem proto_room (K : Type) [Field K] [Fintype K] :
    ∃ s : Room (restrictTotalDegree (Fin 1312) K 2048) (restrictTotalDegree (Fin 1312) K 23) 2 (2 ^ 125),
      s.V1 = restrictTotalDegree _ K 127 ∧ s.V3 = restrictTotalDegree _ K 85 ∧ s.T0 = 2 ^ 86 - 2 :=
  ⟨roomTot K (Fin 1312) (δ := 127) (δ'' := 85) (by simp) (by norm_num), rfl, rfl, rfl⟩
end QueryPcdResults
#print axioms QueryPcdResults.curve_accepts
#print axioms QueryPcdResults.curve_holds
#print axioms QueryPcdResults.guess_sound
#print axioms QueryPcdResults.guess_bits
#print axioms QueryPcdResults.constant_challenge
#print axioms QueryPcdResults.curve_query
#print axioms QueryPcdResults.proto_room

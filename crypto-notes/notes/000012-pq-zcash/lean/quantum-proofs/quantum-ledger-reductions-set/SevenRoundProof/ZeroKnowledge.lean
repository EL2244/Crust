import SevenRoundProof.ColumnKnowledge
/-! Completeness and the uniform view, by reduction to six rounds; the decoding lemma. -/
open Finset BigOperators Classical Polynomial
namespace FlatLedger.PaymentProof
open TapeTheorems
variable {k B K F Inst : Type} [Field k] [Field B] [Field K] [Field F] [Algebra k B] [Algebra k K] [Algebra B F]
  [Fintype K] [Fintype F] [Fintype B] {P : Par k B K F Inst}
namespace Sev
variable (S : Sev P)
noncomputable def gg (χ : S.First) (ω : P.Orc) : F[X] :=
  ∑ s, C (P.κ s) * (ω.2 s).map (algebraMap B F) + ∑ i, S.α χ i * (ω.1 i).map (algebraMap B F)
/-- The view of the prover; the field α of ρ is not read. -/
noncomputable def view (X : Inst) (χ : S.First) (a : P.I → B) (ρ : P.Coins) (ω : P.Orc) : P.View :=
  { P.view X ρ ω with g := S.gg χ ω, z := ∑ i, S.mult ρ.r ρ.θ ρ.ξ a i * ω.1 i }
def Accept (X : Inst) (χ : S.First) (a : P.I → B) (ρ : P.Coins) (V : P.View) : Prop :=
  (V.g.degree < (P.kk + S.m : ℕ) ∧ P.Checks X ρ.u ρ.r ρ.θ ρ.ξ 0 V.p V.v V.v0 V.z) ∧
    ∀ q, S.FitG χ V.g (P.pt q (ρ.s q)) (V.col q) ∧ S.FitZ ρ.r ρ.θ ρ.ξ a V.z (P.pt q (ρ.s q)) (V.col q)
/-- The honest oracles: the f_i as in six rounds, the U_p of degree below k + m. -/
def Hon (H : P.Hid) (wt : P.Wit) (ω : P.Orc) : Prop := H.Hon wt (ω.1, 0) ∧ ∀ s, (ω.2 s).degree < (P.kk + S.m : ℕ)
theorem V_iff (X : Inst) (e1 e2 e3 e4 e5 e6 : S.Step) (ρ : S.Chal) (f : ℕ → P.Col) :
    S.iop.V X [e6, e5, e4, e3, e2, e1] ρ f ↔ S.Accept X e1.1.1 e6.1.2.1 (Par.coinsOf e2.1.2.2 e3.1.2.2 e4.1.2.2 e5.1.2.2 e6.1.2.2 ρ.2.2)
      ⟨e1.2.g, ![e2.2.p, e3.2.p, e4.2.p], e5.2.v, e5.2.v0, e6.2.z, fun q => f (P.pt q (ρ.2.2.2.2.2 q))⟩ :=
  and_congr Iff.rfl ⟨fun h q => h _ (mem_image_of_mem _ (mem_univ q)), fun h p hp => by
    obtain ⟨q, -, rfl⟩ := mem_image.1 hp; exact h q⟩
section sh
variable {R : Type} [CommRing R] [Algebra B R] (a : P.I → B)
noncomputable def sh (c : Option P.I → R) : Option P.I → R
  | none => c none + ∑ i ∈ S.J, a i • c (some i)
  | some i => c (some i)
theorem sh_sh (c : Option P.I → R) : S.sh a (S.sh (-a) c) = c := funext fun i => by cases i <;> simp [sh]
theorem sh_inj : Function.Injective (S.sh (R := R) a) := Function.LeftInverse.injective (g := S.sh (-a)) fun c => by
  simpa using S.sh_sh (-a) c
theorem sh_add (c c' : Option P.I → R) : S.sh a (c + c') = S.sh a c + S.sh a c' := funext fun i => by
  cases i <;> simp [sh, sum_add_distrib]; ring
theorem sh_sum (f : B[X] →ₐ[B] R) (r θ ξ) (c : Option P.I → R) :
    ∑ i, f (S.mult r θ ξ a i) * c i = ∑ i, f (P.mult r θ ξ i) * S.sh a c i := by
  simp only [Fintype.sum_option, mult, sh, Option.elim, map_add, map_mul, map_zero, mul_zero, add_zero, add_mul, mul_add,
    sum_add_distrib, mul_sum, ← algebraMap_eq, AlgHom.commutes, Algebra.smul_def, apply_ite (algebraMap B R), mul_ite, ite_mul,
    zero_mul, sum_ite_mem, univ_inter, mul_assoc]
  ring
end sh
variable (X : Inst) (χ : S.First) (a : P.I → B) (ρ : P.Coins)
noncomputable def down (V : P.View) : P.View := { V with g := 0, col := fun q => (S.sh a (V.col q).1, 0) }
theorem down_view (ω : P.Orc) : S.down a (S.view X χ a ρ ω) = P.view X { ρ with α := 0 } (S.sh a ω.1, 0) :=
  Par.View.ext (by simp [down, Par.view, Par.gg]) rfl rfl rfl (S.sh_sum a (AlgHom.id B _) _ _ _ _) (funext fun q => Prod.ext
    (funext fun i => by cases i <;> simp [down, view, Par.view, Par.colAt, sh, eval_finset_sum]) (funext fun s => by
      simp [down, Par.view, Par.colAt]))
theorem down_acc (V : P.View) : S.Accept X χ a ρ V ↔ P.Accept X { ρ with α := 0 } (S.down a V) ∧
    V.g.degree < (P.kk + S.m : ℕ) ∧ ∀ q, S.FitG χ V.g (P.pt q (ρ.s q)) (V.col q) := by
  have z : ∀ p c, S.FitZ ρ.r ρ.θ ρ.ξ a V.z p c ↔ P.FitZ ρ.r ρ.θ ρ.ξ V.z p (S.sh a c.1, 0) := fun p c => by
    have := S.sh_sum a (aeval (P.x p)) ρ.r ρ.θ ρ.ξ c.1
    simp only [coe_aeval_eq_eval] at this
    rw [FitZ, Par.FitZ, this]
  exact ⟨fun h => ⟨⟨h.1.2, fun q => ⟨by simp [Par.FitG, down], (z _ _).1 (h.2 q).2⟩⟩, h.1.1, fun q => (h.2 q).1⟩,
    fun h => ⟨⟨h.2.1, h.1.1⟩, fun q => ⟨h.2.2 q, (z _ _).2 (h.1.2 q).2⟩⟩⟩
theorem down_ext {V V' : P.View} : V = V' ↔ S.down a V = S.down a V' ∧ V.g = V'.g ∧ ∀ q, (V.col q).2 = (V'.col q).2 :=
  ⟨fun e => e ▸ ⟨rfl, rfl, fun _ => rfl⟩, fun ⟨e, g, c⟩ => Par.View.ext g (congrArg (·.p) e) (congrArg (·.v) e) (congrArg (·.v0) e)
    (congrArg (·.z) e) (funext fun q => Prod.ext (S.sh_inj a (congrArg (fun V => (V.col q).1) e)) (c q))⟩
theorem fitG (ω : P.Orc) (p) : S.FitG χ (S.gg χ ω) p (P.colAt ω p) := by
  simp [FitG, gg, Par.colAt, eval_finset_sum, eval_map, eval₂_hom]
theorem α_deg {φ : P.Tup} (d : ∀ i, (φ i).degree < P.kk) :
    (∑ i, S.α χ i * (φ i).map (algebraMap B F)).degree < (P.kk + S.m : ℕ) :=
  PolyMultLevels.deg_sum_lt _ fun i _ => PolyMultLevels.deg_mul_lt (d := S.m) (natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans
    (((PolyMultLevels.deg_lt_iff _ _).1 (S.basis.2 j)).elim (fun z => by simp [z]) Nat.lt_succ_iff.1))
    (degree_map_le.trans_lt (d i)) le_rfl
variable {X} {H : P.Hid} {wt : P.Wit}
theorem hon_sh {φ : P.Tup} {U} (h : H.Hon wt (φ, U)) : H.Hon wt (S.sh a φ, 0) :=
  ⟨fun i => by
    cases i
    exacts [PolyMultLevels.deg_add_lt (h.df none) (PolyMultLevels.deg_sum_lt _ fun i _ => (degree_smul_le _ _).trans_lt (h.df (some i))), h.df _],
    fun _ => (PolyMultLevels.deg_lt_iff _ _).2 (Or.inl rfl), h.cell, h.free, h.q0, h.q, h.pad⟩
theorem complete (rel : P.Rel X wt) {ω : P.Orc} (h : S.Hon H wt ω) : S.Accept X χ a ρ (S.view X χ a ρ ω) :=
  (S.down_acc X χ a ρ _).2 ⟨S.down_view X χ a ρ ω ▸ H.complete rel (S.hon_sh a h.1) _, PolyMultLevels.deg_add_lt (PolyMultLevels.deg_sum_lt _ fun s _ =>
    PolyMultLevels.deg_mul_lt (d := 0) (by simp) (degree_map_le.trans_lt (h.2 s)) le_rfl) (S.α_deg χ h.1.df), fun q => S.fitG χ ω _⟩
variable (H) in
theorem reach (rel : P.Rel X wt) {V : P.View} (acc : S.Accept X χ a ρ V) : ∃ ω, S.Hon H wt ω ∧ S.view X χ a ρ ω = V := by
  obtain ⟨a6, dg, fit⟩ := (S.down_acc X χ a ρ V).1 acc
  obtain ⟨⟨φ6, U6⟩, h, e⟩ := H.reach rel a6
  have h' := S.hon_sh (-a) h
  generalize hφ : S.sh (-a) φ6 = φ at h'
  obtain rfl : S.sh a φ = φ6 := hφ ▸ S.sh_sh a φ6
  let g1 := V.g - ∑ i, S.α χ i * (φ i).map (algebraMap B F)
  have dg1 : g1.degree < (P.kk + S.m : ℕ) := PolyMultLevels.deg_sub_lt dg (S.α_deg χ h'.df)
  let U : P.S → B[X] := fun s => TraceReader.cf (H.kb.coord s) g1
  have gφ : S.gg χ (φ, U) = V.g := by
    rw [gg, ← eq_sub_iff_add_eq]
    ext n
    change _ = g1.coeff n
    conv_rhs => rw [← H.kb.sum_repr (g1.coeff n)]
    simp [finset_sum_coeff, U, TraceReader.cf_coeff, H.hκ, Algebra.smul_def, mul_comm]
  have d : S.down a (S.view X χ a ρ (φ, U)) = S.down a V := (S.down_view X χ a ρ _).trans (Par.View.ext
    (by simp [down, Par.view, Par.gg]) (congrArg (·.p) e) (congrArg (·.v) e) (congrArg (·.v0) e) (congrArg (·.z) e)
    (funext fun q => Prod.ext (congrArg (fun V => (V.col q).1) e) (funext fun s => by simp [down, Par.view, Par.colAt])))
  refine ⟨(φ, U), ⟨h', fun s => (degree_lt_iff_coeff_zero _ _).2 fun m hm => by
    rw [TraceReader.cf_coeff, (degree_lt_iff_coeff_zero _ _).1 dg1 m hm, map_zero]⟩, (S.down_ext a).2 ⟨d, gφ, fun q => ?_⟩⟩
  have e1 : (P.colAt (φ, U) (P.pt q (ρ.s q))).1 = (V.col q).1 := S.sh_inj a (congrArg (fun V => (V.col q).1) d)
  have b := S.fitG χ (φ, U) (P.pt q (ρ.s q))
  rw [FitG, gφ, fit q, e1] at b
  refine H.kb.equivFun.symm.injective ?_
  simpa only [view, Par.view, Module.Basis.equivFun_symm_apply, Algebra.smul_def, mul_comm, H.hκ] using (add_right_cancel b).symm
variable (H) in
def Ker (δ : P.Orc) : Prop := S.Hon H 0 δ ∧ H.Ker { ρ with α := 0 } (S.sh a δ.1, 0) ∧ S.gg χ δ = 0 ∧
  ∀ q, (P.colAt δ (P.pt q (ρ.s q))).2 = 0
theorem view_add (ω : P.Orc) {δ : P.Orc} (h : S.Hon H 0 δ) : S.view X χ a ρ (ω + δ) = S.view X χ a ρ ω ↔ S.Ker χ a ρ H δ := by
  have g : S.gg χ (ω + δ) = S.gg χ ω + S.gg χ δ := by
    simp only [gg, Prod.fst_add, Prod.snd_add, Pi.add_apply, Polynomial.map_add, mul_add, sum_add_distrib]; ring
  rw [S.down_ext a, down_view, down_view, Ker, ← H.view_add X _ (S.sh a ω.1, 0) (S.hon_sh a h.1), Prod.fst_add, sh_add,
    Prod.mk_add_mk (S.sh a ω.1), add_zero, and_iff_right h]
  simp only [view, Par.view, g, Par.colAt_add, Prod.snd_add, add_eq_left]
theorem fibre (rel : P.Rel X wt) {V : P.View} (acc : S.Accept X χ a ρ V) :
    {ω | S.Hon H wt ω ∧ S.view X χ a ρ ω = V}.ncard = {δ | S.Ker χ a ρ H δ}.ncard := by
  obtain ⟨ω, h, rfl⟩ := S.reach χ a ρ H rel acc
  rw [← Set.ncard_image_of_injective {δ | S.Ker χ a ρ H δ} (add_right_injective ω)]
  congr 1
  ext ω'
  constructor
  · rintro ⟨h', e⟩
    exact ⟨ω' - ω, (S.view_add χ a ρ ω ⟨by simpa using h'.1.sub h.1, fun s => PolyMultLevels.deg_sub_lt (h'.2 s) (h.2 s)⟩).1
      (by rwa [add_sub_cancel]), add_sub_cancel _ _⟩
  · rintro ⟨δ, hδ, rfl⟩
    exact ⟨⟨by simpa using h.1.add hδ.1.1, fun s => PolyMultLevels.deg_add_lt (h.2 s) (hδ.1.2 s)⟩, (S.view_add χ a ρ ω hδ.1).2 hδ⟩
theorem hon_ok (rel : P.Rel X wt) : Finite {ω // S.Hon H wt ω} ∧ Nonempty {ω // S.Hon H wt ω} := by
  haveI : ∀ n, Finite (degreeLT B n) := fun n => Finite.of_equiv _ (degreeLTEquiv B n).toEquiv.symm
  obtain ⟨ω, h⟩ := H.hon_nonempty rel
  exact ⟨Finite.of_injective (β := (Option P.I → degreeLT B P.kk) × (P.S → degreeLT B (P.kk + S.m)))
    (fun ω => (fun i => ⟨_, mem_degreeLT.2 (ω.2.1.df i)⟩, fun s => ⟨_, mem_degreeLT.2 (ω.2.2 s)⟩)) fun a b e =>
      Subtype.ext (Prod.ext (funext fun i => congrArg Subtype.val (congrFun (congrArg Prod.fst e) i))
        (funext fun i => congrArg Subtype.val (congrFun (congrArg Prod.snd e) i))),
    ⟨(S.sh 0 ω.1, 0), S.hon_sh 0 h, fun _ => (PolyMultLevels.deg_lt_iff _ _).2 (Or.inl rfl)⟩⟩
variable (H) in
include H in
theorem acc_ok (rel : P.Rel X wt) : Finite {V // S.Accept X χ a ρ V} ∧ Nonempty {V // S.Accept X χ a ρ V} :=
  have := (S.hon_ok (H := H) rel).1
  ⟨Finite.of_surjective (fun ω : {ω // S.Hon H wt ω} => ⟨_, S.complete χ a ρ rel ω.2⟩) fun V =>
    let ⟨ω, h, e⟩ := S.reach χ a ρ H rel V.2; ⟨⟨ω, h⟩, Subtype.ext e⟩,
   (S.hon_ok (H := H) rel).2.map fun ω => ⟨_, S.complete χ a ρ rel ω.2⟩⟩
theorem uniform_view_mean (rel : P.Rel X wt) [Fintype {ω // S.Hon H wt ω}] [Nonempty {ω // S.Hon H wt ω}]
    [Fintype {V // S.Accept X χ a ρ V}] [Nonempty {V // S.Accept X χ a ρ V}] (g : P.View → ℝ) :
    (Law.uniform {ω // S.Hon H wt ω}).E (fun ω => g (S.view X χ a ρ ω))
      = (Law.uniform {V // S.Accept X χ a ρ V}).E fun V => g V := by
  refine uniform_map (β := {V // S.Accept X χ a ρ V}) (fun ω : {ω // S.Hon H wt ω} => ⟨_, S.complete χ a ρ rel ω.2⟩)
    {δ | S.Ker χ a ρ H δ}.ncard (fun V => ?_) fun V => g V
  rw [← S.fibre χ a ρ rel V.2, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext ω
  simp [Subtype.ext_iff, and_comm]
/-- A polynomial as a fraction. -/
noncomputable abbrev fr (p : B[X]) : RatFunc B := algebraMap _ _ p
/-- The decoding lemma, the step from the formula of Rep.star: for any B-linear L on fractions. -/
theorem symbol (L : RatFunc B →ₗ[B] B) {s : Sol P} (D0 : s.D ≠ 0) (r : Pt K) (θ ξ : K) {z : B[X]}
    (e : s.D * z = ∑ i, S.mult r θ ξ a i * s.N i) :
    L (fr z / fr (P.mult r θ ξ none)) = ∑ i ∈ S.J, a i * L (fr (s.N (some i)) / fr s.D)
      + L ((∑ i, fr (P.mult r θ ξ i) * (fr (s.N i) / fr s.D)) / fr (P.mult r θ ξ none)) := by
  haveI : Module.Finite k K := Module.Finite.of_finite
  have m0 : fr (P.mult r θ ξ none) ≠ 0 := RatFunc.algebraMap_ne_zero (P.R.io_ne _ (minpoly.ne_zero (Algebra.IsIntegral.isIntegral θ)))
  have d0 : fr s.D ≠ 0 := RatFunc.algebraMap_ne_zero D0
  have q := congrArg fr (e.trans (S.sh_sum a (AlgHom.id B _) r θ ξ s.N))
  simp only [← smul_eq_mul (a _), ← map_smul, ← map_sum L, ← map_add]
  congr 1
  simp only [Fintype.sum_option, sh, AlgHom.id_apply, map_add, map_mul, map_sum, Algebra.smul_def,
    ← IsScalarTower.algebraMap_apply, ← mul_div_assoc, ← sum_div] at q ⊢
  field_simp
  linear_combination q
end Sev
end FlatLedger.PaymentProof

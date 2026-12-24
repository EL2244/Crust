import FlatLedger.ParameterSet
/-! The free symbol: on good pairs of the payment proof, any F-linear form of the message g is <alpha, Omega*> + y_0,
with Omega*, y_0 functions of the oracle alone. -/
open Finset BigOperators Classical Polynomial
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace FlatLedger.PaymentProof
open TapeTheorems

section ext
variable {B F : Type} [Field B] [Field F] [Algebra B F]
/-- A B-linear form on B[X], extended to F[X]. -/
noncomputable def ext (L : B[X] →ₗ[B] B) : F[X] →ₗ[F] F :=
  Polynomial.lsum fun n => LinearMap.toSpanSingleton F F (algebraMap B F (L (X ^ n)))
theorem ext_map (L : B[X] →ₗ[B] B) (f : B[X]) : ext (F := F) L (f.map (algebraMap B F)) = algebraMap B F (L f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n a =>
    rw [map_monomial, ← smul_X_eq_monomial (a := a), map_smul]
    simp [ext, sum_monomial_index]
/-- The symbol map y(g) = sum_j kappa_j L_j(g). -/
noncomputable def symb {J : Type} [Fintype J] (κ : J → F) (L : J → B[X] →ₗ[B] B) : F[X] →ₗ[F] F := ∑ j, κ j • ext (L j)
theorem symb_map {J : Type} [Fintype J] (κ : J → F) (L : J → B[X] →ₗ[B] B) (f : B[X]) :
    symb κ L (f.map (algebraMap B F)) = ∑ j, κ j * algebraMap B F (L j f) := by
  simp [symb, ext_map, LinearMap.sum_apply]
end ext

namespace Par
variable {k B K F Inst : Type} [Field k] [Field B] [Field K] [Field F] [Algebra k B] [Algebra k K] [Algebra B F]
  [Fintype K] [Fintype F] (P : Par k B K F Inst)

/-- The tuple that fits A columns of the oracle, if any. -/
noncomputable def star (f : ℕ → P.Col) : P.Tup := if h : ∃ φ, P.Near f φ then h.choose else 0
def Near0 (f : ℕ → P.Col) (u : F[X]) : Prop := ∃ T ⊆ range P.ℓ, P.A ≤ #T ∧ u.degree < P.kk ∧
  ∀ p ∈ T, u.eval (algebraMap B F (P.x p)) = ∑ s, P.κ s * algebraMap B F ((f p).2 s)
/-- The polynomial that fits the mask word sum kappa_p U_p on A columns, if any. -/
noncomputable def mask (f : ℕ → P.Col) : F[X] := if h : ∃ u, P.Near0 f u then h.choose else 0

theorem injF : Set.InjOn (fun p => algebraMap B F (P.x p)) (range P.ℓ) :=
  ((algebraMap B F).injective.injOn (s := Set.univ)).comp P.x_inj fun _ _ => trivial

/-- Off the first bad set, a message g that fits A columns is the true combination. -/
theorem g_true (half : P.Half) (f : ℕ → P.Col) {α : Option P.I → F} {g : F[X]}
    (nb : ¬ Bad (range P.ℓ) (fun p => algebraMap B F (P.x p)) P.kk P.A
      (fun p => ∑ s, P.κ s * algebraMap B F ((f p).2 s)) (fun i p => algebraMap B F ((f p).1 i)) α)
    (dg : g.degree < P.kk) (big : P.A ≤ #{p ∈ range P.ℓ | P.FitG α g p (f p)}) :
    P.On f {p ∈ range P.ℓ | P.FitG α g p (f p)} (P.star f) ∧
    g = P.mask f + ∑ i, α i • (P.star f i).map (algebraMap B F) := by
  set T := {p ∈ range P.ℓ | P.FitG α g p (f p)} with hT
  have sub : T ⊆ range P.ℓ := filter_subset _ _
  have fg : Fit (fun p => algebraMap B F (P.x p)) P.kk T _ := ⟨g, dg, fun p hp => (mem_filter.1 hp).2⟩
  have : ∀ i, Fit P.x P.kk T fun p => (f p).1 i := fun i => P.descend sub (P.kA.trans big) (by
    by_contra hn; exact nb ⟨T, sub, big, fg, Or.inr ⟨i, hn⟩⟩)
  choose φ dφ eφ using this
  have on : P.On f T φ := ⟨big, fun i => ⟨dφ i, eφ i⟩⟩
  have ex : ∃ φ, P.Near f φ := ⟨φ, T, sub, on⟩
  have e1 : P.star f = φ := by rw [star, dif_pos ex]; exact P.near_unique half ex.choose_spec ⟨T, sub, on⟩
  obtain ⟨u, du, eu⟩ : Fit (fun p => algebraMap B F (P.x p)) P.kk T fun p => ∑ s, P.κ s * algebraMap B F ((f p).2 s) := by
    by_contra hn; exact nb ⟨T, sub, big, fg, Or.inl hn⟩
  have ex0 : ∃ u, P.Near0 f u := ⟨u, T, sub, big, du, eu⟩
  have e2 : P.mask f = u := by
    rw [mask, dif_pos ex0]
    obtain ⟨T', s', c', d', e'⟩ := ex0.choose_spec
    exact unique P.injF (by rw [card_range]; exact half) s' sub c' big d' du e' eu
  rw [e1, e2]
  refine ⟨on, poly_eq P.injF sub (P.kA.trans big) dg (PolyMultLevels.deg_add_lt du (PolyMultLevels.deg_sum_lt _ fun i _ =>
    (degree_smul_le _ _).trans_lt (by rw [degree_map]; exact dφ i))) fun p hp => ?_⟩
  rw [(mem_filter.1 hp).2, eval_add, eu p hp, eval_finset_sum]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [eval_smul, eval_map, eval₂_hom, eφ i p hp, smul_eq_mul]

/-- The last bad set: all accepted column challenges, if they are few. -/
def Last (X : Inst) (f : ℕ → P.Col) (c : List (P.Chal × P.Msg)) (ρ : P.Chal) : Prop :=
  P.V X c ρ f ∧ (Law.uniform P.Chal).P (fun ρ => P.V X c ρ f) ≤ P.ε 5
theorem last_small (X f c) : (Law.uniform P.Chal).P (P.Last X f c) ≤ P.ε 5 := by
  by_cases h : (Law.uniform P.Chal).P (fun ρ => P.V X c ρ f) ≤ P.ε 5
  · exact (Law.P_mono _ fun _ b => b.1).trans h
  · exact (Law.P_mono _ fun _ b => h b.2).trans ((Law.P_false _).trans_le (P.ε0 5))
/-- A good pair: no challenge is bad, and the verifier accepts. -/
def GoodPair (X : Inst) (f : ℕ → P.Col) (c : List (P.Chal × P.Msg)) (ρ : P.Chal) : Prop :=
  Good (P.Bset X f) c ∧ ¬ P.Last X f c ρ ∧ P.V X c ρ f

/-- The symbol for any set G0 of known columns. -/
theorem symbol_CK (half : P.Half) (X f e5 e4 e3 e2 e1) (hg : Good (P.Bset X f) [e5, e4, e3, e2, e1]) (G0 : Finset ℕ)
    (hA : G0 ⊆ range P.ℓ) (h : P.ε 5 < (Law.uniform P.Chal).P fun ρ => P.pos ρ ⊆ G0 ∧ P.V X [e5, e4, e3, e2, e1] ρ f) :
    (P.Dec [e5, e4, e3, e2, e1] fun p => if p ∈ G0 then some (f p) else none) = P.wit (P.star f) ∧
    P.Rel X (P.wit (P.star f)) ∧ (∀ i, (P.star f i).degree < P.kk) ∧
    e1.2.g = P.mask f + ∑ i, e1.1.α i • (P.star f i).map (algebraMap B F) := by
  have ck0 := P.CK X f _ rfl hg G0 hA h
  obtain ⟨-, -, -, -, n1, -⟩ := hg
  obtain ⟨ρ, -, ck, -⟩ : ∃ ρ, P.pos ρ ⊆ G0 ∧ P.V X [e5, e4, e3, e2, e1] ρ f := by
    by_contra hn
    exact absurd ((Law.P_mono _ fun ρ h => hn ⟨ρ, h⟩).trans ((Law.P_false _).trans_le (P.ε0 5))) (not_le.mpr h)
  suffices s : _ ∧ _ ∧ _ from ⟨s.1, s.1 ▸ ck0, s.2⟩
  simp only [Dec]
  set r : Pt K := ![e2.1.r0, e3.1.r1, e4.1.r2] with hr
  generalize hG : ({p ∈ range P.ℓ | ∃ col, (if p ∈ G0 then some (f p) else none) = some col ∧
    P.FitG e1.1.α e1.2.g p col ∧ P.FitZ r e5.1.θ e5.1.ξ e5.2.z p col} : Finset ℕ) = G
  have mem : ∀ p, p ∈ G ↔ p ∈ G0 ∧ P.FitG e1.1.α e1.2.g p (f p) ∧ P.FitZ r e5.1.θ e5.1.ξ e5.2.z p (f p) := fun p => by
    rw [← hG, mem_filter]
    by_cases hp : p ∈ G0
    · simp [hp, mem_range.mp (hA hp)]
    · simp [hp]
  have sub : G ⊆ range P.ℓ := fun p hp => hA ((mem p).mp hp).1
  have big : P.A ≤ #G := by
    by_contra hs
    refine absurd ((Law.P_mono _ ?_).trans (((P_snd _).trans ((P_snd _).trans (P_snd _))).trans_le
      (P.cov_le (not_le.mp hs)))) (not_le.mpr h)
    exact fun ρ v q => have hp := mem_image_of_mem _ (mem_univ q); (mem _).mpr ⟨v.1 hp, v.2.2 _ hp⟩
  have ag : G ⊆ {p ∈ range P.ℓ | P.FitG e1.1.α e1.2.g p (f p)} := fun p hp => mem_filter.2 ⟨sub hp, ((mem p).mp hp).2.1⟩
  obtain ⟨on, eg⟩ := P.g_true half f (fun b => n1 (Or.inl b)) ck.dg (big.trans (card_le_card ag))
  refine ⟨congrArg P.wit (funext fun i => ?_), fun i => (on.2 i).1, eg⟩
  obtain ⟨k1, k2⟩ := P.keep_spec G
  refine (Lagrange.eq_interpolate_of_eval_eq _ (P.x_inj.mono (coe_subset.mpr (k1.trans sub)))
    (PolyMultLevels.deg_lt_mono (on.2 i).1 (k2 (P.kA.trans big))) fun p hp => ?_).symm
  simp [((mem p).mp (k1 hp)).1, (on.2 i).2 p (ag (k1 hp))]

/-- The word and the offset: functions of the oracle alone. -/
noncomputable def word (Y : F[X] →ₗ[F] F) (f : ℕ → P.Col) (i : Option P.I) : F := Y ((P.star f i).map (algebraMap B F))
noncomputable def offset (Y : F[X] →ₗ[F] F) (f : ℕ → P.Col) : F := Y (P.mask f)

theorem symbol_good (half : P.Half) (Y : F[X] →ₗ[F] F) {X f e5 e4 e3 e2 e1 ρ} (h : P.GoodPair X f [e5, e4, e3, e2, e1] ρ) :
    (P.Dec [e5, e4, e3, e2, e1] fun p => if p ∈ range P.ℓ then some (f p) else none) = P.wit (P.star f) ∧
    P.Rel X (P.wit (P.star f)) ∧ Y e1.2.g = ∑ i, e1.1.α i * P.word Y f i + P.offset Y f := by
  obtain ⟨a, b, -, d⟩ := P.symbol_CK half X f e5 e4 e3 e2 e1 h.1 _ Subset.rfl
    ((not_le.1 fun z => h.2.1 ⟨h.2.2, z⟩).trans_le (Law.P_mono _ fun ρ v => ⟨fun p hp => by
      obtain ⟨q, -, rfl⟩ := mem_image.1 hp; exact mem_range.2 (P.pt_lt _ _), v⟩))
  refine ⟨a, b, ?_⟩
  rw [d, map_add, map_sum, add_comm]
  simp [word, offset]

/-! The forms that read entries: L(f) = sum_u e_u (entry I of component (u, p) of f). -/
variable {U Ph : Type} [Fintype U] [Fintype Ph] (e : Module.Basis U k B) (q : U × Ph ≃ P.C) (b : Ph → B[X])
  (hel : ∀ u p, P.R.el (q (u, p)) = Polynomial.C (e u) * b p)
include hel in
theorem comp_smul (a : B) (f : B[X]) (u p) :
    P.R.comp (q (u, p)) (a • f) = ∑ u', e.repr (a * e u') u • P.R.comp (q (u', p)) f := by
  have := P.R.comp_el (q (u, p)) fun c => ∑ u', e.repr (a * e u') (q.symm c).1 • P.R.comp (q (u', (q.symm c).2)) f
  rw [q.symm_apply_apply] at this
  rw [← this]
  congr 1
  conv_lhs => rw [P.R.recon f]
  rw [← q.sum_comp, ← q.sum_comp, smul_sum, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun p _ => ?_
  simp only [q.symm_apply_apply, hel, map_sum, map_smul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u' _ => ?_
  have s : Polynomial.C (a * e u') = ∑ x, e.repr (a * e u') x • Polynomial.C (e x) := by
    conv_lhs => rw [← e.sum_repr (a * e u')]
    simp only [map_sum, smul_C]
  rw [smul_eq_C_mul, ← mul_assoc, ← mul_assoc, ← C_mul, s, sum_mul, sum_mul]
  simp only [smul_mul_assoc, mul_smul_comm]
/-- The coefficient of f on the basis element (phase p, entry I): B-linear. -/
noncomputable def entry (p : Ph) (I : Fin P.k0) : B[X] →ₗ[B] B where
  toFun f := ∑ u, P.co (P.R.comp (q (u, p)) f) I • e u
  map_add' f g := by simp [co, add_smul, sum_add_distrib]
  map_smul' a f := by
    simp only [P.comp_smul e q b hel, co, map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply,
      sum_smul, RingHom.id_apply, smul_eq_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_smul_comm, ← e.sum_repr (a * e u), smul_sum]
    simp [smul_smul, mul_comm]
variable {J : Type} [Fintype J] (κ : Module.Basis J B F) (pl : J → Option (Ph × Fin P.k0))
/-- Bits to an element of F: sum_j kappa_j sum_u bit(j, u) e_u. -/
noncomputable def bits (t : J → U → k) : F := ∑ j, κ j * algebraMap B F (∑ u, t j u • e u)
/-- Coordinate (j, u) of an element of F. -/
noncomputable def coord (y : F) (j : J) (u : U) : k := e.repr (κ.repr y j) u
theorem coord_bits (t) : coord e κ (bits e κ t) = t := by
  funext j u
  simp only [coord, bits, mul_comm (κ _), ← Algebra.smul_def, Module.Basis.repr_sum_self]
/-- The symbol map of at most s places (phase, entry); none leaves kappa_j out. -/
noncomputable def Ypl : F[X] →ₗ[F] F := symb κ fun j => (pl j).elim 0 fun z => P.entry e q b hel z.1 z.2
theorem Ypl_map (g : B[X]) : P.Ypl e q b hel κ pl (g.map (algebraMap B F)) =
    bits e κ fun j u => (pl j).elim 0 fun z => P.co (P.R.comp (q (u, z.1)) g) z.2 :=
  (symb_map _ _ _).trans (sum_congr rfl fun j _ => by
    beta_reduce; cases pl j; exacts [by simp, rfl])
/-- Where polynomial i holds cell a at component (u, phase of place j), coordinate (j, u) of Omega_i is a witness bit. -/
theorem word_cell (f) (i : P.I) (a : Pt K) (j u z) (hz : pl j = some z) (h : P.loc (.inl (.inl a)) = some (i, q (u, z.1))) :
    coord e κ (P.word (P.Ypl e q b hel κ pl) f (some i)) j u = P.wit (P.star f) a z.2 := by
  rw [word, Ypl_map, coord_bits]; simp [wit, tab, h, hz]
/-- If all components read are committed cells, Omega_i is a function of the rows. -/
theorem word_rows (i : P.I) (a : J → U → Pt K) (h : ∀ j u z, pl j = some z → P.loc (.inl (.inl (a j u))) = some (i, q (u, z.1)))
    (φ : P.Tup) : P.Ypl e q b hel κ pl ((φ (some i)).map (algebraMap B F)) =
      bits e κ fun j u => (pl j).elim 0 fun z => P.wit φ (a j u) z.2 := by
  rw [Ypl_map]
  congr; funext j u
  cases hz : pl j with
  | none => rfl
  | some z => simp [wit, tab, h j u z hz]
end Par

/-- At the proof's sizes, for any row system and at most seven places: up to 112 witness bits a polynomial. -/
theorem Rows.symbol {Inst : Type} (R : Rows Inst) (pl : Fin 7 → Option (Fin 8 × Fin 1664)) :
    ∃ (Y : GF[X] →ₗ[GF] GF) (rd : GF → Fin 7 → Fin 16 → F2),
      (∀ X f e5 e4 e3 e2 e1 ρ, R.par.GoodPair X f [e5, e4, e3, e2, e1] ρ → R.par.Rel X (R.par.wit (R.par.star f)) ∧
        Y e1.2.g = ∑ i, e1.1.α i * R.par.word Y f i + R.par.offset Y f) ∧
      ∀ f (i : R.Ic) a j u z, pl j = some z → R.lc a = some (i, u, z.1) →
        rd (R.par.word Y f (some (.inl i))) j u = R.par.wit (R.par.star f) a z.2 := by
  have hel : ∀ u p, R.par.R.el (Equiv.refl (Fin 16 × Fin 8) (u, p)) = C (R.e u) * (R.pb p).map (algebraMap F2 GB) :=
    fun u p => R.rd_ex.choose_spec.2.1 (u, p)
  let κ := Module.finBasisOfFinrankEq GB GF rkBF
  refine ⟨R.par.Ypl R.e (Equiv.refl _) _ hel κ pl, Par.coord R.e κ, fun X f e5 e4 e3 e2 e1 ρ h => ?_,
    fun f i a j u z hz h => ?_⟩
  · have := (R.par.symbol_good R.half (R.par.Ypl R.e (Equiv.refl _) _ hel κ pl) h).2
    exact ⟨this.1, this.2.trans (by congr)⟩
  · refine R.par.word_cell R.e (Equiv.refl _) _ hel κ pl f (.inl i) a j u z hz ?_
    exact congrArg (Option.map fun z : R.Ic × Fin 16 × Fin 8 => ((.inl z.1 : R.Ic ⊕ Option (Fin 20)), z.2)) h
end FlatLedger.PaymentProof

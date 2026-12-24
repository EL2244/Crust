import RerandomisableKeys.ClassBounds
import SigningProofs.LaneWidths
import SigningProofs.FieldInstances
/-! The class (with the image's L, R) as an instance of ManyMessageSet.Par over R/q, and the two lanes joined to it: the link lane's stages give the key link, the seal's R' gives the class's row relation. -/
namespace EitherOrderSigning.ManyMessageSet
open Classical Finset NegacyclicNorm Real RoundingExtraction RingIntegerLemmas
open OneMessageSigner (Fq nm)
abbrev I := OneMessageSigner.N
variable {K : Type} [CommRing K] [Algebra ℝ K] (N : NegacyclicNorm.Neg 256 K)
def xx : N.R := ⟨N.X, Algebra.self_mem_adjoin_singleton ℤ _⟩
noncomputable def el (a : I → ℤ) : N.R := ev (xx N) a
theorem el_mul (a b) : el N (nmul a b) = el N a * el N b := ev_nmul _ (Subtype.ext (by simpa [xx] using N.hX)) a b
theorem el_lin (a b : I → ℤ) (c : ℤ) : el N (fun i => a i + c * b i) = el N a + c * el N b := by
  simp only [el, ev, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by push_cast; ring
theorem el_sum {J} [Fintype J] (a : J → I → ℤ) : el N (fun i => ∑ j, a j i) = ∑ j, el N (a j) := by
  simp only [el, ev, Int.cast_sum, sum_mul]; exact sum_comm
theorem el_repr (a) (i : Fin 256) : N.b.repr (el N a) i = a i := by
  have : (el N a : K) = ∑ j : Fin 256, (a j : ℝ) • N.b j := by
    simp only [el, ev, xx, N.hb, Algebra.smul_def, map_intCast]; push_cast; rfl
  rw [this, N.b.repr_sum_self]
theorem el_onto (x : N.R) : ∃ a, el N a = x := by
  obtain ⟨x, h⟩ := x
  have s : ∀ (k : I) (c : ℤ), el N (Pi.single k c) = c * xx N ^ k.val := fun k c => by
    rw [el, ev, sum_eq_single k (fun j _ e => by simp [e]) (by simp), Pi.single_eq_same]
  induction h using Algebra.adjoin_induction with
  | mem x m => cases m; exact ⟨_, (s 1 1).trans (by rw [show (1 : I).val = 1 from rfl]; simp [xx])⟩
  | algebraMap r => exact ⟨_, (s 0 r).trans (by simp; rfl)⟩
  | add _ _ _ _ a b => obtain ⟨a, e⟩ := a; obtain ⟨b, f⟩ := b; exact ⟨_, (el_lin N a b 1).trans (by rw [e, f]; simp; rfl)⟩
  | mul _ _ _ _ a b => obtain ⟨a, e⟩ := a; obtain ⟨b, f⟩ := b; exact ⟨_, (el_mul N a b).trans (by rw [e, f]; rfl)⟩
abbrev Rq := N.R ⧸ Ideal.span {(8380417 : N.R)}
noncomputable def mk (a : I → ℤ) : Rq N := Ideal.Quotient.mk _ (el N a)
theorem mk_eq {a b : I → ℤ} (h : ∀ i, 8380417 ∣ a i - b i) : mk N a = mk N b := by
  choose k e using h
  rw [show a = fun i => b i + 8380417 * k i from funext fun i => by linarith [e i], mk, el_lin]
  exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton'.2 ⟨el N k, by push_cast; ring⟩)
theorem mk_onto (y : Rq N) : ∃ a : I → Fin 8380417, mk N (fun i => (a i).val) = y := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y; obtain ⟨a, rfl⟩ := el_onto N x
  exact ⟨fun i => ⟨(a i % 8380417).toNat, by omega⟩, mk_eq N fun i => by simp only; omega⟩
instance : Finite (Rq N) := .of_surjective _ (mk_onto N)
noncomputable def rep (y : Rq N) (i : I) : ℕ := (mk_onto N y).choose i
noncomputable def sc {n} (c : ℤ) (v : Fin 6 → I → Fin n) (k : Fin 6) : Rq N := mk N fun i => c * (v k i).val
variable (A : Fin 6 → Fin 10 → I → ℤ) (b0 : Fin 6 → I → ℤ)
@[reducible] noncomputable def fPar : Par N (Fin 10) (Fin 6) where
  Y := Fin 6 → Rq N; VK := Fin 6 → I → Fin (2 ^ 14); Hh := Fin 6 → I → Fin (2 ^ 17); W1 := Fin 6 → I → Fin (2 ^ 8)
  f := .pi fun k => Submodule.mkQ _ ∘ₗ (∑ j, el N (A k j) • .proj (.inl j) + .proj (.inr k))
  b0 k := mk N (b0 k); del := sc N 512; dh := sc N 64; gam := sc N 32736
  top t k i := ⟨(rep N (t k) i + 32) / 64, by have : rep N (t k) i < _ := Fin.isLt _; omega⟩
  tlo t k := el N fun i => rep N (t k) i - 64 * ((rep N (t k) i + 32) / 64 : ℕ)
  split t := funext fun k => by
    simp only [Pi.add_apply, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, smul_zero, sum_const_zero, zero_add]
    refine (mk_onto N (t k)).choose_spec.symm.trans ((mk_eq N fun i => ?_).trans ((congrArg _ (el_lin N _ _ 1)).trans (by rw [Int.cast_one, one_mul]; rfl)))
    simp only [rep]; omega
  B := √793865263698; T0 := 67800 / (1024 * cos (π / 8) - 8); Rt := 872; S := 128
  Rx := √77356995 + √((2 * √(10 * 256)) ^ 2 + (872 + 2 * √(6 * 256)) ^ 2)
  T00 := div_nonneg (by norm_num) (by
    have := one_sub_sq_div_two_le_cos (x := π / 8); nlinarith [pi_le_four, pi_pos])
  PL x := (∀ j i, |N.b.repr (x j) i| ≤ 288) ∧ nv N x ≤ √77356995
  PS s := nv N (fun j => s (.inl j)) ≤ 2 * √(10 * 256) ∧ nv N (fun k => s (.inr k)) ≤ 2 * √(6 * 256)
  hS s h := (abs_le_of_sq_le_sq' (by
    have a := pow_le_pow_left₀ (nv_nonneg N _) h.1 2; have b := pow_le_pow_left₀ (nv_nonneg N _) h.2 2
    rw [mul_pow, sq_sqrt (by norm_num), nv_sq] at a b
    rw [nv_sq, Fintype.sum_sum_type]; linarith) (by norm_num)).2
  hP x t s h k e := rx_cap N x s t h.2 k e.1 e.2
/-- secrets with coefficients in [-2, 2] are secrets of the class -/
theorem ps_box (s : Fin 10 ⊕ Fin 6 → N.R) (h : ∀ j i, |N.b.repr (s j) i| ≤ 2) : (fPar N A b0).PS s :=
  ⟨by simpa using box_nv N (fun j => s (.inl j)) (by norm_num) fun _ _ => h .., by simpa using box_nv N (fun j => s (.inr j)) (by norm_num) fun _ _ => h ..⟩
theorem f_el (r : Fin 10 → I → ℤ) (e : Fin 6 → I → ℤ) (k) : (fPar N A b0).f (Sum.elim (fun j => el N (r j)) fun k => el N (e k)) k =
    mk N fun i => ∑ j, nmul (A k j) (r j) i + 1 * e k i := by
  rw [mk, el_lin, el_sum]; simp [el_mul]
def fn (n : ℕ) (v : Fin 6 → I → ℤ) (h : ∀ k i, 0 ≤ v k i ∧ v k i < 2 ^ n) (k : Fin 6) (i : I) : Fin (2 ^ n) := ⟨(v k i).toNat, by have := h k i; zify; omega⟩
theorem sc_fn (c n v h k) : sc N c (fn n v h) k = mk N fun i => c * v k i := congrArg _ (funext fun i => by rw [fn, Int.toNat_of_nonneg (h k i).1])
theorem mk_add (a b) : mk N a + mk N b = mk N fun i => a i + 1 * b i := by rw [mk, mk, mk, el_lin]; simp
theorem binr (n) (b : Fin 6 → I → ℕ → Bool) (k i) : 0 ≤ wsum (bin n) (b k i) ∧ wsum (bin n) (b k i) < 2 ^ n := by
  have := (bin_reach n _).1 ⟨b k i, rfl⟩; omega
/-- the link lane's stage equations and cap rows, on ANY bits, give the key link of the class -/
theorem linkKey {w B grp P} (hw : w ^ 128 = -1) (h : StagesCap (fun k j i => A k j i) w B 77356995 grp P) : let S := lin (fPar N A b0)
    let x : S.X := Sum.elim (fun j => el N fun i => wsum (wrCap j) (B.r j i)) fun k => el N fun i => -wsum weWide (B.e k i)
    S.lift (fn 14 _ (binr 14 B.t1)) = S.up (fn 17 _ (binr 17 B.h)) + S.f x ∧ S.P x = true := by
  obtain ⟨e, r, s, c⟩ := stages_linkCap hw (by norm_num) h
  refine ⟨funext fun k => ?_, @decide_eq_true ((fPar N A b0).PL _) (propDecidable _) ⟨Sum.forall.2 ⟨fun j i => ?_, fun k i => ?_⟩, sqrt_le_sqrt ?_⟩⟩
  · show sc N 512 _ k - _ = sc N 64 _ k - _ + (fPar N A b0).f _ k
    rw [f_el, sc_fn, sc_fn, sub_add_eq_add_sub, mk_add]
    refine congrArg (· - _) (mk_eq N fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8380417).1 ?_)
    push_cast; simp only [OneMessageSigner.nm_cast]; linear_combination e k i
  · rw [Sum.elim_inl, el_repr]; exact_mod_cast (r j i).trans (by split <;> norm_num)
  · rw [Sum.elim_inr, el_repr]; exact_mod_cast (abs_neg _).trans_le ((s k i).trans (by norm_num))
  · simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, el_repr, Int.cast_neg, neg_sq]; exact_mod_cast c
theorem re_root {ζ : ℂ} (h : ζ ^ 256 = -1) : ∃ a < 128, ∀ n : ℕ, (ζ ^ n).re = cos (π * (n * (2 * a + 1) % 512 : ℕ) / 256) := by
  have p := Complex.isPrimitiveRoot_exp 512 (by norm_num)
  have c : ∀ m : ℕ, (Complex.exp (2 * π * .I / (512 : ℕ)) ^ m).re = cos (π * m / 256) := fun m => by
    rw [← Complex.exp_nat_mul, ← Complex.exp_ofReal_mul_I_re]; congr 2; push_cast; ring
  have md : ∀ m : ℕ, cos (π * (m % 512 : ℕ) / 256) = cos (π * m / 256) := fun m => by rw [← c, ← c, ← pow_eq_pow_mod _ p.pow_eq_one]
  obtain ⟨k, l, rfl⟩ := p.eq_pow_of_pow_eq_one (show ζ ^ 512 = 1 by rw [show 512 = 256 * 2 from rfl, pow_mul, h]; simp)
  obtain ⟨a, rfl | rfl⟩ := k.even_or_odd'
  · rw [← pow_mul, show 2 * a * 256 = 512 * a by ring, pow_mul, p.pow_eq_one, one_pow] at h; norm_num at h
  by_cases q : a < 128
  · exact ⟨a, q, fun n => by rw [md, ← pow_mul, c, mul_comm n]⟩
  · refine ⟨255 - a, by omega, fun n => ?_⟩
    rw [md, ← pow_mul, c, ← cos_nat_mul_two_pi_sub _ n]; congr 1; push_cast [show a ≤ 255 by omega]; ring
open SignatureRows.ManyImage in
/-- the seal's R' gives the class's row relation: ring equation, norm, spec(z0) <= T0 (parity: bit0) -/
theorem rowSeal (p : SignatureRows.ManyImage.Par) (C : ℕ → ℤ) (hC : ∀ k < 512, |C k - 1024 * cos (π * k / 256)| ≤ 1 / 2)
    (c : p.Del = 512 ∧ p.gam = 32736 ∧ p.T1 = 67800 ∧ p.B2 = 793865263698)
    (hS : ∀ a m u, p.S a m u = C ((u.val + 64 * ((256 * a + m.val) / 128)) * (2 * (m.val % 128) + 1) % 512)) {v : Ce → ℤ} (h : R' p v) (ht hw) :
    let S := lin (fPar N p.A p.b0); let z0 := el N fun u => v (.z u)
    let x : S.X := Sum.elim (fun j => el N fun i => v (.x (j.castAdd 6) i)) fun k => el N fun i => v (.x (k.natAdd 10) i)
    ∃ s, S.f x - S.cY ⟨z0, s⟩ (S.lift (fn 14 (fun k i => v (.t k i)) ht)) = S.rep (fn 8 (fun k i => v (.w k i)) hw, z0) ∧ S.V x = true := by
  refine ⟨sp_spec N _ fun φ t l => ?_, funext fun k => ?_, decide_eq_true (sqrt_le_sqrt ?_)⟩
  · obtain ⟨a, q, e⟩ := re_root (ζ := φ N.X) (by rw [← map_pow, N.hX]; simp)
    refine ⟨_, fun u => e _ ▸ hC _ (Nat.mod_lt _ (by norm_num)), ?_⟩
    have := h.sp ⟨t / 2, by omega⟩ (128 * (t % 2) + a : ℕ)
    simp only [form, hS, c.2.2.1, ZMod.val_cast_of_lt (show 128 * (t % 2) + a < 256 by omega), show (128 * (t % 2) + a) % 128 = a by omega,
      show (256 * (t / 2) + (128 * (t % 2) + a)) / 128 = t by omega, mul_comm (C _)] at this
    simp only [el_repr]; exact_mod_cast this
  · show (fPar N p.A p.b0).f _ k - mk N _ * (sc N 512 _ k - mk N _) = sc N 32736 _ k
    have m : ∀ a b, mk N a * mk N b = mk N (nmul a b) ∧ mk N a * mk N b = mk N (nmul b a) := fun a b =>
      ⟨by rw [mk, mk, mk, el_mul, map_mul], by rw [mk, mk, mk, el_mul, map_mul, mul_comm]⟩
    rw [f_el, sc_fn, sc_fn, mul_sub, (m _ _).1, (m _ _).2, sub_sub_eq_add_sub, sub_eq_iff_eq_add, mk_add, mk_add]
    refine mk_eq N fun i => ?_
    have s : nmul (fun u => v (.z u)) (fun i => 512 * v (.t k i)) i = 512 * nmul (fun u => v (.z u)) (fun i => v (.t k i)) i := by
      simp only [nmul, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    convert h.eq k i using 1; rw [s, ring, c.1, c.2.1]; ring
  · have := h.norm
    rw [c.2.2.2, Fin.sum_univ_add (a := 10) (b := 6)] at this
    simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, el_repr]; exact_mod_cast this
end EitherOrderSigning.ManyMessageSet
#print axioms EitherOrderSigning.ManyMessageSet.fPar
#print axioms EitherOrderSigning.ManyMessageSet.ps_box
#print axioms EitherOrderSigning.ManyMessageSet.linkKey
#print axioms EitherOrderSigning.ManyMessageSet.rowSeal

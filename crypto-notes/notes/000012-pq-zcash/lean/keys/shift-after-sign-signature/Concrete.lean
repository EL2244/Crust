import Roots
import ShiftAfterSign
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic

/-! Lemma 1 for the scheme's own rings, rounding, norm and randomizer test. -/
open Polynomial Finset
namespace ListRejectionSig.Shift.Concrete

variable {d : ℕ} [NeZero d]

abbrev Rq (d q : ℕ) [NeZero d] : Type := R d ⧸ Ideal.span {(q : R d)}

variable {q : ℕ}

/-- the coefficient of x^u, in [0, q) -/
noncomputable def cq (y : Rq d q) (u : ℕ) : ℤ := co (Quotient.out y : R d) u % q

theorem co_congr {a b : R d} (h : Ideal.Quotient.mk (Ideal.span {(q : R d)}) a = Ideal.Quotient.mk _ b) (u : ℕ) :
    co a u ≡ co b u [ZMOD q] := by
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp h)
  have : co a u - co b u = q * co e u := by
    rw [← co_sub, ← he, ← co_zsmul]; congr 1; simp [mul_comm]
  exact (Int.modEq_iff_dvd.mpr ⟨_, this⟩).symm

theorem mk_congr {a b : R d} (h : ∀ u < d, co a u ≡ co b u [ZMOD q]) :
    Ideal.Quotient.mk (Ideal.span {(q : R d)}) a = Ideal.Quotient.mk _ b := by
  refine Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton'.mpr ⟨ofCo fun u => (co a u - co b u) / q, ext_co fun u hu => ?_⟩)
  have : ofCo (fun u => (co a u - co b u) / q) * (q : R d) = (q : ℤ) • ofCo fun u => (co a u - co b u) / q := by
    simp [mul_comm]
  rw [this, co_zsmul, co_ofCo _ hu, co_sub]
  exact Int.mul_ediv_cancel' (h u hu).symm.dvd

theorem cq_mk (a : R d) (u : ℕ) : cq (Ideal.Quotient.mk (Ideal.span {(q : R d)}) a) u = co a u % q :=
  co_congr (Ideal.Quotient.mk_out _) u

/-- the centered lift -/
noncomputable def ctr (y : Rq d q) : R d := ofCo fun u => Int.bmod (cq y u) q

theorem mk_ctr (y : Rq d q) : Ideal.Quotient.mk _ (ctr y) = y := by
  refine (mk_congr fun u hu => ?_).trans (Ideal.Quotient.mk_out y)
  rw [ctr, co_ofCo _ hu]
  exact (Int.bmod_emod).trans (Int.emod_emod_of_dvd _ dvd_rfl)

theorem bmod_sq_le (hq : 0 < q) (x : ℤ) : Int.bmod (x % q) q ^ 2 ≤ x ^ 2 := by
  have l := Int.le_bmod (x := x % q) hq
  have r := Int.bmod_lt (x := x % q) hq
  have e : Int.bmod (x % q) q ≡ x [ZMOD q] := (Int.bmod_emod).trans (Int.emod_emod_of_dvd _ dvd_rfl)
  obtain ⟨k, hk⟩ := e.dvd
  generalize Int.bmod (x % q) q = b at *
  have hx : x = b + q * k := by linarith
  have l' : -(q : ℤ) ≤ 2 * b := by omega
  have r' : 2 * b ≤ q := by omega
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have : 0 ≤ k * (2 * b + q * k) := by
    rcases lt_trichotomy k 0 with h | h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (by nlinarith)
    · simp [h]
    · exact mul_nonneg h.le (by nlinarith)
  rw [hx]; nlinarith [mul_nonneg hq'.le this]

/-- hi(w) = round(w J / q) mod J and rep(j) = round(j q / J), coordinate by coordinate -/
noncomputable def hi (J : ℕ) (y : Rq d q) : Fin d → ZMod J := fun u => ((2 * cq y u * J + q) / (2 * q) : ℤ)
def nearest (q J : ℕ) (j : ℕ) : ℤ := (2 * j * q + J) / (2 * J)
noncomputable def rep {J : ℕ} (w : Fin d → ZMod J) : Rq d q :=
  Ideal.Quotient.mk _ (ofCo fun u => if h : u < d then nearest q J (w ⟨u, h⟩).val else 0)

theorem nearest_lt {J : ℕ} (h0 : 0 < J) (hJ : J ≤ q) {j j' : ℕ} (h : j < j') : nearest q J j < nearest q J j' := by
  have a : (0 : ℤ) < 2 * J := by positivity
  have : (2 * j * q + J : ℤ) + 1 * (2 * J) ≤ 2 * j' * q + J := by
    have : (j : ℤ) + 1 ≤ j' := by exact_mod_cast h
    have : (J : ℤ) ≤ q := by exact_mod_cast hJ
    nlinarith
  have := Int.ediv_le_ediv a this
  rw [Int.add_mul_ediv_right _ _ a.ne'] at this
  exact this

theorem nearest_top {J : ℕ} (h0 : 0 < J) : nearest q J J = q := by
  have a : (0 : ℤ) < 2 * J := by positivity
  rw [nearest, show (2 * J * q + J : ℤ) = J + q * (2 * J) by ring, Int.add_mul_ediv_right _ _ a.ne',
    Int.ediv_eq_zero_of_lt (by positivity) (by omega), zero_add]

theorem rep_injective {J : ℕ} [NeZero J] (hJ : J ≤ q) :
    Function.Injective (rep : (Fin d → ZMod J) → Rq d q) := fun w w' h => by
  have h0 := NeZero.pos J
  funext u
  have e := co_congr h u
  simp only [co_ofCo _ u.2, u.2, dite_true] at e
  have b : ∀ j : ZMod J, nearest q J j.val % q = nearest q J j.val := fun j =>
    Int.emod_eq_of_lt (by unfold nearest; positivity)
      ((nearest_lt h0 hJ (ZMod.val_lt j)).trans_eq (nearest_top h0))
  rw [Int.ModEq, b, b] at e
  apply ZMod.val_injective
  rcases lt_trichotomy (w u).val (w' u).val with l | l | l
  · exact absurd e (nearest_lt h0 hJ l).ne
  · exact l
  · exact absurd e (nearest_lt h0 hJ l).ne'

variable {l1 l2 : ℕ}

noncomputable def coords : (Fin l1 → R d) × (Fin l2 → R d) →+ EuclideanSpace ℝ ((Fin l1 ⊕ Fin l2) × Fin d) :=
  AddMonoidHom.mk' (fun x => WithLp.toLp 2 fun p => (co (Sum.elim x.1 x.2 p.1) p.2 : ℝ)) fun x y => by
    ext ⟨i | i, u⟩ <;> simp [co_add]

/-- the Euclidean norm of the coefficient vector -/
noncomputable def N : AddGroupSeminorm ((Fin l1 → R d) × (Fin l2 → R d)) :=
  (normAddGroupSeminorm _).comp coords

theorem N_eq (x : (Fin l1 → R d) × (Fin l2 → R d)) : N x = Real.sqrt (nsq (Sum.elim x.1 x.2)) := by
  show ‖coords x‖ = _
  rw [EuclideanSpace.norm_eq, nsq, Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun u => (co (Sum.elim x.1 x.2 i) u : ℝ) ^ 2)]
  exact sum_congr rfl fun u _ => by simp [coords]

variable {Rho Msg : Type*}

/-- The scheme at degree d, modulus q, ranks l1 and l2, J high parts and a grid of JT points. -/
noncomputable def scheme (J JT : ℕ) (A : Fin l2 → Fin l1 → Rq d q) (b : Fin l2 → Rq d q)
    (H : (Fin l2 → Fin d → ZMod J) → Rho → Msg → R d) (Hrk : (Fin l2 → Rq d q) → Rho) (B : ℝ) :
    Params (R d) (Fin l1 → R d) (Fin l2 → R d) (Fin l2 → Rq d q) (Fin l2 → Fin d → ZMod J) Rho Msg where
  A := { toFun := fun x i => ∑ j, x j • A i j
         map_add' := fun x y => by funext i; simp [add_smul, sum_add_distrib]
         map_smul' := fun c x => by funext i; simp [smul_sum, mul_smul] }
  pi := (Ideal.Quotient.mkₐ (R d) _).toLinearMap.compLeft (Fin l2)
  ctr y i := ctr (y i)
  pi_ctr y := funext fun i => mk_ctr (y i)
  hi y i := hi J (y i)
  rep w i := rep (w i)
  H := H
  Hrk := Hrk
  N := N
  B := B
  T := {y | ∀ i, ∀ u < d, ∃ j < JT, cq (y i - b i) u = nearest q JT j}

variable {J JT : ℕ} {A : Fin l2 → Fin l1 → Rq d q} {b : Fin l2 → Rq d q}
  {H : (Fin l2 → Fin d → ZMod J) → Rho → Msg → R d} {Hrk : (Fin l2 → Rq d q) → Rho} {B : ℝ}

local notation "P" => scheme J JT A b H Hrk B

/-- the centered lift is the shortest lift -/
theorem ctr_short (hq : 0 < q) (x1 : Fin l1 → R d) (x2 : Fin l2 → R d) :
    N (x1, (P).ctr ((P).pi x2)) ≤ N (x1, x2) := by
  rw [N_eq, N_eq]
  refine Real.sqrt_le_sqrt (sum_le_sum fun i _ => sum_le_sum fun u hu => ?_)
  rcases i with i | i
  · exact le_rfl
  · show (co (ctr (Ideal.Quotient.mk _ (x2 i))) u : ℝ) ^ 2 ≤ (co (x2 i) u : ℝ) ^ 2
    rw [ctr, co_ofCo _ (mem_range.mp hu), cq_mk]
    exact_mod_cast bmod_sq_le hq _

/-- Lemma 1(c): the shifted reply verifies when rk is on the grid and (Z1, Z2 + e) is within B. -/
theorem shifted_verifies (hq : 0 < q) (s y r : (Fin l1 → R d) × (Fin l2 → R d)) (m : Msg) :
    let rk := (P).f s + (P).f r
    let w := (P).hi ((P).f y)
    let c := H w (Hrk rk) m
    let Z := y + c • s + c • r
    N (Z.1, Z.2 + (P).ctr ((P).rep w - (P).f y)) ≤ B → rk ∈ (P).T →
      (P).Verify rk m ((P).shift ((P).f s) r ((P).devReply s y (Hrk rk) m)) := by
  intro rk w c Z hn hT
  have hw : (P).f Z - c • rk = (P).f y := (P).commit_eq s y r c
  have h1 : (P).vW rk c ((P).view rk c Z).2.1 ((P).view rk c Z).2.2 = w := by rw [Params.vW_view, hw]
  have h2 : (P).vV rk c ((P).view rk c Z).2.1 ((P).view rk c Z).2.2
      = (P).ctr ((P).pi (Z.2 + (P).ctr ((P).rep w - (P).f y))) := by
    rw [Params.vV, h1, map_add, (P).pi_ctr, ← hw]; congr 1
    simp only [Params.vU, Params.view, Params.f]; abel
  rw [Params.shift_eq_view]
  refine ⟨?_, ?_, hT⟩
  · show c = H ((P).vW rk c ((P).view rk c Z).2.1 ((P).view rk c Z).2.2) _ _
    rw [h1]; rfl
  · show N (Z.1, (P).vV rk c ((P).view rk c Z).2.1 ((P).view rk c Z).2.2) ≤ B
    rw [h2]; exact (ctr_short hq _ _).trans hn

theorem N_smul_le {h k : ℕ} (hd : d = 2 * h) {Bs : ℕ} {c : R d} (hc : ∑ u ∈ range d, (co c u : ℝ) ^ 2 = k)
    {r : (Fin l1 → R d) × (Fin l2 → R d)} (hr : ok h Bs (Sum.elim r.1 r.2)) : N (c • r) ≤ Real.sqrt k * Bs := by
  have e : Sum.elim (c • r).1 (c • r).2 = c • Sum.elim r.1 r.2 := by
    funext i; rcases i with i | i <;> rfl
  have := nsq_smul_le c _ _ (spec_le hd hr)
  rw [hc] at this
  rw [N_eq, e]
  refine (Real.sqrt_le_sqrt this).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq (by positivity)]; simp

/-- Lemma 1(d): a signature accepted under t + f(r), for any r that passes the test, gives the short
solution x = (z', e') - c r under t. Challenges have squared length k. -/
theorem shift_back {h k : ℕ} (hd : d = 2 * h) {Bs : ℕ}
    (hH : ∀ w ρ m, ∑ u ∈ range d, (co (H w ρ m) u : ℝ) ^ 2 = k)
    (t : Fin l2 → Rq d q) (r : (Fin l1 → R d) × (Fin l2 → R d)) (hr : ok h Bs (Sum.elim r.1 r.2))
    (m : Msg) (sig : R d × (Fin l1 → R d) × (Fin l2 → Fin d → ZMod J))
    (hv : (P).Verify (t + (P).f r) m sig) :
    let w := (P).vW (t + (P).f r) sig.1 sig.2.1 sig.2.2
    let x := (P).sol (t + (P).f r) r sig
    (P).rep w = (P).f x - sig.1 • t ∧ sig.1 = H w (Hrk (t + (P).f r)) m ∧ N x ≤ B + Real.sqrt k * Bs := by
  have hn : N (sig.1 • r) ≤ Real.sqrt k * Bs := N_smul_le hd (hv.1 ▸ hH _ _ _) hr
  have := (P).forgery t r m sig (Real.sqrt k) Bs (Real.sqrt_nonneg _) hn hv
  exact ⟨this.1, this.2.1, this.2.2.1⟩

/-- Without the test, a randomizer moves any key onto any other. -/
theorem any_key_without_test (t t' : Fin l2 → Rq d q) : t + (P).f (0, (P).ctr (t' - t)) = t' := by
  simp [Params.f, (P).pi_ctr]

/-- The test passes nonzero randomizers: integer constants whose squared length is a little below B_s^2. -/
theorem ok_const {I : Type*} [Fintype I] (h : ℕ) (hh : h ≤ d) (Bs : ℤ) (a : I → ℤ)
    (ha : (2 ^ 16 + h) * ∑ i, a i ^ 2 ≤ 2 ^ 16 * Bs ^ 2) : ok h Bs (fun i => (a i : R d)) := by
  have e : auto (fun i => (a i : R d)) = ofCo fun u => if u = 0 then ∑ i, a i ^ 2 else 0 := by
    simp only [auto, map_intCast, ofCo]
    rw [sum_eq_single 0 (fun u _ hu => by simp [hu]) (fun h => absurd (mem_range.mpr (NeZero.pos d)) h)]
    simp [sq]
  intro _ _
  rw [e, co_ofCo _ (NeZero.pos d), sum_eq_zero (s := Ico 1 h) fun u hu => by
    rw [mem_Ico] at hu; rw [co_ofCo _ (by omega), if_neg (by omega), zero_mul]]
  simpa using ha

/-- Lemma 1(d) at set II: the solution has norm at most 144305, below q/2. -/
theorem shift_back_setII {A : Fin 8 → Fin 9 → Rq 128 288733} {b : Fin 8 → Rq 128 288733}
    {H : (Fin 8 → Fin 128 → ZMod 70) → Rho → Msg → R 128} {Hrk : (Fin 8 → Rq 128 288733) → Rho}
    (hH : ∀ w ρ m, ∑ u ∈ range 128, (co (H w ρ m) u : ℝ) ^ 2 = (31 : ℕ))
    (t : Fin 8 → Rq 128 288733) (r : (Fin 9 → R 128) × (Fin 8 → R 128))
    (hr : ok 64 (9475 : ℕ) (Sum.elim r.1 r.2)) (m : Msg) (sig : R 128 × (Fin 9 → R 128) × (Fin 8 → Fin 128 → ZMod 70)) :
    let S := scheme 70 891 A b H Hrk 91550
    let w := S.vW (t + S.f r) sig.1 sig.2.1 sig.2.2
    let x := S.sol (t + S.f r) r sig
    S.Verify (t + S.f r) m sig →
      S.rep w = S.f x - sig.1 • t ∧ sig.1 = H w (Hrk (t + S.f r)) m ∧ N x ≤ 144305 := by
  intro S w x hv
  obtain ⟨h1, h2, h3⟩ := shift_back (d := 128) (h := 64) (by norm_num) hH t r hr m sig hv
  refine ⟨h1, h2, h3.trans ?_⟩
  have : Real.sqrt (31 : ℕ) ≤ 5.56777 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  push_cast at this ⊢
  linarith

theorem ofCo_zero : (ofCo fun _ => 0 : R d) = 0 := by simp [ofCo]

theorem cq_zero (u : ℕ) : cq (0 : Rq d q) u = 0 := by
  have := cq_mk (q := q) (0 : R d) u
  simpa [co] using this

theorem intCast_ne_zero {a : ℤ} (ha : a ≠ 0) : (a : R d) ≠ 0 := fun h => by
  have := congrArg (ev 0) h
  simp [ha] at this

theorem round_zero (hq : 0 < q) [NeZero J] : ctr (rep (hi J (0 : Rq d q)) - (0 : Rq d q)) = 0 := by
  have h1 : hi J (0 : Rq d q) = 0 := by
    funext u
    rw [hi, cq_zero, mul_zero, zero_mul, zero_add, Int.ediv_eq_zero_of_lt (by positivity) (by omega)]; simp
  have h3 : nearest q J 0 = 0 := by
    have := NeZero.pos J
    rw [nearest, Nat.cast_zero, mul_zero, zero_mul, zero_add, Int.ediv_eq_zero_of_lt (by positivity) (by omega)]
  have h2 : rep (0 : Fin d → ZMod J) = (0 : Rq d q) := by simp [rep, h3, ofCo_zero]
  rw [h1, h2]; simp [ctr, cq_zero, ofCo_zero]

theorem accepts {h k : ℕ} (hd : d = 2 * h) (hq : 0 < q) [NeZero J] (hT : 0 < JT) {Bs : ℕ} {c : R d}
    (hc : ∑ u ∈ range d, (co c u : ℝ) ^ 2 = k) (hH : H = fun _ _ _ => c)
    {r : (Fin l1 → R d) × (Fin l2 → R d)} (hr : ok h Bs (Sum.elim r.1 r.2)) (hB : Real.sqrt k * Bs ≤ B)
    (hb : b = (P).f r) (m : Msg) : ∃ sig, (P).Verify (0 + (P).f r) m sig := by
  have f0 : (P).f 0 = 0 := by simp [Params.f]
  have v := shifted_verifies (JT := JT) (A := A) (b := b) (H := H) (Hrk := Hrk) (B := B) hq 0 0 r m
  simp only [f0] at v
  refine ⟨_, v ?_ fun i u _ => ⟨0, hT, ?_⟩⟩
  · have e : (P).ctr ((P).rep ((P).hi 0) - 0) = 0 := funext fun _ => round_zero hq
    rw [e]
    simp only [smul_zero, add_zero, zero_add, hH]
    exact (N_smul_le hd hc hr).trans hB
  · rw [zero_add, ← hb, sub_self, cq_zero, nearest, Nat.cast_zero, mul_zero, zero_mul, zero_add,
      Int.ediv_eq_zero_of_lt (by positivity) (by omega)]

/-- The hypotheses of shift_back_setII hold together: with any matrix there are a hash, an offset, a nonzero
randomizer that passes the test, and a signature that Verify accepts. -/
theorem setII_witness (A : Fin 8 → Fin 9 → Rq 128 288733) (Hrk : (Fin 8 → Rq 128 288733) → Rho) (m : Msg) :
    ∃ (H : (Fin 8 → Fin 128 → ZMod 70) → Rho → Msg → R 128) (b : Fin 8 → Rq 128 288733)
      (r : (Fin 9 → R 128) × (Fin 8 → R 128)) (sig : R 128 × (Fin 9 → R 128) × (Fin 8 → Fin 128 → ZMod 70)),
      (∀ w ρ m, ∑ u ∈ range 128, (co (H w ρ m) u : ℝ) ^ 2 = (31 : ℕ)) ∧ r ≠ 0 ∧ ok 64 (9475 : ℕ) (Sum.elim r.1 r.2) ∧
      (scheme 70 891 A b H Hrk 91550).Verify (0 + (scheme 70 891 A b H Hrk 91550).f r) m sig := by
  obtain ⟨c, hc⟩ : ∃ c : R 128, ∑ u ∈ range 128, (co c u : ℝ) ^ 2 = (31 : ℕ) := by
    refine ⟨ofCo fun u => if u < 31 then 1 else 0, ?_⟩
    rw [sum_congr rfl fun u hu => by rw [co_ofCo _ (mem_range.mp hu)]]
    exact_mod_cast (by decide +kernel : ∑ u ∈ range 128, (if u < 31 then 1 else 0 : ℤ) ^ 2 = 31)
  obtain ⟨r, r0, hr⟩ : ∃ r : (Fin 9 → R 128) × (Fin 8 → R 128), r ≠ 0 ∧ ok 64 (9475 : ℕ) (Sum.elim r.1 r.2) := by
    refine ⟨(fun _ => ((2000 : ℤ) : R 128), fun _ => ((2000 : ℤ) : R 128)),
      fun h => intCast_ne_zero (by norm_num) (congrFun (congrArg Prod.fst h) 0), ?_⟩
    rw [Sum.elim_lam_const_lam_const]
    exact ok_const 64 (by norm_num) _ (fun _ => 2000) (by simp)
  have s : Real.sqrt (31 : ℕ) ≤ 6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  obtain ⟨sig, hs⟩ := accepts (d := 128) (h := 64) (J := 70) (JT := 891) (A := A) (Hrk := Hrk) (B := 91550)
    (b := (scheme 70 891 A 0 (fun _ _ (_ : Msg) => c) Hrk 91550).f r)
    (by norm_num) (by norm_num) (by norm_num) hc rfl hr (by push_cast at s ⊢; linarith) rfl m
  exact ⟨_, _, r, sig, fun _ _ _ => hc, r0, hr, hs⟩

end ListRejectionSig.Shift.Concrete

#print axioms ListRejectionSig.Shift.Concrete.spec_le
#print axioms ListRejectionSig.Shift.Concrete.ok_short
#print axioms ListRejectionSig.Shift.Concrete.rep_injective
#print axioms ListRejectionSig.Shift.Concrete.shifted_verifies
#print axioms ListRejectionSig.Shift.Concrete.shift_back
#print axioms ListRejectionSig.Shift.Concrete.shift_back_setII
#print axioms ListRejectionSig.Shift.Concrete.any_key_without_test
#print axioms ListRejectionSig.Shift.Concrete.setII_witness

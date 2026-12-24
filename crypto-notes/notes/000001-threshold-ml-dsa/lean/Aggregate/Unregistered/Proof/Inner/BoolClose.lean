import Aggregate.Inner.Proof.BoolHalf.Close
import Aggregate.Unregistered.Proof.Inner.BoolRounds

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ
open Aggregate.Circuit.Unregistered (blockCirc sigCirc)
open Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner.Sum
open Aggregate.Iop.Inner.BoolProof (swap3 h2 all_bind all_draw nd_all plain_doomed plain_passes)
open scoped Classical

namespace Aggregate.Iop.Inner.Any.BoolK

variable {K E : Type} [Field K] [Field E] [Algebra K E] (B : Bool8 K E) (n : ℕ) (Z : ℕ → ℕ → W)

noncomputable def xt (lag : ℕ → E) (k : Fin 5) (t y : ℕ) (p : ℕ → E) : E :=
  ∑ i ∈ range (2 ^ n), eqv n p i * ∑ s ∈ range 64, lag s * facAt B i (Z i) k t y s

noncomputable def fT (lag zo zt zy : ℕ → E) (k : Fin 5) : E :=
  ∑ t ∈ range (2 ^ 12), eqv 12 zt t * ∑ y ∈ range (2 ^ 5), eqv 5 zy y * xt B n Z lag k t y zo
noncomputable def cbT (lag rt zo : ℕ → E) : E :=
  ∑ t ∈ range (2 ^ 12), eqv 12 rt t * ∑ y ∈ range (2 ^ 5), B.zk y * xt B n Z lag 4 t y zo
def carried (w : (ℕ → E) → E) (i : ℕ) : E :=
  ∑ b ∈ range (2 ^ 6), ∑ j ∈ range (2 ^ 17), w (bitsOf (2 ^ 17 * b + j)) * zb (Z i) j b
def mT (w : (ℕ → E) → E) (zo : ℕ → E) : E := ∑ i ∈ range (2 ^ n), eqv n zo i * carried Z w i

def InTrue (l : Fin 4 → Link E) (p1w : ℕ → E) (z : E) (rt zo zt zy : ℕ → E) (f : Fin 4 → E) (cb : E)
    (moved : Fin 5 → E) : Prop :=
  (∀ k : Fin 4, f k = fT B n Z (B.lag z) zo zt zy k.castSucc) ∧ cb = cbT B n Z (B.lag z) rt zo ∧
    (∀ q : Fin 4, moved q.castSucc = mT n Z (linkWeight q (l q)) zo) ∧ moved 4 = mT n Z (sampleWeight B p1w) zo

def zh (zo : ℕ → E) : (ℕ → E) → E := colExt fun j b => ∑ i ∈ range (2 ^ n), eqv n zo i * zb (Z i) j b

noncomputable def q4 (D : Drawn E) (kn : (ℕ → E) → E) (zo p : ℕ → E) : E :=
  (rr B D p + kn p + mat B D p) * zh n Z zo p + (∑ j ∈ range B.s, eqv n zo j) * (kr B D + kon B D) * eqv 23 p 0

def test (D : Drawn E) (p : ℕ → E) (v e : E) (zc : ℕ → E) (tb kb ts ks : E) : E :=
  ∑ x : Fin 2, (wb B D x zc * (v * bs (rOf D x) p * tb + e * (1 + top (rOf D x)) * kb) +
    ws B D x zc * top (rOf D x) * (v * top p * ts + e * ks))

noncomputable def q5 (D : Drawn E) (p : ℕ → E) (v e : E) (zc : ℕ → E) : E :=
  test B D p v e zc (tAtPt 7 blockCirc zc p) (kAtPt blockCirc zc) (tAtPt 8 sigCirc zc p) (kAtPt sigCirc zc)

theorem carried_add (w w' : (ℕ → E) → E) (i : ℕ) :
    carried Z (fun p => w p + w' p) i = carried Z w i + carried Z w' i := by
  simp only [carried, add_mul, sum_add_distrib]

theorem mT_known (c : Fin 4 → E) (c' : E) (w : Fin 4 → (ℕ → E) → E) (w' : (ℕ → E) → E) (zo : ℕ → E) :
    mT n Z (fun p => ∑ q, c q * w q p + c' * w' p) zo = ∑ q, c q * mT n Z (w q) zo + c' * mT n Z w' zo := by
  have : ∀ i, carried Z (fun p => ∑ q, c q * w q p + c' * w' p) i =
      ∑ q, c q * carried Z (w q) i + c' * carried Z w' i := fun i => by
    simp only [carried, Fin.sum_univ_four, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [mT, this]
  simp only [Fin.sum_univ_four, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem aff_known (hAff : AffStmt) (D : Drawn E) (l : Fin 4 → Link E) (p1w : ℕ → E) (c : Fin 4 → E) (c' : E) :
    AffOn (Set.Iio 23) fun p => ∑ q, c q * linkWeight q (l q) p + c' * sampleWeight B p1w p :=
  (AffOn.sum _ fun q _ => ((hAff K E B D).2.2.2.2.1 q (l q)).const_mul _).add
    (((hAff K E B D).2.2.2.2.2 p1w).const_mul _)

theorem q4_ok (hAff : AffStmt) (D : Drawn E) {kn : (ℕ → E) → E} (hk : AffOn (Set.Iio 23) kn)
    (zo : ℕ → E) : MDeg 2 (q4 B n Z D kn zo) ∧ Reads 23 (q4 B n Z D kn zo) := by
  have a1 := ((hAff K E B D).1.add hk).add (hAff K E B D).2.1
  have a2 : AffOn (Set.Iio 23) (zh n Z zo) := aff_colExt _
  have a3 := fun c : E => (AffOn.eqv (E := E) 23 0).const_mul c
  refine ⟨((mdeg_of_aff a1).mul (mdeg_of_aff a2)).add fun p k => (mdeg_of_aff (a3 _) p k).mono (by norm_num),
    fun p p' h => ?_⟩
  have e1 := a1.reads p p' h
  unfold q4
  rw [a2.reads p p' h, eqv_congr h]
  exact congrArg (fun x => x * _ + _) e1

theorem q5_ok (hAff : AffStmt) (D : Drawn E) (p : ℕ → E) (v e : E) :
    MDeg 2 (q5 B D p v e) ∧ Reads 20 (q5 B D p v e) := by
  have ab := (hAff K E B D).2.2.1
  have as := (hAff K E B D).2.2.2.1
  have t : ∀ tl c, AffOn (Set.Iio 20) fun zc : ℕ → E => tAtPt tl c zc p := fun tl c => aff_ext1 20 _
  have k : ∀ c, AffOn (Set.Iio 20) fun zc : ℕ → E => kAtPt c zc := fun c => aff_ext1 20 _
  refine ⟨fun q j => ?_, fun q q' h => ?_⟩
  · unfold q5 test
    refine Deg.sum _ fun x _ => ?_
    exact (((mdeg_of_aff (ab x)).mul (mdeg_of_aff (((t 7 blockCirc).const_mul _).add ((k blockCirc).const_mul _)))).add
      ((mdeg_of_aff ((as x).mul_const _)).mul
        (mdeg_of_aff (((t 8 sigCirc).const_mul _).add ((k sigCirc).const_mul _))))) q j
  · have t' : ∀ tl c, tAtPt tl c q p = tAtPt tl c q' p := fun tl c => (t tl c).reads q q' h
    have k' : ∀ c, kAtPt c q = kAtPt c q' := fun c => (k c).reads q q' h
    simp only [q5, test, t', k', fun x => (ab x).reads q q' h, fun x => (as x).reads q q' h]

variable [CharP E 2]

theorem lin_total (hStep : StepStmt) (hSplit : SplitStmt)
    (hA : B.A ^ 8 + B.A ^ 4 + B.A ^ 3 + B.A + 1 = 0) (hZ : ∀ i j, 2 ^ 17 ≤ j → Z i j = 0)
    (hs : B.s ≤ 2 ^ n) (D : Drawn E) (zo : ℕ → E) (kn : (ℕ → E) → E) :
    D.al 0 * fT B n Z D.lag zo D.zt D.zy 0 + D.al 1 * fT B n Z D.lag zo D.zt D.zy 1 +
      D.al 2 * fT B n Z D.lag zo D.zt D.zy 2 + D.al 3 * fT B n Z D.lag zo D.zt D.zy 3 +
      D.al 4 * cbT B n Z D.lag D.rt zo + mT n Z kn zo =
    ∑ y ∈ range (2 ^ 23), q4 B n Z D kn zo (bitsOf y) := by
  have hsel : ∑ j ∈ range B.s, eqv n zo j =
      ∑ i ∈ range (2 ^ n), eqv n zo i * if i < B.s then 1 else 0 := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    exact sum_congr (by ext i; simp only [mem_range, mem_filter]; omega) fun _ _ => rfl
  have one : ∑ y ∈ range (2 ^ 23), eqv 23 (bitsOf y : ℕ → E) 0 = 1 := by
    rw [sum_eq_single 0, eqv_bits (by positivity) (by positivity), if_pos rfl]
    · intro y hy h0; rw [eqv_bits (mem_range.1 hy) (by positivity), if_neg h0]
    · intro h; exact absurd (mem_range.2 (by positivity)) h
  have one' : ∀ c : E, ∑ y ∈ range (2 ^ 23), c * eqv 23 (bitsOf y : ℕ → E) 0 = c :=
    fun c => by rw [← mul_sum, one, mul_one]
  have lhs : D.al 0 * fT B n Z D.lag zo D.zt D.zy 0 + D.al 1 * fT B n Z D.lag zo D.zt D.zy 1 +
      D.al 2 * fT B n Z D.lag zo D.zt D.zy 2 + D.al 3 * fT B n Z D.lag zo D.zt D.zy 3 +
      D.al 4 * cbT B n Z D.lag D.rt zo = ∑ i ∈ range (2 ^ n), eqv n zo i * sides B D i (Z i) := by
    simp only [fT, cbT, xt]
    rw [swap3 (range (2 ^ n)), swap3 (range (2 ^ n)), swap3 (range (2 ^ n)), swap3 (range (2 ^ n)),
      swap3 (range (2 ^ n))]
    rw [mul_sum (range (2 ^ n)), mul_sum (range (2 ^ n)), mul_sum (range (2 ^ n)),
      mul_sum (range (2 ^ n)), mul_sum (range (2 ^ n)), ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [sides]; ring
  have rhs : ∀ w : (ℕ → E) → E, ∑ y ∈ range (2 ^ 23), w (bitsOf y) * zh n Z zo (bitsOf y) = mT n Z w zo := by
    intro w
    have e : ∑ y ∈ range (2 ^ 23), w (bitsOf y) * zh n Z zo (bitsOf y) = ∑ b ∈ range (2 ^ 6),
        ∑ j ∈ range (2 ^ 17), ∑ i ∈ range (2 ^ n), eqv n zo i * (w (bitsOf (2 ^ 17 * b + j)) * zb (Z i) j b) := by
      refine (sum_pow_add 17 6 _).trans (sum_congr rfl fun b hb => sum_congr rfl fun j hj => ?_)
      rw [zh, colExt_bits _ (mem_range.1 hb) (mem_range.1 hj), mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [e, mT, sum_congr rfl fun b _ => sum_comm, sum_comm]
    exact sum_congr rfl fun i _ => by simp only [carried, mul_sum]
  unfold q4
  rw [sum_add_distrib, one', rhs fun p => rr B D p + kn p + mat B D p, lhs, hsel, mT, mT, sum_mul,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [carried_add, carried_add, hStep K E B D i (Z i) hA, hSplit K E B D i (Z i) (hZ i)]
  simp only [carried]
  ring

theorem q5_total (D : Drawn E) (kn : (ℕ → E) → E) (zo p : ℕ → E) :
    q4 B n Z D kn zo p + (rr B D p + kn p) * zh n Z zo p +
      (∑ j ∈ range B.s, eqv n zo j) * eqv 23 p 0 * kr B D =
    ∑ ρ ∈ range (2 ^ 20),
      q5 B D p (zh n Z zo p) ((∑ j ∈ range B.s, eqv n zo j) * eqv 23 p 0) (bitsOf ρ) := by
  have : ∀ v e : E, ∑ ρ ∈ range (2 ^ 20), q5 B D p v e (bitsOf ρ) = v * mat B D p + e * kon B D := by
    intro v e
    rw [mat, kon, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun ρ hρ => ?_
    simp only [q5, test, tAtPt, kAtPt, sum_eqv_bits (mem_range.1 hρ), Fin.sum_univ_two]
    ring
  rw [this, q4]
  linear_combination ((rr B D p + kn p) * zh n Z zo p +
    (∑ j ∈ range B.s, eqv n zo j) * eqv 23 p 0 * kr B D) * (h2 (E := E))

omit [CharP E 2] in
theorem test_congr (D : Drawn E) (p : ℕ → E) (v σ : E) (zc : ℕ → E) {tb kb ts ks kb' ks' : E}
    (hb : eqv 18 (own 7 p) 0 * kb = eqv 18 (own 7 p) 0 * kb')
    (hs : eqv 19 (own 8 p) 0 * ks = eqv 19 (own 8 p) 0 * ks') :
    test B D p v (σ * eqv 23 p 0) zc tb kb ts ks = test B D p v (σ * eqv 23 p 0) zc tb kb' ts ks' := by
  have e1 : eqv 23 p 0 * kb = eqv 23 p 0 * kb' := by
    rw [(zero_own p).2]; linear_combination (∏ k ∈ Ico 7 12, (1 + p k)) * hb
  have e2 : eqv 23 p 0 * ks = eqv 23 p 0 * ks' := by
    rw [(zero_own p).1]; linear_combination (∏ k ∈ Ico 8 12, (1 + p k)) * hs
  refine sum_congr rfl fun x _ => ?_
  linear_combination (wb B D x zc * σ * (1 + top (rOf D x))) * e1 + (ws B D x zc * top (rOf D x) * σ) * e2

variable [Fintype E]

theorem one_lambda {t k t' k' : E} (h : ¬ (t = t' ∧ k = k')) :
    Compressed.chance {lam : E | (1 + lam) * t' + lam * k' = (1 + lam) * t + lam * k} ≤ (1 : ℚ) / Fintype.card E := by
  have d : ∀ a b : E, Deg 1 fun lam : E => (1 + lam) * a + lam * b := fun a b =>
    ((Deg.const 1 a).add (Deg.id.const_mul (a + b))).congr fun x => by ring
  refine le_trans ((d t' k').chance_eq (d t k) fun e => h ?_) (by simp)
  have e0 := e 0
  have e1 := e 1
  simp only [add_zero, one_mul, zero_mul, CharTwo.add_self_eq_zero, zero_add] at e0 e1
  exact ⟨e0.symm, e1.symm⟩

def OutIs (lr0 : ℕ) (R : PointClaim E × Leaving E × Leaving E → Prop) : Prop :=
  ∀ zo p zc v lam x y, R (⟨drop lr0 p, drop 17 p, fun k => if k < n then zo k else p (k - n), v⟩,
      ⟨0, zc, fun k => if k < 19 then own 8 p k else if k = 19 then 0 else lam, x⟩,
      ⟨0, zc, fun k => if k < 18 then own 7 p k else if k = 18 then 0 else if k = 19 then 1 else lam, y⟩) ↔
    zh n Z zo p = v ∧ (1 + lam) * tAtPt 8 sigCirc zc p + lam * eqv 19 (own 8 p) 0 * kAtPt sigCirc zc = x ∧
      (1 + lam) * tAtPt 7 blockCirc zc p + lam * eqv 18 (own 7 p) 0 * kAtPt blockCirc zc = y

theorem closing_doomed (hStep : StepStmt) (hSplit : SplitStmt) (hAff : AffStmt)
    (hA : B.A ^ 8 + B.A ^ 4 + B.A ^ 3 + B.A + 1 = 0) (hZ : ∀ i j, 2 ^ 17 ≤ j → Z i j = 0) (lr0 : ℕ)
    {R : PointClaim E × Leaving E × Leaving E → Prop} (hR : OutIs n Z lr0 R)
    {κ : ℚ} (hκ : (2 : ℚ) / Fintype.card E ≤ κ) (l : Fin 4 → Link E) (p1w : ℕ → E) (z : E)
    (rt zo zt zy : ℕ → E) (f : Fin 4 → E) (cb : E) (moved : Fin 5 → E)
    (h : ¬ InTrue B n Z l p1w z rt zo zt zy f cb moved) :
    Doomed (ENNReal.ofReal κ) R (closing B n lr0 l p1w z rt zo zt zy f cb moved) := by
  have hκ1 : (1 : ℚ) / Fintype.card E ≤ κ :=
    le_trans (div_le_div_of_nonneg_right (by norm_num) Front.card_pos.le) hκ
  by_cases hs : B.s ≤ 2 ^ n
  swap
  · refine all_draw fun a => all_bind _ fun s v => ?_
    exact doomed_check.2 fun hc => absurd hc.2 hs
  let g : Fin 10 → E := ![f 0 + fT B n Z (B.lag z) zo zt zy 0, f 1 + fT B n Z (B.lag z) zo zt zy 1,
    f 2 + fT B n Z (B.lag z) zo zt zy 2, f 3 + fT B n Z (B.lag z) zo zt zy 3,
    cb + cbT B n Z (B.lag z) rt zo, moved 4 + mT n Z (sampleWeight B p1w) zo,
    moved 0 + mT n Z (linkWeight 0 (l 0)) zo, moved 1 + mT n Z (linkWeight 1 (l 1)) zo,
    moved 2 + mT n Z (linkWeight 2 (l 2)) zo, moved 3 + mT n Z (linkWeight 3 (l 3)) zo]
  have hg : ∃ i, g i ≠ 0 := by
    by_contra hc
    push Not at hc
    refine h ⟨fun k => ?_, CharTwo.add_eq_zero.1 (hc 4), fun q => ?_, CharTwo.add_eq_zero.1 (hc 5)⟩
    · fin_cases k
      exacts [CharTwo.add_eq_zero.1 (hc 0), CharTwo.add_eq_zero.1 (hc 1), CharTwo.add_eq_zero.1 (hc 2),
        CharTwo.add_eq_zero.1 (hc 3)]
    · fin_cases q
      exacts [CharTwo.add_eq_zero.1 (hc 6), CharTwo.add_eq_zero.1 (hc 7), CharTwo.add_eq_zero.1 (hc 8),
        CharTwo.add_eq_zero.1 (hc 9)]
  refine doomed_draw_of _ ((chance_affine 0 g (Or.inr hg)).trans hκ1) fun a ha => ?_
  let D : Drawn E := ⟨B.lag z, point a, rt, zt, zy⟩
  let kn : (ℕ → E) → E := fun p => ∑ q : Fin 4, point a (6 + q) * linkWeight q (l q) p +
    point a 5 * sampleWeight B p1w p
  have hk : AffOn (Set.Iio 23) kn := aff_known B hAff D l p1w _ _
  have tot := lin_total B n Z hStep hSplit hA hZ hs D zo kn
  rw [mT_known] at tot
  obtain ⟨d4, r4⟩ := q4_ok B n Z hAff D hk zo
  refine Doomed.bind (fun s hs4 => ?_) (plain_doomed d4 r4 hκ fun e => ha ?_)
  swap
  · have e' := e.trans tot.symm
    rw [Fin.sum_univ_four, Fin.sum_univ_four] at e'
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_succ, Fin.sum_univ_zero, g, zero_add]
    change a 0 * f 0 + a 1 * f 1 + a 2 * f 2 + a 3 * f 3 + a 4 * cb + a 5 * moved 4 +
      (a 6 * moved 0 + a 7 * moved 1 + a 8 * moved 2 + a 9 * moved 3) =
      a 0 * _ + a 1 * _ + a 2 * _ + a 3 * _ + a 4 * _ + (a 6 * _ + a 7 * _ + a 8 * _ + a 9 * _ + a 5 * _) at e'
    show a 0 * (f 0 + _) + (a 1 * (f 1 + _) + (a 2 * (f 2 + _) + (a 3 * (f 3 + _) + (a 4 * (cb + _) +
      (a 5 * (moved 4 + _) + (a 6 * (moved 0 + _) + (a 7 * (moved 1 + _) + (a 8 * (moved 2 + _) +
        (a 9 * (moved 3 + _) + 0))))))))) = 0
    have := CharTwo.add_eq_zero.2 e'
    linear_combination this
  intro v
  refine doomed_check.2 fun _ => ?_
  by_cases hv : zh n Z zo s.2 = v
  swap
  · refine all_bind _ fun t ⟨tb, kb, ts, ks⟩ => doomed_check.2 fun _ => all_draw fun lam => ?_
    exact fun hr => hv ((hR _ _ _ _ _ _ _).1 hr).1
  subst hv
  obtain ⟨d5, r5⟩ := q5_ok B hAff D s.2 (zh n Z zo s.2) ((∑ j ∈ range B.s, eqv n zo j) * eqv 23 s.2 0)
  refine Doomed.bind (fun t ht => ?_) (plain_doomed d5 r5 hκ fun e => hs4 ?_)
  swap
  · rw [← q5_total B n Z D kn zo s.2] at e
    exact add_right_cancel (add_right_cancel e)
  rintro ⟨tb, kb, ts, ks⟩
  refine doomed_check.2 fun hc => ?_
  by_cases hb : tb = tAtPt 7 blockCirc t.2 s.2 ∧
      eqv 18 (own 7 s.2) 0 * kb = eqv 18 (own 7 s.2) 0 * kAtPt blockCirc t.2
  · have hsig : ¬ (ts = tAtPt 8 sigCirc t.2 s.2 ∧
        eqv 19 (own 8 s.2) 0 * ks = eqv 19 (own 8 s.2) 0 * kAtPt sigCirc t.2) := fun hsig => ht (by
      rw [q5, ← test_congr B D _ _ _ _ hb.2 hsig.2, ← hb.1, ← hsig.1]; exact hc)
    refine doomed_draw_of _ ((one_lambda hsig).trans hκ1) fun lam hl hr => hl ?_
    have := ((hR _ _ _ _ _ _ _).1 hr).2.1
    simpa only [Set.mem_ofPred_eq, mul_assoc] using this
  · refine doomed_draw_of _ ((one_lambda hb).trans hκ1) fun lam hl hr => hl ?_
    have := ((hR _ _ _ _ _ _ _).1 hr).2.2
    simpa only [Set.mem_ofPred_eq, mul_assoc] using this

theorem closing_passes (hStep : StepStmt) (hSplit : SplitStmt) (hAff : AffStmt)
    (hA : B.A ^ 8 + B.A ^ 4 + B.A ^ 3 + B.A + 1 = 0) (hZ : ∀ i j, 2 ^ 17 ≤ j → Z i j = 0) (lr0 : ℕ)
    {R : PointClaim E × Leaving E × Leaving E → Prop} (hR : OutIs n Z lr0 R)
    {δ : ℚ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hs1 : 1 ≤ B.s) (hs : B.s ≤ 2 ^ n) (l : Fin 4 → Link E)
    (p1w : ℕ → E) (z : E) (rt zo zt zy : ℕ → E) (f : Fin 4 → E) (cb : E) (moved : Fin 5 → E)
    (h : InTrue B n Z l p1w z rt zo zt zy f cb moved) :
    ¬ Doomed (ENNReal.ofReal δ) R (closing B n lr0 l p1w z rt zo zt zy f cb moved) := by
  refine nd_all h0 h1 fun a => ?_
  let D : Drawn E := ⟨B.lag z, point a, rt, zt, zy⟩
  let kn : (ℕ → E) → E := fun p => ∑ q : Fin 4, point a (6 + q) * linkWeight q (l q) p +
    point a 5 * sampleWeight B p1w p
  have hk : AffOn (Set.Iio 23) kn := aff_known B hAff D l p1w _ _
  have tot := lin_total B n Z hStep hSplit hA hZ hs D zo kn
  rw [mT_known] at tot
  obtain ⟨d4, r4⟩ := q4_ok B n Z hAff D hk zo
  obtain ⟨hf, hcb, mq, m4⟩ := h
  refine nd_bind (fun s hs4 => ?_) (plain_passes d4 r4 h0 h1 (Eq.trans ?_ tot))
  swap
  · rw [hf 0, hf 1, hf 2, hf 3, hcb, m4, sum_congr rfl fun q _ => by rw [mq q],
      show (0 : Fin 4).castSucc = 0 by decide, show (1 : Fin 4).castSucc = 1 by decide,
      show (2 : Fin 4).castSucc = 2 by decide, show (3 : Fin 4).castSucc = 3 by decide]
    simp only [D]
    ring
  refine nd_send (zh n Z zo s.2) (nd_check ⟨hs1, hs⟩ ?_)
  obtain ⟨d5, r5⟩ := q5_ok B hAff D s.2 (zh n Z zo s.2) ((∑ j ∈ range B.s, eqv n zo j) * eqv 23 s.2 0)
  refine nd_bind (fun t ht => ?_) (plain_passes d5 r5 h0 h1 ?_)
  swap
  · rw [← q5_total B n Z D kn zo s.2, hs4]
  refine nd_send (tAtPt 7 blockCirc t.2 s.2, kAtPt blockCirc t.2, tAtPt 8 sigCirc t.2 s.2, kAtPt sigCirc t.2)
    (nd_check ht ?_)
  exact nd_all h0 h1 fun lam hn => hn ((hR _ _ _ _ _ _ _).2 ⟨rfl, rfl, rfl⟩)

end Aggregate.Iop.Inner.Any.BoolK

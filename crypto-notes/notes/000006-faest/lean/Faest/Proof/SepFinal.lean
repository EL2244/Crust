import Faest.Proof.SepSimIntro
import Faest.Proof.IdealInj
/-! `cor:musep` from `thm:musep`. -/
namespace Faest.Sep
open Prog hiding pure bind
open Ctx Ideal
variable {C : Ctx} {X S : Sig} {α β : Type} {a : Nat}

theorem mean_expect (D : C.Law X) (p : Prog Sig.empty β) (g : β → C.Ciph → X.Fn → Rat) :
    D.mean (fun E x => p.expect fun b => g b E x) = p.expect fun b => D.mean (g b) := by
  unfold Law.mean icm
  rw [← expect_comm]
  exact congrArg _ (funext fun E => expect_comm ..)

theorem mean_nonneg (D : C.Law X) {f} (h : ∀ E x, 0 ≤ f E x) : 0 ≤ D.mean f :=
  expect_nonneg _ fun E => expect_nonneg _ (h E)

theorem simulate_empty (p : Prog Sig.empty α) :
    p.simulate (S' := Sig.empty) (fun (q : Empty) (_ : Unit) => nomatch q) () = p.bind fun a => .pure (a, ()) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
  | query q => exact nomatch q

theorem inWorld_bind (B : C.RAdv X S α) (f : α → C.RAdv X S β) (E x) :
    (B.bind f).inWorld E x = (B.inWorld E x).bind fun a => (f a).inWorld E x := by
  simp only [inWorld, answer, given_bind, lift_bind]

/-- What `BrkSimulated` says for one context. -/
def Simulated (C : Ctx) (a : Nat) : Prop := ∀ (S : Sig) (α σ : Type) (R : C.RAdv (C.BrkSig a) S α) (T : Nat), R.Uses T →
  (C.unbrk a R).Calls (2 ^ (C.g + 1) * T) ∧
  (∀ P m, R.Asks (Sum.elim P fun _ => false) m → (C.unbrk a R).Asks P m) ∧
  ∀ (h : (q : S.Q) → σ → Prog Sig.empty (S.R q × σ)) st (f : α × σ → C.Ciph → Bool),
    let pr (E) (p : Prog S α) := ((p.simulate h st).bind fun r => .pure (f r E)).prob
    let real := (C.brkLaw a).mean fun E x => pr E (R.inWorld E x)
    let sim := icm fun E => pr E ((C.unbrk a R).given E)
    real - sim ≤ C.epsBrk a T ∧ sim - real ≤ C.epsBrk a T

theorem close (h : Simulated C a) (p : Prog Sig.empty β) {I : β → C.RAdv (C.BrkSig a) Sig.empty α} {T}
    (hI : ∀ b, (I b).Uses T) (f : β → α → Bool) :
    let real := (C.brkLaw a).mean fun E x => p.expect fun b => ((I b).inWorld E x).expect fun r => ind (f b r = true)
    let sim := p.expect fun b => (C.free a (I b)).expect fun r => ind (f b r = true)
    real ≤ sim + C.epsBrk a T ∧ sim ≤ real + C.epsBrk a T := by
  have key (b) := (h _ _ Unit (I b) T (hI b)).2.2 (fun (q : Empty) _ => nomatch q) () fun r _ => f b r.1
  simp only [simulate_empty, prob_eq, expect_bind, expect_pure] at key
  simp only [mean_expect, free, expect_bind]
  constructor
  all_goals
    rw [← expect_const p (C.epsBrk a T), ← expect_add]
    refine expect_mono _ fun b => ?_
    have := key b
    unfold icm at this
    grind

theorem ow_le (h : Simulated C a) {I T} (hI : ∀ pk, Uses (I pk) T) :
    (C.brkLaw a).ow I ≤ C.advOW (fun pk => C.free a (I pk)) + C.epsBrk a T := by
  have := (close h C.keyGen (I := fun kp => I kp.2) (fun kp => hI kp.2) fun kp k => C.validKey kp.2 k).1
  simpa only [Law.ow, advOW, prob_eq, bind_eq, pure_eq, expect_bind, expect_pure] using this

theorem prg_le (h : Simulated C a) (Y) {B T} (hB : ∀ pk, Uses (B pk) T) {η : Rat} (hη : 0 ≤ η) :
    (C.brkLaw a).prg Y η B ≤ C.advPRG Y η (fun pk => C.free a (B pk)) + (2 + η) * C.epsBrk a T := by
  have h1 := close h C.keyGen (I := fun kp => B kp.2) (fun kp => hB kp.2) fun _ b => b
  have h2 := close h ((bits _).bind fun x => Y.bind fun y => .pure (⟨x, y⟩ : PK C.P)) hB fun _ b => b
  simp only [expect_bind, expect_pure] at h2
  simp only [Law.prg, advPRG, prgProb, prob_eq, ite_true, Bool.false_eq_true, ite_false, expect_bind]
  obtain ⟨h1, h1'⟩ := h1
  have h3 := Rat.mul_le_mul_of_nonneg_left h2.2 (c := 1 + η) (by grind)
  have h4 := Rat.mul_nonneg (a := 2 + η) (b := C.epsBrk a T) (by grind) (by grind)
  grind

theorem hashed_le (h : Simulated C a) {J : C.RAdv (C.BrkSig a) C.O α} {T} (hJ : Uses J T) (z : α → Bits)
    (win : C.Ciph → α → Block → Bool) :
    let pr (E) (p : Prog C.O α) := probROM (p.bind fun o => (C.hash .H4 (z o) 128).bind fun iv => .pure (win E o iv))
    (C.brkLaw a).mean (fun E x => pr E (J.inWorld E x)) ≤ icm (fun E => pr E ((C.unbrk a J).given E)) + C.epsBrk a T := by
  let R : C.RAdv (C.BrkSig a) C.O (α × Block) := J.bind fun o =>
    .query (.inl (.inl ⟨.H4, z o⟩)) fun (y : C.Ans) => .pure (o, y.setWidth 128)
  have hR : R.Uses T := AtMost.bind (m := 0) hJ fun o => atMost_query.2 ⟨fun h => (nomatch h), fun _ => trivial⟩
  have := ((h _ _ _ R T hR).2.2 lazyRO [] fun r E => win E r.1.1 r.1.2).1
  have e : C.unbrk a R = (C.unbrk a J).bind fun o =>
      .query (.inl ⟨.H4, z o⟩) fun (y : C.Ans) => .pure (o, y.setWidth 128) := by
    simp only [unbrk, R, simulate_bind, bind_assoc', pure_bind']
    rfl
  have e1 (E x o) : (Prog.query (.inl (.inl ⟨.H4, z o⟩)) fun (y : C.Ans) => .pure (o, y.setWidth 128) :
      C.RAdv (C.BrkSig a) C.O _).inWorld E x = (C.hash .H4 (z o) 128).bind fun iv => .pure (o, iv) := rfl
  have e2 (E o) : (Prog.query (.inl ⟨.H4, z o⟩) fun (y : C.Ans) => .pure (o, y.setWidth 128) :
      C.Adv C.O _).given E = (C.hash .H4 (z o) 128).bind fun iv => .pure (o, iv) := rfl
  simp only [e, R, inWorld_bind, given_bind, e1, e2, simulate_bind, bind_assoc', simulate_pure, pure_bind'] at this
  simp only [probROM, simulate_bind, bind_assoc', simulate_pure, pure_bind']
  grind

theorem inj_le (h : Simulated C a) {J T} (hJ : Uses J T) :
    (C.brkLaw a).inj J ≤ icm (fun E => (C.withE E).advInj ((C.unbrk a J).given E)) + C.epsBrk a T :=
  hashed_le h hJ (fun o => C.zH4 o.1 o.2.1) _

theorem div_pow_nonneg {x : Rat} (h : 0 ≤ x) (n : Nat) : 0 ≤ x / 2 ^ n := by
  have := div_le_div_right' (c := 2 ^ n) (Rat.pow_nonneg (by decide)) h
  rwa [Rat.div_def 0, Rat.zero_mul] at this

theorem prpBrk_nonneg (C : Ctx) (a T) : 0 ≤ C.prpBrk a T := by
  refine div_pow_nonneg ?_ _
  have := Rat.natCast_nonneg (a := T)
  have := Rat.natCast_nonneg (a := min T (2 ^ (C.P.lam - a)))
  grind

theorem prp_le {B : C.RAdv (C.BrkSig a) PrpSig Bool} {η x : Rat} (hη : 0 ≤ η) (h0 : 0 ≤ x)
    (h : (C.brkLaw a).prpReal B - (C.brkLaw a).prpIdeal B ≤ x) : (C.brkLaw a).prp η B ≤ x := by
  have h4 : 0 ≤ (C.brkLaw a).prpIdeal B := mean_nonneg _ fun _ _ => by
    rw [prpIdeal, prob_eq]; exact expect_nonneg _ fun _ => ind_nonneg _
  have h5 := Rat.mul_nonneg hη h4
  unfold Law.prp; grind

theorem brkHarmless_of (h : BrkSimulated) (hP : ∀ C a, a < C.P.lam → Forward C a) : BrkHarmless := by
  intro s T b o e c a h1 h2 t η hη
  have hS : Simulated _ a := h s T b o e c a h1 h2
  refine ⟨fun B => ⟨fun hB => prp_le hη (prpBrk_nonneg ..) ((hP _ a h2 B).1 t hB), fun tE tB e1 e2 =>
      prp_le hη (div_pow_nonneg (Rat.add_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) _) ((hP _ a h2 B).2 tE tB e1 e2)⟩,
    fun I hI => ow_le hS hI, fun Y B hB => prg_le hS Y hB hη, fun em J hJ => ?_⟩
  exact Rat.le_trans (inj_le hS hJ) (Rat.add_le_add_right.2 ((idealInj s T b _).2 em _ (hS _ _ Unit J t hJ).1))

theorem sum_le {γ : Type} {l : List γ} {f : γ → Rat} {x : Rat} (h : ∀ b ∈ l, f b ≤ x) : (l.map f).sum ≤ l.length * x := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have := h b (.head _)
    have := ih fun b hb => h b (.tail _ hb)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add, Rat.natCast_ofNat]
    grind

/-- A loss `L` with `0.6 < L · x / 2^λ` and `x ≤ k · 2^(λ−a)`. -/
theorem loss {L x k y : Rat} {l a : Nat} (ha : a < l) (hL : 0 ≤ L) (h : 0.6 < L * (x / 2 ^ l)) :
    0.6 * 2 ^ l < L * x ∧ (x ≤ k * 2 ^ (l - a) → 0 ≤ k → y * k = 0.6 → y * 2 ^ a < L) := by
  have N : (0 : Rat) < 2 ^ l := Rat.pow_pos (by decide)
  have l1 : 0.6 * 2 ^ l < L * x := by
    have := Rat.mul_lt_mul_of_pos_right h N
    rwa [Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt N)] at this
  refine ⟨l1, fun hx hk hy => Rat.not_le.1 fun hle => ?_⟩
  have e : (2 : Rat) ^ l = 2 ^ a * 2 ^ (l - a) := by rw [← Swap.pow_add']; congr 1; omega
  have b5 := Rat.mul_le_mul_of_nonneg_left hx hL
  have := Rat.mul_le_mul_of_nonneg_right hle (Rat.mul_nonneg hk (Rat.pow_nonneg (a := 2) (n := l - a) (by decide)))
  rw [e, ← hy] at l1
  grind

theorem inj_nonneg (C : Ctx) (p) : 0 ≤ C.ideal.inj p := by
  have N : (0 : Rat) ≤ 2 ^ C.P.lam := Rat.pow_nonneg (by decide)
  have d {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x / y := by
    have := div_le_div_right' hy hx
    rwa [Rat.div_def 0, Rat.zero_mul] at this
  exact Rat.mul_nonneg (by decide +kernel) (Rat.add_nonneg
    (d (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) Rat.natCast_nonneg)
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) N) N)) (d Rat.natCast_nonneg N))

theorem separation_of (h1 : BrkAttack) (h2 : BrkHarmless) : Separation := by
  refine forBrk_two h1 h2 fun _ C a _ _ a2 h1 h2 hT hF det qs a3 hq hq' R c c1 c5 hR A hA hB m₀ m₁ z0 z1 k0 k1 => ?_
  obtain ⟨p1, p2, p3, p4⟩ := h2 c.T c.η c5
  have win := ((h1 hT hF det qs hq').2 A hA).2 a3 hq
  obtain ⟨r1, r2, r3, r4, r5⟩ := hR _ (C.brkLaw a) A hB
  have ze : 0 ≤ C.epsBrk a c.T := div_pow_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (by decide +kernel)) _
  have main {x : Rat} (z : 0 ≤ x) (h : ∀ B ∈ R.prp A, (C.brkLaw a).prp c.η B ≤ x) :
      0.63 < c.prp * x + C.others a c m₀ m₁ := by
    have := r5 x _ _ _ z (Rat.add_nonneg z0 ze) (Rat.add_nonneg z1 (Rat.mul_nonneg (a := 2 + c.η) (by grind) ze))
      (Rat.add_nonneg (inj_nonneg C _) ze) h
      (fun I hI => Rat.le_trans (p2 I (r2 I hI)) (Rat.add_le_add_right.2 (k0 I hI)))
      (fun B hB => Rat.le_trans (p3 _ B (r3 B hB)) (Rat.add_le_add_right.2 (k1 B hB)))
      fun em J hJ => p4 em J (r4 J hJ)
    unfold others; grind
  have m1 := main (prpBrk_nonneg ..) fun B hB => (p1 B).1 (r1 B hB)
  refine ⟨m1, fun ho => ⟨fun hT => ?_, fun tE tB h => ?_⟩⟩
  · refine (loss a2 c1 (x := c.T + (min c.T (2 ^ (C.P.lam - a)) : Nat) / 2) (k := 2.5) (by unfold prpBrk at m1; grind)).2 ?_
      (by decide +kernel) (by decide +kernel)
    have u : (c.T : Rat) ≤ 2 * 2 ^ (C.P.lam - a) := by exact_mod_cast hT
    have v : ((min c.T (2 ^ (C.P.lam - a)) : Nat) : Rat) ≤ 2 ^ (C.P.lam - a) := by exact_mod_cast Nat.min_le_right _ _
    grind
  · have m2 := main (div_pow_nonneg (Rat.add_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) _)
      fun B hB => (p1 B).2 tE tB (h B hB).1 (h B hB).2
    have := loss a2 c1 (x := tE + tB) (k := 2) (y := 0.3) (by grind)
    exact ⟨this.1, fun hT => this.2 (by exact_mod_cast hT) (by grind) (by grind)⟩

end Faest.Sep

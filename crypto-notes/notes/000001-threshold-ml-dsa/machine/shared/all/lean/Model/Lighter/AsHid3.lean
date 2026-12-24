import Model.Lighter.AsHid2
/-! The hidden attempts. -/
set_option linter.unusedSectionVars false
namespace Lighter.As
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej Rej.Asm Classical
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub Rej.EA
set_option exponentiation.threshold 500
open HidAux (lim_fun)
open TruncAux (san san_sign)

/-- Signs on the hidden coordinates. -/
def sg (vs : Nat → Bool) (o : Nat → Int) (i : Nat) : Int := if vs i then 1 else san o i
theorem sg_sign (vs : Nat → Bool) (o : Nat → Int) (i : Nat) : IsSign (sg vs o i) := by
  unfold sg; split
  · exact Or.inl rfl
  · exact san_sign o i
def fl (R : Row) (b : Pat) (σ x : XI) : XI := (fun i => sg (vis R.p1.d b) σ.1 i * x.1 i, fun i => sg (vis R.p2.d b) σ.2 i * x.2 i)
noncomputable def SS (R : Row) : (XI → ℝ) → ℝ := W2 sgnR sgnR R.p1.n R.p2.n
theorem mean_SS (R : Row) : Mean (SS R) := mean_W2 mean_sgn mean_sgn _ _

theorem Ex_fl (R : Row) (b : Pat) (σ : XI) (F : XI → ℝ) : R.Ex (fun x => F (fl R b σ x)) = R.Ex F := by
  unfold Row.Ex
  rw [← R.p1.Ex_flip _ (sg_sign (vis R.p1.d b) σ.1) (fun x => R.p2.Ex fun y => F (x, y))]
  congr 1; funext x
  exact R.p2.Ex_flip _ (sg_sign (vis R.p2.d b) σ.2) (fun y => F (fun i => sg (vis R.p1.d b) σ.1 i * x i, y))
theorem Ex_SS (R : Row) (b : Pat) (F : XI → ℝ) : R.Ex F = R.Ex fun x => SS R fun σ => F (fl R b σ x) := by
  rw [comm_Ex R _ _ (mean_SS R).toLinExp (fun x σ => F (fl R b σ x))]
  simp only [Ex_fl]
  exact ((mean_SS R).const _).symm

theorem xh_mul (p : Part) (L : Rat) (σ x : Nat → Int) (i : Nat) : p.xh L (fun i => σ i * x i) i = (σ i : ℝ) * p.xh L x i := by
  unfold Part.xh; rw [Ring.intCast_mul, Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
noncomputable def Xb1 (p : Part) (a : Nat) (u x : Nat → ℝ) : ℝ :=
  prodTo p.d fun t => exp (-(x (p.d * a + t) * u (p.d * a + t)) + -(p.r2 * (u (p.d * a + t) * u (p.d * a + t)) / 2))
theorem Xb1_eq (p : Part) (a : Nat) (u x : Nat → ℝ) : Xb1 p a u x = exp (-p.ipb a x u - p.r2 * p.ipb a u u / 2) := by
  unfold Xb1 Part.ipb
  rw [prodTo_exp, sumTo_add, sumTo_neg, sumTo_neg]
  congr 1
  have e := sumTo_congr (n := p.d) (f := fun t => p.r2 * (u (p.d * a + t) * u (p.d * a + t)) / 2)
    (g := fun t => p.r2 / 2 * (u (p.d * a + t) * u (p.d * a + t))) (fun t _ => by
      generalize u (p.d * a + t) * u (p.d * a + t) = z; grind)
  rw [e, sumTo_mul_left]
  generalize sumTo p.d (fun t => u (p.d * a + t) * u (p.d * a + t)) = z
  generalize sumTo p.d (fun t => x (p.d * a + t) * u (p.d * a + t)) = z'
  grind
theorem Xb_eq (R : Row) (a : Nat) (u : XR) (x : XI) : Xb R a u x = Xb1 R.p1 a u.1 (R.xh x).1 * Xb1 R.p2 a u.2 (R.xh x).2 := by
  rw [Xb1_eq, Xb1_eq, ← exp_add]; unfold Xb Row.ipb Row.ip0; congr 1; grind
theorem sgn_one (x u k : ℝ) : sgnR (fun o => exp (-((((if o = 1 then 1 else -1 : Int)) : ℝ) * x * u) + k)) = cosh (u * x) * exp k := by
  show (exp (-(((1 : Int) : ℝ) * x * u) + k) + exp (-(((-1 : Int) : ℝ) * x * u) + k)) / 2 = _
  rw [Ring.intCast_neg, Ring.intCast_one, cosh_exp, show -((1 : ℝ) * x * u) + k = -u * x + k by grind,
    show -(-(1 : ℝ) * x * u) + k = u * x + k by grind]
  grind
theorem sgn_Xb1 (p : Part) (L : Rat) (b : Pat) {a : Nat} (ha : a < 32) (hb : ¬ (b a).isSome = true) (u : Nat → ℝ) (x : Nat → Int) :
    vecE sgnR 0 p.n (fun σ => Xb1 p a u (p.xh L fun i => sg (vis p.d b) σ i * x i)) = Xc1 p a u (p.xh L x) := by
  have k := one_block mean_sgn p.d ha (fun t o => exp (-((((if o = 1 then 1 else -1 : Int)) : ℝ) * p.xh L x (p.d * a + t) * u (p.d * a + t))
    + -(p.r2 * (u (p.d * a + t) * u (p.d * a + t)) / 2)))
  simp only [sgn_one] at k
  refine Eq.trans ?_ k
  show vecE sgnR 0 (32 * p.d) _ = _
  congr 1; funext σ
  apply prodTo_congr; intro t ht
  rw [xh_mul]; unfold sg
  rw [vis_blk b ht, if_neg hb]; rfl
theorem sg_vis (b : Pat) {d a t : Nat} (ht : t < d) (hb : (b a).isSome = true) (σ x : Nat → Int) :
    sg (vis d b) σ (d * a + t) * x (d * a + t) = x (d * a + t) := by
  unfold sg; rw [vis_blk b ht, if_pos hb, Int.one_mul]
theorem xh_at (p : Part) (L : Rat) {x x' : Nat → Int} {i : Nat} (h : x i = x' i) : p.xh L x i = p.xh L x' i := by
  unfold Part.xh; rw [h]
theorem sg_at (vs : Nat → Bool) {σ σ' : Nat → Int} {i : Nat} (h : σ i = σ' i) : sg vs σ i = sg vs σ' i := by
  unfold sg san; rw [h]
theorem Xb1_congr (p : Part) (a : Nat) (u : Nat → ℝ) {y y' : Nat → ℝ} (h : ∀ t, t < p.d → y (p.d * a + t) = y' (p.d * a + t)) :
    Xb1 p a u y = Xb1 p a u y' := prodTo_congr (fun t ht => by rw [h t ht])

variable (R : Row) (N : Nat) (b : Pat) (s : Nat → ℝ) (T : Nat) (α : Nat → Nat → ℝ) (B : Nat → XR) (y : XR)
theorem Kb_fl {a : Nat} (hb : (b a).isSome = true) (σ x : XI) : R.Kb N a y (R.xh (fl R b σ x)) = R.Kb N a y (R.xh x) := by
  have e1 : R.p1.Kb R.L N a y.1 (R.xh (fl R b σ x)).1 = R.p1.Kb R.L N a y.1 (R.xh x).1 :=
    Kb_congr R.p1 R.L N a (fun _ _ => rfl) (fun t ht => xh_at R.p1 R.L (x := (fl R b σ x).1) (x' := x.1) (sg_vis b ht hb σ.1 x.1))
  have e2 : R.p2.Kb R.L N a y.2 (R.xh (fl R b σ x)).2 = R.p2.Kb R.L N a y.2 (R.xh x).2 :=
    Kb_congr R.p2 R.L N a (fun _ _ => rfl) (fun t ht => xh_at R.p2 R.L (x := (fl R b σ x).2) (x' := x.2) (sg_vis b ht hb σ.2 x.2))
  unfold Row.Kb
  rw [e1, e2]
theorem LH_sym : LH R N b s T α B y = R.Ex fun x => prodTo 32 fun a =>
    if (b a).isSome then s a * R.Kb N a y (R.xh x) else sumTo T fun t => α a t * Xc R a (B t) x := by
  unfold LH
  rw [Ex_SS R b]
  congr 1; funext x
  have M := mean_SS R
  refine (W2_prod mean_sgn comm_sgn mean_sgn comm_sgn R.p1.n R.p2.n R.p1.d R.p2.d (fun a σ =>
    if (b a).isSome then s a * R.Kb N a y (R.xh (fl R b σ x)) else sumTo T fun t => α a t * Xb R a (B t) (fl R b σ x)) 32
    (fun a _ σ σ' a1 a2 => ?_)).trans (prodTo_congr fun a ha => ?_)
  · dsimp only
    split
    · next hb => rw [Kb_fl R N b y hb, Kb_fl R N b y hb]
    · apply sumTo_congr; intro t _
      have e1 : Xb1 R.p1 a (B t).1 (R.xh (fl R b σ x)).1 = Xb1 R.p1 a (B t).1 (R.xh (fl R b σ' x)).1 :=
        Xb1_congr R.p1 a (B t).1 (fun t ht => xh_at R.p1 R.L (x := (fl R b σ x).1) (x' := (fl R b σ' x).1)
          (congrArg (fun z => z * x.1 (R.p1.d * a + t)) (sg_at (vis R.p1.d b) (a1 t ht))))
      have e2 : Xb1 R.p2 a (B t).2 (R.xh (fl R b σ x)).2 = Xb1 R.p2 a (B t).2 (R.xh (fl R b σ' x)).2 :=
        Xb1_congr R.p2 a (B t).2 (fun t ht => xh_at R.p2 R.L (x := (fl R b σ x).2) (x' := (fl R b σ' x).2)
          (congrArg (fun z => z * x.2 (R.p2.d * a + t)) (sg_at (vis R.p2.d b) (a2 t ht))))
      rw [Xb_eq, Xb_eq, e1, e2]
  · show SS R _ = _
    by_cases hb : (b a).isSome = true
    · simp only [if_pos hb, Kb_fl R N b y hb]; exact M.const _
    · simp only [if_neg hb]
      rw [lin_sumTo M.toLinExp]
      apply sumTo_congr; intro t _
      rw [M.smul]; congr 1
      simp only [Xb_eq]
      unfold Xc
      rw [show (R.xh x).1 = R.p1.xh R.L x.1 from rfl, show (R.xh x).2 = R.p2.xh R.L x.2 from rfl,
        ← sgn_Xb1 R.p1 R.L b ha hb (B t).1 x.1, ← sgn_Xb1 R.p2 R.L b ha hb (B t).2 x.2, ← W2_two mean_sgn mean_sgn]
      rfl

noncomputable def Hn (a : Nat) (x : XI) : ℝ := EE R N fun y => R.Kb N a y (R.xh x) * sumTo T fun t => α a t * Kc R a (B t) y
theorem mg_blk (b : Pat) {d a t : Nat} (ht : t < d) (y y' : Nat → ℝ) :
    merge (vis d b) y y' (d * a + t) = if (b a).isSome then y (d * a + t) else y' (d * a + t) := by
  show (if vis d b (d * a + t) = true then _ else _) = _
  rw [vis_blk b ht]
theorem Kb1_mg (p : Part) (L : Rat) (N : Nat) (b : Pat) (a : Nat) (y y' x : Nat → ℝ) :
    p.Kb L N a (merge (vis p.d b) y y') x = if (b a).isSome then p.Kb L N a y x else p.Kb L N a y' x := by
  split
  · next hb => exact Kb_congr p L N a (fun t ht => by rw [mg_blk b ht, if_pos hb]) (fun _ _ => rfl)
  · next hb => exact Kb_congr p L N a (fun t ht => by rw [mg_blk b ht, if_neg hb]) (fun _ _ => rfl)
theorem Kb_mg (a : Nat) (y' x : XR) : R.Kb N a (mg R b y y') x = if (b a).isSome then R.Kb N a y x else R.Kb N a y' x := by
  show R.p1.Kb R.L N a (merge (vis R.p1.d b) y.1 y'.1) x.1 * R.p2.Kb R.L N a (merge (vis R.p2.d b) y.2 y'.2) x.2 = _
  rw [Kb1_mg, Kb1_mg]
  split <;> rfl
theorem loc_Kb (a : Nat) (x : XR) : Loc R a fun y => R.Kb N a y x := fun z z' a1 a2 => by
  have e1 := Kb_congr R.p1 R.L N a (x := x.1) a1 (fun _ _ => rfl)
  have e2 := Kb_congr R.p2 R.L N a (x := x.2) a2 (fun _ _ => rfl)
  show R.p1.Kb R.L N a z.1 x.1 * R.p2.Kb R.L N a z.2 x.2 = R.p1.Kb R.L N a z'.1 x.1 * R.p2.Kb R.L N a z'.2 x.2
  rw [e1, e2]
theorem EE_side : (EE R N fun y' => (FF R N (mg R b y y') + 1) * prodTo 32 fun a => om R b s T α B a y')
    = R.Ex fun x => prodTo 32 fun a => if (b a).isSome then s a * R.Kb N a y (R.xh x) else Hn R N T α B a x := by
  have M := mean_EE R N
  have e : ∀ y', ((FF R N (mg R b y y') + 1) * prodTo 32 fun a => om R b s T α B a y')
      = R.Ex fun x => prodTo 32 fun a => R.Kb N a (mg R b y y') (R.xh x) * om R b s T α B a y' := fun y' => by
    rw [LL_two, ← lin_mul_right (mean_Ex R).toLinExp]
    congr 1; funext x; rw [prodTo_mul]
  simp only [e]
  rw [← comm_Ex R _ _ M.toLinExp (fun x y' => prodTo 32 fun a => R.Kb N a (mg R b y y') (R.xh x) * om R b s T α B a y')]
  congr 1; funext x
  rw [EE_prod' R N (fun a y' => R.Kb N a (mg R b y y') (R.xh x) * om R b s T α B a y') (fun a _ z z' a1 a2 => by
    dsimp only
    rw [loc_om R b s T α B a z z' a1 a2, Kb_mg, Kb_mg]
    split
    · rfl
    · exact congrArg (fun q => q * om R b s T α B a z') (loc_Kb R N a (R.xh x) z z' a1 a2))]
  apply prodTo_congr; intro a _
  simp only [Kb_mg]
  unfold om
  by_cases hb : (b a).isSome = true
  · simp only [if_pos hb]; rw [M.const]; grind
  · simp only [if_neg hb]; rfl

theorem prod_ite (c : Nat → Bool) (u v : Nat → ℝ) : prodTo 32 (fun a => if c a then u a else v a)
    = prodTo 32 (fun a => if c a then u a else 1) * prodTo 32 (fun a => if c a then 1 else v a) := by
  rw [← prodTo_mul]; apply prodTo_congr; intro a _; split <;> grind
theorem fac_sub (a b c : ℝ) : a * b - a * c = a * (b - c) := by grind
theorem xh_bdd {p : Part} {L : Rat} (h : p.Ok L) {n C : Nat} {x : Nat → Int} (hx : Bdd n C x) (i : Nat) : ab (p.xh L x i) ≤ (C : ℝ) := by
  have a := HidAux.cast_bound (hx.2 i)
  have c := Part.sv_range h
  have c0 := Noise.cast_nonneg (K := ℝ) C
  have d := HidAux.div_bound (B := (C : ℝ)) (w := p.sv L) (by grind) a.1 a.2 (by have := mul_le_left c0 c.1; grind)
  unfold Part.xh
  exact ab_le d.2 (by have := d.1; grind)
theorem Kb_bdd {p : Part} {L : Rat} (h : p.Ok L) (C : Nat) : ∃ K : ℝ, 0 ≤ K ∧ Ev fun N => ∀ n a y x, Bdd n C x → p.Kb L N a y (p.xh L x) ≤ K := by
  obtain ⟨K, k0, k⟩ := Part.ker_bound h (C : ℝ)
  refine ⟨K ^ p.d, pow_nonneg' k0 _, k.mono fun N hN n a y x hx => ?_⟩
  exact HidAux.prod_le_pow p.d _ (fun t _ => ⟨Std.le_of_lt (Part.ker_pos h ((p.gr L).pos N) _ _ _), hN _ _ (xh_bdd h hx _)⟩)
theorem lim_ab {x : Nat → ℝ} {c : ℝ} (h : IsLim x c) : IsLim (fun N => ab (c - x N)) 0 := fun ε hε => by
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  have a := hN n hn
  have c0 := ab_nonneg (c - x n)
  have c1 : ab (c - x n) ≤ ε := ab_le a.2 (by grind)
  constructor <;> grind

variable {R}
theorem hidden (h1 : R.p1.Ok R.L) (h2 : R.p2.Ok R.L) (b : Pat) (s : Nat → ℝ) (T : Nat) (α : Nat → Nat → ℝ) (B : Nat → XR) {ε : ℝ} (hε : 0 < ε) :
    Ev fun N => ∀ y, ab (LH R N b s T α B y - EE R N fun y' => (FF R N (mg R b y y') + 1) * prodTo 32 fun a => om R b s T α B a y') ≤ ε := by
  obtain ⟨K1, k1, e1⟩ := Kb_bdd h1 (R.p1.n * R.p1.zb)
  obtain ⟨K2, k2, e2⟩ := Kb_bdd h2 (R.p2.n * R.p2.zb)
  have M := mean_Ex R
  have l1 : ∀ x, IsLim (fun N => ab (prodTo 32 (fun a => if (b a).isSome then 1 else sumTo T fun t => α a t * Xc R a (B t) x)
      - prodTo 32 (fun a => if (b a).isSome then 1 else Hn R N T α B a x))) 0 := fun x =>
    lim_ab (lim_prodTo 32 (fun a ha => by
      by_cases hb : (b a).isSome = true
      · simp only [if_pos hb]; exact IsLim.const 1
      · simp only [if_neg hb]; exact lim_hid h1 h2 ha T (α a) B x))
  have l2 := IsLim.smul (prodTo 32 fun a => if (b a).isSome then ab (s a) * (K1 * K2) else 1) (M.lim _ _ l1)
  rw [M.const, Semiring.mul_zero] at l2
  refine ((lim_ev_le l2 hε).and (e1.and e2)).mono fun N hN y => ?_
  refine Std.le_trans ?_ hN.1
  rw [LH_sym, EE_side, ← lin_sub M.toLinExp, ← M.smul]
  refine Std.le_trans ((Pos.of_mean M).ab_le _) (Ex_mono2 h1 h2 fun x x1 x2 => ?_)
  rw [prod_ite (fun a => (b a).isSome), prod_ite (fun a => (b a).isSome) _ (fun a => Hn R N T α B a x), fac_sub, ab_mul]
  apply mul_le_right (ab_nonneg _)
  rw [ab_prodTo]
  apply prodTo_le (fun _ _ => ab_nonneg _)
  intro a _
  split
  · have p1 := Std.le_of_lt (Part.Kb_pos h1 N a y.1 (R.xh x).1)
    have p2 := Std.le_of_lt (Part.Kb_pos h2 N a y.2 (R.xh x).2)
    rw [ab_mul]
    apply mul_le_left (ab_nonneg _)
    unfold Row.Kb
    rw [ab_of_nonneg (mul_nonneg' p1 p2)]
    exact Noise.mul_le_mul4 p1 (hN.2.1 _ a y.1 x.1 x1) p2 (hN.2.2 _ a y.2 x.2 x2)
  · rw [ab_of_nonneg (by grind)]; exact Std.le_refl _
end Lighter.As

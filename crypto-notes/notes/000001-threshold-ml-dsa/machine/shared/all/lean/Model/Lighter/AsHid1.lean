import Model.Lighter.AsDef
/-! Means on both grids: merges and products over attempts. -/
set_option linter.unusedSectionVars false
namespace Lighter.As
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej Rej.Asm Classical
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub Rej.EA
set_option exponentiation.threshold 500

noncomputable def W2 (E E' : (Int → ℝ) → ℝ) (n n' : Nat) (F : XI → ℝ) : ℝ := vecE E 0 n fun k => vecE E' 0 n' fun k' => F (k, k')
def mgI (vs vs' : Nat → Bool) (k k' : XI) : XI := (merge vs k.1 k'.1, merge vs' k.2 k'.2)
def LocI (d d' a : Nat) (G : XI → ℝ) : Prop := ∀ k k' : XI, (∀ t, t < d → k.1 (d * a + t) = k'.1 (d * a + t)) →
  (∀ t, t < d' → k.2 (d' * a + t) = k'.2 (d' * a + t)) → G k = G k'

section
variable {E E' : (Int → ℝ) → ℝ} (hE : Mean E) (cE : Comm E) (hE' : Mean E') (cE' : Comm E')
include hE hE'
theorem mean_W2 (n n' : Nat) : Mean (W2 E E' n n') := (mean_vecE hE 0 n).bind (mean_vecE hE' 0 n') Prod.mk
theorem W2_two (n n' : Nat) (F G : (Nat → Int) → ℝ) : W2 E E' n n' (fun k => F k.1 * G k.2) = vecE E 0 n F * vecE E' 0 n' G := by
  unfold W2
  rw [← lin_mul_right (mean_vecE hE 0 n).toLinExp]
  congr 1; funext k
  exact (mean_vecE hE' 0 n').smul (F k) G
include cE cE'
theorem W2_merge (n n' : Nat) (vs vs' : Nat → Bool) (F : XI → ℝ) :
    W2 E E' n n' (fun k => W2 E E' n n' fun k' => F (mgI vs vs' k k')) = W2 E E' n n' F := by
  unfold W2 mgI
  rw [← vecE_merge hE cE 0 n vs (fun a => vecE E' 0 n' fun b => F (a, b))]
  congr 1; funext a
  rw [cE'.vec 0 n' _ _ (mean_vecE hE 0 n).toLinExp (fun b a' => vecE E' 0 n' fun b' => F (merge vs a a', merge vs' b b'))]
  congr 1; funext a'
  exact vecE_merge hE' cE' 0 n' vs' (fun b => F (merge vs a a', b))
theorem W2_indep (n n' : Nat) (vs vs' : Nat → Bool) (F G : XI → ℝ) (hF : ∀ k k', F (mgI vs vs' k k') = F k)
    (hG : ∀ k k', G (mgI vs vs' k k') = G k') : W2 E E' n n' (fun k => F k * G k) = W2 E E' n n' F * W2 E E' n n' G := by
  have M := mean_W2 hE hE' n n'
  rw [← W2_merge hE cE hE' cE' n n' vs vs' (fun k => F k * G k), ← lin_mul_right M.toLinExp]
  congr 1; funext k
  rw [← M.smul]
  congr 1; funext k'
  rw [hF, hG]
theorem W2_prod (n n' d d' : Nat) (G : Nat → XI → ℝ) (m : Nat) (h : ∀ a, a < m → LocI d d' a (G a)) :
    W2 E E' n n' (fun k => prodTo m fun a => G a k) = prodTo m fun a => W2 E E' n n' (G a) := by
  induction m with
  | zero => simp only [prodTo_zero]; exact (mean_W2 hE hE' n n').const 1
  | succ m ih =>
    simp only [prodTo_succ]
    have lt : ∀ d a t : Nat, a < m → t < d → d * a + t < d * m := fun d a t ha ht => by
      have := Nat.mul_le_mul_left d (show a + 1 ≤ m by omega)
      rw [Nat.mul_succ] at this; omega
    rw [W2_indep hE cE hE' cE' n n' (fun i => decide (i < d * m)) (fun i => decide (i < d' * m)) _ (G m), ih (fun a ha => h a (by omega))]
    · intro k k'
      apply prodTo_congr; intro a ha
      apply h a (by omega)
      · intro t ht
        show (if decide (d * a + t < d * m) = true then _ else _) = _
        rw [if_pos (decide_eq_true (lt d a t ha ht))]
      · intro t ht
        show (if decide (d' * a + t < d' * m) = true then _ else _) = _
        rw [if_pos (decide_eq_true (lt d' a t ha ht))]
    · intro k k'
      apply h m (by omega)
      · intro t _
        show (if decide (d * m + t < d * m) = true then _ else _) = _
        rw [if_neg (by simp)]
      · intro t _
        show (if decide (d' * m + t < d' * m) = true then _ else _) = _
        rw [if_neg (by simp)]
end

theorem prod_single {m a : Nat} (ha : a < m) (c : ℝ) : prodTo m (fun j => if j = a then c else 1) = c := by
  rw [prodTo_upd ha, if_pos rfl, prodTo_congr (g := fun _ => (1 : ℝ)) (fun i _ => by
    unfold upd; split
    · rfl
    · next e => exact if_neg e), prodTo_one,
    Semiring.mul_one]
theorem one_block {E : (Int → ℝ) → ℝ} (hE : Mean E) (d : Nat) {a : Nat} (ha : a < 32) (f : Nat → Int → ℝ) :
    vecE E 0 (32 * d) (fun x => prodTo d fun t => f t (x (d * a + t))) = prodTo d fun t => E (f t) := by
  have k := HidAux.vecE_blocks hE.toLinExp 0 32 d (fun j z => if j = a then prodTo d (fun t => f t (z t)) else 1)
    (fun j z z' h => by
      split
      · exact prodTo_congr (fun t ht => by rw [h t ht])
      · rfl)
  have l : (fun x : Nat → Int => prodTo 32 fun j => if j = a then prodTo d (fun t => f t (x (d * j + t))) else 1)
      = fun x => prodTo d fun t => f t (x (d * a + t)) := by
    funext x
    rw [← prod_single ha (prodTo d fun t => f t (x (d * a + t)))]
    apply prodTo_congr; intro j _
    split
    · next e => rw [e]
    · rfl
  rw [l] at k
  rw [k, ← prod_single ha (prodTo d fun t => E (f t))]
  apply prodTo_congr; intro j _
  split
  · exact vecE_prod hE.toLinExp 0 d f
  · exact (mean_vecE hE 0 d).const 1

variable {R : Row}
theorem mean_Ex (R : Row) : Mean R.Ex := R.p1.mean_Ex.bind R.p2.mean_Ex Prod.mk
theorem comm_Ex (R : Row) : Comm R.Ex := BasicAux.comm_bind R.p1.comm_Ex R.p2.comm_Ex Prod.mk
theorem EA_W2 (R : Row) (N : Nat) : R.EA N = W2 (E1 ((R.p1.gr R.L).h N) ((R.p1.gr R.L).K N)) (E1 ((R.p2.gr R.L).h N) ((R.p2.gr R.L).K N))
    R.p1.n R.p2.n := by
  funext F; unfold Row.EA Rej.EA W2; rfl
theorem mean_EA2 (R : Row) (N : Nat) : Mean (R.EA N) := (mean_EA _ _ _).bind (mean_EA _ _ _) Prod.mk
theorem mean_EE (R : Row) (N : Nat) : Mean (EE R N) := BasicAux.mean_comp (mean_EA2 R N) (R.pt N)
theorem pt_mg (R : Row) (N : Nat) (b : Pat) (k k' : XI) :
    R.pt N (mgI (vis R.p1.d b) (vis R.p2.d b) k k') = mg R b (R.pt N k) (R.pt N k') := by
  unfold Row.pt mgI mg
  congr 1 <;> funext i <;> unfold merge Rej.pt <;> dsimp only <;> split <;> rfl
theorem EE_merge (R : Row) (N : Nat) (b : Pat) (G : XR → ℝ) : EE R N (fun y => EE R N fun y' => G (mg R b y y')) = EE R N G := by
  unfold EE
  rw [EA_W2, ← W2_merge (mean_E1 _ _) (comm_E1 _ _) (mean_E1 _ _) (comm_E1 _ _) _ _ (vis R.p1.d b) (vis R.p2.d b) (fun k => G (R.pt N k))]
  simp only [pt_mg]
theorem EA_two (R : Row) (N : Nat) (F G : (Nat → Int) → ℝ) : R.EA N (fun k => F k.1 * G k.2) = EAp R.p1 R.L N F * EAp R.p2 R.L N G := by
  rw [EA_W2, W2_two (mean_E1 _ _) (mean_E1 _ _)]
  unfold EAp Rej.EA; rfl
theorem EE_two (R : Row) (N : Nat) (F G : (Nat → ℝ) → ℝ) : EE R N (fun y => F y.1 * G y.2) = E1p R.p1 R.L N F * E1p R.p2 R.L N G :=
  EA_two R N (fun k => F (Rej.pt ((R.p1.gr R.L).h N) k)) (fun k => G (Rej.pt ((R.p2.gr R.L).h N) k))
theorem EE_prod' (R : Row) (N : Nat) (G : Nat → XR → ℝ) (h : ∀ a, a < 32 → Loc R a (G a)) :
    EE R N (fun y => prodTo 32 fun a => G a y) = prodTo 32 fun a => EE R N (G a) := by
  unfold EE
  rw [EA_W2]
  refine W2_prod (mean_E1 _ _) (comm_E1 _ _) (mean_E1 _ _) (comm_E1 _ _) _ _ R.p1.d R.p2.d (fun a k => G a (R.pt N k)) 32 (fun a ha k k' a1 a2 => ?_)
  apply h a ha
  · intro t ht
    show _ * ((k.1 _ : Int) : ℝ) = _ * ((k'.1 _ : Int) : ℝ)
    rw [a1 t ht]
  · intro t ht
    show _ * ((k.2 _ : Int) : ℝ) = _ * ((k'.2 _ : Int) : ℝ)
    rw [a2 t ht]
theorem EE_prod (_h1 : R.p1.Ok R.L) (_h2 : R.p2.Ok R.L) (N : Nat) (G : Nat → XR → ℝ) (h : ∀ a, a < 32 → Loc R a (G a)) :
    EE R N (fun y => prodTo 32 fun a => G a y) = prodTo 32 fun a => EE R N (G a) := EE_prod' R N G h
theorem Kc1_congr (p : Part) (a : Nat) (u : Nat → ℝ) {y y' : Nat → ℝ} (h : ∀ t, t < p.d → y (p.d * a + t) = y' (p.d * a + t)) :
    Kc1 p a u y = Kc1 p a u y' := prodTo_congr (fun t ht => by rw [h t ht])
theorem Kb_congr (p : Part) (L : Rat) (N a : Nat) {y y' x x' : Nat → ℝ} (h : ∀ t, t < p.d → y (p.d * a + t) = y' (p.d * a + t))
    (h' : ∀ t, t < p.d → x (p.d * a + t) = x' (p.d * a + t)) : p.Kb L N a y x = p.Kb L N a y' x' :=
  prodTo_congr (fun t ht => by rw [h t ht, h' t ht])
theorem loc_om (R : Row) (b : Pat) (s : Nat → ℝ) (T : Nat) (α : Nat → Nat → ℝ) (B : Nat → XR) (a : Nat) : Loc R a (om R b s T α B a) := by
  intro y y' a1 a2
  unfold om; split
  · rfl
  · apply sumTo_congr; intro t _
    unfold Kc; rw [Kc1_congr _ _ _ a1, Kc1_congr _ _ _ a2]
theorem Ex_two (R : Row) (F G : (Nat → Int) → ℝ) : R.Ex (fun x => F x.1 * G x.2) = R.p1.Ex F * R.p2.Ex G := by
  unfold Row.Ex
  rw [← lin_mul_right R.p1.mean_Ex.toLinExp]
  congr 1; funext k
  exact R.p2.mean_Ex.smul (F k) G
theorem LL_two (R : Row) (N : Nat) (y : XR) : FF R N y + 1 = R.Ex fun x => prodTo 32 fun a => R.Kb N a y (R.xh x) := by
  have e : FF R N y + 1 = R.p1.LL R.L N y.1 * R.p2.LL R.L N y.2 := by unfold FF; grind
  rw [e, Part.LL_eq_Kb, Part.LL_eq_Kb, ← Ex_two]
  congr 1; funext x
  rw [← prodTo_mul]; rfl
theorem Ex_mono2 (h1 : R.p1.Ok R.L) (h2 : R.p2.Ok R.L) {F G : XI → ℝ}
    (h : ∀ x : XI, Bdd R.p1.n (R.p1.n * R.p1.zb) x.1 → Bdd R.p2.n (R.p2.n * R.p2.zb) x.2 → F x ≤ G x) : R.Ex F ≤ R.Ex G :=
  Part.Ex_mono h1 (fun x hx => Part.Ex_mono h2 (fun y hy => h (x, y) hx hy))
theorem blk_div {d a t : Nat} (ht : t < d) : (d * a + t) / d = a := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht]; rfl
theorem vis_blk (b : Pat) {d a t : Nat} (ht : t < d) : vis d b (d * a + t) = (b a).isSome := by unfold vis; rw [blk_div ht]
end Lighter.As

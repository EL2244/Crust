import Model.Reject.Basic3
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

noncomputable def He (v : ℝ) : Nat → ℝ → ℝ
  | 0, _ => 1
  | 1, y => y
  | d + 2, y => y * He v (d + 1) y - ((d : ℝ) + 1) * v * He v d y

theorem He_zero (v y : ℝ) : He v 0 y = 1 := rfl
theorem WordsAux.He_one (v y : ℝ) : He v 1 y = y := rfl
theorem WordsAux.He_two (v : ℝ) (d : Nat) (y : ℝ) :
    He v (d + 2) y = y * He v (d + 1) y - ((d : ℝ) + 1) * v * He v d y := rfl
theorem WordsAux.cast_succ (d : Nat) : ((d + 1 : Nat) : ℝ) = (d : ℝ) + 1 := by
  rw [Noise.cast_add, Noise.cast_one]
open WordsAux

theorem He_succ (v : ℝ) (d : Nat) (y : ℝ) : He v (d + 1) y = y * He v d y - (d : ℝ) * v * He v (d - 1) y := by
  cases d with
  | zero => rw [He_one, He_zero, Noise.cast_zero]; grind
  | succ d => rw [He_two, cast_succ]; rfl

theorem He_neg (v : ℝ) (d : Nat) (y : ℝ) : He v d (-y) = (-1) ^ d * He v d y := by
  have key : ∀ d, He v d (-y) = (-1) ^ d * He v d y ∧ He v (d + 1) (-y) = (-1) ^ (d + 1) * He v (d + 1) y := by
    intro d
    induction d with
    | zero => rw [He_zero, He_zero, He_one, He_one]; grind
    | succ d ih =>
      refine ⟨ih.2, ?_⟩
      rw [He_two, He_two, ih.1, ih.2, Semiring.pow_succ _ (d + 1), Semiring.pow_succ _ d]
      grind
  exact (key d).1

theorem He_scale (a v : ℝ) (d : Nat) (y : ℝ) : He (a * a * v) d (a * y) = a ^ d * He v d y := by
  have key : ∀ d, He (a * a * v) d (a * y) = a ^ d * He v d y ∧
      He (a * a * v) (d + 1) (a * y) = a ^ (d + 1) * He v (d + 1) y := by
    intro d
    induction d with
    | zero => rw [He_zero, He_zero, He_one, He_one]; grind
    | succ d ih =>
      refine ⟨ih.2, ?_⟩
      rw [He_two, He_two, ih.1, ih.2, Semiring.pow_succ _ (d + 1), Semiring.pow_succ _ d]
      grind
  exact (key d).1

noncomputable def W (v : ℝ) (n : Nat) (w : List Nat) (y : Nat → ℝ) : ℝ := prodTo n (fun i => He v (w.count i) (y i))
noncomputable def poly (v : ℝ) (n m : Nat) (φ : List Nat → ℝ) (y : Nat → ℝ) : ℝ := sumVec n m (fun w => φ w * W v n w y)
def Sym (φ : List Nat → ℝ) : Prop := ∀ u u' : List Nat, u.Perm u' → φ u = φ u'
noncomputable def contr (k : Nat) (a : Nat → ℝ) (φ : List Nat → ℝ) : List Nat → ℝ :=
  fun u => sumTo k (fun j => a j * φ (j :: u))
noncomputable def hat (k : Nat) (A : Nat → Nat → ℝ) : (List Nat → ℝ) → List Nat → ℝ
  | φ, [] => φ []
  | φ, i :: w => hat k A (contr k (A i) φ) w
noncomputable def nsq (k m : Nat) (φ : List Nat → ℝ) : ℝ := sumVec k m (fun u => φ u * φ u)
def Orth (n k : Nat) (A : Nat → Nat → ℝ) : Prop :=
  ∀ j j', j < k → j' < k → sumTo n (fun i => A i j * A i j') = iv (j = j')
def Rows (n k : Nat) (A : Nat → Nat → ℝ) (x : ℝ) : Prop := ∀ i, i < n → sumTo k (fun j => A i j * A i j) ≤ x
noncomputable def tmul (n : Nat) (A : Nat → Nat → ℝ) (y : Nat → ℝ) : Nat → ℝ := fun j => sumTo n (fun i => A i j * y i)
noncomputable def parI (n : Nat) (π : Nat → Nat) (w : List Nat) : ℝ := prodTo n (fun i => iv (w.count i % 2 = π i))
noncomputable def evenI (n : Nat) (w : List Nat) : ℝ := parI n (fun _ => 0) w
def dfact : Nat → Nat
  | 0 => 1
  | r + 1 => (2 * r + 1) * dfact r

theorem WordsAux.prod_out {n i : Nat} (hi : i < n) (f g : Nat → ℝ) (h : ∀ j, j ≠ i → f j = g j) :
    prodTo n f = f i * prodTo n (upd g i 1) := by
  rw [prodTo_upd hi f]; congr 1
  apply prodTo_congr; intro j _
  by_cases e : j = i
  · rw [e, upd_self, upd_self]
  · rw [upd_ne _ _ e, upd_ne _ _ e, h j e]

theorem WordsAux.count_ne {i j : Nat} (h : j ≠ i) (w : List Nat) : (i :: w).count j = w.count j :=
  List.count_cons_of_ne (fun e => h e.symm)
theorem WordsAux.lin_vec (n m : Nat) : LinExp (fun F : List Nat → ℝ => sumVec n m F) :=
  ⟨sumVec_add n m, sumVec_mul_left n m⟩
theorem WordsAux.vec_sumTo (n m k : Nat) (F : Nat → List Nat → ℝ) :
    sumVec n m (fun w => sumTo k (fun i => F i w)) = sumTo k (fun i => sumVec n m (F i)) :=
  lin_sumTo (lin_vec n m) k F

theorem W_nil (v : ℝ) (n : Nat) (y : Nat → ℝ) : W v n [] y = 1 := prodTo_one n
theorem W_perm (v : ℝ) (n : Nat) {w w' : List Nat} (h : w.Perm w') (y : Nat → ℝ) : W v n w y = W v n w' y :=
  prodTo_congr (fun i _ => by rw [h.count_eq i])
theorem W_cons (v : ℝ) {n i : Nat} (hi : i < n) (w : List Nat) (y : Nat → ℝ) :
    W v n (i :: w) y = y i * W v n w y - (w.count i : ℝ) * v * W v n (w.erase i) y := by
  unfold W
  rw [prod_out hi (fun j => He v ((i :: w).count j) (y j)) (fun j => He v (w.count j) (y j))
      (fun j e => by rw [count_ne e]),
    prod_out hi (fun j => He v ((w.erase i).count j) (y j)) (fun j => He v (w.count j) (y j))
      (fun j e => by rw [List.count_erase_of_ne e]),
    prod_out hi (fun j => He v (w.count j) (y j)) (fun j => He v (w.count j) (y j)) (fun _ _ => rfl),
    List.count_cons_self, List.count_erase_self, He_succ]
  grind
theorem W_congr (v : ℝ) (n : Nat) (w : List Nat) {y y' : Nat → ℝ} (h : ∀ i, i < n → y i = y' i) : W v n w y = W v n w y' :=
  prodTo_congr (fun i hi => by rw [h i hi])

theorem sumVec_comm (n m n' m' : Nat) (F : List Nat → List Nat → ℝ) :
    sumVec n m (fun w => sumVec n' m' (fun w' => F w w')) = sumVec n' m' (fun w' => sumVec n m (fun w => F w w')) := by
  induction m generalizing F with
  | zero => rfl
  | succ m ih =>
    simp only [sumVec_succ]
    rw [vec_sumTo]
    exact sumTo_congr (fun x _ => ih (fun l w' => F (x :: l) w'))
theorem sumVec_append (n a b : Nat) (F : List Nat → ℝ) :
    sumVec n (a + b) F = sumVec n a (fun u => sumVec n b (fun w => F (u ++ w))) := by
  induction a generalizing F with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, sumVec_succ, sumVec_succ]
    exact sumTo_congr (fun x _ => ih (fun l => F (x :: l)))
theorem sumVec_mono {n m : Nat} {F G : List Nat → ℝ} (h : ∀ w, w.length = m → (∀ i ∈ w, i < n) → F w ≤ G w) :
    sumVec n m F ≤ sumVec n m G := sumVec_le h

theorem Sym.cons {φ : List Nat → ℝ} (h : Sym φ) (j : Nat) : Sym (fun u => φ (j :: u)) :=
  fun _ _ p => h _ _ (p.cons j)
theorem Sym.mul {φ ψ : List Nat → ℝ} (h : Sym φ) (k : Sym ψ) : Sym (fun u => φ u * ψ u) :=
  fun u u' p => by show φ u * ψ u = φ u' * ψ u'; rw [h u u' p, k u u' p]

theorem sum_count {n i : Nat} (hi : i < n) (m : Nat) {F : List Nat → ℝ} (hF : Sym F) :
    sumVec n (m + 1) (fun w => (w.count i : ℝ) * F w) = ((m : ℝ) + 1) * sumVec n m (fun w => F (i :: w)) := by
  have head : ∀ (m : Nat) (F : List Nat → ℝ), sumVec n (m + 1) (fun w => (w.count i : ℝ) * F w)
      = sumTo n (fun x => sumVec n m (fun l => (l.count i : ℝ) * F (x :: l))) + sumVec n m (fun l => F (i :: l)) := by
    intro m F
    rw [sumVec_succ, ← sumTo_single n i (fun x => if x = i then sumVec n m (fun l => F (i :: l)) else 0) hi
      (fun x _ e => if_neg e) |>.trans (if_pos rfl), ← sumTo_add]
    apply sumTo_congr; intro x _
    by_cases e : x = i
    · rw [if_pos e, ← sumVec_add, e]
      exact sumVec_congr (fun l _ _ => by rw [List.count_cons_self, cast_succ]; grind)
    · rw [if_neg e, Semiring.add_zero]
      exact sumVec_congr (fun l _ _ => by rw [count_ne (fun e' => e e'.symm)])
  induction m generalizing F with
  | zero =>
    rw [head, sumTo_eq_zero (fun x _ => by rw [sumVec_zero, List.count_nil, Noise.cast_zero]; grind), Noise.cast_zero]
    grind
  | succ m ih =>
    rw [head, sumTo_congr (fun x _ => ih (hF.cons x)), sumTo_mul_left, sumVec_succ n m, cast_succ,
      sumTo_congr (fun x _ => sumVec_congr (fun l _ _ => hF (x :: i :: l) (i :: x :: l) (List.Perm.swap i x l)))]
    grind

theorem Sym.contr {φ : List Nat → ℝ} (h : Sym φ) (k : Nat) (a : Nat → ℝ) : Sym (contr k a φ) :=
  fun u u' p => sumTo_congr (fun j _ => by rw [h _ _ (p.cons j)])
theorem WordsAux.contr_comm {φ : List Nat → ℝ} (h : Sym φ) (k : Nat) (a b : Nat → ℝ) :
    contr k a (contr k b φ) = contr k b (contr k a φ) := by
  funext u
  unfold contr
  simp only [← sumTo_mul_left]
  rw [sumTo_comm]
  exact sumTo_congr (fun j _ => sumTo_congr (fun j' _ => by rw [h _ _ (List.Perm.swap j' j u)]; grind))
theorem WordsAux.hat_cons (k : Nat) (A : Nat → Nat → ℝ) (φ : List Nat → ℝ) (i : Nat) (w : List Nat) :
    hat k A φ (i :: w) = hat k A (contr k (A i) φ) w := rfl
theorem Sym.hat {φ : List Nat → ℝ} (h : Sym φ) (k : Nat) (A : Nat → Nat → ℝ) : Sym (hat k A φ) := by
  intro u u' p
  induction p generalizing φ with
  | nil => rfl
  | cons x _ ih => exact ih (h.contr k (A x))
  | swap x y l => rw [hat_cons, hat_cons, hat_cons, hat_cons, contr_comm h]
  | trans _ _ ih1 ih2 => exact (ih1 h).trans (ih2 h)

theorem sym_parI (n : Nat) (π : Nat → Nat) : Sym (parI n π) :=
  fun _ _ p => prodTo_congr (fun i _ => by rw [p.count_eq i])
theorem parI_01 (n : Nat) (π : Nat → Nat) (w : List Nat) : parI n π w = 0 ∨ parI n π w = 1 := by
  unfold parI
  induction n with
  | zero => exact Or.inr rfl
  | succ n ih =>
    rw [prodTo_succ]
    by_cases e : w.count n % 2 = π n
    · rw [iv_true e, Semiring.mul_one]; exact ih
    · rw [iv_false e]; exact Or.inl (Semiring.mul_zero _)
theorem parI_cons {n i : Nat} (hi : i < n) (π : Nat → Nat) (hπ : π i ≤ 1) (w : List Nat) :
    parI n π (i :: w) = parI n (upd π i (1 - π i)) w := by
  unfold parI
  apply prodTo_congr; intro j _
  by_cases e : j = i
  · subst e
    rw [List.count_cons_self, upd_self]
    by_cases c : (w.count j + 1) % 2 = π j
    · rw [iv_true c, iv_true (by omega)]
    · rw [iv_false c, iv_false (by omega)]
  · rw [count_ne e, upd_ne _ _ e]
theorem evenI_cons_le {n i : Nat} (hi : i < n) (w : List Nat) :
    evenI n (i :: w) ≤ (w.count i : ℝ) * evenI n (w.erase i) := by
  unfold evenI parI
  rw [prod_out hi (fun j => iv ((i :: w).count j % 2 = 0)) (fun j => iv (w.count j % 2 = 0))
      (fun j e => by rw [count_ne e]),
    prod_out hi (fun j => iv ((w.erase i).count j % 2 = 0)) (fun j => iv (w.count j % 2 = 0))
      (fun j e => by rw [List.count_erase_of_ne e]),
    List.count_cons_self, List.count_erase_self]
  have r0 : (0 : ℝ) ≤ prodTo n (upd (fun j => (iv (w.count j % 2 = 0) : ℝ)) i 1) := prodTo_nonneg (fun j _ => by
    by_cases e : j = i
    · rw [e, upd_self]; grind
    · rw [upd_ne _ _ e]; exact Noise.iv_nonneg _)
  generalize prodTo n _ = R at *
  by_cases c : (w.count i + 1) % 2 = 0
  · have c1 : (1 : ℝ) ≤ (w.count i : ℝ) := by
      have := Noise.cast_le (K := ℝ) (show 1 ≤ w.count i by omega); rwa [Noise.cast_one] at this
    rw [iv_true c, iv_true (show (w.count i - 1) % 2 = 0 by omega)]
    have := mul_le_right r0 c1
    grind
  · rw [iv_false c, Semiring.zero_mul]
    exact mul_nonneg' (Noise.cast_nonneg _) (mul_nonneg' (Noise.iv_nonneg _) r0)

theorem hat_sumTo (k : Nat) (A : Nat → Nat → ℝ) (m : Nat) (c : Nat → ℝ) (φ : Nat → List Nat → ℝ) (w : List Nat) :
    hat k A (fun u => sumTo m (fun t => c t * φ t u)) w = sumTo m (fun t => c t * hat k A (φ t) w) := by
  induction w generalizing φ with
  | nil => rfl
  | cons i w ih =>
    simp only [hat_cons]
    rw [← ih]; congr 1; funext u
    unfold contr
    simp only [← sumTo_mul_left]
    rw [sumTo_comm]
    exact sumTo_congr (fun t _ => sumTo_congr (fun j _ => by grind))
theorem WordsAux.hat_smul (k : Nat) (A : Nat → Nat → ℝ) (c : ℝ) (φ : List Nat → ℝ) (w : List Nat) :
    hat k A (fun u => c * φ u) w = c * hat k A φ w := by
  have := hat_sumTo k A 1 (fun _ => c) (fun _ => φ) w
  have z : ∀ a : ℝ, 0 + a = a := fun a => by grind
  simp only [sumTo_succ, sumTo_zero, z] at this
  exact this
theorem hat_sign (n k : Nat) (A : Nat → Nat → ℝ) (o : Nat → ℝ) (φ : List Nat → ℝ) {w : List Nat} (hw : ∀ i ∈ w, i < n) :
    hat k (fun i j => o i * A i j) φ w = prodTo n (fun i => o i ^ w.count i) * hat k A φ w := by
  induction w generalizing φ with
  | nil =>
    rw [prodTo_congr (g := fun _ => 1) (fun i _ => by rw [List.count_nil, Semiring.pow_zero]), prodTo_one, Semiring.one_mul]
    rfl
  | cons i w ih =>
    have hi := hw i (List.mem_cons_self ..)
    have e : contr k (fun j => o i * A i j) φ = fun u => o i * contr k (A i) φ u := by
      funext u; unfold contr; rw [← sumTo_mul_left]; exact sumTo_congr (fun j _ => by grind)
    rw [hat_cons, hat_cons, ih _ (fun j hj => hw j (List.mem_cons_of_mem _ hj)), e, hat_smul,
      prod_out hi (fun j => o j ^ (i :: w).count j) (fun j => o j ^ w.count j) (fun j e => by rw [count_ne e]),
      prod_out hi (fun j => o j ^ w.count j) (fun j => o j ^ w.count j) (fun _ _ => rfl),
      List.count_cons_self, Semiring.pow_succ]
    grind
theorem WordsAux.neg_one_pow (c : Nat) : ((-1 : ℝ)) ^ c = if c % 2 = 0 then 1 else -1 := by
  induction c with
  | zero => rw [Semiring.pow_zero, if_pos rfl]
  | succ c ih =>
    rw [Semiring.pow_succ, ih]
    by_cases e : c % 2 = 0
    · rw [if_pos e, if_neg (by omega)]; grind
    · rw [if_neg e, if_pos (by omega)]; grind
theorem sgnE_count (n : Nat) (w : List Nat) :
    sgnE n (fun o => prodTo n (fun i => ((o i : Int) : ℝ) ^ w.count i)) = evenI n w := by
  unfold sgnE evenI parI
  rw [vecE_prod mean_sgn.toLinExp 0 n (fun i a => ((a : Int) : ℝ) ^ w.count i)]
  apply prodTo_congr; intro i _
  show (((1 : Int) : ℝ) ^ w.count i + ((-1 : Int) : ℝ) ^ w.count i) / 2 = iv (w.count i % 2 = 0)
  rw [Ring.intCast_neg, Ring.intCast_one, Semiring.one_pow, neg_one_pow]
  by_cases e : w.count i % 2 = 0
  · rw [if_pos e, iv_true e]; grind
  · rw [if_neg e, iv_false e]; grind

theorem nsq_nonneg (k m : Nat) (φ : List Nat → ℝ) : 0 ≤ nsq k m φ := sumVec_nonneg (fun _ => sq_nn _)
theorem WordsAux.nsq_succ (k m : Nat) (φ : List Nat → ℝ) :
    nsq k (m + 1) φ = sumVec k m (fun u => sumTo k (fun j => φ (j :: u) * φ (j :: u))) := by
  rw [vec_sumTo]; rfl
theorem nsq_contr (k m : Nat) (a : Nat → ℝ) (φ : List Nat → ℝ) :
    nsq k m (contr k a φ) ≤ sumTo k (fun j => a j * a j) * nsq k (m + 1) φ := by
  rw [nsq_succ, ← sumVec_mul_left]
  exact sumVec_le (fun u _ _ => (pos_sumTo k).cs_sq a (fun j => φ (j :: u)))
theorem WordsAux.orth_sum {n k : Nat} {A : Nat → Nat → ℝ} (hA : Orth n k A) (X : Nat → Nat → ℝ) :
    sumTo n (fun i => sumTo k (fun j' => A i j' * sumTo k (fun j => A i j * X j j'))) = sumTo k (fun j => X j j) := by
  simp only [← sumTo_mul_left]
  rw [sumTo_comm]
  apply sumTo_congr; intro j' hj'
  rw [sumTo_comm, sumTo_congr (g := fun j => iv (j' = j) * X j j') (fun j hj => by
    rw [← hA j' j hj' hj, ← sumTo_mul_right]; exact sumTo_congr (fun i _ => by grind)),
    sumTo_single k j' _ hj' (fun j _ e => by rw [iv_false (fun e' => e e'.symm), Semiring.zero_mul]), iv_true rfl,
    Semiring.one_mul]
theorem nsq_contr_sum {n k : Nat} {A : Nat → Nat → ℝ} (hA : Orth n k A) (m : Nat) (φ : List Nat → ℝ) :
    sumTo n (fun i => nsq k m (contr k (A i) φ)) = nsq k (m + 1) φ := by
  rw [nsq_succ]
  unfold nsq
  rw [← vec_sumTo]
  apply sumVec_congr; intro u _ _
  rw [← orth_sum hA (fun j j' => φ (j :: u) * φ (j' :: u))]
  apply sumTo_congr; intro i _
  unfold contr
  rw [← sumTo_mul_left]
  apply sumTo_congr; intro j' _
  rw [← sumTo_mul_right, ← sumTo_mul_left]
  exact sumTo_congr (fun j _ => by grind)

end Rej

import Model.Lighter.Model
import Model.Reject.NumL
/-! Plain facts on one part (proofs of the statements of Model/Lighter/Part.lean). -/
set_option linter.unusedSectionVars false
namespace Lighter.Part.Pa
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
open Skel
open Rej.ModelAux (dpos cast_si tmul_mul norm_mul)
variable {p : Part} {L : Rat}

theorem mean_bE : Mean LawsA.bE := by
  have := BasicAux.mean_comp mean_bit (fun a : Int => decide (a = 1))
  exact this
theorem mean_En (p : Part) : Mean p.En := BasicAux.mean_comp (mean_vecE mean_bE false p.signs) p.entry
theorem comm_En (p : Part) : Comm p.En := fun β E' h F => LawsA.comm_bE.vec false p.signs β E' h fun b y => F (p.entry b) y
theorem mean_Ex (p : Part) : Mean p.Ex := (mean_vecE (mean_En p) 0 p.n).bind (mean_sgnE p.n) fun z o => p.mixed o z
theorem comm_Ex (p : Part) : Comm p.Ex := BasicAux.comm_bind ((comm_En p).vec 0 p.n) (comm_sgn.vec 0 p.n) fun z o => p.mixed o z
theorem vec_pos {α : Type} {E : (α → ℝ) → ℝ} (h : ∀ F : α → ℝ, (∀ x, 0 < F x) → 0 < E F) (a₀ : α) (n : Nat) :
    ∀ F : (Nat → α) → ℝ, (∀ x, 0 < F x) → 0 < vecE E a₀ n F := by
  induction n with
  | zero => intro F hF; rw [BasicAux.vecE_zero]; exact hF _
  | succ n ih => intro F hF; rw [BasicAux.vecE_succ]; exact h _ fun a => ih _ fun x => hF _
theorem Ex_pos (p : Part) {F : (Nat → Int) → ℝ} (h : ∀ x, 0 < F x) : 0 < p.Ex F :=
  vec_pos (E := p.En) (fun F hF => vec_pos (E := LawsA.bE) (fun G hG => by
      have := hG false; have := hG true; unfold LawsA.bE; grind) false _ _ fun _ => hF _) 0 _ _
    fun _ => vec_pos (E := sgnR) (fun G hG => by have := hG 1; have := hG (-1); unfold sgnR; grind) 0 _ _ fun _ => h _

unseal sumTo
theorem abs_sum (n : Nat) (f : Nat → Int) : (sumTo n f).natAbs ≤ sumTo n fun i => (f i).natAbs := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [Num.nsum_succ, sumTo_succ]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_right ih _)
theorem nsum_le {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) : sumTo n f ≤ sumTo n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => rw [Num.nsum_succ, Num.nsum_succ]; exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))
theorem nsum_add (n : Nat) (f g : Nat → Nat) : sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Num.nsum_succ, Num.nsum_succ, Num.nsum_succ, ih]; omega
theorem nsum_comm (n m : Nat) (f : Nat → Nat → Nat) : sumTo n (fun i => sumTo m (f i)) = sumTo m fun j => sumTo n fun i => f i j := by
  induction m with
  | zero =>
    show sumTo n (fun _ => 0) = 0
    induction n with
    | zero => rfl
    | succ n ih => rw [Num.nsum_succ, ih]
  | succ m ih => rw [Num.nsum_succ, ← ih, ← nsum_add]; rfl
theorem nsum_succ' (n : Nat) (f : Nat → Nat) : sumTo (n + 1) f = f 0 + sumTo n fun i => f (i + 1) := by
  induction n with
  | zero => show 0 + f 0 = f 0 + 0; omega
  | succ n ih => rw [Num.nsum_succ, ih, Num.nsum_succ]; omega
theorem list_sum {α : Type} (a₀ : α) (g : α → Nat) (h0 : g a₀ = 0) (l : List α) : ∀ n, sumTo n (fun i => g (l.getD i a₀)) ≤ (l.map g).sum := by
  induction l with
  | nil => intro n; induction n with
    | zero => exact Nat.le_refl 0
    | succ n ih => rw [Num.nsum_succ]; simp only [List.getD_nil, h0] at *; omega
  | cons a l ih => intro n; cases n with
    | zero => exact Nat.zero_le _
    | succ n => rw [nsum_succ', List.map_cons, List.sum_cons]; exact Nat.add_le_add_left (ih n) _
seal sumTo
theorem sgn_abs (b : Bool) : (E2E.sgn b).natAbs = 1 := by cases b <;> rfl
theorem entry_le (p : Part) (b : Nat → Bool) : (p.entry b).natAbs ≤ p.zb := by
  have a : (sumTo p.a.length fun i => E2E.sgn (b i) * (p.a.getD i 0 + sumTo p.rows.length fun e =>
      (p.rows.getD e []).getD i 0 * E2E.sgn (b (p.a.length + e)))).natAbs
      ≤ (p.a.map Int.natAbs).sum + (p.rows.map fun r => (r.map Int.natAbs).sum).sum := by
    refine Nat.le_trans (abs_sum _ _) (Nat.le_trans (nsum_le (g := fun i => (p.a.getD i 0).natAbs +
      sumTo p.rows.length fun e => ((p.rows.getD e []).getD i 0).natAbs) fun i _ => ?_) ?_)
    · rw [Int.natAbs_mul, sgn_abs, Nat.one_mul]
      refine Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left (Nat.le_trans (abs_sum _ _) (nsum_le fun e _ => ?_)) _)
      rw [Int.natAbs_mul, sgn_abs, Nat.mul_one]; exact Nat.le_refl _
    · rw [nsum_add, nsum_comm]
      refine Nat.add_le_add (list_sum 0 Int.natAbs rfl _ _) (Nat.le_trans (nsum_le fun e _ => list_sum 0 Int.natAbs rfl _ _) ?_)
      exact list_sum [] (fun r : List Int => (r.map Int.natAbs).sum) rfl _ _
  unfold entry zb
  generalize (sumTo p.a.length fun i => E2E.sgn (b i) * (p.a.getD i 0 + sumTo p.rows.length fun e =>
      (p.rows.getD e []).getD i 0 * E2E.sgn (b (p.a.length + e)))) = x at *
  generalize (p.a.map Int.natAbs).sum + _ = S at *
  generalize p.den = d
  cases d with
  | zero => simp
  | succ d =>
    have h1 := Int.ediv_mul_add_emod x ((d + 1 : Nat) : Int)
    have h2 := Int.emod_nonneg x (b := ((d + 1 : Nat) : Int)) (by omega)
    have h3 := Int.emod_lt_of_pos x (b := ((d + 1 : Nat) : Int)) (by omega)
    have h4 := Nat.div_add_mod S (d + 1)
    have h5 := Nat.mod_lt S (show d + 1 > 0 by omega)
    generalize x / ((d + 1 : Nat) : Int) = y at *
    generalize S / (d + 1) = s at *
    apply Nat.le_of_not_lt; intro hlt
    have h6 : (s + 2) * (d + 1) ≤ y.natAbs * (d + 1) := Nat.mul_le_mul_right _ hlt
    have h7 : (y * ((d + 1 : Nat) : Int)).natAbs = y.natAbs * (d + 1) := by rw [Int.natAbs_mul]; rfl
    rw [Nat.add_mul, Nat.mul_comm s] at h6
    omega
theorem En_mono (p : Part) {F G : Int → ℝ} (h : ∀ e : Int, e.natAbs ≤ p.zb → F e ≤ G e) : p.En F ≤ p.En G :=
  (mean_vecE mean_bE false p.signs).mono _ _ fun b => h _ (entry_le p b)
theorem vec_not (k n : Nat) (hk : k ≤ n) (F : (Nat → Bool) → ℝ) :
    vecE LawsA.bE false n (fun b => F fun i => if i < k then !b i else b i) = vecE LawsA.bE false n F := by
  induction n generalizing k F with
  | zero =>
    rw [BasicAux.vecE_zero, BasicAux.vecE_zero]; congr 1; funext i; rw [if_neg (by omega)]
  | succ n ih =>
    cases k with
    | zero => congr 1
    | succ k =>
      rw [BasicAux.vecE_succ, BasicAux.vecE_succ]
      have e : ∀ a, vecE LawsA.bE false n (fun x => F fun i => if i < k + 1 then !BasicAux.vc a x i else BasicAux.vc a x i)
          = vecE LawsA.bE false n fun x => F (BasicAux.vc (!a) x) := fun a => by
        rw [← ih k (by omega) fun x => F (BasicAux.vc (!a) x)]
        congr 1; funext x; congr 1; funext i
        cases i with
        | zero => rw [if_pos (by omega)]; rfl
        | succ i => show (if i + 1 < k + 1 then !x i else x i) = if i < k then !x i else x i; simp
      rw [funext e]; unfold LawsA.bE; simp only [Bool.not_false, Bool.not_true]; grind
theorem En_neg (h : p.Ok L) (F : Int → ℝ) : p.En (fun e => F (-e)) = p.En F := by
  unfold En
  rw [← vec_not p.a.length p.signs (Nat.le_add_right _ _) fun b => F (p.entry b)]
  congr 1; funext b; rw [h.sym]
theorem mix_sign (p : Part) (i j : Nat) : p.mix i j = 1 ∨ p.mix i j = -1 := by
  unfold mix Had.pm Had.sgnN
  generalize p.core.getD _ 0 / _ = u
  have : u % 2 = 0 ∨ u % 2 = 1 := by omega
  rcases this with e | e <;> rw [e] <;> split <;> simp
theorem Ex_mono (p : Part) {F G : (Nat → Int) → ℝ} (h : ∀ x, Bdd p.n (p.n * p.zb) x → F x ≤ G x) : p.Ex F ≤ p.Ex G := by
  unfold Ex
  apply vecE_mono_supp (fun e : Int => e.natAbs ≤ p.zb) (fun _ _ => En_mono p); intro e he _
  apply vecE_mono_supp IsSign sgnR_mono; intro o ho ho'
  apply h
  refine ⟨fun i hi => by rw [mixed, ho' i hi, Int.zero_mul], fun i => ?_⟩
  by_cases hi : i < p.n
  · have b := sumTo_abs_le (n := p.n) (f := fun l => p.mix i l * e l) (b := p.zb) (fun l hl => by
      have := he l hl
      rcases mix_sign p i l with e | e <;> rw [e] <;> omega)
    rw [mixed]
    rw [← Int.natCast_mul] at b
    rcases ho i hi with e | e <;> rw [e] <;> omega
  · rw [mixed, ho' i (by omega), Int.zero_mul]; exact Nat.zero_le _
theorem Ex_flip (p : Part) (σ : Nat → Int) (hσ : ∀ i, IsSign (σ i)) (F : (Nat → Int) → ℝ) : p.Ex (fun x => F fun i => σ i * x i) = p.Ex F := by
  unfold Ex
  congr 1; funext e
  rw [← sgnE_flip p.n σ hσ (fun o => F (p.mixed o e))]
  congr 1; funext o
  refine congrArg F (funext fun i => ?_)
  unfold mixed; rw [Int.mul_assoc]
theorem draws_E {α : Type} {d : Dist α} {E : (α → ℝ) → ℝ} (h : ∀ g, ofRat (d.E g) = E fun a => ofRat (g a)) (a₀ : α) (n : Nat)
    (g : (Nat → α) → Rat) : ofRat ((E2E.draws d a₀ n).E g) = vecE E a₀ n fun b => ofRat (g b) := by
  unfold E2E.draws
  induction n generalizing g with
  | zero => rw [BasicAux.vecE_zero]; exact congrArg ofRat (Dist.E_pure _ _)
  | succ n ih =>
    rw [prodF_range_succ, ih, vecE_snoc]
    congr 1; funext x
    exact h _
theorem entryLaw_E (p : Part) (g : Int → Rat) : ofRat (p.entryLaw.E g) = p.En fun e => ofRat (g e) := by
  rw [entryLaw, Dist.E_map, LawsA.draws_E]; rfl
theorem law_E (p : Part) (g : (Nat → Int) → Rat) : ofRat (p.law.E g) = p.Ex fun x => ofRat (g x) := by
  rw [law, Dist.E_bind, draws_E (entryLaw_E p), Ex]
  congr 1; funext z
  rw [Dist.E_map, draws_E (E := sgnR) (fun g => by rw [Dist.E_map, LawsA.fairBit_E, ← LawsA.bE_sgn])]; rfl
theorem cut_ct (p : Part) (L : Rat) (M : Nat) : Cut (p.ct L M) M :=
  ⟨by rw [ct, if_neg (by omega)], fun d hd => by rw [ct, if_neg (by omega)]⟩
theorem LL_eq_Kb (p : Part) (L : Rat) (N : Nat) (y : Nat → ℝ) : p.LL L N y = p.Ex fun x => prodTo 32 fun a => p.Kb L N a y (p.xh L x) := by
  unfold LL; congr 1; funext x
  exact prodTo_mul_index 32 p.d _
end Lighter.Part.Pa

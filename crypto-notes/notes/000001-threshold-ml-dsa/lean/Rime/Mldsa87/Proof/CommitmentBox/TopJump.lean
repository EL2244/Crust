import Rime.Mldsa87.Proof.CommitmentBox.TopBase
open Rime.Lemmas.Binding Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Tokens
open Classical Finset Function Common
open Shared.Games
open scoped ENNReal
open Rime.Lemmas.GadgetBinding (piPMF prodPMF)
open Rime.Lemmas.Binding (Ex ind Ex_bind Ex_map Ex_pure Ex_comm Ex_mono Ex_sum Ex_const Ex_mul_left Ex_le_const Ex_add Ex_prod)
variable {ρ : Row} {n : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (G : Given) (gaps : Gaps) (mixes : Mixes)
  (O : Opener ρ Cn) (w : Tok.Widths ρ) (B : Caller ρ n) (hS : ρ.Sizes) (hO : O.Ok)
open Rime.Lemmas.OneRound.Lat (gapOne atColumn joined)
local notation "H" => Tok.hop O.gad w (setup O B)
def runOf (M : ℕ) (pre : Mat → Vec 8 Fq → PMF (Cast ρ n)) (A : Mat) (y : Vec 8 Fq) : ℝ≥0∞ :=
  ENNReal.ofReal (odds ((solver O M pre).run B (A, y)))
theorem gaps_sum {ι : Type} [Fintype ι] (V₁ V₂ : ℝ) (test : ι → Mat → (Fin ρ.m → Vec 8 Fq) → ℝ≥0∞) (s : ι → ℝ) :
    ∑ k, s k * Tok.gaps V₁ V₂ (test k) = ∑ x : ι × Fin ρ.m, s x.1 *
      gapOne (unif Mat) (gauss₂ √V₁ √V₂) image (atColumn (gauss₂ √V₁ √V₂) image (test x.1) x.2) := by
  simp only [Tok.gaps, mul_sum, Fintype.sum_prod_type]
theorem card_abs_one (ι : Type) [Fintype ι] : ∑ _x : ι, |(1 : ℝ)| = Fintype.card ι := by simp
theorem cols_flip (θ : Fin n) (i : Fin ρ.m) (A : Mat) (y : Vec 8 Fq) : ∀ c ∈ (cols O θ i A y).support, c.flip = false := by
  unfold cols; exact flip_bind _ _ fun D => flip_map _ _ fun _ => rfl
theorem never_flip (b : Bool) (θ : Fin n) (i : Fin ρ.m) (A : Mat) (y : Vec 8 Fq) :
    ∀ c ∈ (never O b θ i A y).support, c.flip = false := by
  unfold never; exact flip_bind _ _ fun D => flip_bind _ _ fun κ => flip_map _ _ fun _ => rfl
theorem mates_flip (b : Bool) (θ θ' : Fin n) (i : Fin ρ.m) (A : Mat) (y : Vec 8 Fq) :
    ∀ c ∈ (mates O w b θ θ' i A y).support, c.flip = false := by
  unfold mates; exact flip_bind _ _ fun D => flip_bind _ _ fun κ => flip_bind _ _ fun R => flip_bind _ _ fun R' =>
    flip_map _ _ fun _ => rfl
theorem marks_flip (z : ℕ) (b : Bool) (i : Fin ρ.m) (A : Mat) (y : Vec 8 Fq) :
    ∀ c ∈ (marks (n := n) O w z b i A y).support, c.flip = false := by
  unfold marks; exact flip_bind _ _ fun y => flip_bind _ _ fun κ => flip_bind _ _ fun sh => flip_bind _ _ fun q =>
    flip_bind _ _ fun p => flip_map _ _ fun _ => rfl
include G gaps mixes hS hO
theorem termU : max 0 (∑ θ, Tok.gaps ρ.vc1 ρ.vc2 fun A => (H).testU A θ) ≤ advU O B := by
  have e := gaps_sum (ι := Fin n) ρ.vc1 ρ.vc2 (fun θ A => (H).testU A θ) fun _ => 1
  simp only [one_mul] at e
  rw [e]
  have g (x : Fin n × Fin ρ.m) : atColumn (gauss₂ √ρ.vc1 √ρ.vc2) image (fun A => (H).testU A x.1) x.2 =
      runOf O B 0 (cols O x.1 x.2) := funext fun A => funext fun y => (gaps ρ n Cn O w B hS hO A y false x.1 x.2).1
  simp only [g]
  let L := solver (n := n) O 0 (mixed univ (fun _ => (1 : ℝ)) fun x : Fin n × Fin ρ.m => cols O x.1 x.2)
  have hm := mixes ρ n Cn O w B hS hO (Fin n × Fin ρ.m) univ (fun _ => 1) 0 (fun x => cols O x.1 x.2)
  have key : |∑ x : Fin n × Fin ρ.m, (1 : ℝ) * gapOne (unif Mat) (gauss₂ √ρ.vc1 √ρ.vc2) image (runOf O B 0 (cols O x.1 x.2))| ≤
      (∑ _x : Fin n × Fin ρ.m, |(1 : ℝ)|) * mlwe ρ.vc1 ρ.vc2 (L.run B) :=
    sum_gap_le G univ _ _ _ _ (fun _ _ _ => odds_le_one _) _ fun hs A y => hm A y (fun x A y => cols_flip O x.1 x.2 A y) hs
  have hadv : advU O B = (n : ℝ) * ρ.m * mlwe ρ.vc1 ρ.vc2 (L.run B) := rfl
  simp only [one_mul, card_abs_one, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at key
  rw [hadv]
  exact max_le (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (abs_nonneg _)) ((le_abs_self _).trans key)
theorem termN : max 0 (∑ θ, (Tok.gaps ρ.vc1 ρ.vc2 (fun A D => Lemmas.Binding.Ex (sides ρ n) fun κ => (H).testN A false θ κ D) -
    Tok.gaps ρ.vc1 ρ.vc2 (fun A D => Lemmas.Binding.Ex (sides ρ n) fun κ => (H).testN A true θ κ D))) ≤ advN O B := by
  let f (x : Bool × Fin n × Fin ρ.m) := gapOne (unif Mat) (gauss₂ √ρ.vc1 √ρ.vc2) image (runOf O B 0 (never O x.1 x.2.1 x.2.2))
  have g (b : Bool) (θ : Fin n) (i : Fin ρ.m) : atColumn (gauss₂ √ρ.vc1 √ρ.vc2) image
      (fun A D => Lemmas.Binding.Ex (sides ρ n) fun κ => (H).testN A b θ κ D) i = runOf O B 0 (never O b θ i) :=
    funext fun A => funext fun y => (gaps ρ n Cn O w B hS hO A y b θ i).2.1
  have e : ∑ θ, (Tok.gaps ρ.vc1 ρ.vc2 (fun A D => Lemmas.Binding.Ex (sides ρ n) fun κ => (H).testN A false θ κ D) -
      Tok.gaps ρ.vc1 ρ.vc2 (fun A D => Lemmas.Binding.Ex (sides ρ n) fun κ => (H).testN A true θ κ D)) =
      ∑ x : Bool × Fin n × Fin ρ.m, (if x.1 then -1 else 1) * f x := by
    simp only [Tok.gaps, g, f, Fintype.sum_prod_type, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false,
      neg_one_mul, one_mul, sum_neg_distrib, sum_sub_distrib]
    ring
  let L := solver (n := n) O 0 (mixed univ (fun x => if x.1 then (-1 : ℝ) else 1) fun x : Bool × Fin n × Fin ρ.m =>
    never O x.1 x.2.1 x.2.2)
  have hm := mixes ρ n Cn O w B hS hO (Bool × Fin n × Fin ρ.m) univ (fun x => if x.1 then (-1 : ℝ) else 1) 0
    (fun x => never O x.1 x.2.1 x.2.2)
  have key := sum_gap_le G univ (fun x : Bool × Fin n × Fin ρ.m => if x.1 then (-1 : ℝ) else 1) ρ.vc1 ρ.vc2
    (fun x => runOf O B 0 (never O x.1 x.2.1 x.2.2)) (fun _ _ _ => odds_le_one _) (L.run B)
    fun hs A y => hm A y (fun x A y => never_flip O x.1 x.2.1 x.2.2 A y) hs
  have c : ∑ x : Bool × Fin n × Fin ρ.m, |(if x.1 then (-1 : ℝ) else 1)| = 2 * n * ρ.m := by
    have one : ∀ x : Bool × Fin n × Fin ρ.m, |(if x.1 then (-1 : ℝ) else 1)| = 1 := fun x => by split_ifs <;> simp
    simp only [one, sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  have hadv : advN O B = 2 * (n : ℝ) * ρ.m * mlwe ρ.vc1 ρ.vc2 (L.run B) := rfl
  rw [e, hadv, ← c]
  exact max_le (mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)) ((le_abs_self _).trans key)
theorem termS (b : Bool) : |∑ θ, ∑ θ', Tok.gaps w.one.P w.two.P (fun A D => Lemmas.Binding.Ex (sides ρ n) fun κ => (H).testS A b θ θ' κ D)| ≤
    n ^ 2 * ρ.m * mlwe w.one.P w.two.P ((toMates n O w b).run B) := by
  let f (x : Fin n × Fin n × Fin ρ.m) := gapOne (unif Mat) (gauss₂ √w.one.P √w.two.P) image
    (runOf O B 0 (mates O w b x.1 x.2.1 x.2.2))
  have g (θ θ' : Fin n) (i : Fin ρ.m) : atColumn (gauss₂ √w.one.P √w.two.P) image
      (fun A D => Lemmas.Binding.Ex (sides ρ n) fun κ => (H).testS A b θ θ' κ D) i = runOf O B 0 (mates O w b θ θ' i) :=
    funext fun A => funext fun y => (gaps ρ n Cn O w B hS hO A y b θ i).2.2.1 θ'
  have e : ∑ θ, ∑ θ', Tok.gaps w.one.P w.two.P (fun A D => Lemmas.Binding.Ex (sides ρ n) fun κ => (H).testS A b θ θ' κ D) =
      ∑ x : Fin n × Fin n × Fin ρ.m, (1 : ℝ) * f x := by
    simp only [Tok.gaps, g, f, Fintype.sum_prod_type, one_mul]
  let L := solver (n := n) O 0 (mixed univ (fun _ => (1 : ℝ)) fun x : Fin n × Fin n × Fin ρ.m => mates O w b x.1 x.2.1 x.2.2)
  have hm := mixes ρ n Cn O w B hS hO (Fin n × Fin n × Fin ρ.m) univ (fun _ => 1) 0 (fun x => mates O w b x.1 x.2.1 x.2.2)
  have key := sum_gap_le G univ (fun _ : Fin n × Fin n × Fin ρ.m => (1 : ℝ)) w.one.P w.two.P
    (fun x => runOf O B 0 (mates O w b x.1 x.2.1 x.2.2)) (fun _ _ _ => odds_le_one _) (L.run B)
    fun hs A y => hm A y (fun x A y => mates_flip O w b x.1 x.2.1 x.2.2 A y) hs
  have hadv : mlwe w.one.P w.two.P ((toMates n O w b).run B) = mlwe w.one.P w.two.P (L.run B) := rfl
  rw [e, hadv]
  refine key.trans (le_of_eq ?_)
  simp only [card_abs_one, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
theorem termA (hn : 1 ≤ n) (r : Rates) (hr : ∀ j ∈ r.I, r.z j ≤ r.M + 1) :
    max 0 (∑ j ∈ r.I, r.u j * (Tok.gaps w.one.Z w.two.Z (fun A y => Lemmas.Binding.Ex (sides ρ n) fun κ =>
      (H).testA A (r.rate j) κ (Tok.lift O.gad w false A y)) - Tok.gaps w.one.Z w.two.Z (fun A y =>
        Lemmas.Binding.Ex (sides ρ n) fun κ => (H).testA A (r.rate j) κ (Tok.lift O.gad w true A y)))) ≤ advA O w r B := by
  let x (c : ℕ × Bool × Fin ρ.m) : ℝ := if c.2.1 then -r.u c.1 else r.u c.1
  let f (c : ℕ × Bool × Fin ρ.m) := gapOne (unif Mat) (gauss₂ √w.one.Z √w.two.Z) image
    (runOf O B r.M (marks (n := n) O w (r.z c.1) c.2.1 c.2.2))
  have g (j : ℕ) (hj : j ∈ r.I) (b : Bool) (i : Fin ρ.m) : atColumn (gauss₂ √w.one.Z √w.two.Z) image
      (fun A y => Lemmas.Binding.Ex (sides ρ n) fun κ => (H).testA A (r.rate j) κ (Tok.lift O.gad w b A y)) i =
        runOf O B r.M (marks (n := n) O w (r.z j) b i) :=
    funext fun A => funext fun y => (gaps ρ n Cn O w B hS hO A y b ⟨0, hn⟩ i).2.2.2 r.M (r.z j) (hr j hj)
  have e : ∑ j ∈ r.I, r.u j * (Tok.gaps w.one.Z w.two.Z (fun A y => Lemmas.Binding.Ex (sides ρ n) fun κ =>
      (H).testA A (r.rate j) κ (Tok.lift O.gad w false A y)) - Tok.gaps w.one.Z w.two.Z (fun A y =>
        Lemmas.Binding.Ex (sides ρ n) fun κ => (H).testA A (r.rate j) κ (Tok.lift O.gad w true A y))) =
      ∑ c ∈ r.I ×ˢ univ, x c * f c := by
    rw [sum_product]
    refine sum_congr rfl fun j hj => ?_
    simp only [Tok.gaps, g j hj, x, f, Fintype.sum_prod_type, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false,
      mul_sum, sum_sub_distrib, neg_mul, sum_neg_distrib]
    simp only [Tok.unif, unif]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    ring
  let L := solver (n := n) O r.M (mixed (r.I ×ˢ univ) x fun c => marks O w (r.z c.1) c.2.1 c.2.2)
  have hm := mixes ρ n Cn O w B hS hO (ℕ × Bool × Fin ρ.m) (r.I ×ˢ univ) x r.M fun c => marks O w (r.z c.1) c.2.1 c.2.2
  have key := sum_gap_le G (r.I ×ˢ univ) x w.one.Z w.two.Z
    (fun c => runOf O B r.M (marks (n := n) O w (r.z c.1) c.2.1 c.2.2)) (fun _ _ _ => odds_le_one _) (L.run B)
    fun hs A y => hm A y (fun c A y => marks_flip O w (r.z c.1) c.2.1 c.2.2 A y) hs
  have c : ∑ c ∈ r.I ×ˢ univ, |x c| = r.total * (2 * ρ.m) := by
    rw [sum_product, Rates.total, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    simp only [x, apply_ite, abs_neg, ite_self, sum_const, card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hadv : advA O w r B = r.total * (2 * ρ.m) * mlwe w.one.Z w.two.Z (L.run B) := rfl
  rw [e, hadv, ← c]
  exact max_le (mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)) ((le_abs_self _).trans key)
end Rime.Mldsa87.Tokens

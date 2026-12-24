import Mathlib
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Finset BigOperators
namespace RandomizedEncoding
abbrev F := ZMod 2

section dist
variable {X Y W W' R S T R' S' : Type} [Fintype R] [Fintype S] [Fintype T] [Fintype R'] [Fintype S']
  [Nonempty R] [Nonempty S] [Nonempty T] [Nonempty R'] [Nonempty S'] {ε δ : ℝ}
/-- A(uniform r) and B(uniform s) are within ε for every [0,1]-valued test (= total variation) -/
def Close (ε : ℝ) (A : R → W) (B : S → W) : Prop :=
  ∀ D : W → ℝ, (∀ w, 0 ≤ D w ∧ D w ≤ 1) → |(𝔼 r, D (A r)) - 𝔼 s, D (B s)| ≤ ε
lemma ex01 {D : R → ℝ} (h : ∀ w, 0 ≤ D w ∧ D w ≤ 1) : 0 ≤ 𝔼 r, D r ∧ 𝔼 r, D r ≤ 1 :=
  ⟨expect_nonneg fun r _ => (h r).1, expect_le univ_nonempty fun r _ => (h r).2⟩
lemma exP (f : R × S → ℝ) : 𝔼 p, f p = 𝔼 r, 𝔼 s, f (r, s) := by
  rw [← univ_product_univ, expect_product]
lemma Close.trans {A : R → W} {B : S → W} {C : T → W} (h : Close ε A B) (k : Close δ B C) :
    Close (ε + δ) A C := fun D hD =>
  (abs_sub_le _ _ _).trans (add_le_add (h D hD) (k D hD))
lemma Close.mono {A : R → W} {B : S → W} (h : Close ε A B) (k : ε ≤ δ) : Close δ A B :=
  fun D hD => (h D hD).trans k
lemma Close.map {A : R → W} {B : S → W} (h : Close ε A B) (φ : W → W') :
    Close ε (fun r => φ (A r)) (fun s => φ (B s)) := fun D hD => h (fun w => D (φ w)) fun _ => hD _
lemma Close.bij {A : R → W} {B : S → W} (σ : R → S) (hσ : σ.Bijective) (h : ∀ r, A r = B (σ r)) :
    Close 0 A B := fun D _ => by
  rw [Fintype.expect_bijective σ hσ (fun r => D (A r)) (fun s => D (B s)) fun r => by rw [h]]; simp
lemma Close.one (A : R → W) (B : S → W) : Close 1 A B := fun D hD => by
  have a := ex01 fun r => hD (A r)
  have b := ex01 fun r => hD (B r)
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
lemma Close.cond {A : T × R → W} {B : T × S → W} (e : T → ℝ)
    (h : ∀ t, Close (e t) (fun r => A (t, r)) (fun s => B (t, s))) : Close (𝔼 t, e t) A B :=
  fun D hD => by
  rw [exP, exP, ← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (expect_le_expect fun t _ => h t D hD)
lemma Close.cond' {A : T × R → W} {B : T × S → W}
    (h : ∀ t, Close ε (fun r => A (t, r)) (fun s => B (t, s))) : Close ε A B := by
  simpa using Close.cond (fun _ => ε) h
/-- randomized post-processing -/
lemma Close.rmap {A : R → W} {B : S → W} (h : Close ε A B) (φ : W → T → W') :
    Close ε (fun p : R × T => φ (A p.1) p.2) (fun p : S × T => φ (B p.1) p.2) := fun D hD => by
  rw [exP, exP]
  exact h (fun w => 𝔼 t, D (φ w t)) fun w => ex01 fun _ => hD _
lemma Close.prod {A : R → W} {B : S → W} {A' : R' → W'} {B' : S' → W'} (h : Close ε A B)
    (k : Close δ A' B') : Close (ε + δ) (fun p : R × R' => (A p.1, A' p.2))
      (fun p : S × S' => (B p.1, B' p.2)) :=
  (h.rmap fun w t => (w, A' t)).trans (Close.cond' fun s => k.map fun w => (B s, w))
/-- Randomized encoding (after 2017/385, δ = 0, t unbounded), perfectly correct, ε-private: g(x;r), r uniform. -/
def IsRE (f : X → Y) (g : X → R → W) (ε : ℝ) : Prop :=
  (∃ dec : W → Y, ∀ x r, dec (g x r) = f x) ∧
  ∃ (S : Type) (_ : Fintype S) (_ : Nonempty S) (sim : Y → S → W), ∀ x, Close ε (g x) (sim (f x))
/-- Inputs with the same value have encodings within 2ε. So the encoder, run on a fixed input with that value, is a
simulator with error 2ε. -/
theorem IsRE.two_inputs {f : X → Y} {g : X → R → W} (h : IsRE f g ε) {x x'} (e : f x = f x') :
    Close (2 * ε) (g x) (g x') := fun D hD => by
  obtain ⟨-, S, _, _, s, hs⟩ := h
  have a := abs_le.1 (hs x D hD)
  have b := abs_le.1 (hs x' D hD)
  rw [e] at a
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
/-- composition lemma -/
theorem IsRE.comp {f : X → Y} {g : X → R → W} {h : X × R → R' → W'} (a : IsRE f g ε)
    (b : IsRE (fun p : X × R => g p.1 p.2) h δ) :
    IsRE f (fun x (p : R × R') => h (x, p.1) p.2) (ε + δ) := by
  obtain ⟨⟨d, hd⟩, S, _, _, s, hs⟩ := a
  obtain ⟨⟨d', hd'⟩, S', _, _, s', hs'⟩ := b
  refine ⟨⟨fun w => d (d' w), fun x p => by simp [hd, hd']⟩, S × S', inferInstance, inferInstance,
    fun y p => s' (s y p.1) p.2, fun x => ?_⟩
  rw [add_comm]
  exact (Close.cond' (B := fun p : R × S' => s' (g x p.1) p.2) fun r => hs' (x, r)).trans
    ((hs x).rmap s')
/-- concatenation lemma -/
theorem IsRE.concat {Y' : Type} {f : X → Y} {g : X → R → W} {f' : X → Y'} {g' : X → R' → W'}
    (a : IsRE f g ε) (b : IsRE f' g' δ) : IsRE (fun x => (f x, f' x))
      (fun x (p : R × R') => (g x p.1, g' x p.2)) (ε + δ) := by
  obtain ⟨⟨d, hd⟩, S, _, _, s, hs⟩ := a
  obtain ⟨⟨d', hd'⟩, S', _, _, s', hs'⟩ := b
  exact ⟨⟨fun w => (d w.1, d' w.2), fun x p => by simp [hd, hd']⟩, S × S', inferInstance,
    inferInstance, fun y p => (s y.1 p.1, s' y.2 p.2), fun x => (hs x).prod (hs' x)⟩
/-- substitution lemma -/
theorem IsRE.subst {X' : Type} {f : X → Y} {g : X → R → W} (a : IsRE f g ε) (φ : X' → X) :
    IsRE (fun x => f (φ x)) (fun x => g (φ x)) ε := by
  obtain ⟨⟨d, hd⟩, S, _, _, s, hs⟩ := a
  exact ⟨⟨d, fun x r => hd _ _⟩, S, _, ‹_›, s, fun x => hs _⟩
lemma IsRE.congr {Y' : Type} {f : X → Y} {f' : X → Y'} {g : X → R → W} (a : IsRE f g ε)
    (u : Y → Y') (v : Y' → Y) (hu : ∀ x, u (f x) = f' x) (hv : ∀ x, v (f' x) = f x) (h : ε ≤ δ) :
    IsRE f' g δ := by
  obtain ⟨⟨d, hd⟩, S, _, _, s, hs⟩ := a
  exact ⟨⟨fun w => u (d w), fun x r => by simp [hd, hu]⟩, S, _, ‹_›, fun y => s (v y),
    fun x => by simpa [hv] using (hs x).mono h⟩
end dist

lemma F01 : ∀ u : F, u = 0 ∨ u = 1 := by decide

section deg
variable {X X' W W' Y Y' : Type} [AddCommGroup X] [AddCommGroup X'] [AddCommGroup W] [AddCommGroup W']
@[fun_prop] def Aff (f : X → W) : Prop := ∀ a b, f (a + b) + f 0 = f a + f b
@[fun_prop] lemma Aff.id : Aff fun x : X => x := fun a b => by simp
@[fun_prop] lemma Aff.const (c : W) : Aff fun _ : X => c := fun a b => rfl
@[fun_prop] lemma Aff.comp {g : W → W'} {f : X → W} (hg : Aff g) (hf : Aff f) :
    Aff fun x => g (f x) := fun a b => by
  have := hg (f (a + b)) (f 0); rw [hf, hg] at this; exact this.symm
@[fun_prop] lemma Aff.apply {I : Type} (i : I) : Aff fun x : I → W => x i := fun a b => by simp
@[fun_prop] lemma Aff.pi {I : Type} {f : X → I → W} (h : ∀ i, Aff fun x => f x i) :
    Aff fun x i => f x i := fun a b => funext fun i => h i a b
@[fun_prop] lemma Aff.mk {f : X → W} {g : X → W'} (hf : Aff f) (hg : Aff g) :
    Aff fun x => (f x, g x) := fun a b => Prod.ext (hf a b) (hg a b)
@[fun_prop] lemma Aff.fst {f : X → W × W'} (hf : Aff f) : Aff fun x => (f x).1 :=
  fun a b => congrArg Prod.fst (hf a b)
@[fun_prop] lemma Aff.snd {f : X → W × W'} (hf : Aff f) : Aff fun x => (f x).2 :=
  fun a b => congrArg Prod.snd (hf a b)
@[fun_prop] lemma Aff.add {f g : X → W} (hf : Aff f) (hg : Aff g) : Aff fun x => f x + g x :=
  fun a b => by rw [add_add_add_comm, hf, hg, add_add_add_comm]
lemma Aff.hom (φ : X →+ W) : Aff φ := fun a b => by simp

/-- working notion of degree 2; turned into MvPolynomials in toPoly -/
inductive QuadScalar : (X → F) → Prop
  | mul {f g : X → F} : Aff f → Aff g → QuadScalar fun x => f x * g x
  | add {f g : X → F} : QuadScalar f → QuadScalar g → QuadScalar fun x => f x + g x
def Quad (f : X → W) : Prop := ∀ φ : W →+ F, QuadScalar fun x => φ (f x)
lemma Aff.quad {f : X → W} (h : Aff f) : Quad f := fun φ => by
  simpa using QuadScalar.mul ((Aff.hom φ).comp h) (Aff.const 1)
lemma Quad.add {f g : X → W} (hf : Quad f) (hg : Quad g) : Quad fun x => f x + g x :=
  fun φ => by simpa using (hf φ).add (hg φ)
lemma Quad.mul {f g : X → F} (hf : Aff f) (hg : Aff g) : Quad fun x => f x * g x := fun φ => by
  have : ∀ a b : F, φ (a * b) = φ a * b := fun a b => by rcases F01 b with h | h <;> simp [h]
  simpa [this] using QuadScalar.mul ((Aff.hom φ).comp hf) hg
lemma Quad.map {f : X → W} (hf : Quad f) (ψ : W →+ W') : Quad fun x => ψ (f x) :=
  fun φ => hf (φ.comp ψ)
lemma Quad.mk {f : X → W} {g : X → W'} (hf : Quad f) (hg : Quad g) : Quad fun x => (f x, g x) := by
  simpa using (hf.map (.inl W W')).add (hg.map (.inr W W'))
lemma Quad.sum {I : Type} (s : Finset I) {f : I → X → W} (h : ∀ i, Quad (f i)) :
    Quad fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (Aff.const (0 : W)).quad
  | insert a s ha ih => simpa [sum_insert ha] using (h a).add ih
lemma Quad.pi {I : Type} [Fintype I] {f : X → I → W} (h : ∀ i, Quad fun x => f x i) : Quad f := by
  classical
  simpa [univ_sum_single] using
    Quad.sum univ fun i => (h i).map (AddMonoidHom.single (fun _ => W) i)
lemma Quad.comp {f : X → W} {g : X' → X} (hf : Quad f) (hg : Aff g) : Quad fun x => f (g x) :=
  fun φ => by
  have : ∀ u : X → F, QuadScalar u → QuadScalar fun x => u (g x) := fun u hu => by
    induction hu with
    | mul a b => exact .mul (a.comp hg) (b.comp hg)
    | add _ _ a b => exact a.add b
  exact this _ (hf φ)

/-- f has a quadratic encoding with error ε, a coin bits, b output bits -/
def RE2 (f : X → Y) (ε : ℝ) (a b : ℕ) : Prop :=
  ∃ (R W : Type) (_ : AddCommGroup R) (_ : Module F R) (_ : Fintype R) (_ : AddCommGroup W)
    (_ : Module F W) (_ : Fintype W) (g : X → R → W), Quad (fun p : X × R => g p.1 p.2) ∧
    IsRE f g ε ∧ Fintype.card R = 2 ^ a ∧ Fintype.card W = 2 ^ b
variable {ε δ : ℝ} {a b a' b' : ℕ}
lemma RE2.congr {f : X → Y} {f' : X → Y'} (h : RE2 f ε a b) (u : Y → Y') (v : Y' → Y)
    (hu : ∀ x, u (f x) = f' x) (hv : ∀ x, v (f' x) = f x) (he : ε ≤ δ) : RE2 f' δ a b := by
  obtain ⟨R, W, _, _, _, _, _, _, g, q, r, c⟩ := h
  exact ⟨R, W, _, ‹_›, _, _, ‹_›, _, g, q, r.congr u v hu hv he, c⟩
lemma RE2.mono {f : X → Y} (h : RE2 f ε a b) (k : ε ≤ δ) : RE2 f δ a b :=
  h.congr id id (fun _ => rfl) (fun _ => rfl) k
end deg

section final
open MvPolynomial
variable {σ ι Y : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
lemma Aff.toPoly {u : (σ → F) → F} (h : Aff u) :
    ∃ p : MvPolynomial σ F, p.totalDegree ≤ 1 ∧ ∀ v, eval v p = u v := by
  let l : (σ → F) →+ F := AddMonoidHom.mk' (fun v => u v - u 0) fun a b => by
    linear_combination h a b
  refine ⟨C (u 0) + ∑ i, l (Pi.single i 1) • X i, (totalDegree_add _ _).trans (max_le (by simp)
    (totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le _ _).trans (by simp))), fun v => ?_⟩
  have : ∑ i, l (Pi.single i 1) * v i = l v := by
    conv_rhs => rw [← univ_sum_single v, map_sum]
    exact sum_congr rfl fun i _ => by rcases F01 (v i) with h | h <;> simp [h]
  simp only [map_add, eval_C, map_sum, smul_eval, eval_X, this]
  simp [l]
lemma QuadScalar.toPoly {u : (σ → F) → F} (h : QuadScalar u) :
    ∃ p : MvPolynomial σ F, p.totalDegree ≤ 2 ∧ ∀ v, eval v p = u v := by
  induction h with
  | mul a b =>
    obtain ⟨p, hp, e⟩ := a.toPoly
    obtain ⟨q, hq, e'⟩ := b.toPoly
    exact ⟨p * q, (totalDegree_mul _ _).trans (by omega), fun v => by simp [e, e']⟩
  | add _ _ a b =>
    obtain ⟨p, hp, e⟩ := a
    obtain ⟨q, hq, e'⟩ := b
    exact ⟨p + q, (totalDegree_add _ _).trans (max_le hp hq), fun v => by simp [e, e']⟩

/-- law of A(r), r uniform -/
noncomputable def law {R W : Type} [Fintype R] [DecidableEq W] (A : R → W) (w : W) : ℝ :=
  #{r | A r = w} / Fintype.card R
section
variable {R S W : Type} [Fintype R] [Fintype S] [Fintype W] [DecidableEq W] [Nonempty R] [Nonempty S]
lemma law_ex (A : R → W) (D : W → ℝ) : 𝔼 r, D (A r) = ∑ w, law A w * D w := by
  rw [expect_eq_sum_div_card, ← sum_fiberwise' univ A D, sum_div]
  exact sum_congr rfl fun w _ => by simp [law]; ring
lemma law_sum (A : R → W) : ∑ w, law A w = 1 := by simpa using (law_ex A fun _ => 1).symm
/-- Close is exactly total variation distance (half the L1 distance of the laws) -/
theorem close_iff_tv {ε : ℝ} (A : R → W) (B : S → W) :
    Close ε A B ↔ 1 / 2 * ∑ w, |law A w - law B w| ≤ ε := by
  have key : ∀ D : W → ℝ, (𝔼 r, D (A r)) - 𝔼 s, D (B s)
      = ∑ w, (law A w - law B w) * (D w - 1 / 2) := fun D => by
    simp only [law_ex, sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, law_sum]; ring
  rw [mul_sum]
  refine ⟨fun h => le_trans ?_ ((le_abs_self _).trans
    (h (fun w => if law B w ≤ law A w then 1 else 0) fun w => by split_ifs <;> simp)), fun h D hD => ?_⟩
  · rw [key fun w => if law B w ≤ law A w then 1 else 0]
    refine sum_le_sum fun w _ => ?_
    split_ifs with c
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  · rw [key]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun w _ => ?_).trans h)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [(hD w).1], by linarith [(hD w).2]⟩)
      (abs_nonneg _)
end

/-- Textbook statement: b polynomials over F_2 of total degree ≤ 2 in the inputs and a coin bits;
a decoder correct on every tape; a simulator law depending on f(x) only, within ε in total variation. -/
def Deg2RE (f : (ι → ZMod 2) → Y) (ε : ℝ) (a b : ℕ) : Prop :=
  ∃ P : Fin b → MvPolynomial (ι ⊕ Fin a) (ZMod 2), (∀ j, (P j).totalDegree ≤ 2) ∧
    (∃ dec : (Fin b → ZMod 2) → Y, ∀ x r, dec (fun j => eval (Sum.elim x r) (P j)) = f x) ∧
    ∃ S : Y → (Fin b → ZMod 2) → ℝ, (∀ y w, 0 ≤ S y w) ∧ (∀ y, ∑ w, S y w = 1) ∧ ∀ x,
      1 / 2 * ∑ w, |(#{r : Fin a → ZMod 2 | (fun j => eval (Sum.elim x r) (P j)) = w} : ℝ) / 2 ^ a
        - S (f x) w| ≤ ε

lemma coords (R : Type) [AddCommGroup R] [Module F R] [Fintype R] {a : ℕ}
    (h : Fintype.card R = 2 ^ a) : Nonempty (R ≃+ (Fin a → F)) := by
  have := Module.card_eq_pow_finrank (K := F) (V := R)
  rw [h, ZMod.card] at this
  exact ⟨(Module.finBasisOfFinrankEq F R
    (Nat.pow_right_injective le_rfl this).symm).equivFun.toAddEquiv⟩
lemma RE2.poly {f : (ι → F) → Y} {ε a b} (h : RE2 f ε a b) :
    ∃ P : Fin b → MvPolynomial (ι ⊕ Fin a) F, (∀ j, (P j).totalDegree ≤ 2) ∧
      IsRE f (fun x (r : Fin a → F) j => eval (Sum.elim x r) (P j)) ε := by
  obtain ⟨R, W, _, _, _, _, _, _, g, q, ⟨⟨d, hd⟩, S, _, _, s, hs⟩, c, c'⟩ := h
  obtain ⟨e⟩ := coords R c
  obtain ⟨e'⟩ := coords W c'
  have := q.comp (g := fun v : ι ⊕ Fin a → F => (fun i => v (.inl i), e.symm fun i => v (.inr i)))
    (.mk (by fun_prop) ((Aff.hom e.symm.toAddMonoidHom).comp (f := fun (v : ι ⊕ Fin a → F) i =>
      v (.inr i)) (by fun_prop)))
  choose P hP hE using fun j =>
    (this ((Pi.evalAddMonoidHom _ j).comp e'.toAddMonoidHom)).toPoly
  have E : ∀ x r, (fun j => eval (Sum.elim x r) (P j)) = e' (g x (e.symm r)) := fun x r =>
    funext fun j => hE j _
  refine ⟨P, hP, ⟨fun w => d (e'.symm w), fun x r => by simp [E, hd]⟩, S, ‹_›, ‹_›,
    fun y t => e' (s y t), fun x => ?_⟩
  simpa using (Close.bij (B := fun r => e' (g x r)) e.symm e.symm.bijective (E x)).trans ((hs x).map e')
theorem RE2.final {f : (ι → F) → Y} {ε a b} (h : RE2 f ε a b) : Deg2RE f ε a b := by
  obtain ⟨P, hP, d, S, _, _, s, hs⟩ := h.poly
  refine ⟨P, hP, d, fun y => law (s y), fun y w => by unfold law; positivity, fun y => law_sum _,
    fun x => ?_⟩
  simpa [law] using (close_iff_tv _ _).1 (hs x)
end final
end RandomizedEncoding
#print axioms RandomizedEncoding.IsRE.two_inputs
#print axioms RandomizedEncoding.IsRE.comp
#print axioms RandomizedEncoding.IsRE.concat
#print axioms RandomizedEncoding.IsRE.subst
#print axioms RandomizedEncoding.close_iff_tv
#print axioms RandomizedEncoding.RE2.final

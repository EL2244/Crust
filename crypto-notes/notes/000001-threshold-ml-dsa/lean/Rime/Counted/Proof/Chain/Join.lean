import Rime.Counted.Proof.Chain.Lin
import Rime.Counted.Proof.Chain.Ready
import Rime.Proof.Shake.FullPass
open Cost Cost.Circuit Rime.Model
noncomputable section
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace Rime.Counted
open Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans Signs marker relabel forger lift moveString)
open Cost.Data (code)
open Cost.Chain (onto)
open Rime.Counted.Library.Programs (split asking atop nothing port tuple Routes Resends Tagged port_tagged below pieces)
open scoped ENNReal
open Rime.Counted.Lin
set_option linter.unusedSectionVars false
structure Marking where (s q k w : ℕ) (p e : Price) (n : Uses)
structure Turning where (s k k₀ w : ℕ) (p : Rates) (e : Price) (n n₀ : Uses)
def Marking.Holds (A : Marking) (x : Caps) : Prop :=
  ∃ p e, MarkerCert x A.s p e A.n A.q ∧ p.Below A.p (serving x A.k A.w) ∧ e.Below A.e (serving x A.k A.w)
def Turning.Holds (B : Turning) (x : Caps) (C : ℕ → Rates → Price → Uses → Uses → Prop) : Prop :=
  ∃ o e, C B.s { B.p with op := o } e B.n B.n₀ ∧ o.Below B.p.op (serving x B.k B.w) ∧ e.Below B.e (serving x B.k₀ B.w)
def flatL (c' : ℕ → ℕ) (f : Lin) (n : ℕ) : Lins := let m (i : ℕ) := max (c' i) (c' (i + 4))
  { call := ((one 7 (m 48)).plus (one 9 (2 * m 49))).add (m 46 + 2 * m 47 + 4), req := f.add (n + 31), b₀ := m 47 - 1, b₁ := m 49 }
def signL (B : Turning) (l : Lins) : Lins := { B.p.on l with op := ((B.p.on l).op.plus (B.n.on l)).plus (serveL B.k B.w) }
def Turning.ends (B : Turning) (j : ℕ) (l : Lins) : Lin := (Lin.scale j ((B.e.on l).plus (serveL B.k₀ B.w))).plus (B.n₀.on l)
def Marking.move (A : Marking) (l : Lins) : Lin := ((((A.p.on l).plus (serveL A.k A.w)).plus (markL' A.n A.q l)).plus (one 10 1)).add 719
def Marking.ends (A : Marking) (l : Lins) : Lin :=
  ((((A.e.on l).plus (serveL A.k A.w)).plus (markL' A.n A.q l)).plus (one 10 1)).add (2 ^ 24 + 2 ^ 18 + 500)
def Joined (c c' : ℕ → ℕ) (A : Marking) (B : Turning) (s n : ℕ) (f e a : Lin) : Prop := let ψ := flatL c' f n; let φ := signL B ψ
  More c' c ∧ Prints c ∧ ψ.Plain ∧ φ.Plain ∧ A.s + 3 * B.s + s + 2 ^ 16 + 800 ≤ c 0 ∧
    Covers c (A.move φ) (((A.ends φ).plus (B.ends 1 ψ)).plus (e.add n)) a
instance {c c' A B s n f e a} : Decidable (Joined c c' A B s n f e a) := by unfold Joined; infer_instance
variable {x : Caps} {D : Val → PMF ℤ} {y : Prices} {c c' : ℕ → ℕ}
theorem flatL_hash (h : More c' c) (f : Lin) (n j : ℕ) (hj : j < 2) (ℓ : ℕ) :
    steps y c' j (ℓ + 2) + 4 ≤ ((flatL c' f n).at x y).call + ((flatL c' f n).at x y).bit * ℓ + ℓ := by
  have m (i : ℕ) : c' (i + 4 * j) ≤ max (c' i) (c' (i + 4)) := by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    exacts [le_max_left .., le_max_right ..]
  have one := (h.2 j hj).2.2.1.trans (m 47)
  have a := Nat.mul_le_mul_right (ℓ + 2) (m 47); have b := Nat.mul_le_mul_right y.g (m 48); have d := m 46
  have e := Nat.mul_le_mul (m 49) (blocks_bit y (ℓ + 2))
  simp (disch := omega) only [flatL, Lins.at, afford, at_add, at_plus, at_one, atom, steps]
  generalize max (c' 47) (c' (47 + 4)) = m₇ at *
  generalize max (c' 49) (c' (49 + 4)) = m₉ at *
  obtain ⟨m₇, rfl⟩ : ∃ k, m₇ = k + 1 := ⟨m₇ - 1, by omega⟩
  have e₁ : y.g * (c' (48 + 4 * j) + c' (49 + 4 * j) * ((ℓ + 2) / 1088)) = c' (48 + 4 * j) * y.g + c' (49 + 4 * j) * (y.g * ((ℓ + 2) / 1088)) := by ring
  have e₂ : m₉ * (y.bit * (ℓ + 2)) = m₉ * y.bit * ℓ + 2 * m₉ * y.bit := by ring
  have e₃ : (m₇ + 1) * (ℓ + 2) = m₇ * ℓ + ℓ + 2 * (m₇ + 1) := by ring
  rw [e₁, Nat.add_sub_cancel, Nat.add_mul m₇]
  omega
theorem signL_raised {B : Turning} {o : Price} {l : Lins} (h : l.Plain) (ho : o.Below B.p.op (serving x B.k B.w)) :
    Raised 0 (signing (Rates.at { B.p with op := o } (l.at x y)) (B.n.at x (dues y) (l.at x y))) ((signL B l).at x y) := by
  have := B.n.le_on (x := x) (y := y) h
  have := ho (l.at x y)
  have := le_serve (x := x) (y := y) B.k B.w
  have e := Rates.on_at (x := x) (y := y) B.p l
  refine ⟨rfl, (congrArg Fees.call e).ge, (congrArg Fees.big e).ge, le_rfl, (congrArg Fees.bit e).ge, ?_, (congrArg Fees.req e).ge⟩
  change o.at (l.at x y) + _ + 0 ≤ (((B.p.op.on l).plus (B.n.on l)).plus (serveL B.k B.w)).at x y
  rw [at_plus, at_plus, Price.on_at]; omega
variable {I' Q' α' : Type} {R' : Q' → Type} [_root_.Cost.Data I'] [_root_.Cost.Data Q'] [∀ z, _root_.Cost.Data (R' z)] [_root_.Cost.Data α'] [Nonempty α'] [Inj Q'] [Inj α'] {δ e₁ : ℝ≥0∞} {i : ℕ}
  {X : Chain x I' R' α'} [m : Merges x X.V] {lay : I' → PMF Wide.Patch} {at₀ : X.σ → Option Key} {view : X.σ × Wide.Patch → Val → Prop}
  {φ : Shape} {M : Reduction} {l v : Code} {seen : Val → Val} {rP : _root_.Cost.Rep Wide.Patch} {Φ : Val → ℕ} {A : Marking} {B : Turning} {s sa n b : ℕ}
  {f e a : Lin} {below : Q' → Bool} {held : Player (Shake.full x.C) (Output x.ρ x.W) → I' → Prog Q' R' α'} {err : ℕ → ℝ≥0∞}
def Chained (x : Caps) (D : Val → PMF ℤ) (i : ℕ) (c : ℕ → ℕ) (δ : ℝ≥0∞) (M : Reduction) (X : Chain x I' R' α') [Merges x X.V] (lay : I' → PMF Wide.Patch)
    (view : X.σ × Wide.Patch → Val → Prop) (rP : _root_.Cost.Rep Wide.Patch) (seen : Val → Val) (φ : Shape) (Φ : Val → ℕ) (l : Code) (b : ℕ) (f e a : Lin)
    (y : Prices) : Prop := ∃ J S rI' f' st o j, let E := library x D y i
  Upper E δ (x.B + wide) M (merged x X) J S rI' (sized b) f' st o 0 ∧ (∀ θ, Lands (J θ) (low θ E R')) ∧
  (∀ z, rI' z (Data.code z) ∧ _root_.Cost.Ex E δ (low (plain x) E R') (Data.code z) (sample (lay z)) rP l j) ∧
  Sees c E δ (x.B + wide) M (merged x X) J S b f' o view rP seen φ Φ ∧ f' ≤ f.at x y ∧ j + st + o + b ≤ e.at x y + attempts x * a.at x y
theorem flat_solved (H : Hyps x D) (hA : A.Holds x) (hB : B.Holds x (RelabelCert x))
    (ans : AnsCert x i sa c' X lay at₀ view φ)
    (law : ∀ P, Sends Sum.isLeft P x.N → ∀ z, Close (2 ^ 23) e₁ (held P z) ((flat' x X lay (fat x X at₀)).run P z))
    (small : Small M s) (chain : ∀ y, Chained x D i c δ M X lay view rP seen φ Φ l b f e a y) (hv : ∀ E t, ∃ k ≤ n, run E v t = pure (seen t, k))
    (text : φ.text ≤ 100) (still : Still X m fun _ => true) (hb : ∀ z, i = 4 → below z) (he : ∀ T : ℕ, 1 ≤ T → δ * T + e₁ ≤ err T)
    (cov : Joined c c' A B (5 * s + l.size + 4 * v.size + 5 * sa) n f e a) :
    Solved x D i c I' R' α' below (fun P => held ((lift x.C x.S).run P)) err := by
  have caps := H.caps
  obtain ⟨more, prints, p₁, p₂, c0, cov⟩ := cov
  obtain ⟨pA, eA, hA, a₁, a₂⟩ := hA
  obtain ⟨oB, eB, hB, b₁, b₂⟩ := hB
  obtain ⟨Ml, zl, C⟩ := lift_cert hA hB (by omega)
  obtain ⟨thin, a', za, plain, same, short, ans⟩ := ans H.row H.fit (by omega)
  have size := whole_size (l := l) (v := v) (a := a') zl small
  refine solved_of (Θ := Ghost x) (δ := δ) (e₁ := e₁) (M := wholeM Ml (flatM M l v a')) (L := wholeL x X lay thin) H (fun y => ?_)
    (whole_plain plain more.1) (fun z h => hb z (of_decide_eq_true h)) (by omega) prints (fun P hP z => ?_) he
  swap
  · have hP' := (Shake.passed x.ρ H.row _ _ _ _ _ x.S x.b wire_wired ⟨H.ok, shows_wire _⟩ P (Gains.counted 0) x.N hP).2
    exact (((law _ hP' z).trans (.of_same (ε := 0) (same _ z))).trans (.of_alike (ε := 0) (whole_law hP z))).mono (by simp)
  obtain ⟨J, S, rI', f', st, o, j, U, hJ, hl, sees, hf, ht⟩ := chain y
  have own := cov.own (x := x) (y := y)
  have m₁ := marking_le (x := x) (y := y) A.n A.q p₂
  have m₂ := B.n₀.le_on (x := x) (y := y) p₁
  have m₃ := le_serve (x := x) (y := y) A.k A.w
  have m₄ := le_serve (x := x) (y := y) B.k₀ B.w
  have a₁ := a₁ ((signL B (flatL c' f n)).at x y)
  have a₂ := a₂ ((signL B (flatL c' f n)).at x y)
  have b₂ := b₂ ((flatL c' f n).at x y)
  obtain ⟨Sl, C⟩ := C (library x D y i) δ _ ((flatL c' f n).at x y) (dues y) (o + 8) (Lins.lends H i _) (Lins.lends H i _) (scheme_of H y i)
    (Nat.add_le_add_left (Nat.le_add_left ..) _) (signL_raised p₁ b₁)
  obtain ⟨h1, h2⟩ := whole_ready H (Lins.lends H i _) C (Nat.add_assoc ..).symm U hJ (hv _) hl (ans D y) sees
    (by simp only [flatL, Lins.at, afford, at_add]; omega) (flatL_hash more f n) le_rfl more still short
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, h1, h2, by rw [text_beside, text_beside]; omega, le_trans ?_ own⟩
  simp (disch := omega) only [Marking.move, Marking.ends, Turning.ends, at_scale, at_add, at_plus, at_one, Price.on_at, atom, total, marking, one_mul]
  refine le_trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (?_ : _ ≤ _))) (le_trans (le_of_eq (Nat.add_comm ..))
    ((Nat.add_le_add_left ?_ _).trans_eq (Nat.add_assoc ..).symm)) <;> omega

structure Boxing where (s₁ s₂ s₃ sw : ℕ) (p₁ e₁ p₂ e₂ e₃ c : Price) (p₃ w : Rates)
def Boxing.l₃ (K : Boxing) (p : ℕ) (low : Lins) : Lins := (wayL K.w K.c (tollL p)).sup low
def Boxing.l₂ (K : Boxing) (p : ℕ) (low : Lins) : Lins := (K.p₃.on (K.l₃ p low)).up 339
def Boxing.l₁ (K : Boxing) (p : ℕ) (low : Lins) : Lins := { K.l₂ p low with req := (K.p₂.on (K.l₂ p low)).add 354 }
def Boxing.move (K : Boxing) (p : ℕ) (low : Lins) : Lin := (K.p₁.on (K.l₁ p low)).add 436
def Boxing.ends (K : Boxing) (p n : ℕ) (low : Lins) : Lin :=
  ((K.e₁.on (K.l₁ p low)).plus (Lin.scale 2 (K.e₂.on (K.l₂ p low)))).plus (Lin.scale n (K.e₃.on (K.l₃ p low)))
theorem Boxing.boxes (K : Boxing) (H : Hyps x D) {p : ℕ} (hp : perms x 1 .all ≤ p) (low : Lins) :
    Boxes x (library x D y i) K.p₂ K.p₃ K.w K.c ((tollL p).at x y) ((K.l₃ p low).at x y) ((K.l₂ p low).at x y) ((K.l₁ p low).at x y) :=
  ⟨Lins.lends H i _, Lins.lends H i _, Lins.lends H i _, Lins.lends H i _, tollL_tolls hp, by rw [← wayL_at]; exact Lins.left .., by
    rw [Boxing.l₂, Lins.up_at, Rates.on_at]; exact raised_lifted .., (Lins.β_at _).trans (Lins.β_at _).symm, by
    rw [← Price.on_at, ← at_add]; exact le_rfl⟩
theorem lay_none {E : Library} {Q : Type} {R : Q → Type} {J : Port Q R} {w : Val} : _root_.Cost.Ex E δ J w (sample (pure (0 : Wide.Patch))) any (.num 0) 1 :=
  ⟨.alike ⟨.sure _ _, .left 0 (.refl _)⟩ (.refl _) (.ret ⟨trivial, le_rfl⟩)⟩
theorem streams_le : ∀ T : ℕ, 1 ≤ T → (0 : ℝ≥0∞) * T + 1 / 2 ^ 1100 ≤ 1 / 2 ^ 1001 := fun _ _ => by
  rw [zero_mul, zero_add]; gcongr <;> norm_num
theorem twice_eps (H : Hyps x D) : ∀ T : ℕ, 1 ≤ T → (x.ε : ℝ≥0∞) * T + 1 / 2 ^ 1100 ≤ 2 * x.ε * T := fun T h => by
  have a : (1 : ℝ≥0∞) / 2 ^ 1000 ≤ x.ε := by simpa [ENNReal.coe_inv] using ENNReal.coe_le_coe.2 H.floor
  have b : (1 : ℝ≥0∞) / 2 ^ 1100 ≤ 1 / 2 ^ 1000 := by gcongr <;> norm_num
  rw [two_mul, add_mul]
  exact add_le_add_right ((b.trans a).trans (le_mul_of_one_le_right' (by exact_mod_cast h))) _
end Rime.Counted

import Rime.Counted.Kept.Proof.Lib
import Rime.Counted.Proof.Chain.Join
open Cost Cost.Circuit Rime.Counted.Kept Rime.Model
noncomputable section
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace Rime.Counted.Blocks
open Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample)
open Rime.Shake (Hash Ans Signs marker relabel forger lift moveString)
open Cost.Data (code)
open Rime.Counted.Library.Programs (split asking atop nothing port tuple Routes Resends Tagged port_tagged below pieces)
open scoped ENNReal
open Rime.Counted.Lin
open Cost.Kept (Truly)
open Rime.Counted.Kept (Bill Priced text takes ends)
open Cost.Circuit (beside)
variable {x : Caps} {D : Val → PMF ℤ} {y : Prices} {i : ℕ} {c c' : ℕ → ℕ} {I' Q' α' Θ : Type} {R' : Q' → Type} [Cost.Data I'] [Cost.Data Q'] [∀ z, Cost.Data (R' z)]
  [Cost.Data α'] [Nonempty α'] [Inj Q'] [Inj α'] {δ e₁ : ℝ≥0∞}

def Linked (x : Caps) (E : Library) (i : ℕ) (c : ℕ → ℕ) (R' : Q' → Type) [∀ z, Cost.Data (R' z)] (a : Code) {σ : Type} (S : Θ → ℕ → Cost.Rep σ) (φ : Shape)
    (C : ℕ → Kept.Chain) : Prop := ∀ θ k s t, S θ k s t → ∀ j < 2, ∀ a' g,
  Kept.Chained x i j (C j) E (Kept.Truly E R' (2 ^ 23)) a φ a' g (c (223 + 70 * j)) (takes j c g) (ends j c a' g) t
section
variable {M : Reduction} {L : Whole x I' R' α'} {below : Q' → Bool} {Ch : ℕ → Kept.Chain}
theorem ruled {e : Θ → L.Z → ℕ × Val} {m : (z : L.Z) → Val → L.V z} {θ₀ : Θ} {bad : L.Z → Bool} {S : Θ → ℕ → Cost.Rep L.σ} {f start out b T : ℕ}
    {φ : Shape} {Φ : Val → ℕ} {A : Adversary x} (C : Fitted x D y i c δ M L e m θ₀ bad S f start out b)
    (V : Viewed x D y i c δ M L e m S f out b φ Φ) (K : Linked x (library x D y i) i c R' M.ans S φ Ch)
    {mk : Val → Bool} (plain : Cost.Plain mk M.ans (c 3)) (hmk : ∀ z : Q', mk (Data.code z) → below z) (c0 : M.size + 16 * φ.text + Kept.text Ch ≤ c 0)
    (c1 : 2 ^ 24 ≤ c 1) (bits : 1 ≤ c 47 ∧ 1 ≤ c 51) (hT : start + 2 ^ 18 + (x.N * (f + x.B) + (out + x.B + b)) ≤ T) (hA : Brief x A) :
    Kept.Fast x D y i c T A M I' R' α' below ∧
      ∀ z : I', (Data.code z).size ≤ 2 ^ 18 → Close (2 ^ 23) (δ * T) (L.run A z) ((layer x D y i Sum.isLeft M I' R' α').run A z) := by
  obtain ⟨h1, h2⟩ := family C.turns (tops (y := y) (f := f) c1) C.rest (C.first.wide c1) C.still hA.fair (fun vk => Charged.of_calls
    (bad := fun z => z.isRight ∧ x.B < (Data.code z).size) (f := f + x.B) (b := out + x.B + b) (by
      rintro (z | z) u v
      exacts [absurd rfl u, Nat.add_le_add_left (by simpa using v) _]) (hA.1 vk) (hA.2 vk).1
    (spends_more (fun _ _ h => by omega) (hA.2 vk).2)) hT
  refine ⟨⟨φ, Φ, Ch, c0, h1 fun θ k s t hS => ?_, M.pointwise _ plain hmk⟩, h2⟩
  obtain ⟨v1, v2, v3, v4, S', C', v5, v6⟩ := V θ k s t hS
  refine ⟨(C.rest θ).quick (tops (y := y) (f := f) c1) low_grounded (fun z hz => ⟨fun u => by
      cases z; exacts [absurd u Bool.false_ne_true, absurd hz Bool.false_ne_true], ?_⟩) hS, ⟨v3, v4, fun z hz l => ?_⟩,
    fun j hj a _ g => ⟨fun w => ⟨v1, v2 j hj a g w⟩, K θ k s t hS j hj a g⟩⟩
  · have := le_steps (y := y) bits z (Data.code z).size
    simp only [allPort, if_pos hz]; omega
  · exact Ends.mono (fun _ _ ⟨_, _, ⟨_, k', u, _⟩, _⟩ => v6 k' _ _ u) ((C'.host z _ s t k hz ⟨rfl, fun _ => l⟩ v5).ends low_grounded 0)
theorem solved_of {held : Adversary x → I' → Prog Q' R' α'} {e : ℕ → ℝ≥0∞}
    (ready : ∀ y, ∃ (p : Θ → L.Z → ℕ × Val) (m θ₀ bad S f start out b φ Φ : _), Fitted x D y i c δ M L p m θ₀ bad S f start out b ∧
      Viewed x D y i c δ M L p m S f out b φ Φ ∧ Linked x (library x D y i) i c R' M.ans S φ Ch ∧ φ.text ≤ 2 ^ 12 ∧ total x f start out b ≤ ownSteps x y c)
    {mk : Val → Bool} (plain : Cost.Plain mk M.ans (c 3)) (hmk : ∀ z : Q', mk (Data.code z) → below z) (c0 : M.size + 2 ^ 16 + Kept.text Ch ≤ c 0)
    (P : Prints c) (law : ∀ A, Sends Sum.isLeft A x.N → ∀ z, Close (2 ^ 23) e₁ (held A z) (L.run A z)) (he : ∀ T : ℕ, 1 ≤ T → δ * T + e₁ ≤ e T) :
    Kept.Solved x D i c I' R' α' below held e := by
  refine ⟨M, fun y A hA => ?_⟩
  obtain ⟨p, m, θ₀, bad, S, f, start, out, b, φ, Φ, C, V, K, s, t⟩ := ready y
  unfold total at t
  have := Nat.mul_le_mul_left x.N (show f + x.B ≤ f + x.B + 346 by omega)
  obtain ⟨h1, h2⟩ := ruled (T := ownSteps x y c) C V K plain hmk (by omega) P.1 ⟨(P.2 0 (by omega)).1, (P.2 1 (by omega)).1⟩ (by omega) hA
  exact ⟨h1, fun z hz => ((law A hA.1 z).trans (h2 z hz)).mono (he _ (by omega))⟩
end

theorem text_viewed (C : ℕ → Kept.Chain) : Kept.text (fun j => (C j).viewed) = Kept.text C + 24 := by
  simp only [Kept.text, Finset.sum_range_succ, Finset.sum_range_zero, viewed_size]; omega
variable {X : Chain x I' R' α'} [m : Merges x X.V] {lay : I' → PMF Wide.Patch} {at₀ : X.σ → Option Key} {view : X.σ × Wide.Patch → Val → Prop}
  {φ : Shape} {M : Reduction} {l v : Code} {seen : Val → Val} {rP : Cost.Rep Wide.Patch} {Φ : Val → ℕ} {A : Marking} {B : Turning} {s sa s' sb n b : ℕ}
  {f e a : Lin} {below : Q' → Bool} {held : Player (Shake.full x.C) (Output x.ρ x.W) → I' → Prog Q' R' α'} {err : ℕ → ℝ≥0∞}
  {P : ℕ → Bill}
def Room (c : ℕ → ℕ) (P : ℕ → Bill) (sa s' sb : ℕ) : Prop := 4 * sa + s' + 24 ≤ 5 * sb ∧ ∀ j < 2, ((P j).add 12).Under c j
theorem whole_size {Ml : Reduction} {a : Code} {z : ℕ} (h : Ml.size ≤ z) (h' : Small M s) :
    (wholeM Ml (flatM M l v a)).size ≤ z + 5 * s + l.size + 4 * v.size + 4 * a.size + 300 := by
  have := flat_small (l := l) (v := v) (a := a) h'
  simp only [wholeM, flatM, Reduction.comp, handler, Reduction.size, Code.size, Nat.size_zero, Nat.size_one] at *; omega
theorem flat_solved (H : Hyps x D) (hA : A.Holds x) (hB : B.Holds x (RelabelCert x)) (ans : Kept.AnsCert x i sa s' c' P X lay at₀ view φ)
    (law : ∀ P, Sends Sum.isLeft P x.N → ∀ z, Close (2 ^ 23) e₁ (held P z) ((flat' x X lay (fat x X at₀)).run P z))
    (small : Small M s) (chain : ∀ y, Chained x D i c δ M X lay view rP seen φ Φ l b f e a y) (hv : ∀ E t, ∃ k ≤ n, run E v t = pure (seen t, k))
    (form : φ.text ≤ 100) (still : Still X m fun _ => true) (hb : ∀ z, i = 4 → below z) (he : ∀ T : ℕ, 1 ≤ T → δ * T + e₁ ≤ err T)
    (cov : Joined c c' A B (5 * s + l.size + 4 * v.size + 5 * sb) n f e a) (room : Room c P sa s' sb) :
    Kept.Solved x D i c I' R' α' below (fun P => held ((lift x.C x.S).run P)) err := by
  have caps := H.caps
  obtain ⟨more, prints, p₁, p₂, c0, cov⟩ := cov
  obtain ⟨pA, eA, hA, a₁, a₂⟩ := hA
  obtain ⟨oB, eB, hB, b₁, b₂⟩ := hB
  obtain ⟨Ml, zl, C⟩ := lift_cert hA hB (by omega)
  obtain ⟨thin, a', Ch, za, zc, plain, same, short, ans⟩ := ans H.row H.fit (by omega)
  have size := whole_size (l := l) (v := v) (a := a') zl small
  refine solved_of (Θ := Ghost x) (δ := δ) (e₁ := e₁) (M := wholeM Ml (flatM M l v a')) (L := wholeL x X lay thin) (Ch := fun j => (Ch j).viewed) (fun y => ?_)
    (whole_plain plain more.1) (fun z h => hb z (of_decide_eq_true h)) (by have := room.1; rw [text_viewed]; omega) prints (fun P hP z => ?_) he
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
  obtain ⟨h1, h2⟩ := whole_ready H (Lins.lends H i _) C (Nat.add_assoc ..).symm U hJ (hv _) hl (fun θ t w h => (ans D y θ t w h).1) sees
    (by simp only [flatL, Lins.at, afford, at_add]; omega) (flatL_hash more f n) le_rfl more still short
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, h1, h2, ?_, by rw [text_beside, text_beside]; omega, le_trans ?_ own⟩
  · rintro θ k s w ⟨k₁, k₂, -, -, t, p, h₂, h₃, e⟩ j hj
    rw [pair_of e]
    exact ((ans D y θ _ _ (sees θ k₂ _ t _ p h₂ h₃).1).2 j hj _).view.under (room.2 j hj)
  simp (disch := omega) only [Marking.move, Marking.ends, Turning.ends, at_scale, at_add, at_plus, at_one, Price.on_at, atom, total, marking, one_mul]
  refine le_trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (?_ : _ ≤ _))) (le_trans (le_of_eq (Nat.add_comm ..))
    ((Nat.add_le_add_left ?_ _).trans_eq (Nat.add_assoc ..).symm)) <;> omega
end Rime.Counted.Blocks

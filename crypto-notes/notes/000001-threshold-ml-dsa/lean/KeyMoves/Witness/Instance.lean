import KeyMoves.Witness.Names
import KeyMoves.Statement.Claims
import KeyMoves.Proof.Members
import KeyMoves.Proof.Shares
import Mathlib.NumberTheory.LucasLehmer

/-! # A small instance of the model

* `design_ok`: the design meets `Design.Ok` at the errors `2 / p`, `2 / p` and `1 / p`, for the prime `p = 2 ^ 61 - 1` and any set of named places.
* `picks_ok`: the written sets meet `Picks.Ok`.
* `error_small`: the bound of `Realizes` is under `2 ^ -25` for up to `2 ^ 20` counted calls of each kind, so the claims have content here.

The rings are not those of ML-DSA, and nothing here is said of real sizes. -/
namespace KeyMoves.Witness
open Finset Function

instance : Fact (Nat.Prime 2305843009213693951) := ⟨(lucas_lehmer_sufficiency 61 (by simp) (by norm_num) : (mersenne 61).Prime)⟩
/-- Entry `i` of a short list of values, or 0. -/
def nth {M : Type} [Zero M] {w : ℕ} (y : Fin w → M) (i : ℕ) : M := if h : i < w then y ⟨i, h⟩ else 0
theorem nth_add {M : Type} [AddZeroClass M] {w : ℕ} (y z : Fin w → M) (i : ℕ) : nth (y + z) i = nth y i + nth z i := by unfold nth; split <;> simp
theorem nth_smul {M : Type} [AddCommGroup M] [Module F M] {w : ℕ} (a : F) (y : Fin w → M) (i : ℕ) : nth (a • y) i = a • nth y i := by
  unfold nth; split <;> simp
/-- The inverses of the differences of seven points. -/
def small (d : ℕ) : F :=
  [0, 1, 1152921504606846976, 1537228672809129301, 576460752303423488, 1844674407370955161, 1921535841011411626, 1976436865040309101].getD d 0
def twoTerms (γ : F) : F × F →ₗ[F] F := ⟨⟨fun v => γ * v.1 + γ * γ * v.2, fun _ _ => by simp; ring⟩, fun _ _ => by simp; ring⟩
/-- Seven points. The two coordinates of a key come from two outputs of a dealing, and they are two parts of the long opening. -/
def rings : Rings T₀ where
  pt j := (j : F)
  room := 7
  inv (x : F) := if x.val ≤ 7 then small x.val else - small (-x).val
  comb := twoTerms
  weigh := twoTerms
  joinCell w := ⟨⟨fun y => (((nth y 0).1.1, if 1 < w then (nth y 1).1.1 else (nth y 0).1.2), (nth y 0).2),
    fun _ _ => by split <;> simp [nth_add, Prod.ext_iff]⟩, fun _ _ => by split <;> simp [nth_smul, Prod.ext_iff]⟩
  joinCoin w := ⟨⟨fun y => nth y 0, fun _ _ => nth_add ..⟩, fun _ _ => nth_smul ..⟩
  cut w := ⟨⟨fun v h => if 1 < w then (if h.val = 0 then v.1 else if h.val = 1 then v.2 else 0, 0) else v,
    fun _ _ => by funext h; simp only [Pi.add_apply]; split_ifs <;> simp⟩, fun _ _ => by funext h; simp only [Pi.smul_apply]; split_ifs <;> simp⟩
  glue w := ⟨⟨fun y => ((nth y 0).1, if 1 < w then (nth y 1).1 else (nth y 0).2), fun _ _ => by split <;> simp [nth_add, Prod.ext_iff]⟩,
    fun _ _ => by split <;> simp [nth_smul, Prod.ext_iff]⟩

section
open Polynomial
variable {K : Type} [Field K] [Fintype K]
theorem share_le {p : K → Prop} {n : ℕ} (q : Polynomial K) (hq : q ≠ 0) (hn : q.natDegree ≤ n) (h : ∀ x, p x → q.eval x = 0) :
    share K p ≤ n / Fintype.card K := by
  classical
  rw [share_eq]
  have : #(univ.filter p) ≤ n := (Polynomial.card_le_degree_of_subset_roots fun x hx => (Polynomial.mem_roots hq).2 (h x (by simpa using hx))).trans hn
  exact div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity)
theorem two_rare (v : K × K) (hv : v ≠ 0) (b : K) : share K (fun γ => γ * v.1 + γ * γ * v.2 = b) ≤ 2 / Fintype.card K := by
  have hq : (C v.2 * X ^ 2 + C v.1 * X + C (-b) : K[X]) ≠ 0 := fun e => by
    have h₁ := congrArg (·.coeff 1) e; have h₂ := congrArg (·.coeff 2) e
    simp [coeff_X, coeff_C] at h₁ h₂
    exact hv (Prod.ext h₁ h₂)
  exact_mod_cast share_le (p := fun γ => γ * v.1 + γ * γ * v.2 = b) _ hq natDegree_quadratic_le fun x hx => by simp [← hx]; ring
theorem one_rare (z : K) (hz : z ≠ 0) (y : K) : share K (fun b => b * z = y) ≤ 1 / Fintype.card K := by
  have hq : (C z * X + C (-y) : K[X]) ≠ 0 := fun e => hz (by simpa [coeff_C] using congrArg (·.coeff 1) e)
  exact_mod_cast share_le (p := fun b => b * z = y) _ hq natDegree_linear_le fun x hx => by simp [← hx]; ring
end
theorem card_F : (Fintype.card F : ℝ) = 2305843009213693951 := by rw [ZMod.card]; norm_num
theorem rings_ok : rings.Ok (2 / 2305843009213693951) (2 / 2305843009213693951) (1 / 2305843009213693951) where
  errors := by norm_num
  zero := Nat.cast_zero
  units := by decide +kernel
  cells w hw c := ⟨fun h => if 1 < w ∧ h.val = 1 then ((c.1.2, 0), 0) else c, by by_cases h : 1 < w <;> simp [rings, nth, h, hw]⟩
  coins w hw c := ⟨fun _ => c, by simp [rings, nth, hw]⟩
  parts w hw v := by by_cases h : 1 < w <;> simp [rings, nth, h, hw]
  comb v hv b := card_F ▸ two_rare v hv b
  weigh v hv := card_F ▸ two_rare v hv 0
  blind z hz y := card_F ▸ one_rare z hz y

/-- The seven lines of the Fano plane. Each two of the seven points lie on one of them. -/
def fano : List (Finset ℕ) := [{1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 7}, {1, 5, 6}, {2, 6, 7}, {1, 3, 7}]
/-- A forest in which each member is a top. -/
def tops (K : Com T₀) (d : ℕ) (l : List (Finset ℕ)) : Layout :=
  ⟨l.toFinset, d, l, fun _ => none, fun W => rising (K.all \ W), fun _ x => x % 2 = 0⟩
/-- All sets of `f` lines, but the Fano plane for an own set-up of seven lines. -/
def layout (_ : Bool) (K : Com T₀) (kind : Kind) (L : Finset ℕ) : Layout := match kind with
  | .whole => tops K K.f (((rising K.all).sublistsLen K.f).map List.toFinset)
  | .own => if K.N = 7 then tops K 3 fano else tops K K.f (((rising L).sublistsLen K.f).map List.toFinset)
  | .pairs => tops K 0 []
/-- Place `100 w + 10 e + j` draws its keys for setting `w` and epoch `e`. -/
def design (named : List Place) : Design T₀ :=
  { H := name, rings := fun _ => rings, large := id, layout, named := fun p => p ∈ named, home := fun p => (⟨p / 100, false⟩, p % 100 / 10) }
/-- The committee of `N` lines for setting `w` and epoch `e`. -/
def com (w e N : ℕ) : Com T₀ := ⟨⟨w, false⟩, e, (List.range N).map fun i => some (100 * w + 10 * e + i + 1, 100 * w + 10 * e + i + 1)⟩
/-- The bad lines with the least other lines, and the first member over the bad lines. -/
def picks {T : Sorts} (D : Design T) : Picks T :=
  ⟨fun K => K.bad D ∪ least (K.f - #(K.bad D)) (K.all \ K.bad D), fun K L => ((D.forest K .own L).members.find? (K.bad D ∩ L ⊆ ·)).getD ∅⟩

/-- The instance meets the premises on names and rings. It has seven points, and it is not at the sizes of proofs/key-moves-by-rows.md. -/
theorem design_ok (named : List Place) : (design named).Ok (2 / 2305843009213693951) (2 / 2305843009213693951) (1 / 2305843009213693951) :=
  ⟨name_inj, fun _ => rings_ok⟩
/-- The written sets meet their premises, in each design. -/
theorem picks_ok {T : Sorts} (D : Design T) : (picks D).Ok D where
  plus K h := by
    have hb : K.bad D ⊆ K.all := filter_subset _ _
    have hN : #K.all = K.N := by simp [Com.all]
    refine ⟨subset_union_left, union_subset hb ((least_subset ..).trans sdiff_subset), ?_⟩
    have := h.1.2.2.1; have := h.2
    rw [picks, card_union_of_disjoint (disjoint_sdiff.mono_right (least_subset ..)), card_least (by rw [card_sdiff_of_subset hb]; omega)]
    omega
  own K L h hF := by
    obtain ⟨h1, -, h2, h3⟩ := hF.2.2.1 rfl
    obtain ⟨X, hX, hL, hc⟩ := exists_subsuperset_card_eq (s := K.bad D ∩ L) (t := L) inter_subset_right
      ((card_le_card inter_subset_left).trans h.2) (by omega)
    obtain ⟨U, hU, hXU⟩ := h2 X (mem_powersetCard.2 ⟨hL, hc⟩)
    rcases e : (D.forest K .own L).members.find? (K.bad D ∩ L ⊆ ·) with _ | V
    · exact absurd (hX.trans hXU) (by simpa using List.find?_eq_none.1 e U (List.mem_filter.2 ⟨hF.2.2.2.2.2.1 U hU, by simpa using hU⟩))
    · simp only [picks, e, Option.getD_some]
      exact ⟨by simpa using (List.mem_filter.1 (List.mem_of_find?_eq_some e)).2, by simpa using List.find?_some e⟩
/-- The bounds are under `2 ^ -25` for up to `2 ^ 20` counted calls of each kind. -/
theorem error_small {q₁ q₂ q₃ : ℕ} (h₁ : q₁ ≤ 2 ^ 20) (h₂ : q₂ ≤ 2 ^ 20) (h₃ : q₃ ≤ 2 ^ 20) :
    (q₁ * 128 ^ 2 * (2 / 2305843009213693951) + q₂ * (2 / 2305843009213693951) + q₃ * (1 / 2305843009213693951) : ℝ) < 1 / 2 ^ 25 := by
  have : (q₁ : ℝ) ≤ 2 ^ 20 := by exact_mod_cast h₁
  have : (q₂ : ℝ) ≤ 2 ^ 20 := by exact_mod_cast h₂
  have : (q₃ : ℝ) ≤ 2 ^ 20 := by exact_mod_cast h₃
  linarith

end KeyMoves.Witness

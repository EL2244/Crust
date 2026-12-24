import LargeFew.Statement.Claims
import MoulinTables.Witness.Rows

/-! # The printed rows meet the bounds on a profile -/
noncomputable section
namespace LargeFew.Witness
open Common Finset Function Classical
open MoulinTables (Row)

/-- N holders, f corrupt, up to κ slots and panels of T₁ and T₂. -/
structure Size where (N f κ T₁ T₂ : ℕ)
/-- The sizes in bounds. -/
def Size.Ok (s : Size) : Prop := 1 ≤ s.κ ∧ 2 * s.f + 2 * s.κ - 1 ≤ s.N ∧ s.f + s.κ ≤ s.T₁ ∧ s.T₁ ≤ s.T₂ ∧ s.T₂ ≤ s.N ∧ s.N + s.κ ≤ 256
/-- The profile admits each M from T₂ to N with each number of slots up to κ that fits. The makers are the first members of L, the widths are the least ones, and the
ranking is Moulin's. -/
def row (s : Size) (h : s.T₂ ≤ s.N) (N' T most : ℕ) (chain : Bool) (self : Fin N' → Option (Fin s.N)) (Said : Type) : Profile where
  N := s.N
  f := s.f
  N' := N'
  T := T
  T₁ := s.T₁
  T₂ := s.T₂
  most := most
  chain := chain
  admits M κ := 1 ≤ κ ∧ κ ≤ s.κ ∧ 2 * s.f + 2 * κ - 1 ≤ M ∧ s.T₂ ≤ M
  self := self
  maker x _ := if h' : s.T₂ ≤ #x.helpers then x.helpers.orderEmbOfCardLe h' else Fin.castLE h
  dev := (√((Row.three.smooth₁ + 32 * 1183 ^ 2) / (s.T₁ - s.f : ℕ)), √((Row.three.smooth₂ + 1200 ^ 2) / (s.T₂ - s.f : ℕ)))
  rank := Moulin.ranked
  Said := Said
/-- Conditions on a profile beside the bounds that the ideal steps read: the sizes of row A1 of proofs/tables-large-alone.md for all that is admitted, and makers inside L. -/
def Shaped (p : Profile) : Prop := (∀ M κ, p.admits M κ → 1 ≤ κ ∧ 2 * p.f + 2 * κ - 1 ≤ M ∧ p.f + κ ≤ p.T₁ ∧ p.T₁ ≤ p.T₂ ∧ p.T₂ ≤ M) ∧
  ∀ (x : p.Req) a t, Sized x → p.maker x a t ∈ x.helpers
variable {s : Size} (ok : s.Ok) (N' T most : ℕ) (chain : Bool) (self : Fin N' → Option (Fin s.N)) (Said : Type)
theorem card_first {n k : ℕ} (h : k ≤ n) : #({t | t.val < k} : Finset (Fin n)) = k := by
  rw [Fin.card_filter_val_lt, min_eq_right h]
theorem row_ok : (row s ok.2.2.2.2.1 N' T most chain self Said).Ok ∧ Shaped (row s ok.2.2.2.2.1 N' T most chain self Said) := by
  obtain ⟨a, b, c, d, e, g⟩ := id ok
  have s1 : 0 ≤ Row.three.smooth₁ := by unfold Row.smooth₁; positivity
  have s2 : 0 ≤ Row.three.smooth₂ := by unfold Row.smooth₂; positivity
  have w {x : ℝ} {m : ℕ} (hx : 0 ≤ x) (hm : 0 < m) : x ≤ m * √(x / m) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
  refine ⟨⟨⟨show s.T₂ + s.f < 2 * s.T₂ by omega, ⟨show s.T₂ ≤ 256 by omega, show s.f + 1 ≤ s.T₁ by omega, show s.f + 1 ≤ s.T₂ by omega⟩,
    fun _ => ⟨fun _ => card_first d, fun _ => card_fin _⟩,
    ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, w (by positivity) (show 0 < s.T₁ - s.f by omega), w (by positivity) (show 0 < s.T₂ - s.f by omega)⟩,
    MoulinTables.Honest.ranked_injective⟩, show s.N ≤ 256 by omega, fun M κ h => ?_, fun x _ => ?_⟩, fun M κ h => ?_, fun x _ t h => ?_⟩
  · simp only [row] at h ⊢; omega
  · simp only [row]; split_ifs
    exacts [(orderEmbOfCardLe _ _).injective, Fin.castLE_injective _]
  · simp only [row] at h ⊢; omega
  · simp only [row]
    split_ifs with h'
    exacts [orderEmbOfCardLe_mem .., (h' h.2.2.2.2).elim]
/-- A request on all holders and all slots fits, for each set of T signers. -/
theorem row_fits (hm : 1 ≤ most) (S : Finset (Fin N')) (hS : #S = T) : ∃ x : (row s ok.2.2.2.2.1 N' T most chain self Said).Req,
    Fits x ∧ x.signers = S ∧ x.helpers = univ ∧ x.slots = s.κ ∧ x.pairs.Nonempty := by
  obtain ⟨a, b, c, d, e, g⟩ := id ok
  exact ⟨⟨S, 0, univ, s.κ, 0, 0, univ, univ, univ⟩, ⟨⟨hS, a, le_rfl, b.trans (card_fin _).ge, e.trans (card_fin _).ge⟩, ⟨⟨0, hm⟩, mem_univ _⟩,
    ⟨⟨0, hm⟩, mem_univ _⟩, by simp⟩, rfl, rfl, rfl, ⟨(⟨0, hm⟩, ⟨0, hm⟩), mem_univ _⟩⟩

/-- 25, 50 and 100 holders with the slots and panels of specs/frazil-large.md, and 200 with the slots of Table 1 in proofs/frazil-large.md and the panels of
code/calc/variants/tables_few_costs.out. -/
def sizes : List Size := [⟨25, 8, 5, 13, 19⟩, ⟨50, 16, 9, 25, 36⟩, ⟨100, 33, 17, 50, 68⟩, ⟨200, 66, 34, 111, 133⟩]
theorem sizes_ok : ∀ s ∈ sizes, s.Ok := by simp [sizes, Size.Ok]
/-- The premises hold beside all corrupt sets in bounds, such sets of full size exist, and a request fits for each set S. -/
def Met (p : Profile) (κ : ℕ) : Prop := p.Ok ∧ Shaped p ∧ p.rank = Moulin.ranked ∧
  (∃ (C : Finset p.Helper) (Cs : Finset p.Signer), #C = p.f ∧ #Cs = p.T - 1 ∧ Bounded C Cs ∧ ∀ j, ∀ a ∈ p.self j, j ∈ Cs ↔ a ∈ C) ∧
  ∀ S : Finset p.Signer, #S = p.T → ∃ x : p.Req, Fits x ∧ x.signers = S ∧ x.helpers = univ ∧ x.slots = κ ∧ x.pairs.Nonempty
/-- **Inside:** 9 of 25, 17 of 50, 34 of 100 and 67 of 200, in both forms of lists. -/
theorem inside_rows : ∀ s ∈ sizes, ∀ (most : ℕ) (chain : Bool) (Said : Type), 1 ≤ most → ∃ p : Profile, p.N = s.N ∧ p.f = s.f ∧ p.N' = s.N ∧ p.T = s.f + 1 ∧
    p.T₁ = s.T₁ ∧ p.T₂ = s.T₂ ∧ p.most = most ∧ p.chain = chain ∧ p.Said = Said ∧ (∀ j, ∃ a ∈ p.self j, a.val = j.val) ∧ Met p s.κ := by
  intro s hs most chain Said hm
  have ok := sizes_ok s hs
  obtain ⟨a, b⟩ := row_ok ok s.N (s.f + 1) most chain some Said
  have c : #({t | t.val < s.f} : Finset (Fin s.N)) = s.f := card_first (by unfold Size.Ok at ok; omega)
  exact ⟨row s ok.2.2.2.2.1 s.N (s.f + 1) most chain some Said, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j => ⟨j, rfl, rfl⟩, a, b, rfl,
    ⟨_, _, c, c, ⟨a, c.le, c.trans_lt (Nat.lt_succ_self _)⟩, by rintro j _ ⟨⟩; rfl⟩, row_fits ok _ _ _ _ _ _ hm⟩
/-- **Outside:** any T from 1 on, so 3, 17 and 67, among any list of T or more signers, beside the same helpers. -/
theorem outside_rows : ∀ s ∈ sizes, ∀ (N' T most : ℕ) (chain : Bool) (Said : Type), 1 ≤ T → T ≤ N' → 1 ≤ most → ∃ p : Profile, p.N = s.N ∧ p.f = s.f ∧
    p.N' = N' ∧ p.T = T ∧ p.T₁ = s.T₁ ∧ p.T₂ = s.T₂ ∧ p.most = most ∧ p.chain = chain ∧ p.Said = Said ∧ (∀ j, p.self j = none) ∧ Met p s.κ := by
  intro s hs N' T most chain Said h1 h2 hm
  have ok := sizes_ok s hs
  obtain ⟨a, b⟩ := row_ok ok N' T most chain (fun _ => none) Said
  have c : #({t | t.val < s.f} : Finset (Fin s.N)) = s.f := card_first (by unfold Size.Ok at ok; omega)
  have c' : #({t | t.val < T - 1} : Finset (Fin N')) = T - 1 := card_first (by omega)
  exact ⟨row s ok.2.2.2.2.1 N' T most chain (fun _ => none) Said, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, a, b, rfl,
    ⟨_, _, c, c', ⟨a, c.le, c'.trans_lt (Nat.sub_lt h1 one_pos)⟩, nofun⟩, row_fits ok _ _ _ _ _ _ hm⟩

end LargeFew.Witness

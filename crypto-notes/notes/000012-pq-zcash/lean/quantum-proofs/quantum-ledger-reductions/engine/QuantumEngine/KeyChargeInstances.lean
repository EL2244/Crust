import TwoOracleStatements
import KeyStatements
import QuantumEngine.ClockInstances
/-! Toy instances with fixed sizes: places of a tree, the key bound and the charged bounds.
The proof of NamedToy has one round and no witness, so (W) holds trivially and every accepted form counts. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
set_option exponentiation.threshold 300
noncomputable section
namespace QueryEngine

open Classical
/-- Places of a binary tree: a call at the path π names its two children, and π' lies below π if it extends π. -/
def treePlaces {X Y : Type} (pos : X → List Bool) (l r : X → Y) : Places pos Y where
  fld x := [(false :: pos x, l x), (true :: pos x, r x)]
  sub π π' := π <:+ π'
  refl := List.suffix_refl
  below x κ hκ π s := by
    obtain ⟨b, e⟩ : ∃ b, κ.1 = b :: pos x := by
      rcases List.mem_pair.1 hκ with rfl | rfl <;> exact ⟨_, rfl⟩
    rw [e] at s
    exact ⟨(List.suffix_cons b _).trans s, fun c => by have := s.length_le; rw [← c] at this; simp at this⟩
  apart x := List.pairwise_pair.2 fun π a b => by
    have := (List.suffix_of_suffix_length_le a b (by simp)).eq_of_length (by simp)
    simp at this
/-- A root, its two children and a grandchild; the call x has the digest x. -/
def pos4 : Fin 4 → List Bool := ![[], [false], [true], [true, false]]
def tree4 : Places pos4 (Fin 4) :=
  treePlaces _ ![1, 0, 0, 0] ![2, 3, 0, 0]
/-- The reading below the root finds the three other calls. -/
theorem tree4_reading : ∀ x ≠ 0, x ∈ (tree4.down 2 0).eval (lk pos4 fun x => some x) := by
  have c : Cons pos4 (fun x => some x) fun x => some x := fun x y e => by
    obtain rfl : x = y := Option.some.inj e
    rw [lk, ← Finset.min_singleton]
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and, Option.some.injEq, mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h], h⟩⟩
  have k := fun n x x' f => (EngineResults.reading_proof tree4 (fun x => some x) n x).2.2 _ x' x' c f rfl
  intro x h
  fin_cases x
  · exact absurd rfl h
  · exact k 1 0 1 (by simp [tree4, treePlaces, pos4]) (mem_insert_self _ _)
  · exact k 1 0 2 (by simp [tree4, treePlaces, pos4]) (mem_insert_self _ _)
  · exact k 1 0 1 (by simp [tree4, treePlaces, pos4]) (mem_insert_of_mem (k 0 1 3 (by simp [tree4, treePlaces, pos4]) (mem_insert_self _ _)))

namespace NamedToy
section
variable {X Y K Rs : Type} {k : ℕ} [Fintype X] [DecidableEq X] [LinearOrder X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs]
  (x : X) {S : Option X → Finset (Vl K k Rs)} {ε : ℝ}
/-- Labels that name a call already occur with this chance. -/
theorem named_some : (S (some x)).card / Fintype.card (Vl K k Rs) - 31 / Fintype.card Y
    ≤ (U Y x S ε).inst.p fun u => u.2.2 ≠ none := by
  have r := (toy (Y := Y) (Val := Vl K k Rs) x).record' (fun _ => ()) (fun w x' => if x' = x then w.1 else none) (k := 1)
    (fun w => by
      exact_mod_cast (card_le_card (t := {x}) fun x' h => by
        by_contra c; simp [notMem_singleton.1 c] at h).trans (card_singleton x).le) (toy_works x).1
  rw [sub_le_iff_le_add, ← coin_pr (Y := Y) x, ← (toy x).comp_pr]
  refine (pj_le_or (fun b h => ?_) _).trans (add_le_add le_rfl (r.trans (div_le_div_of_nonneg_right
    (by norm_num [toy]) (Nat.cast_nonneg _))))
  refine (Classical.em _).imp_left fun c => ⟨(b.1.1.1, (), some x), Option.some_ne_none x, ⟨⟨rfl, h.2⟩, rfl⟩, ?_⟩
  obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 h.1
  show R.val b.1.1.1 b = _
  rw [e]; exact c x y (by simp [e])
/-- The first use, for any Θ and with its parameters. -/
theorem full (ε0 : 0 < ε) (hS : ∀ Z, ((S Z).card : ℝ) ≤ ε * Fintype.card (Vl K k Rs)) : ∃ (Φ : FPar) (P : EP),
    let ν : Num := ⟨β, 1, 1, 1, 1, 1, 2 * ε, 2, 0, 1 / 8, 0, 0, 0, 0, 0, 0, fun _ => 2, Φ, P⟩
    P.e1 = 1 / 2 ∧ (∀ Θ, Full (𝒯 := fun _ : Unit => toy x) (fun _ => 1) ν (fun _ => U Y x S ε) Θ fun _ _ => False) ∧
    ν.bound (Fintype.card Y) ≤ 1 / 4 + 103 * ε + 528 / Fintype.card Y := by
  obtain ⟨n, C, fp⟩ := fillPar_ex (ν := 2) (ζ := 1 / 10) (N := 1) (N' := 1) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl
  obtain ⟨P, hP, pν, p1, p2, pC, -, -, hm, hδ, -⟩ := ep_ex (ν := 2) (e1 := 1 / 2) (e2 := 3 / 5) (c0 := 3 / 10) (n := 1)
    (ω0 := 1 / 8) (C := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by norm_num) le_rfl le_rfl
  have o := ok (Y := Y) x ε0 hS fp
  have st := fun c => (o.inst.starts one_pos one_pos hP pν c).1
  refine ⟨⟨2, 1 / 10, 1, 1, _, n, C⟩, P, p1, fun Θ => ⟨⟨fun _ u _ _ b w _ v => v.elim, by simp [Inst.p, pj_false],
      one_pos, one_pos, hP, pν, by simp only [p2]; norm_num, pC.ge, by norm_num, by simpa using hm,
      by simp only [p2]; exact hδ.le.trans_eq (by ring), ?_,
      o.inst.advIn0 Function.injective_id Function.injective_id, ⟨grid0 (o.inst.after st).1 Function.injective_id _, ?_⟩⟩,
      fun _ => o⟩, ?_⟩
  · rw [Fintype.sum_unique, one_mul]; exact (o.inst.ops.eT_zero _ fun _ _ => rfl).le
  · rw [Fintype.sum_unique, one_mul]
    exact (sum_eq_zero fun a _ => if_neg fun c => c.elim (fun ⟨_, _, _, _, _, _, c⟩ => c.1 c.2) fun c => c.1 c.2).le
  · have : (0 : ℝ) ≤ (Fintype.card Y : ℝ)⁻¹ := by positivity
    simp only [Num.bound, Num.from, Bg.Lam, Bg.res, β, p1, div_eq_mul_inv]
    norm_num
    linarith
end
/-- Two calls, names of 32 bits and coins of 16 bits; the coin 0 is bad for the call true. -/
def S16 (Z : Option Bool) : Finset (Vl (ZMod 2) 16 Unit) := if Z = some true then {0} else ∅
abbrev U16 := U (Fin 32 → Bool) true S16 (1 / 2 ^ 16)
theorem card16 : (Fintype.card (Vl (ZMod 2) 16 Unit) : ℝ) = 2 ^ 16 := by simp; norm_num
theorem card32 : (Fintype.card (Fin 32 → Bool) : ℝ) = 2 ^ 32 := by simp; norm_num
theorem dens16 (Z) : ((S16 Z).card : ℝ) ≤ 1 / 2 ^ 16 * Fintype.card (Vl (ZMod 2) 16 Unit) := by
  rw [card16, S16]; split_ifs <;> simp
theorem low16 : (1 : ℝ) / 2 ^ 17 ≤ (S16 (some true)).card / Fintype.card (Vl (ZMod 2) 16 Unit) - 31 / Fintype.card (Fin 32 → Bool) := by
  rw [card16, card32, S16, if_pos rfl, card_singleton]; norm_num
/-- Keys of 8 bits: every label has the key 0, which is valid iff the point names no call. -/
def keys16 : KeyD U16.inst.M (Fin 8 → Bool) := ClockToy.D fun _ => false
/-- All hypotheses of key_programs and key_finder_bound; a sound label with no valid key occurs with chance in [2^-17, 2^-9]. -/
theorem key_closed : ∃ (Φ : FPar) (j m' : ℕ), U16.inst.Ok (fun _ => 2) Φ 1 4 1 1 0 ∧ tq (Fin 8 → Bool) j ^ 2 ≤ 1 ∧ 0 < m' ∧
    (Fintype.card (Fin 8 → Bool) : ℝ) ≤ 2 * m' ^ 2 ∧ U16.inst.P.F1 U16.inst.φ ≤ 1 / 2 ^ 10 ∧ (∀ u, U16.inst.M.valid u = ∅) ∧
    AdvIn (fun _ : Unit => 1) (fun _ => U16.inst) (fun _ => 2) 1 4 0 0 ∧
    U16.inst.WK keys16 ∧ AdvK (fun _ : Unit => 1) (fun _ => U16.inst) (fun _ => keys16) Φ 4 1 j 1 m' 0 0 ∧
    1 / 2 ^ 17 ≤ U16.inst.p (U16.inst.ΘK keys16) ∧ U16.inst.p (U16.inst.ΘK keys16) ≤ 1 / 2 ^ 9 := by
  obtain ⟨Φ, j, m', ζ, o, hj, hm, f, a, nv, w, c, θ⟩ := ClockToy.keyed (Y := Fin 32 → Bool) true (fun _ : Fin 8 => false)
    (by norm_num) dens16
  have b := EngineResults.key_finder_bound (fun _ => o) (by norm_num) hj one_pos (fun _ => zero_le_one) (by simp) (fun _ => f) a
    (fun _ => nv) (fun _ => w) hm c (α := 1 / 4) (by norm_num) le_rfl
  refine ⟨Φ, j, m', o, hj, Nat.pos_of_ne_zero fun z => ?_, hm, f.trans (by rw [card32]; norm_num), nv, a, w, c,
    (low16.trans (named_some true)).trans_eq (congrArg _ (funext fun u => propext (θ u).symm)), ?_⟩
  · rw [z] at hm; norm_num at hm
  · rw [Fintype.sum_unique, one_mul, ζ, card32] at b
    change _ * U16.inst.p (U16.inst.ΘK keys16) ≤ _ at b
    norm_num at b ⊢
    linarith
/-- All hypotheses of charged_bound with Θ empty and every form charged; a charged form occurs with chance at least 2^-17, and the bound is below 1. -/
theorem charged_closed : ∃ (ν ν' : Num) (V : Unit → Use (toy (Y := Fin 32 → Bool) (Val := Vl (ZMod 2) 16 Unit) true) (fun _ => ()) ν.Γ ν.β)
    (C : ∀ κ, Charge (V κ)), Full (𝒯 := fun _ => toy true) (fun _ => 1) ν V (fun _ _ => False) (fun _ _ => False) ∧
    (∀ κ, (C κ).Ok ν') ∧ ν'.r = ν.r ∧ ν'.t = ν.t ∧ ν'.lb = ν.lb ∧ Second (fun _ => 1) ν' (fun κ => (C κ).inst) (fun _ _ => False) ∧
    1.03 * ν.P.e1 ≤ ν'.P.e1 ∧ 1 / 2 ^ 17 ≤ (C ()).inst.p (fun _ => True) ∧
    ν.bound (Fintype.card (Fin 32 → Bool)) + ν'.second ≤ 0.51 := by
  obtain ⟨Φ, P, e, f, b⟩ := full (Y := Fin 32 → Bool) true (by norm_num) dens16
  obtain ⟨ν', C, -, c, ⟨r, t, l, e', s, n⟩, h, -⟩ := works' (Y := Fin 32 → Bool) true (by norm_num) dens16
  refine ⟨_, ν', fun _ => U16, fun _ => C, f _, fun _ => c, r, t, l, h, by rw [← e] at e'; exact e',
    (low16.trans (named true)).trans ((pj_proj _).le_of (pj_proj _) (pj_mul_of' fun b ⟨u, _, a⟩ =>
      ⟨u, trivial, ⟨⟨a.1.1, n _ _ _⟩, a.1.2⟩, a.2⟩) _), (add_le_add b s.le).trans ?_⟩
  rw [card32]; norm_num
/-- The same for charged_bound_lin, with a bound of 2^-9. -/
theorem charged_lin_closed : ∃ (ν ν' : Num) (V : Unit → Use (toy (Y := Fin 32 → Bool) (Val := Vl (ZMod 2) 16 Unit) true) (fun _ => ()) ν.Γ ν.β)
    (C : ∀ κ, Charge (V κ)), FullL (𝒯 := fun _ => toy true) (fun _ => 1) ν 4 V (fun _ _ => False) (fun _ _ => False) ∧
    (∀ κ, (C κ).Ok ν') ∧ ν'.r = ν.r ∧ ν'.t = ν.t ∧ ν'.lb = ν.lb ∧ SecondL (fun _ => 1) ν' 4 (fun κ => (C κ).inst) (fun _ _ => False) ∧
    1.03 * ν.P.e1 ≤ ν'.P.e1 ∧ 1 / 2 ^ 17 ≤ (C ()).inst.p (fun _ => True) ∧
    ν.Psi (Fintype.card (Fin 32 → Bool)) + ν.ph 4 / (1 - ν.P.δ) ^ 2 + ν'.ph 4 / (1 - ν'.P.δ) ^ 2 ≤ 1 / 2 ^ 9 := by
  obtain ⟨ν, ν', V, C, f, c, ⟨r, t, l, e, n⟩, h, p, b⟩ := worksL (Y := Fin 32 → Bool) true (by norm_num) dens16 (δ := 1 / 2 ^ 10)
    (by norm_num) (by norm_num)
  refine ⟨ν, ν', V, C, f _, c, r, t, l, h, e, (low16.trans p).trans ((pj_proj _).le_of (pj_proj _) (pj_mul_of' fun b ⟨u, _, a⟩ =>
      ⟨u, trivial, ⟨⟨a.1.1, n _ _ _⟩, a.1.2⟩, a.2⟩) _), b.trans ?_⟩
  rw [card32]; norm_num
end NamedToy

end QueryEngine

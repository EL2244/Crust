import DeciderStatements
import LinearAmpStatements
import FreeTimeStatements
import NameLayerStatements
import SelectionStatements
import UnreadClockStatements
import Mathlib.FieldTheory.Finite.GaloisField
/-! The run that asks a name and then the coin at its digest, at fixed sizes: names of 128 bits, coins of 36 bits. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding hiding Flags
noncomputable section
namespace QueryEngine

open Classical QueryEngine.LayerBudget
set_option synthInstance.maxSize 1024
namespace FixedToy
abbrev Nm := GaloisField 2 128
instance : Fintype Nm := Fintype.ofFinite _
theorem cardNm : (Fintype.card Nm : ℝ) = 2 ^ 128 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 128 (by norm_num)]; norm_num
abbrev G := GaloisField 2 16
instance : Fintype G := Fintype.ofFinite _
theorem cardG : Fintype.card G = 2 ^ 16 := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 16 (by norm_num)
abbrev Rs := GaloisField 2 20
instance : Fintype Rs := Fintype.ofFinite _
theorem cardRs : Fintype.card Rs = 2 ^ 20 := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 20 (by norm_num)
abbrev Cn := Vl G 1 Rs
theorem cardCn : (Fintype.card Cn : ℝ) = 2 ^ 36 := by simp [cardG, cardRs]; norm_num
abbrev T := toy (Y := Nm) (Val := Cn) true
/-- One bad coin if the point names a call, none if it does not. -/
def S (Z : Option Bool) : Finset Cn := Z.elim ∅ fun _ => {0}
theorem S_card (Z : Option Bool) : ((S Z).card : ℝ) ≤ 1 := by cases Z <;> simp [S]
theorem hS (Z : Option Bool) : ((S Z).card : ℝ) ≤ 1 / 2 ^ 36 * Fintype.card Cn := by
  rw [cardCn]; exact (S_card Z).trans (by norm_num)
theorem low : (0 : ℝ) < (S (some true)).card / Fintype.card Cn - 31 / Fintype.card Nm := by
  rw [cardCn, cardNm]; simp [S]; norm_num
/-- The hypotheses of charged_bound, for any Θ; a form is selected with positive chance and the bound is below 0.51. -/
theorem charged : ∃ (ν ν' : Num) (U : Unit → Use T (fun _ => ()) ν.Γ ν.β) (C : ∀ κ, Charge (U κ)),
    (∀ Θ, Full (𝒯 := fun _ => T) (fun _ => 1) ν U Θ fun _ _ => False) ∧ (∀ κ, (C κ).Ok ν') ∧
    (ν'.r = ν.r ∧ ν'.t = ν.t ∧ ν'.lb = ν.lb ∧ 1.03 * ν.P.e1 ≤ ν'.P.e1 ∧ ∀ z Z b, (C ()).N z Z b) ∧
    Second (fun _ => 1) ν' (fun κ => (C κ).inst) (fun _ _ => False) ∧
    (0 < (U ()).inst.p fun _ => True) ∧ ν.bound (Fintype.card Nm) + ν'.second ≤ 0.51 := by
  have ε0 : (0 : ℝ) < 1 / 2 ^ 36 := by norm_num
  obtain ⟨ν', Cg, -, c, ⟨a1, a2, a3, a4, a5, a6⟩, s, -⟩ := NamedToy.works' (Y := Nm) true ε0 hS
  obtain ⟨n, C, fp⟩ := fillPar_ex (ν := 2) (ζ := 1 / 10) (N := 1) (N' := 1) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl
  obtain ⟨P, hP, pν, p1, p2, pC, -, -, hm, hδ, -⟩ := ep_ex (ν := 2) (e1 := 1 / 2) (e2 := 3 / 5) (c0 := 3 / 10) (n := 1)
    (ω0 := 1 / 8) (C := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by norm_num) le_rfl le_rfl
  have o := NamedToy.ok (Y := Nm) true ε0 hS fp
  have st := fun c => (o.inst.starts one_pos one_pos hP pν c).1
  refine ⟨⟨NamedToy.β, 1, 1, 1, 1, 1, 2 * (1 / 2 ^ 36), 2, 0, 1 / 8, 0, 0, 0, 0, 0, 0, fun _ => 2, ⟨2, 1 / 10, 1, 1, _, n, C⟩, P⟩,
    ν', fun _ => NamedToy.U Nm true S _, fun _ => Cg, fun Θ => ⟨⟨fun _ u _ _ b w _ v => v.elim, by simp [Inst.p, pj_false],
      one_pos, one_pos, hP, pν, by simp only [p2]; norm_num, pC.ge, by norm_num, by simpa using hm,
      by simp only [p2]; exact hδ.le.trans_eq (by ring), ?_,
      o.inst.advIn0 Function.injective_id Function.injective_id, ⟨grid0 (o.inst.after st).1 Function.injective_id _, ?_⟩⟩,
      fun _ => o⟩, fun _ => c, ⟨a1, a2, a3, p1 ▸ a4, a6⟩, s, low.trans_le (NamedToy.named true), ?_⟩
  · rw [Fintype.sum_unique, one_mul]; exact (o.inst.ops.eT_zero _ fun _ _ => rfl).le
  · rw [Fintype.sum_unique, one_mul]
    exact (sum_eq_zero fun a _ => if_neg fun c => c.elim (fun ⟨_, _, _, _, _, _, c⟩ => c.1 c.2) fun c => c.1 c.2).le
  · simp only [Num.bound, Num.from, Bg.Lam, Bg.res, NamedToy.β, p1, a5, cardNm]
    norm_num
/-- The hypotheses of charged_bound_sum, for any Θ, with a bound below 1/25. -/
theorem charged_sum : ∃ (ν ν' : Num) (U : Use T (fun _ => ()) ν.Γ ν.β) (C : Charge U) (B t t' : ℝ),
    U.std.Hyp ν.e ν.cm ∧ U.inst.Ok ν.cm ν.Φ ν.r ν.n ν.t ν.lb ν.η ∧ U.std.ops.F1 T.comp.φ ≤ B ∧
    (∀ Θ, RestL (fun _ : Unit => 1) ν 4 (fun _ => U.inst) Θ fun _ _ => False) ∧
    C.inst.Ok ν'.cm ν'.Φ ν'.r ν'.n ν'.t ν'.lb ν'.η ∧ SecondL (fun _ : Unit => 1) ν' 4 (fun _ => C.inst) (fun _ _ => False) ∧
    ν.Tail Unit 4 t ∧ ν'.Tail Unit 4 t' ∧ 1.03 * ν.P.e1 ≤ ν'.P.e1 ∧ (∀ z Z b, C.N z Z b) ∧
    (0 < U.inst.p fun _ => True) ∧ ν.main B + t + t' ≤ 1 / 25 := by
  obtain ⟨ν, ν', U, C, h, c, ⟨a1, a2, a3, a4, a5⟩, s, l, b⟩ := NamedToy.worksL (Y := Nm) true (by norm_num) hS
    (δ := 1 / 100) (by norm_num) (by norm_num)
  have o := (h fun _ _ => True).ok ()
  refine ⟨ν, ν', U (), C (), _, _, _, o.std, o.inst, o.F1, fun Θ => (h Θ).toRestL,
    (onceL (fun _ => one_pos.le) (by simp) (h fun _ _ => True) c a1 a2 a3 s a4).1 (), s, .inl rfl, .inl rfl, a4, a5,
    low.trans_le l, le_trans b ?_⟩
  rw [cardNm]; norm_num
/-- The two theorems on this run, for any Θ. -/
theorem charged_use : (∃ (ν : Num) (U : Use T (fun _ => ()) ν.Γ ν.β) (C : Charge U), (0 < U.inst.p fun _ => True) ∧
      ∀ Θ : U.M.U → Prop, ‖pj (fun b => ∃ u, U.M.occ u b ∧ (Θ u ∨ C.N u.1 u.2.2 b)) T.comp.φ‖ ^ 2 ≤ 0.51) ∧
    ∃ (ν : Num) (U : Use T (fun _ => ()) ν.Γ ν.β) (C : Charge U), (0 < U.inst.p fun _ => True) ∧
      ∀ Θ : U.M.U → Prop, U.inst.p Θ + C.inst.p (fun u => ¬ Θ u) ≤ 1 / 25 := by
  obtain ⟨ν, ν', U, C, h, c, ⟨a1, a2, a3, a4, -⟩, s, l, b⟩ := charged
  obtain ⟨μ, μ', V, D, B, t, t', s1, o, f, r, o', s', k, k', e, -, l', b'⟩ := charged_sum
  refine ⟨⟨ν, U (), C (), l, fun Θ => ?_⟩, μ, V, D, l', fun Θ => ?_⟩
  · simpa using (EngineResults.charged_bound (fun _ => one_pos.le) (by simp) (h fun _ => Θ) c a1 a2 a3 s a4).2.trans b
  · have := (EngineResults.charged_bound_sum (fun _ => one_pos.le) (by simp) (fun _ : Unit => V.std) (fun _ => T.comp.φ)
      (fun _ => D.N) (fun _ => D.hw) (fun _ => D.Brk) (fun _ => s1) (fun _ => o) (fun _ => f) (r fun _ => Θ)
      (fun _ => o') s' k k' e).trans b'
    simp only [Fintype.sum_unique, one_mul] at this
    exact this

/-- The coins whose first 16 bits are zero. -/
def zero : Finset Cn := univ.filter fun v => v.1 = 0
theorem zero_card : (zero.card : ℝ) = 2 ^ 20 := by
  have : zero = univ.image fun r : Rs => ((0 : Fin 1 → G), r) := by ext ⟨a, r⟩; simp [zero, eq_comm]
  rw [this, card_image_of_injective _ fun _ _ e => (Prod.ext_iff.1 e).2]; simp [cardRs]; norm_num
theorem zero_ne : zero.Nonempty := ⟨(0, 0), by simp [zero]⟩
theorem zero_dens {ι : Type} (i : ι) : dens (fun _ => zero) i = 1 / 2 ^ 16 := by
  rw [dens, zero_card, cardCn]; norm_num
theorem one {α : Type} [Fintype α] {p : α → Prop} {_ : DecidablePred p} (a : α) (h : ∀ z, p z → z = a) :
    ((univ.filter p).card : ℝ) ≤ 1 := by
  exact_mod_cast card_le_one.2 fun x hx y hy => (h x (mem_filter.1 hx).2).trans (h y (mem_filter.1 hy).2).symm
section
variable {Y Val : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Val] [DecidableEq Val] [Nonempty Val]
/-- The run as a program with layers, with the second coin layer classical. -/
def fl : (toy (Y := Y) (Val := Val) true).wide.Fl 1 :=
  let f := tfl (Val := Val) true (fun _ : Option Y => True) (.inr ⟨rfl, fun _ => trivial⟩)
  ⟨f.cl, f.ko, f.kn, f.kv, fun H g w n => by rw [Two.wide_real] at n; convert f.unset H g w n <;> rfl⟩
theorem fl_bud : (fl (Y := Y) (Val := Val)).Bud univ 1 1 2 :=
  have b := (tfl_works (Val := Val) true (fun _ : Option Y => True) (.inr ⟨rfl, fun _ => trivial⟩)).1
  ⟨b.use, b.wd.imp fun _ k => ⟨k.1, k.2.1, fun H g w n => by rw [Two.wide_real] at n; convert k.2.2 H g w n <;> rfl⟩,
    fun H g w n => by rw [Two.wide_real] at n; convert b.few H g w n <;> rfl⟩
end
/-- label_drift_layers on this run: one quantum and one classical coin layer, the label read from the names,
16 zero bits. -/
theorem drift : (fl (Y := Nm) (Val := Cn)).Bud univ 1 1 2 ∧ NamedToy.R.Res T.wide 64 ∧ ∀ hr : 0 < ((1 : ℕ) : ℝ) + 1,
    ∑ z, ∑ l, 1 * ev ((fw fl.flags hr one_pos z).filt (pj fun b => b.2 z ∈ zero ∧ z = b.1.1.1) (cell z (avg zero)) 1)
      (pj (fun b => NamedToy.R.val z b = l) T.wide.comp.φ) ≤ 13 / 2 ^ 16 := by
  have r : NamedToy.R.Res T.wide 64 := .inl (by simp [Wide.tot, Two.wide, toy]; norm_num)
  refine ⟨fl_bud, r, fun hr => (EngineResults.label_drift_layers NamedToy.R fl (e := 1 / 2 ^ 16) (p := 1 / 2 ^ 16) r hr one_pos
    (by norm_num) fl_bud (by norm_num) (fun _ _ => zero) (fun _ _ => zero_ne) (fun _ => zero) (fun _ _ => Subset.rfl)
    (by norm_num) (fun _ => by rw [zero_card, cardCn]; norm_num) (fun z _ b => b.2 z ∈ zero) (fun z a => z = a.1.1)
    (fun a => one a.1.1 fun _ e => e) (fun _ _ _ k _ => k) (τ := fun _ _ => 1) (w := fun _ _ => 1) (cb := 1)
    (fun _ _ => one_pos) (fun _ _ => one_pos.le) (fun _ _ => le_rfl) one_pos.le
    fun _ _ => by rw [zero_dens]; norm_num).trans ?_⟩
  have s : √(((1 : ℕ) : ℝ) + 1) ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have s0 := Real.sqrt_nonneg (((1 : ℕ) : ℝ) + 1)
  have m := min_le_left (1 : ℝ) (2 * √(1 / 2 ^ 16) + 1 / 2 ^ 16)
  rw [cardNm]
  generalize √(((1 : ℕ) : ℝ) + 1) = a at s s0
  generalize min (1 : ℝ) _ = b at m
  push_cast
  nlinarith

/-- The data of the named run with 16 zero bits: the bad coin has density 2^-20 among the coins with the zero bits. -/
def M : Data (sig2 (Option Nm × Option Cn) Bool Nm (Option Nm) G Rs 1) :=
  { NamedToy.M Nm S (1 / 2 ^ 20) with ok := fun _ _ => zero }
theorem hyp : M.Hyp 1 1 1 1 :=
  have h := NamedToy.hyp (Y := Nm) (ε := 1 / 2 ^ 20) (S := S) fun Z => by
    rw [cardCn]; exact (S_card Z).trans (by norm_num)
  { h with
    ok_ne := fun _ _ => zero_ne
    zero := fun z Z b s _ _ => by
      have a : b.2 z ∈ S Z := s.2
      show b.2 z ∈ zero
      cases Z with
      | none => exact absurd a (notMem_empty _)
      | some x => rw [mem_singleton.1 a]; simp [zero]
    B_dens := fun Z _ _ _ _ => by
      show ((zero ∩ S Z).card : ℝ) ≤ 1 / 2 ^ 20 * zero.card
      rw [zero_card]
      exact (Nat.cast_le.2 (card_le_card inter_subset_right)).trans ((S_card Z).trans (by norm_num)) }
/-- One key on a clock with two segments. -/
def clock : OneC (sig2 (Option Nm × Option Cn) Bool Nm (Option Nm) G Rs 1) :=
  ⟨M, T.comp, 2, T.plainFl.flags, useg (h := 1) (m := 1) (e := 1) one_pos rfl le_rfl, 1, 1, ⟨one_pos, one_pos⟩,
    4000 * 2 ^ 20, 1 / 2 ^ 10, 1, 1, fun _ _ => 3, fun _ _ => 3, fun _ _ => 1 / (1000 * 2 ^ 20), fun _ _ => 1 / 2 ^ 20⟩
theorem clock_ok {P : UP} (hP : P.Hyp) (p1 : P.ν = 4000 * 2 ^ 20 + 6) (p2 : P.e0 = 1 / 2 ^ 10) (p3 : P.ℓ = 200) :
    clock.Ok 1 1 1 1 (fun _ => 3) P (1 / 2 ^ 20) where
  hyp := hyp
  none _ := rfl
  Wt := ⟨2, fun _ => (card_le_univ _).trans_eq (Fintype.card_fin 2), fun _ _ => by
    show (200 : ℝ) * (1 / (1000 * 2 ^ 20)) * ((1 : ℕ) + 1) * (√1 + (2 : ℕ) * 1) ≤ (2 * (2 : ℕ) * 1 + √1) * (1 / 2 ^ 20)
    norm_num⟩
  ε0 _ _ := by show (0 : ℝ) ≤ 1 / 2 ^ 20; norm_num
  ν0 := by dsimp only [clock]; norm_num
  e0 := by dsimp only [clock]; norm_num
  lam := one_pos.le
  a0 := one_pos
  α1 _ _ := by dsimp only [clock]; norm_num
  τ0 _ _ := by dsimp only [clock]; norm_num
  τβ0 _ _ := by dsimp only [clock]; norm_num
  G _ _ := by dsimp only [clock, M, NamedToy.M]; norm_num
  τ _ _ := by dsimp only [clock]; norm_num
  τ1 _ _ := by dsimp only [clock]; norm_num
  τ2 _ _ := by
    show 2 * √(1 / (1000 * 2 ^ 20)) ≤ 1 / (((1 : ℕ) : ℝ) + 1)
    have : √(1 / (1000 * 2 ^ 20)) ≤ 1 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    rw [Nat.cast_one]; linarith
  hop _ := by
    show ∑ _i ∈ range 1, (3 : ℝ) * (4.05 * (1 / (1000 * 2 ^ 20)) * (((1 : ℕ) : ℝ) + 1) ^ 2 / 3) ≤ _
    norm_num
  cm0 _ := three_pos
  cm _ _ := le_rfl
  par := hP
  floor := p2
  top _ _ := by rw [p1]; dsimp only [clock]; norm_num
  places := by rw [p3]; show ((Fintype.card Unit : ℕ) : ℝ) ≤ 200; simp
theorem mu {c μ : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 16) (h : 5 ≤ μ) {π : Option Nm → Option Bool → ℝ} (hπ : ∀ z l, π z l ≤ c) :
    Mu univ (fun _ => zero) M.shows 2 (0 : ℕ) π μ := by
  have d : √(1 / 2 ^ 16 : ℝ) ≤ 1 / 2 ^ 8 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  refine ⟨fun _ => c, 1 / 4, 1, 16, hπ, fun _ => c0, by norm_num, by norm_num, by norm_num, fun z _ => ?_, fun z _ => ?_,
    fun x => ?_, le_trans ?_ h⟩
  · rw [zero_dens]; nlinarith [Real.sqrt_nonneg (1 / 2 ^ 16 : ℝ)]
  · rw [zero_dens]; linarith
  · rw [Fintype.sum_eq_single (⟨x.1.1, mem_univ _⟩ : (univ : Finset (Option Nm)))
      fun z ne => by exact if_neg fun e => ne (Subtype.ext e)]
    split_ifs <;> linarith
  · norm_num
/-- clock_nest_F1 and clock_nest_theorem on one instance: F1 ≤ 2^-20, a form is selected with positive chance,
and the bound is at most 1/40. -/
theorem clock_works : ∃ N : NumU, RestC (fun _ : Unit => 1) N 1 (1 / 2 ^ 20) (fun _ => clock) (fun _ _ => False)
      (fun _ => (clock.eng N.r).priorV N.P N.Q N.n) ∧
    1 ≤ N.Q.C ∧ N.n * (1 + N.Q.e / N.Q.lam) ≤ 4 ∧ N.a 4 ≤ 1 / 4 ∧ clock.inst.P.F1 clock.φ ≤ 1 / 2 ^ 20 ∧
    (0 < clock.inst.p fun _ => True) ∧ (clock.inst.p fun _ => True) ≤ 1 / 40 ∧
    N.mainC 1 (1 / 2 ^ 20) (1 / 2 ^ 20) + N.ph 4 / (1 - N.Q.δ) ≤ 1 / 40 := by
  obtain ⟨N, h, a1, a2, a3, b⟩ := rest_toyC (I := clock) (r := 1) (cm := fun _ => 3) (ν := 4000 * 2 ^ 20 + 6)
    (x := 1 / 2 ^ 20) (by norm_num) rfl rfl (by norm_num) (fun _ => clock_ok) (fun u b w _ v => v.elim)
    Function.injective_id Function.injective_id Function.injective_id
  have f : clock.inst.P.F1 clock.φ ≤ 1 / 2 ^ 20 := by
    refine (EngineResults.clock_nest_F1 (h.ok ()) (q := 2) (qc := 0) (Q := 2) (ϖ := fun _ => 1) (rb := 1) (by simp [clock])
      (NamedToy.R.labels T) rfl (T.plain_bud univ (k := 1) fun _ _ => le_rfl).bud
      (fun _ _ => card_le_card inter_subset_right) (by dsimp only [clock]; norm_num) (kn := 2)
      (fun _ => (card_le_univ _).trans_eq (Fintype.card_fin 2)) (fun _ _ _ => mem_univ _)
      (fun a => one a.1.1 fun _ e => e) (fun _ => zero) (fun _ _ => Subset.rfl)
      (fun _ _ => by rw [zero_dens]; norm_num) (θ := 3 / 2 ^ 36) (qh := 2) (μ := 5) (μ' := 5) (by norm_num)
      (fun Z i => (congrArg (3 * (1 / 2 ^ 20) * ·) (zero_dens i)).trans_le (by norm_num))
      ((sum_le_card_nsmul _ _ 2 fun _ _ => by exact_mod_cast min_le_left _ _).trans
        (by show (univ : Finset (Fin 2)).card • (2 : ℝ) ≤ ((1 : ℕ) + 1) * 2; norm_num))
      (by norm_num) (mu (c := 3) (by norm_num) (by norm_num) le_rfl fun _ _ => le_rfl)
      (mu (c := 12) (by norm_num) (by norm_num) le_rfl fun _ _ => by dsimp only [clock]; norm_num)).trans ?_
    show 1.0274 * (3 / 2 ^ 36 * (2 * (2 : ℕ) * 1 + √((0 : ℕ) + 1)) ^ 2 + 4.05 * ((1 : ℕ) + 1) ^ 2 * 5 ^ 2 / (4000 * 2 ^ 20)
      + ((1 : ℕ) + 1) * (2 : ℕ) * (∑ _s ∈ range 2, (4 * √((1 : ℕ) / Fintype.card Nm)) ^ 2) * (2 * 5 ^ 2)) ≤ (1 / 2 ^ 20 : ℝ)
    rw [mul_pow, Real.sq_sqrt (by positivity), cardNm]; norm_num
  have k := EngineResults.clock_nest_theorem (fun _ => one_pos.le) (by simp) (fun _ => f) h a1 a2 a3 fun _ _ => True
  rw [Fintype.sum_unique, one_mul] at k
  refine ⟨N, h, a1, a2, a3, f, low.trans_le ((NamedToy.named (ε := 1 / 2 ^ 20) true).trans_eq ?_),
    k.trans ((b _).trans (by norm_num)), (b _).trans (by norm_num)⟩
  unfold Inst.p; rfl
end FixedToy

end QueryEngine

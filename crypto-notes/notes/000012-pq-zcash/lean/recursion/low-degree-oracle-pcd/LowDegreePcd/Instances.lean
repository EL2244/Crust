import LowDegreePcd.CurveInstance
import LowDegreePcd.BrokenSchemes
/-! Closed instances over GF(2^128): the two-curve step at the prototype's sizes, a moved query, and runs in which
every clause of Theorem 4 holds. -/
namespace LowDegreeOracle.Instances
open Finset Classical
noncomputable section
abbrev K := GaloisField 2 128
instance : Fintype K := Fintype.ofFinite _
theorem cardK : Fintype.card K = 2 ^ 128 := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 128 (by norm_num)

/-! ### 25 groups of 112 rows, two accumulators and a mask; m = 1312, D = 2048, a = 8 -/
def nodes : Fin 112 ↪ K := (Function.Embedding.nonempty_of_card_le (by rw [cardK]; simp)).some
def ends : (Fin 25 ⊕ Fin 2) ⊕ Unit ↪ K := (Function.Embedding.nonempty_of_card_le (by rw [cardK]; simp)).some
def idx : (Fin 25 ⊕ Fin 2) × Fin 8 ≃ Fin 216 := Fintype.equivFinOfCardEq (by simp)
/-- every output of every row is used -/
def gate : Gate K (Fin 8) (Fin 25) (Fin 112) (Fin 2) (univ : Finset K) :=
  Gate.std nodes ends ends.injective (univ.image fun r => ends (.inl r)) (fun _ => mem_image_of_mem _ (mem_univ _))
    (fun _ _ => True) (fun i => idx i) (Fin.val_injective.comp idx.injective) 215
    (fun i => Nat.le_of_lt_succ (idx i).2) univ
theorem gate_numbers : gate.N0 = 215 ∧ gate.e1 = 111 ∧ gate.e2 = 27 ∧ gate.eW = 26 := by
  refine ⟨rfl, by simp [gate, Gate.std], by simp [gate, Gate.std], ?_⟩
  show (univ.image fun r => ends (.inl r)).card - 1 = 26
  rw [card_image_of_injective _ fun _ _ e => Sum.inl_injective (ends.injective e)]; simp

variable (f : Fin 8 → MvPolynomial.restrictTotalDegree (Fin 1312) K 2048)
  (x : Fin 25 → Fin 112 → Fin 1312 → K) (Z : Fin 2 → Fin 1312 → K) (z0 : Unit → Fin 1312 → K)
abbrev pl (j : Fin 8) : MvPolynomial (Fin 1312) K := (f j).1
theorem pl_deg (j) : (pl f j).totalDegree ≤ 2048 := (MvPolynomial.mem_restrictTotalDegree _ _ _).1 (f j).2
/-- two traces on the same points: one with the values of f, one whose accumulator values are off by 1 -/
def trace (t : Bool) : Rows (Fin 1312) gate :=
  Rows.std nodes nodes.injective ends _ _ _ _ _ _ _ _ _ x (fun k a j => val (pl f j) (x k a)) Z
    (fun r j => val (pl f j) (Z r) + if t then 0 else 1) z0
theorem trace_true : (trace f x Z z0 true).True' (pl f) := ⟨fun _ _ _ _ => rfl, fun _ _ _ => (add_zero _).symm⟩
theorem trace_false : ¬ (trace f x Z z0 false).True' (pl f) := fun h =>
  one_ne_zero (left_eq_add.1 (h.2 0 0 trivial))
theorem trace_fits (c ρ1 ρ2) : (trace f x Z z0 true).Fits 2048 c ((trace f x Z z0 true).P1 (pl f) c) ρ1
    ((trace f x Z z0 true).P2 (pl f) c ρ1) ρ2 (fun i => ((trace f x Z z0 true).Γ ρ1 i).eval ρ2)
    fun j => val (pl f j) fun i => ((trace f x Z z0 true).Γ ρ1 i).eval ρ2 :=
  Rows.complete _ _ (pl_deg f) (trace_true f x Z z0) c ρ1 ρ2
/-- the first challenge 1 is bad for the false trace: its sixteen errors cancel -/
theorem bad_one : (trace f x Z z0 false).bad0 (pl f) ⟨1, mem_univ _⟩ := by
  refine ⟨trace_false f x Z z0, fun a => ?_⟩
  simp only [Fintype.sum_sum_type, Rows.clOf, Rows.ptOf, Sum.elim_inl, Sum.elim_inr, trace, Rows.std, gate, Gate.std]
  simp [CharTwo.two_eq_zero (R := K)]
theorem miss {α : Type} [Fintype α] {B : α → Prop} {_ : DecidablePred B} {n : ℕ} (h : (univ.filter B).card ≤ n)
    (hn : n < Fintype.card α) : ∃ a, ¬ B a := by
  by_contra c
  push Not at c
  rw [filter_true_of_mem fun a _ => c a, card_univ] at h
  omega
/-- The premises of the last clause of `gate_rbr` hold together with both traces in the list: the values are accepted,
no challenge is bad and the true trace fits. The false trace does not fit. -/
theorem gate_step : ∃ c p1 ρ1 p2 ρ2 Z' Y, (∀ j, val (pl f j) Z' = Y j) ∧ ¬ Bad0 (trace f x Z z0) (pl f) univ c ∧
    ¬ Bad1 (trace f x Z z0) (pl f) 2048 univ c {p1} ρ1 ∧ ¬ Bad2 (trace f x Z z0) (pl f) 2048 univ c ρ1 {p2} ρ2 ∧
    (trace f x Z z0 true).Fits 2048 c p1 ρ1 p2 ρ2 Z' Y ∧ ¬ (trace f x Z z0 false).Fits 2048 c p1 ρ1 p2 ρ2 Z' Y := by
  obtain ⟨b0, b1, b2, s⟩ := gate_rbr (trace f x Z z0) (pl f) 2048 (pl_deg f) univ
  obtain ⟨n0, n1, n2, n3⟩ := gate_numbers
  obtain ⟨c, h0⟩ := miss b0 (by rw [n0, Fintype.card_coe, card_univ, card_univ, cardK]; simp)
  obtain ⟨ρ1, h1⟩ := miss (b1 c {(trace f x Z z0 true).P1 (pl f) c} univ) (by rw [n1, cardK]; simp)
  obtain ⟨ρ2, h2⟩ := miss (b2 c ρ1 {(trace f x Z z0 true).P2 (pl f) c ρ1} univ) (by rw [n2, n3, cardK]; simp)
  exact ⟨c, _, ρ1, _, ρ2, _, _, fun _ => rfl, h0, h1, h2, trace_fits f x Z z0 c ρ1 ρ2, fun h => trace_false f x Z z0
    (s c _ ρ1 _ ρ2 _ _ (fun _ => rfl) h0 h1 h2 false (mem_univ _) _ (mem_singleton_self _) _ (mem_singleton_self _) h)⟩

/-! ### an unused query at (0, 1), before or after (1, 0) is programmed -/
section move
open RankRule
def plain : Prog (K × K) K K := .prog (1, 0) 1 (.query (1, 1) .done)
def early : Prog (K × K) K K := .query (0, 1) fun _ => plain
def late : Prog (K × K) K K := .prog (1, 0) 1 (.query (0, 1) fun _ => .query (1, 1) .done)
/-- both hypotheses of `RankRule.move`, with an oracle that neither run refuses -/
theorem moved : Ins plain early ∧ Ins plain late ∧ ∃ g : K × K →ₗ[K] K, Ok g early ⊥ ∧ Ok g late ⊥ := by
  have q : Ins (.query (1, 1) .done : Prog (K × K) K K) (.query (1, 1) .done) := .query _ .done
  refine ⟨.add _ fun _ => .prog _ _ q, .prog _ _ (.add _ fun _ => q), LinearMap.fst K K K, ⟨?_, rfl, trivial⟩,
    ⟨by simp, rfl, trivial⟩⟩
  simp [Submodule.mem_span_singleton]
end move

/-! ### Theorem 4 -/
section full
open CurveInstance Chains
def par : Par K := (CurveInstance.par cardK).some
/-- an adversary that first asks for a simulated proof of three rounds, then queries as `q` says -/
def adv (q : List (Y K × Option (Dig K)) → Pt K) (slots : ℕ → Fin 3 → Dig K) (data : ℕ → Sym K) (y0 : ℕ → Y K)
    (h : List (Y K × Option (Dig K))) : Pt K ⊕ Spec (Dig K) (Sym K) (Y K) 0 3 :=
  if h = [] then .inr (Spec.grind 0 ((shape nT).l 0) 0 slots data y0) else .inl (q h)
def play (q slots data y0) := game (2 ^ 80) (2 ^ 40) (adv q slots data y0) fun h sp e => by
  unfold adv at e
  split_ifs at e
  cases e
  exact Spec.grind_ok _ 0 0 _ _ _ fun k k' e _ _ => by simpa using e
/-- against each such adversary with 2^80 steps, a run of nonzero probability meets every clause -/
theorem full (q slots data y0) : ∃ ω g, ((play q slots data y0).R (Lc par) ω).wt (2 ^ 80) g ≠ 0 ∧
    (pcd par (Circ1 par)).Full ((play q slots data y0).R (Lc par) ω) (reads par _) g := by
  by_contra c
  push Not at c
  have e : ((play q slots data y0).sim (Lc par)).Pr _ ≤ _ := extraction par cardK _ _ le_rfl le_rfl
  have o : ((play q slots data y0).sim (Lc par)).Pr
      (fun ω g => ((play q slots data y0).R (Lc par) ω).wt (2 ^ 80) g ≠ 0) = 1 := by
    have t : ∀ {R : PRun K (Module.Dual K (V K)) (Y K)} {n}, R.M n (fun g => R.wt n g ≠ 0) = 1 := fun {R n} => by
      rw [← R.total n, PRun.M, PRun.M, filter_true]; congr 1; convert sum_filter_ne_zero _
    unfold SimRunNonce.Pr
    erw [sum_congr rfl fun ω _ => t]
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have := o.ge.trans ((SimRunNonce.Pr_mono _ c).trans e)
  norm_num at this
end full

/-! ### the toy of `SilentRounds` at the same oracle, in a run that holds a claim with a child -/
section toy
open CurveInstance
abbrev TW := Silent.W (Dig K) 1
set_option exponentiation.threshold 1312 in
theorem bits : Nonempty (TW ↪ (Fin 1312 → Bool)) := by
  obtain ⟨e⟩ : Nonempty (Option (Dig K) ↪ (Fin 1312 → Bool)) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_option, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, cardK, ← pow_mul]
    exact Nat.succ_le_of_lt (Nat.pow_lt_pow_right one_lt_two (by decide)))
  refine ⟨⟨fun w => e w.1.head?, ?_⟩⟩
  rintro ⟨_ | ⟨a, _ | _⟩, h⟩ ⟨_ | ⟨b, _ | _⟩, h'⟩ c <;> first | (simp at h; done) | (simp at h'; done) | simp_all
def loc := locTotal (F := K) (D := 2048) (dl := 127) (dl' := 23) bits.some bits.some.injective (by simp)
theorem dig (σ : Dig K) : P (fun y : Y K => τ y = σ) ≤ 1 / 2 ^ 256 := by
  simpa only [P_true, true_and, mul_one] using P_cond kap (fun _ => True) (fun _ y => τ y = σ) (1 / 2 ^ 256) fun r _ => by
    rw [← cardDig cardK]; exact eta σ r
def toy := Silent.pcd loc τ kap _ dig
def leaf : TW := ⟨[], Nat.zero_le _⟩
def node (y : Y K) : TW := ⟨[τ y], le_rfl⟩
/-- two queries: the leaf, then the point that lists its digest -/
def two : Mach (Y K) TW (Pt K) TW where
  init := leaf
  op _ s := .inl (loc.cube s)
  upd _ _ := node
  w0 := leaf
  nonneg _ _ _ h := nomatch h
  one _ _ _ h := nomatch h
def sim : SimRunNonce (Y K) (Dig K) toy.Lc toy.hd toy.hh where
  n := 2
  T := 2
  nS := 0
  R _ := two.run loc 2
  R_n _ := rfl
  R_T _ := rfl
  start _ _ _ := False
  start_meas _ _ _ _ h _ := h
  start_card _ _ := by simp
  late_Q _ _ _ _ _ := rfl
  late_prog _ _ _ _ _ := rfl
  late_pt _ _ _ _ _ := rfl
  late_start _ _ _ := rfl
  hasN _ := False
  sv _ := 0
  nn := id
  pred _ _ _ _ := 0
  pred_meas _ _ _ _ _ := rfl
  call _ _ _ _ h := nomatch h
/-- For some oracle the run meets every clause, its table holds an accepted true claim x, and x unfolds through its child. -/
theorem toy_full : ∃ g x, toy.Full (two.run loc 2) (Silent.reads loc τ kap _ dig) g ∧
    toy.Accept (toy.fin (two.run loc 2) g) x x x (fun _ _ => kap 0) ∧ toy.O.tru g x ∧ toy.kids x x ≠ [] ∧
    toy.Unf (toy.db ((two.run loc 2).S 2 g) g) (toy.fin (two.run loc 2) g) g id ((two.run loc 2).ProgdBy 2 g)
      (x, x, x, fun _ _ => kap 0) := by
  have e := toy.cell_pcd_extraction_full (Silent.reads loc τ kap _ dig) sim (η := 1 / 2 ^ 256)
    (show 2 ≤ 2 ^ (127 + 1) - 2 by norm_num) (show 0 + 1 ≤ 2 ^ (23 + 1) - 2 by norm_num) (Nat.zero_le _) (by positivity)
    (fun d r => by rw [← cardDig cardK]; exact eta d r) (show (0:ℝ) ≤ 1 / 2 ^ 256 by positivity) le_rfl
    (fun d => by rw [← cardDig cardK]; exact nonce d) (fun _ _ _ _ _ h => nomatch h)
    fun _ => ⟨fun _ _ h => (nomatch h), fun _ _ ⟨_, _, h, _⟩ => (nomatch h), fun _ _ ⟨_, _, h, _⟩ => nomatch h⟩
  obtain ⟨g, h⟩ : ∃ g, toy.Full (two.run loc 2) (Silent.reads loc τ kap _ dig) g := by
    by_contra c
    have : (1:ℝ) ≤ ((2:ℕ):ℝ) * 0 + ((2:ℕ):ℝ) * ((((2:ℕ):ℝ) + 1) / 2 + ((0:ℕ):ℝ) + ((0:ℕ):ℝ) * (((0:ℕ):ℝ) + 2)) * (1 / 2 ^ 256) :=
      (Broken.pr_one sim fun _ g h => c ⟨g, h⟩).ge.trans e
    norm_num at this
  have m : loc.cube (node (g (loc.e leaf))) ∈ two.Q loc g (1 + 1) := by
    rw [Mach.Q]; exact (@mem_insert _ (_) _ _ _).2 (.inl rfl)
  have o : (two.run loc 2).Open toy.hd 2 g (node (g (loc.e leaf))) :=
    ⟨node (g (loc.e leaf)), LRun.loc_of_mem (R := two.run loc 2) (mem_spanPts m), rfl⟩
  have a := Silent.accept loc τ kap _ dig (q := toy.fin (two.run loc 2) g) (PCDBlocks.tab_some.2 ⟨o, rfl⟩)
  have t : toy.O.tru g (node (g (loc.e leaf))) := ⟨rfl, trivial⟩
  exact ⟨g, _, h, a, t, List.cons_ne_nil _ _,
    h.good.2.2 id 2 _ _ _ _ (Silent.closed loc τ kap _ dig) le_rfl o a (.inl trivial) t⟩
end toy
end
end LowDegreeOracle.Instances
#print axioms LowDegreeOracle.Instances.gate_step
#print axioms LowDegreeOracle.Instances.bad_one
#print axioms LowDegreeOracle.Instances.moved
#print axioms LowDegreeOracle.Instances.full
#print axioms LowDegreeOracle.Instances.toy_full

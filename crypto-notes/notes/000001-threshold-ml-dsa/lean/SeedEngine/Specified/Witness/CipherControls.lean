import SeedEngine.Specified.Proof.CipherBase
import SeedEngine.Keyed.Witness.Counter
/-! # The price of a cipher by the blocks that are read: controls on one stream

One long label holds a few blocks. A program reads its stream once and tests it. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Cipher
open Finset Function Classical Common
open SeedEngine.Setting (Few)
open Keyed (Counter expanded expanding toLabel aroundLabel prf prp answering)
open scoped ENNReal

/-- The claim `InBlocksRead`, where each flag that is false drops a premise: the chance to pass a cap, the blocks on which the program depends, the count of labels
and the sum of their prices. -/
def InBlocksWith (rare heeds few sums : Bool) : Prop := ∀ (O L K Blk κ : Type) (RO : O → Type) (Y Y₀ : L → Type) [∀ y, Nonempty (RO y)]
  [Fintype K] [Nonempty K] [Fintype Blk] [Nonempty Blk] [Fintype κ] [Nonempty κ] [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)]
  [∀ l, Fintype (Y₀ l)] [∀ l, Nonempty (Y₀ l)] (E : Env O RO) (F₀ : K → (l : L) → Y₀ l) (gen : (l : L) → Y₀ l → Y l)
  (enc : κ → Equiv.Perm Blk) (long : L → Prop) (C : Counter {l // long l} (fun l => Y l) Blk) (N : Probes C), (rare → N.Rare) →
  (∀ l, ¬ long l → expanded gen l = unif _) → (∀ l : {l // long l}, expanded gen l = (unif κ).map (C.gen enc l)) →
  ∀ (D : Prog (O ⊕ L) (Two RO Y) Prop) (n : ℕ) (W : ℝ), (heeds → Heeds N.Unseen D) → (few → Few (longAsked long) n D ∅) →
  (sums → Sums (longAsked long) N.cost W D ∅) → 0 ≤ W →
  |prf E (fun k l => gen l (F₀ k l)) D - (prf E F₀ (D.via (expanding gen)) +
    ∑ m ∈ range n, prp E enc ((toLabel gen long m D).via N.asking))| ≤ W

/-- With all four premises this follows from the claim. -/
theorem with_all (h : InBlocksRead) : InBlocksWith true true true true := by
  intro O L K Blk κ RO Y Y₀ _ _ _ _ _ _ _ _ _ _ _ E F₀ gen enc long C N a b c D n W d e f _
  exact h O L K Blk κ RO Y Y₀ E F₀ gen enc long C N (a rfl) b c D n W (d rfl) (e rfl) (f rfl)

section One
variable {Blk : Type} {b : ℕ} (c : Fin b ↪ Blk)

/-- The one label is long. -/
abbrev always : Unit → Prop := fun _ => True

/-- Counter mode on `b` blocks. -/
abbrev one : Counter {l // always l} (fun _ => Fin b → Blk) Blk := ⟨fun _ => b, fun _ => c, fun _ => .refl _⟩

/-- A rule with its cap and chance. -/
abbrev rule (p : Probe (Fin b) Blk) (cap : ℕ) (beyond : ℝ) : Probes (Y := fun _ => Fin b → Blk) (one c) := ⟨fun _ => p, fun _ => cap, beyond⟩

/-- Reads the stream and tests it. -/
def tests (φ : (Fin b → Blk) → Prop) : Prog (Empty ⊕ Unit) (Two (fun _ => Unit) fun _ => Fin b → Blk) Prop :=
  .ask (.inr ()) fun y : Fin b → Blk => .ret (φ y)

variable [Fintype Blk] [Nonempty Blk] (e : Equiv.Perm Blk) (p : Probe (Fin b) Blk) (cap : ℕ) (beyond : ℝ) (φ : (Fin b → Blk) → Prop)

/-- The stream under the one key. -/
abbrev gen : Unit → Unit → Fin b → Blk := fun _ _ i => e (c i)

/-- The left side of the claim for this program, with a cipher that has one key. -/
def gap (n : ℕ) : ℝ := |prf Env.closed (fun (k : Unit) l => gen c e l k) (tests φ) -
  (prf Env.closed (fun (k : Unit) (_ : Unit) => k) ((tests φ).via (expanding (gen c e))) +
    ∑ m ∈ range n, prp Env.closed (fun _ : Unit => e) ((toLabel (gen c e) always m (tests φ)).via (rule c p cap beyond).asking))|

omit [Fintype Blk] [Nonempty Blk] in
theorem pr_draw {Z : Type} (μ : PMF Z) (ψ : Z → Prop) {f : Z → Prog Empty (fun _ => Unit) Prop} (h : ∀ z, f z = pure (ψ z)) :
    Env.closed.Pr (sample μ >>= f) = (mean μ fun z => ind (ψ z)).toReal := by
  simp only [Env.Pr, funext h, Env.law_sample_seq, Env.law_pure, ← mean_ind_true, mean_bind, mean_pure]

theorem term_all : prf Env.closed (fun (k : Unit) l => gen c e l k) (tests φ) =
    (ind (φ fun i => e (c i))).toReal - (mean (unif (Fin b → Blk)) fun y => ind (φ y)).toReal := by
  refine congrArg₂ (· - ·) ((pr_draw _ (fun _ => φ fun i => e (c i)) fun _ => rfl).trans (by rw [mean_const])) ?_
  exact pr_draw _ φ fun _ => rfl

omit [Fintype Blk] [Nonempty Blk] in
theorem term_key : prf Env.closed (fun (k : Unit) (_ : Unit) => k) ((tests φ).via (expanding (gen c e))) = 0 := by
  refine sub_eq_zero.2 ((pr_draw _ (fun _ => φ fun i => e (c i)) fun _ => rfl).trans ?_)
  exact (pr_draw _ (fun _ => φ fun i => e (c i)) fun _ => rfl).symm

theorem term_cipher : prp Env.closed (fun _ : Unit => e) ((toLabel (gen c e) always 0 (tests φ)).via (rule c p cap beyond).asking) =
    (ind (φ (p.trim fun i => e (c i)))).toReal - (mean (unif (Equiv.Perm Blk)) fun π => ind (φ (p.trim fun i => π (c i)))).toReal := by
  have a : toLabel (gen c e) always 0 (tests φ) = tests φ := by
    simp [toLabel, tests, Prog.serve, aroundLabel]; rfl
  have k (π : Equiv.Perm Blk) : ((tests φ).via (rule c p cap beyond).asking).via (answering π) = pure (φ (p.trim fun i => π (c i))) := by
    show (((rule c p cap beyond).asking (.inr ())) >>= fun y : Fin b → Blk => pure (φ y)).via _ = _
    rw [via_bind, Probes.asking, dif_pos trivial, via_map, Probe.run_via (t := fun i => π (c i)) (fun _ => rfl) _ _ fun _ _ h => by cases h]
    refine congrArg (fun y => (Prog.ret (φ y) : Prog Empty (fun _ => Unit) Prop)) (funext fun i => ?_)
    simp only [Probe.trim, Equiv.refl_apply]
    split_ifs <;> rfl
  rw [a, prp, pr_draw _ _ fun _ => k e, pr_draw _ _ k, mean_const]

omit [Fintype Blk] [Nonempty Blk] in
theorem few_tests : Few (longAsked always) 1 (tests φ) ∅ := fun _ => by simp [Few, longAsked]

omit [Nonempty Blk] in
theorem sums_tests {W : ℝ} (h : cap * (cap - 1) / 2 / Fintype.card Blk + beyond ≤ W) :
    Sums (longAsked always) (rule c p cap beyond).cost W (tests φ) ∅ := fun _ => by simpa [Sums, longAsked, Probes.cost] using h

omit [Fintype Blk] [Nonempty Blk] in
theorem heeds_tests (h : ∀ t t', (∀ i ∈ p.asked t, t' i = t i) → (φ t ↔ φ t')) : Heeds (rule c p cap beyond).Unseen (tests φ) :=
  ⟨fun t t' k => congrArg _ (propext (h t t' ((dif_pos trivial).mp k))), fun _ => trivial⟩

/-- The weakened claim, read on this program. -/
theorem InBlocksWith.gap {r h f s} (k : InBlocksWith r h f s) {n : ℕ} {W : ℝ} (hr : r → p.Capped cap beyond)
    (hh : h → Heeds (rule c p cap beyond).Unseen (tests φ)) (hf : f → Few (longAsked always) n (tests φ) ∅)
    (hs : s → Sums (longAsked always) (rule c p cap beyond).cost W (tests φ) ∅) (hW : 0 ≤ W) : gap c e p cap beyond φ n ≤ W :=
  @k Empty Unit Unit Blk Unit (fun _ => Unit) (fun _ => Fin b → Blk) (fun _ => Unit) _ _ _ _ _ _ _ _ _ _ _ Env.closed (fun k _ => k) (gen c e)
    (fun _ => e) always (one c) (rule c p cap beyond) (fun x _ => hr x) (fun _ x => absurd trivial x) (fun _ => rfl) _ n W hh hf hs hW
end One

/-! ## Two blocks of one bit -/

/-- The counters are the two values of a block. -/
abbrev two : Fin 2 ↪ Fin 2 := .refl _
/-- Asks for both blocks. -/
def both : Probe (Fin 2) (Fin 2) := .ask 0 fun _ => .ask 1 fun _ => .stop
/-- The two blocks are equal. -/
def equal (y : Fin 2 → Fin 2) : Prop := y 0 = y 1

theorem asked_both (t) : both.asked t = univ := by ext i; fin_cases i <;> simp [both, Probe.asked]
theorem trim_both (t) : both.trim t = t := funext fun i => if_pos (asked_both t ▸ mem_univ i)

theorem mean_equal : (mean (unif (Fin 2 → Fin 2)) fun y => ind (equal y)).toReal = 1 / 2 := by
  rw [show (mean (unif (Fin 2 → Fin 2)) fun y => ind (equal y)) = _ from
    (Keyed.Witness.mean_two (Y := fun _ : Fin 2 => Fin 2) (c := 0) (c' := 1) (by decide) fun a b => ind (a = b)).trans Keyed.Witness.mean_same]
  simp

theorem gap_equal {p : Probe (Fin 2) (Fin 2)} (hp : p = .stop ∨ p = both) (cap beyond) : gap two 1 p cap beyond equal 1 = 1 / 2 := by
  have z : prp Env.closed (fun _ : Unit => (1 : Equiv.Perm (Fin 2)))
      ((toLabel (gen two 1) always 0 (tests equal)).via (rule two p cap beyond).asking) = 0 := by
    rw [term_cipher, sub_eq_zero]
    rcases hp with rfl | rfl
    · simp [equal, Probe.trim, Probe.asked]
    · simp [equal, trim_both]
  rw [gap, sum_range_one, z, term_key, term_all, mean_equal]
  simp [equal]

/-- **Control: the program may depend only on blocks that the rule asks for.** A rule that asks for nothing has the price zero, and a program that
compares two blocks still tells a permutation from a function. -/
theorem needs_heeds : ¬ InBlocksWith true false true true := fun k => by
  have := k.gap two 1 .stop 0 0 equal (n := 1) (W := 0) (fun _ => by simp [Probe.Capped, Probe.asked]) nofun (fun _ => few_tests _)
    (fun _ => sums_tests _ _ _ _ _ (by simp)) le_rfl
  rw [gap_equal (.inl rfl)] at this
  norm_num at this

theorem heeds_both (cap beyond φ) : Heeds (rule two both cap beyond).Unseen (tests φ) :=
  heeds_tests _ _ _ _ _ fun t t' h => by rw [show t' = t from funext fun i => h i (asked_both t ▸ mem_univ i)]

/-- **Control: a rule must keep to its cap.** A rule that asks for both blocks has the price zero at the cap 1. -/
theorem needs_rare : ¬ InBlocksWith false true true true := fun k => by
  have := k.gap two 1 both 1 0 equal (n := 1) (W := 0) nofun (fun _ => heeds_both ..) (fun _ => few_tests _)
    (fun _ => sums_tests _ _ _ _ _ (by simp)) le_rfl
  rw [gap_equal (.inr rfl)] at this
  norm_num at this

theorem capped_both : both.Capped 2 0 := by simp [Probe.Capped, asked_both]

/-- **Control: the bound must cover the prices.** -/
theorem needs_sums : ¬ InBlocksWith true true true false := fun k => by
  have := k.gap two 1 both 2 0 equal (n := 1) (W := 0) (fun _ => capped_both) (fun _ => heeds_both ..) (fun _ => few_tests _) nofun le_rfl
  rw [gap_equal (.inr rfl)] at this
  norm_num at this

/-- **The bound is reached.** At two blocks of one bit all premises hold with the bound `1/2`, and the two sides differ by exactly this. -/
theorem bound_reached : let N := rule two both 2 0
    N.Rare ∧ Heeds N.Unseen (tests equal) ∧ Few (longAsked always) 1 (tests equal) ∅ ∧ Sums (longAsked always) N.cost (1 / 2) (tests equal) ∅ ∧
      gap two 1 both 2 0 equal 1 = 1 / 2 :=
  ⟨fun _ => capped_both, heeds_both .., few_tests _, sums_tests _ _ _ _ _ (by norm_num), gap_equal (.inr rfl) _ _⟩

/-- **Control: each long label needs a term for the cipher.** One block has the price zero. Under a cipher that changes nothing the program foretells it, and with no
term for the cipher nothing pays for this. -/
theorem needs_few : ¬ InBlocksWith true true false true := fun k => by
  have := k.gap two 1 (.ask 0 fun _ => .stop) 1 0 (fun y => y 0 = 0) (n := 0) (W := 0) (fun _ => by simp [Probe.Capped, Probe.asked])
    (fun _ => heeds_tests _ _ _ _ _ fun t t' h => by rw [h 0 (by simp [Probe.asked])]) nofun (fun _ => sums_tests _ _ _ _ _ (by simp)) le_rfl
  rw [gap, sum_range_zero, term_key, term_all, show (mean (unif (Fin 2 → Fin 2)) fun y => ind (y 0 = 0)) = _ from
    (Keyed.Witness.mean_two (Y := fun _ : Fin 2 => Fin 2) (c := 0) (c' := 1) (by decide) fun a _ => ind (a = 0))] at this
  simp [mean_ind_eq] at this
  norm_num at this

/-! ## A spare block -/

/-- Block 0 holds a string and block 1 its spare. The value 1 is refused. -/
def spare : Probe (Fin 2) (Fin 2) := .spares [0] [[(0, (· = 0)), (1, (· = 0))]]
/-- The first string fits, or its spare does. -/
def fits (y : Fin 2 → Fin 2) : Prop := (if y 0 = 0 then y 0 else y 1) = 0

theorem mem_spare (t i) : i ∈ spare.asked t ↔ i = 0 ∨ t 0 ≠ 0 := by
  by_cases h : t 0 = 0 <;> by_cases h' : t 1 = 0 <;> fin_cases i <;> simp [spare, Probe.spares, Probe.andThen, Probe.untilGood, Probe.asked, h, h']

theorem capped_spare : spare.Capped 1 (1 / 2) := by
  have : (univ.filter fun t : Fin 2 → Fin 2 => 1 < #(spare.asked t)) ⊆ {![1, 0], ![1, 1]} := fun t h => by
    have k : t 0 ≠ 0 := fun e => (mem_filter.1 h).2.not_ge (card_le_one.2 fun i a j b =>
      (((mem_spare t i).1 a).resolve_right (· e)).trans (((mem_spare t j).1 b).resolve_right (· e)).symm)
    clear h; revert t; decide
  have c : #(univ.filter fun t : Fin 2 → Fin 2 => 1 < #(spare.asked t)) ≤ 2 := (card_le_card this).trans card_le_two
  refine le_trans (b := ((2 : ℕ) : ℝ)) (Nat.cast_le.2 (by convert c)) ?_
  norm_num

theorem fits_congr (t t' : Fin 2 → Fin 2) (h : ∀ i ∈ spare.asked t, t' i = t i) : fits t ↔ fits t' := by
  have a := h 0 ((mem_spare t 0).2 (.inl rfl))
  by_cases k : t 0 = 0
  · simp [fits, a, k]
  · simp [fits, a, k, h 1 ((mem_spare t 1).2 (.inr k))]

theorem gap_spare (cap beyond) : gap two 1 spare cap beyond fits 1 = 1 / 4 := by
  have k (π : Equiv.Perm (Fin 2)) : fits (spare.trim fun i => π (two i)) :=
    (fits_congr _ _ (spare.trim_agrees _)).1 (by revert π; unfold fits; decide)
  have m : (mean (unif (Fin 2 → Fin 2)) fun y => ind (fits y)).toReal = 3 / 4 := by
    rw [show (mean (unif (Fin 2 → Fin 2)) fun y => ind (fits y)) = _ from
      Keyed.Witness.mean_two (Y := fun _ : Fin 2 => Fin 2) (c := 0) (c' := 1) (by decide) fun a b => ind ((if a = 0 then a else b) = 0)]
    simp [mean_unif, Fin.sum_univ_two]
    rw [ENNReal.toReal_add (ENNReal.div_ne_top (by simp) (by simp)) (by simp)]
    norm_num
  rw [gap, sum_range_one, term_cipher, term_key, term_all, m]
  simp only [k, ind_true, mean_const, sub_self, show fits (fun i => (1 : Equiv.Perm (Fin 2)) (two i)) from by simp [fits]]
  norm_num

/-- **The premises can be met with a spare block.** The rule asks for the spare block only after a refusal, and its cap lies under the length of the stream. The program uses
the spare block. The two sides differ by `1/4`, although the square at this cap is zero, so the chance to pass the cap is a needed part of the price. -/
theorem spare_met : let N := rule two spare 1 (1 / 2)
    N.Rare ∧ Heeds N.Unseen (tests fits) ∧ Few (longAsked always) 1 (tests fits) ∅ ∧ Sums (longAsked always) N.cost (1 / 2) (tests fits) ∅ ∧
      (∀ t, 1 ∈ spare.asked t ↔ t 0 ≠ 0) ∧ (fits ![1, 0] ∧ ¬ fits ![1, 1]) ∧ gap two 1 spare 1 (1 / 2) fits 1 = 1 / 4 :=
  ⟨fun _ => capped_spare, heeds_tests _ _ _ _ _ fits_congr, few_tests _, sums_tests _ _ _ _ _ (by norm_num), fun t => by simp [mem_spare],
    by simp [fits], gap_spare _ _⟩

/-! ## The table of answers -/

/-- Asks one input twice, and after each answer the label that it names. -/
def twice : Prog (Unit ⊕ Bool) (Two (fun _ => Bool) fun _ => Unit) Unit :=
  .ask (.inl ()) fun a : Bool => .ask (.inr a) fun _ => .ask (.inl ()) fun b : Bool => .ask (.inr b) fun _ => .ret ()

/-- **The table is needed for the count.** Behind it the program asks for one label on each path, and without it for two on some path. -/
theorem table_counts : Few (longAsked fun _ => True) 1 (noted twice) ∅ ∧ ¬ Few (longAsked fun _ => True) 1 twice ∅ := by
  constructor
  · have : noted twice = .ask (.inl ()) fun a : Bool => .ask (.inr a) fun _ => .ask (.inr a) fun _ => .ret () := by
      refine congrArg (Prog.ask _) (funext fun a => congrArg (Prog.ask _) (funext fun _ => ?_))
      have e (T : Unit → Option Bool) (h : T () = some a) : Prod.fst <$> (Prog.ask (.inl ()) fun b : Bool => .ask (.inr b) fun _ => .ret () :
          Prog (Unit ⊕ Bool) (Two (fun _ => Bool) fun _ => Unit) Unit).serve noting T = .ask (.inr a) fun _ => .ret () := by
        simp only [Prog.serve, noting, h]
        rfl
      exact e _ (by simp)
    rw [this]
    exact fun a _ _ => by simp [Few, longAsked]
  · intro h
    have := h true () false ()
    simp [Few, longAsked] at this

end SeedEngine.Specified.Witness.Cipher

import SeedEngine.Specified.Witness.CipherEngineRuns
import SeedEngine.Specified.Proof.CipherClosed
/-! # The price of a cipher in the engine: controls

An environment tests whether the two blocks of a stream of the hidden seed are equal. In counter mode they never are, and on a uniform stream they are with
chance `2⁻¹²⁸`. No solver for `F₀` or for the cipher gains anything, so only the price pays for this. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Cipher
open Finset Function Classical Common Joining Streaming
open SeedEngine.Setting (Few)
open Setup.Setting (Serves hiddenSets)
open Setup.Witness.Serving (Direct)
open Keyed (toKey around)
open Common.Prog (Calls)

/-- The claim `ByBlocks`, where each flag that is false drops a premise: the one on what programs read and time shows, the one on the blocks that the environment uses, and the
sum of the bounds for labels of other steps. -/
def ByBlocksWith (read heeds sums : Bool) : Prop := ∀ (E : Setting) [E.Chosen] (Y : Hashing E) (S : Streaming Y) (P : Setup.Setting)
  (T : Serves E S.short P) (X : E.Profile) (I : Intake E) (L : Form S P) (N : Probes L.counter) (β : ℝ) (γ : S.Other → ℝ), N.Rare →
  (read → ∀ x y, X.parse x = some y → ∀ n u a a', L.Alike N (n, .inl u) a a' → a.1 = a'.1 ∧
    ∀ w, S.read y.prog u (w, a.2) = S.read y.prog u (w, a'.2) ∧ S.shown y.prog u (w, a.2) = S.shown y.prog u (w, a'.2)) →
  (∀ n y a a', L.Alike N (n, .inr y) a a' → a.1 = a'.1) → (∀ n r U, L.cost N (n, .inl (.seed r U)) ≤ β) →
  (∀ n U x, L.cost N (n, .inr (.inl U, x)) ≤ γ x) →
  ∀ (B : Type) (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) (C : Finset E.Sets)
  (A : Joint S P B RB Prop) (n o : ℕ) (W : ℝ), Few Top.taken n A ∅ →
  (∀ U ∈ C, Few (Top.under U) o A ∅ ∧ (sums → Sums (Top.under U) γ W A ∅)) → (heeds → Heeds (L.Unread N) A) → 0 ≤ W →
  |setTerms T X I L.fn opens Z C A - L.blockTerms T X I opens Z C N A (n + o)| ≤ #C * (n * β + W)

/-- With all premises this follows from the claim. -/
theorem byBlocksWith_all (h : ByBlocks) : ByBlocksWith true true true := fun E _ Y S P T X I L N β γ a b c d e B RB opens Z C A n o W f g k _ =>
  h E Y S P T X I L N β γ ⟨a, b rfl, c, d, e⟩ B RB opens Z C A n o W ⟨f, fun U hU => ⟨(g U hU).1, (g U hU).2 rfl⟩, k rfl⟩

section Layers
variable {O L N K : Type} {RO : O → Type} {V : L → Type} {good : (c : O ⊕ L) → (Two RO V c → Prop) → Prop} {D : Prog (O ⊕ L) (Two RO V) Prop}

theorem tests_noted (h : Tests Sum.isRight good id D) : Tests Sum.isRight good id (noted D) := by
  refine Tests.map _ (Tests.serve (out := id) ?_ ?_ h _)
  · rintro (y | z) t e
    · simp only [noting]
      split
      exacts [trivial, (Calls.call_zero rfl _).map]
    · exact absurd rfl e
  · rintro (y | z) t φ e g
    exacts [(nomatch e), ⟨.inr z, rfl, (·, t), rfl, g⟩]

theorem tests_toKey [Fintype K] [Nonempty K] [∀ l, Fintype (V l)] [∀ l, Nonempty (V l)] [Fintype N] (F : K → (l : L) → V l) (key : L → N)
    (T S : Finset N) (a : N) (e : ∀ l φ, good (.inr l) φ → key l = a) (h : Tests Sum.isRight good id D) :
    Tests Sum.isRight good id (toKey F key T S a D) := by
  intro k
  refine Tests.map _ (Tests.serve (out := id) ?_ ?_ h _)
  · rintro (y | z) t e
    exacts [(Calls.call_zero rfl _).map, absurd rfl e]
  · rintro (y | z) t φ c g
    exacts [(nomatch c), ⟨.inr z, rfl, (·, t), if_pos (e z φ g), g⟩]
end Layers

section Solvers
variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} (T : Serves E S.short P) (X : E.Profile) (I : Intake E)
  (L : Form S P) (N : Probes L.counter) {B : Type} {RB : B → Type} (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB)
  {U : E.Sets} (A : Joint S P B RB Prop)

theorem tests_solvers {good} (e : ∀ l φ, good (.inr l) φ → S.short.keyOf l.2 = .inl U)
    (h : Tests Sum.isRight good id (revealed T X I L.fn opens Z {U} A)) :
    Tests Sum.isRight good id (setSolver T X I L.fn opens Z {U} (.inl U) A) ∧
      Tests Sum.isRight good id (tableSolver T X I opens Z {U} L.fn (.inl U) A) :=
  ⟨tests_toKey _ _ _ _ _ e h, tests_toKey _ _ _ _ _ e (tests_noted h)⟩

theorem terms_single (h : hiddenSets {U} = {.inl U}) (n : ℕ) :
    setTerms T X I L.fn opens Z {U} A - L.blockTerms T X I opens Z {U} N A n =
      Keyed.prf Y.oracle (fun k b => L.gen b (L.F₀ k b)) ((setSolver T X I L.fn opens Z {U} (.inl U) A).via L.π.asking) -
      (Keyed.prf Y.oracle L.F₀ (((tableSolver T X I opens Z {U} L.fn (.inl U) A).via L.π.asking).via (Keyed.expanding L.gen)) +
        ∑ m ∈ range (L.parts * n), Keyed.prp Y.oracle L.enc (L.blockSolver T X I opens Z {U} N U m A)) := by
  rw [setTerms, Form.blockTerms, sum_congr h fun _ _ => rfl, sum_congr h fun _ _ => rfl, sum_singleton, sum_singleton, sum_singleton]
  exact congrArg (· - _) (Keyed.Proof.inParts _ _ _ _ _ L.π Y.oracle _ _)
end Solvers

section Gap
variable {b : Bool}

theorem gap_of {D₁ D₂ : Solving ends up Prop} (t₁ : Tests Sum.isRight (Twin b) id D₁) (t₂ : Tests Sum.isRight (Twin b) id D₂)
    (p : Bool → Probe (Fin 2) Blk) (cap : Bool → ℕ) {x : Prop} (hx : ∀ π : Equiv.Perm Blk, twin (blocks ((p b).trim fun i => π (ctr i))) ↔ x) (n : ℕ) :
    |Keyed.prf Y.oracle (fun k b => form.gen b (form.F₀ k b)) (D₁.via form.π.asking) -
      (Keyed.prf Y.oracle form.F₀ ((D₂.via form.π.asking).via (Keyed.expanding form.gen)) + ∑ m ∈ range (form.parts * n),
        Keyed.prp Y.oracle form.enc ((Keyed.toLabel form.gen form.long m (D₂.via form.π.asking)).via (rules p cap).asking))| = 1 / 2 ^ 128 := by
  have a : Keyed.prf Y.oracle (fun k b => form.gen b (form.F₀ k b)) (D₁.via form.π.asking) = -(2 ^ 128)⁻¹ := term_labels t₁
  have c : Keyed.prf Y.oracle form.F₀ ((D₂.via form.π.asking).via (Keyed.expanding form.gen)) = 0 := term_keys t₂
  have d (m) : Keyed.prp Y.oracle form.enc ((Keyed.toLabel form.gen form.long m (D₂.via form.π.asking)).via (rules p cap).asking) = 0 :=
    term_blocks t₂ p cap hx m
  rw [a, c, sum_eq_zero fun m _ => d m, add_zero, sub_zero, abs_neg, one_div, abs_of_pos (by positivity)]

/-- The left side of the claim for an environment after the admission. -/
def engineGap (N : Probes form.counter) (k : Reader Prop) (n : ℕ) : ℝ :=
  |setTerms served X asIs form.fn Sum.getLeft? handsOn {G.plus} (admitted k) -
    form.blockTerms served X asIs Sum.getLeft? handsOn {G.plus} N (admitted k) n|

theorem engineGap_eq {k : Reader Prop} (h : Tests Sum.isRight (Twin b) id (revealed served X asIs form.fn Sum.getLeft? handsOn {G.plus} (admitted k)))
    (p : Bool → Probe (Fin 2) Blk) (cap : Bool → ℕ) {x : Prop} (hx : ∀ π : Equiv.Perm Blk, twin (blocks ((p b).trim fun i => π (ctr i))) ↔ x) (n : ℕ) :
    engineGap (rules p cap) k n = 1 / 2 ^ 128 := by
  have t := tests_solvers served X asIs form Sum.getLeft? handsOn (admitted k) (fun _ _ g => g.1) h
  have e := terms_single served X asIs form (rules p cap) Sum.getLeft? handsOn (admitted k) sets_plus n
  unfold Form.blockSolver at e
  unfold engineGap
  rw [e]
  generalize setSolver served X asIs form.fn Sum.getLeft? handsOn {G.plus} (.inl G.plus) (admitted k) = D₁ at t
  generalize tableSolver served X asIs Sum.getLeft? handsOn {G.plus} form.fn (.inl G.plus) (admitted k) = D₂ at t
  exact gap_of t.1 t.2 p cap hx n
end Gap

/-! ## Rules -/

/-- Asks for both blocks, or for none. -/
def bothOr (b : Bool) : Probe (Fin 2) Blk := if b then .ask 0 fun _ => .ask 1 fun _ => .stop else .stop
/-- The rules that ask for both blocks under the labels that `f` marks, with the caps 2 and 0. -/
abbrev marked (f : Bool → Bool) : Probes form.counter := rules (fun b => bothOr (f b)) fun b => if f b then 2 else 0

theorem asked_all (t) : (bothOr true).asked t = univ := by ext i; fin_cases i <;> simp [bothOr, Probe.asked]

theorem trim_twin (c : Bool) (π : Equiv.Perm Blk) : twin (blocks ((bothOr c).trim fun i => π (ctr i))) ↔ c = false := by
  cases c
  · simp [twin, bothOr, Probe.trim, Probe.asked]
  · rw [show (bothOr true).trim (fun i => π (ctr i)) = fun i => π (ctr i) from funext fun i => if_pos (asked_all _ ▸ mem_univ i)]
    simpa using not_twin π

theorem marked_rare (f) : (marked f).Rare := fun l => by
  show (bothOr (f (side l))).Capped (if f (side l) then 2 else 0) 0
  cases f (side l)
  · simp [Probe.Capped, bothOr, Probe.asked]
  · simp [Probe.Capped, asked_all]

theorem marked_cost (f) (z : Lab) (h : ends.OfSeed z.2) : form.cost (marked f) z = if f z.2.isLeft then 1 / 2 ^ 128 else 0 := by
  have c : Fintype.card Blk = 2 ^ 128 := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have a : (marked f).cost (.inl z) = 0 := if_neg id
  have e : (marked f).cost (.inr z) = _ := if_pos h
  refine (Fin.sum_univ_two _).trans ((congrArg₂ (· + ·) a e).trans ?_)
  show (0 : ℝ) + (((if f z.2.isLeft then 2 else 0 : ℕ) : ℝ) * (((if f z.2.isLeft then 2 else 0 : ℕ) : ℝ) - 1) / 2 / (Fintype.card Blk : ℕ) + 0) = _
  rw [c]
  split_ifs <;> norm_num

theorem marked_front {f} {z : Lab} {a a'} (h : form.Alike (marked f) z a a') : ((glue z.2).symm a).1 = ((glue z.2).symm a').1 :=
  (dif_neg id).mp (h 0)

theorem marked_eq {f} {z : Lab} (e : f z.2.isLeft) {a a'} (h : form.Alike (marked f) z a a') : a = a' := by
  refine (glue z.2).symm.injective (Prod.ext (marked_front h) ?_)
  by_cases s : ends.OfSeed z.2
  · refine blocks.symm.injective (funext fun i => ((dif_pos (show longPart (.inr z) from s)).mp (h 1) i ?_).symm)
    show i ∈ (bothOr (f z.2.isLeft)).asked _
    rw [e, asked_all]
    exact mem_univ i
  · exact (dif_neg (show ¬ longPart (.inr z) from s)).mp (h 1)

/-- The weakened claim, read on these rules. -/
theorem ByBlocksWith.gap {r h s} (c : ByBlocksWith r h s) (f : Bool → Bool) (hr : r → f true) {k : Reader Prop} {n o : ℕ} {W : ℝ}
    (h₁ : Few Top.taken n (admitted k) ∅) (h₂ : Few (Top.under G.plus) o (admitted k) ∅)
    (h₃ : s → Sums (Top.under G.plus) (fun _ => if f false then 1 / 2 ^ 128 else 0) W (admitted k) ∅)
    (h₄ : h → Heeds (form.Unread (marked f)) (admitted k)) (hW : 0 ≤ W) :
    engineGap (marked f) k (n + o) ≤ n * (if f true then 1 / 2 ^ 128 else 0) + W := by
  have := c G Y ends up served X asIs form (marked f) (if f true then 1 / 2 ^ 128 else 0) (fun _ => if f false then 1 / 2 ^ 128 else 0) (marked_rare f)
    (fun x _ _ _ n u a a' e => by rw [marked_eq (z := (n, .inl u)) (hr x) e]; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩)
    (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 0 → G.Dg) ..) (fun n r U => (marked_cost f (n, .inl (.seed r U)) ⟨U, rfl⟩).le)
    (fun n U x => (marked_cost f (n, .inr (.inl U, x)) ⟨U, rfl⟩).le) _ _ Sum.getLeft? handsOn {G.plus} (admitted k) n o W h₁
    (fun U hU => by rw [mem_singleton.1 hU]; exact ⟨h₂, h₃⟩) h₄ hW
  rwa [card_singleton, Nat.cast_one, one_mul] at this

/-! ## Counts -/

theorem few_admitted {β : Type} {f : (c : (Direct up ⊕ up.Look) ⊕ Top ends up) → Two (Two (fun _ => Unit) Setup.Setting.Look.Ans) Top.Ans c → Option β}
    (e : ∀ c r, f (.inl (.inl c)) r = none) (e' : ∀ i m r, f (.inr (.admit i m)) r = none)
    {k : Reader Prop} {n : ℕ} (h : Few f n k ∅) : Few f n (admitted k) ∅ := by
  rw [admitted]
  induction entering with
  | nil => exact fun r => by rw [e']; exact h
  | cons c l ih => exact fun r => by rw [e]; exact ih

theorem sums_admitted {w : Unit → ℝ} {W : ℝ} {k : Reader Prop} (h : Sums (Top.under G.plus) w W k ∅) : Sums (Top.under G.plus) w W (admitted k) ∅ := by
  rw [admitted]
  induction entering with
  | nil => exact fun _ => h
  | cons c l ih => exact fun _ => ih

theorem heeds_admitted {N : Probes form.counter} {k : Reader Prop} (h : Heeds (form.Unread N) k) : Heeds (form.Unread N) (admitted k) := by
  rw [admitted]
  induction entering with
  | nil => exact ⟨fun _ _ _ => rfl, fun _ => h⟩
  | cons c l ih => exact ⟨fun _ _ _ => rfl, fun _ => ih⟩

theorem reads_names : Few Top.taken 0 (admitted readsTwin) ∅ := few_admitted (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ => le_rfl
theorem reads_labels : Few (Top.under G.plus) 1 (admitted readsTwin) ∅ :=
  few_admitted (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ => (card_le_univ _).trans (Fintype.card_unit).le
theorem reads_sums {x : ℝ} (h : 0 ≤ x) : Sums (Top.under G.plus) (fun _ => x) x (admitted readsTwin) ∅ :=
  sums_admitted fun _ => (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => h).trans (by simp)
theorem heeds_marked {f : Bool → Bool} (e : f false) (A : Reader Prop) : Heeds (form.Unread (marked f)) A :=
  Proof.heeds_of_all (fun n y i h t => by
    fin_cases i
    · exact h.elim
    · show (bothOr (f false)).asked _ = _
      rw [e, asked_all]) A
theorem clocks_names : Few Top.taken 1 (admitted clocksTwin) ∅ := few_admitted (fun _ _ => rfl) (fun _ _ _ => rfl) fun a o _ => by
  cases o
  exacts [Nat.zero_le _, le_rfl]
theorem clocks_labels : Few (Top.under G.plus) 0 (admitted clocksTwin) ∅ := few_admitted (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ => le_rfl
theorem clocks_sums (w) : Sums (Top.under G.plus) w 0 (admitted clocksTwin) ∅ := sums_admitted fun _ _ _ => le_rfl

theorem reads_gap (f n) : engineGap (marked f) readsTwin n = 1 / 2 ^ 128 :=
  engineGap_eq (b := false) (k := readsTwin) (tests_revealed form.fn fun _ => behind_reads form.fn _) (fun b => bothOr (f b))
    (fun b => if f b then 2 else 0) (trim_twin (f false)) n
theorem clocks_gap (f n) : engineGap (marked f) clocksTwin n = 1 / 2 ^ 128 :=
  engineGap_eq (b := true) (k := clocksTwin) (tests_revealed form.fn (behind_clocks form.fn)) (fun b => bothOr (f b))
    (fun b => if f b then 2 else 0) (trim_twin (f true)) n

/-! ## The controls -/

/-- **Control: the environment may use only blocks that the rules ask for.** Under the label of another step the rule asks for nothing and has the price zero. An
environment that compares the two blocks there still tells the cipher from a random function. -/
theorem engine_needs_heeds : ¬ ByBlocksWith true false true := fun c => by
  have := c.gap id (fun _ => rfl) reads_names reads_labels (fun _ => reads_sums le_rfl) nofun le_rfl
  rw [reads_gap] at this
  norm_num at this

/-- **Control: the labels of other steps must be paid.** The rule asks for both blocks, and the bound leaves their price out. -/
theorem engine_needs_sums : ¬ ByBlocksWith true true false := fun c => by
  have := c.gap (fun _ => true) (fun _ => rfl) (W := 0) reads_names reads_labels nofun (fun _ => heeds_marked rfl _) le_rfl
  rw [reads_gap] at this
  norm_num at this

/-- **Control: time may show only blocks that the rules ask for.** Under the label of a seed in the engine the rule asks for nothing, and time shows both blocks. -/
theorem engine_needs_read : ¬ ByBlocksWith false true true := fun c => by
  have := c.gap not nofun clocks_names clocks_labels (fun _ => clocks_sums _) (fun _ => heeds_marked rfl _) le_rfl
  rw [clocks_gap] at this
  norm_num at this

/-- **The premises can be met, and the bound is reached.** Let the rules ask for both blocks under each label of a seed. One environment reads a stream of another step, and
one starts a batch and asks for time. Both meet all premises, and for both the two sides differ by `2⁻¹²⁸`, which is the bound. -/
theorem engine_bound_reached : let N := marked fun _ => true
    form.Spares X N (1 / 2 ^ 128) (fun _ => 1 / 2 ^ 128) ∧
    (form.Brings {G.plus} N (fun _ => 1 / 2 ^ 128) (admitted readsTwin) 0 1 (1 / 2 ^ 128) ∧ engineGap N readsTwin (0 + 1) = 1 / 2 ^ 128) ∧
    form.Brings {G.plus} N (fun _ => 1 / 2 ^ 128) (admitted clocksTwin) 1 0 0 ∧ engineGap N clocksTwin (1 + 0) = 1 / 2 ^ 128 :=
  ⟨⟨marked_rare _, fun _ _ _ n u a a' e => by rw [marked_eq (z := (n, .inl u)) rfl e]; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩,
      fun _ _ _ _ _ => Subsingleton.elim (α := Fin 0 → G.Dg) .., fun n r U => (marked_cost _ (n, .inl (.seed r U)) ⟨U, rfl⟩).le,
      fun n U x => (marked_cost _ (n, .inr (.inl U, x)) ⟨U, rfl⟩).le⟩,
    ⟨⟨reads_names, fun _ hU => by rw [mem_singleton.1 hU]; exact ⟨reads_labels, reads_sums (by positivity)⟩, heeds_marked rfl _⟩, reads_gap _ _⟩,
    ⟨clocks_names, fun _ hU => by rw [mem_singleton.1 hU]; exact ⟨clocks_labels, clocks_sums _⟩, heeds_marked rfl _⟩, clocks_gap _ _⟩

end SeedEngine.Specified.Witness.Cipher

import OneRun.OracleInstances
/-! The one-run lift: statements. The definitions are in OneRun/Model.lean and OneRun/OracleModel.lean. -/
open Finset
noncomputable section
namespace OneRun
open Classical

section plain
variable {Q A W O : Type} [Fintype A] [Nonempty A]

/-- One random strategy, chosen from 𝒜 and n alone, gives every game of at most n turns the joint distribution of
conversation and outcome that 𝒜 gives it. -/
theorem one_run_lift [Fintype Q] (𝒜 : Attacker Q A) (n : ℕ) :
    ∃ μ : Law (Strategy Q A), ∀ (O : Type) (G : Game Q A O), G.Turns n → ∀ S : Conv Q A × O → Prop,
      𝒜.pr (G.log []) S = μ.ex fun σ => σ.pr (G.log []) S :=
  ⟨𝒜.mixture (early Q A n), fun _ _ h S => 𝒜.pr_mixture _ _ ((h.log []).inside (by simp)) S⟩

/-- A linear inequality between probabilities, with coefficients of any sign, that holds for every strategy. -/
theorem linear_lift {ι : Type} [Fintype ι] (T : ι → Trial Q A) (c : ι → ℝ) (b : ℝ)
    (h : ∀ σ, ∑ i, c i * (T i).cl σ ≤ b) (𝒜 : Attacker Q A) : ∑ i, c i * (T i).qu 𝒜 ≤ b :=
  linear_le T c b h 𝒜

omit [Fintype A] [Nonempty A] in
/-- The reduction with the attacker inside is a quantum attacker, and its chance against the challenger is the
chance in the game that the two show to the attacker. -/
theorem reduction_lift {Q' A' : Type} (R : Reduction Q A Q' A') (C : Trial Q' A') (𝒜 : Attacker Q A) :
    (R.on C).qu 𝒜 = C.qu (R.around 𝒜) :=
  (R.around_qu 𝒜 C).symm

/-- The lemma: the bound of a chain of steps holds for every quantum attacker. -/
theorem chain_lift {T T' : Trial Q A} {B} (h : Chain T T' B) (𝒜 : Attacker Q A) : T.qu 𝒜 ≤ T'.qu 𝒜 + B 𝒜 :=
  h.lift 𝒜

/-- Extractors: a chain for the game with witnesses bounds the attacker, at the attacker joined with the extractor. -/
theorem extractor_lift [Fintype W] [Nonempty W] {G : Game Q A O} {P : O → Prop} {B}
    (h : Chain ⟨G.beside W, P⟩ .never B) {𝒳 : Attacker Q (A × W)} {𝒜 : Attacker Q A} (e : Extends 𝒳 𝒜 G) :
    𝒜.pr G P ≤ B 𝒳 := by
  simpa [e.pr, Trial.qu.eq_1 ⟨_, P⟩] using h.lift 𝒳

/-- The same for two games that the attacker is to tell apart. -/
theorem extractor_lift_pair [Fintype W] [Nonempty W] {O' : Type} {G : Game Q A O} {G' : Game Q A O'} {P P' B}
    (h : Chain ⟨G.beside W, P⟩ ⟨G'.beside W, P'⟩ B) {𝒳 : Attacker Q (A × W)} {𝒜 : Attacker Q A}
    (e : Extends 𝒳 𝒜 G) (e' : Extends 𝒳 𝒜 G') : 𝒜.pr G P ≤ 𝒜.pr G' P' + B 𝒳 := by
  rw [e.pr, e'.pr]; exact h.lift 𝒳
end plain

section oracle
variable {X Y Q A Q' A' O : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

/-- One random family of strategies, one for each table, serves every table and every game. -/
theorem oracle_lift [Fintype Q] [Fintype A] [Nonempty A] (𝒜 : OAttacker X Y Q A) (n : ℕ) :
    ∃ μ : Law ((X → Y) → Strategy Q A), ∀ (h : X → Y) (O : Type) (G : Game Q A O), G.Turns n →
      ∀ S : Conv Q A × O → Prop, (𝒜.fix h).pr (G.log []) S = μ.ex fun σ => (σ h).pr (G.log []) S :=
  (𝒜.mixture n).imp fun _ e h _ _ t S => e h _ _ (t.log []) S

/-- In experiment i, a value j drawn from ρ i fixes both the table and the game. A linear inequality that holds for
all strategies that know the table holds for 𝒜. -/
theorem oracle_linear_lift [Fintype A] [Nonempty A] {ι J : Type} [Fintype ι] (ρ : ι → Law J)
    (h : ι → J → X → Y) (T : ι → J → Trial Q A) (c : ι → ℝ) (b : ℝ)
    (rel : ∀ σ : (X → Y) → Strategy Q A, ∑ i, c i * (ρ i).ex (fun j => (T i j).cl (σ (h i j))) ≤ b)
    (𝒜 : OAttacker X Y Q A) : ∑ i, c i * (ρ i).ex (fun j => (T i j).qu (𝒜.fix (h i j))) ≤ b :=
  𝒜.linear_le ρ h T c b rel

/-- A game that draws j, and names the table h j in each message, is the mean of the games with a fixed table. So
chain_lift at 𝒜.shown covers games and reductions that supply the oracle. -/
theorem oracle_joint {J : Type} (ρ : Law J) (h : J → X → Y) (G : J → Game Q A O) (P : O → Prop) (𝒜 : OAttacker X Y Q A) :
    𝒜.shown.pr (.drawn ρ h G) P = ρ.ex fun j => (𝒜.fix (h j)).pr (G j) P :=
  𝒜.pr_drawn ρ h G P

omit [Fintype X] [Fintype Y] [AddCommGroup Y] in
/-- Under one table, a strategy that sees the table acts as a strategy for the game. So a condition that holds for
each table and every strategy is a side condition of such a chain. -/
theorem oracle_strategy (τ : Strategy ((X → Y) × Q) A) (h : X → Y) :
    ∃ σ : Strategy Q A, ∀ (O : Type) (G : Game Q A O) (P : O → Prop), τ.pr (G.under h) P = σ.pr G P :=
  ⟨_, fun _ G _ => Game.val_under h τ G _ []⟩

omit [Fintype X] [Fintype Y] [AddCommGroup Y] in
/-- Conditions that hold for each table give the rules near, flag, last and linear, for games that name the table. -/
theorem oracle_steps {J : Type} (ρ : Law J) (h : J → X → Y) (G G' : J → Game Q A O) (P P' : O → Prop) (δ : ℝ) :
    ((∀ j (σ : Strategy Q A) S, σ.pr (G j) S ≤ σ.pr (G' j) S + δ) →
      Chain ⟨.drawn ρ h G, P⟩ ⟨.drawn ρ h G', P⟩ fun _ => δ) ∧
    ((∀ j (σ : Strategy Q A) (S : O → Prop), σ.pr (G j) (fun o => S o ∧ ¬P' o) = σ.pr (G' j) fun o => S o ∧ ¬P' o) →
      ∀ B, Chain ⟨.drawn ρ h G', P'⟩ .never B → Chain ⟨.drawn ρ h G, P⟩ ⟨.drawn ρ h G', P⟩ B) ∧
    ((∀ j (σ : Strategy Q A), σ.pr (G j) P ≤ δ) → Chain ⟨.drawn ρ h G, P⟩ .never fun _ => δ) ∧
    ∀ (ι : Type) [Fintype ι] (U U' : ι → J → Game Q A O) (E E' : ι → O → Prop) (c : ι → ℝ)
      (B : ι → Attacker ((X → Y) × Q) A → ℝ), (∀ i, 0 ≤ c i) →
      (∀ j (σ : Strategy Q A), σ.pr (G j) P - σ.pr (G' j) P' ≤
        ∑ i, c i * (σ.pr (U i j) (E i) - σ.pr (U' i j) (E' i)) + δ) →
      (∀ i, Chain ⟨.drawn ρ h (U i), E i⟩ ⟨.drawn ρ h (U' i), E' i⟩ (B i)) →
      Chain ⟨.drawn ρ h G, P⟩ ⟨.drawn ρ h G', P'⟩ fun 𝒜 => ∑ i, c i * B i 𝒜 + δ := by
  refine ⟨fun e => .near _ _ _ _ fun τ S => ?_, fun e B => .flag _ _ _ _ fun τ S => ?_, fun e => .last _ _ fun τ => ?_,
    fun ι _ U U' E E' c B hc e => .linear _ _ _ _ c δ hc fun τ => ?_⟩ <;> simp only [Trial.cl, Game.pr_drawn]
  · rw [← ρ.ex_const δ, ← Law.ex_add]; exact ρ.ex_mono fun _ => e _ _ _
  · exact ρ.ex_congr fun _ => e _ _ _
  · exact (ρ.ex_mono fun _ => e _ _).trans_eq (ρ.ex_const δ)
  · rw [← ρ.ex_const δ]
    simp only [← Law.ex_sub, ← Law.ex_cmul, ← Law.ex_sum, ← Law.ex_add]
    exact ρ.ex_mono fun _ => e _ _

/-- The rule reduce, for a reduction that passes the queries on to a challenger that draws its table. The game that
the two show is the mean of the games for each table, and so is the chance of the reduction with the attacker inside. -/
theorem oracle_reduce {J : Type} (R : OReduction X Y Q A Q' A') (ρ : Law J) (h : J → X → Y) (C : J → Game Q' A' O)
    (P : O → Prop) : R.shown.on ⟨.drawn ρ h C, P⟩ = ⟨.drawn ρ h fun j => (R.fix (h j)).inside (C j) R.s₀, P⟩ ∧
      ∀ 𝒜 : OAttacker X Y Q A, Trial.qu ⟨.drawn ρ h C, P⟩ (R.shown.around 𝒜.shown) =
        ρ.ex fun j => ((R.around 𝒜).fix (h j)).pr (C j) P :=
  ⟨R.on_drawn ρ h C P, fun 𝒜 => (R.pass 𝒜 _).trans ((R.around 𝒜).pr_drawn ρ h C P)⟩

/-- A reduction that passes the queries on. With the attacker inside it is an attacker with the challenger's oracle,
and its queries are the attacker's t and the reduction's own r. -/
theorem oracle_reduction_lift (R : OReduction X Y Q A Q' A') (𝒜 : OAttacker X Y Q A) :
    (∀ C : Trial ((X → Y) × Q') A', (R.shown.on C).qu 𝒜.shown = C.qu (R.around 𝒜).shown ∧
      C.qu (R.shown.around 𝒜.shown) = C.qu (R.around 𝒜).shown) ∧
    ∀ k n r t, R.Within R.s₀ k n r → 𝒜.Budget n t → (R.around 𝒜).Budget k (t + r) :=
  ⟨fun C => ⟨(R.shown.around_qu _ C).symm.trans (R.pass 𝒜 C), R.pass 𝒜 C⟩, fun k _ _ _ g b i => R.around_within 𝒜 k g (b i)⟩

/-- Zhandry's theorem. With t queries by the attacker and r reads by the game, two laws of the table that agree on
any 2(t + r) points give the same distribution of outcomes. -/
theorem few_points (𝒜 : OAttacker X Y Q A) (G : OGame X Y Q A O) {n t r : ℕ} (b : 𝒜.Budget n t)
    (g : G.Spend n r fun _ _ _ => True) {μ ν : Law (X → Y)} (a : μ.Agree ν (2 * (t + r))) (P : O → Prop) :
    μ.ex (fun h => (𝒜.fix h).pr (G.fix h) P) = ν.ex fun h => (𝒜.fix h).pr (G.fix h) P :=
  𝒜.few_points G b g a P
end oracle

/-! ### The model -/

/-- With finitely many messages, every game has a bound on its turns. -/
theorem turns_exist {Q A O : Type} [Finite A] (G : Game Q A O) : ∃ n, G.Turns n := G.exists_turns

/-- Turns counts the attacker's messages, and log records them with the game's. -/
theorem turns_instance {Q A : Type} [Nonempty A] (x y : Q) : let G : Game Q A Unit := .ask x fun _ => .ask y fun _ => .done ()
    (∀ n, G.Turns n ↔ 2 ≤ n) ∧ G.log [] = .ask x fun a => .ask y fun b => .done ([(y, b), (x, a)], ()) :=
  ⟨fun n => by simp [Game.Turns]; omega, rfl⟩

/-- Probabilities add up to 1. -/
theorem total {Q A O : Type} (G : Game Q A O) (𝒜 : Attacker Q A) : 𝒜.pr G (fun _ => True) = 1 := 𝒜.pr_true G

/-- Every strategy is an attacker, so a bound for all attackers is a bound for all strategies. -/
theorem strategy_attacker {Q A : Type} (σ : Strategy Q A) (T : Trial Q A) : T.qu σ.attacker = T.cl σ := σ.attacker_pr _ _

/-- The register carries over from turn to turn, and a measurement in the other basis disturbs it. -/
theorem qubit_turns : (once true true).qu (qubit false) = 1 / 2 ∧ (thrice true true true).qu (qubit false) = 1 ∧
    (thrice false true false).qu (qubit false) = 1 / 2 :=
  ⟨qubit_once.1, qubit_thrice⟩

/-- An attacker that sends witnesses extends itself without them, in every game. -/
theorem extends_instance {Q A W O : Type} (𝒳 : Attacker Q (A × W)) (G : Game Q A O) : Extends 𝒳 𝒳.strip G :=
  𝒳.strip_extends G

/-- A reduction keeps its memory from one message of the challenger to the next. -/
theorem memory_instance {A : Type} :
    (echo A).inside (.ask () fun a => .ask () fun b => .done (a, b)) (echo A).s₀ = .ask () fun a => .done (a, a) := rfl

/-- Deutsch's algorithm finds h 0 + h 1 with one query. Budgets count that query, in each turn. -/
theorem deutsch_instance : (∀ h, (deutsch.fix h).pr (.ask () .done) (· = h 0 + h 1) = 1) ∧
    ∀ n t, deutsch.Budget n t ↔ n ≤ t :=
  ⟨fun h => by simp [deutsch_pr], deutsch_budget⟩

/-- The budgets of a game and of a reduction count turns and reads. -/
theorem reads_instance {X Y : Type} [Inhabited X] [Inhabited Y] : (∀ h : X → Y, reopenReads.fix h = reopen h) ∧
    (∀ n r, (reopenReads (X := X) (Y := Y)).Spend n r (fun _ _ _ => True) ↔ 2 ≤ n ∧ 2 ≤ r) ∧
    ∀ k n r, (lookUp (X := X) (Y := Y)).Within () k n r ↔ k ≤ n ∧ k ≤ r :=
  ⟨fun _ => rfl, fun n r => by simp [reopenReads, OGame.Spend]; omega, lookUp_within⟩

/-- Games with an oracle draw coins, which cost nothing. -/
theorem coin_instance {X Y : Type} [Fintype X] [Inhabited X] [Inhabited Y] :
    (∀ h : X → Y, preimage.fix h = .coin (.unif X) fun x => .ask (h x) fun a => .done (h a = h x)) ∧
    ∀ n r, (preimage (X := X) (Y := Y)).Spend n r (fun _ _ _ => True) ↔ 1 ≤ n ∧ 2 ≤ r :=
  ⟨fun _ => rfl, fun n r => by simp [preimage, OGame.Spend, Law.unif]; omega⟩

/-! ### Instances -/

/-- A statistical step at distance 1/|S|. -/
theorem near_instance {S A : Type} [Fintype S] [Nonempty S] (s : S) (P : Option A → Prop) :
    Chain ⟨drops A s, P⟩ ⟨.ask () fun a => .done (some a), P⟩ fun _ => (Fintype.card S : ℝ)⁻¹ :=
  .near _ _ _ _ (drops_near s)

/-- A chain with a reduction, a flag and two bounds: n guesses at a pseudorandom secret that opens a bit. -/
theorem lock_bound {K S : Type} [Fintype K] [Nonempty K] [Fintype S] [Nonempty S] (F : K → S) (n : ℕ)
    (𝒜 : Attacker (Option Bool) (S × Bool)) : (keyedLock F n).qu 𝒜 ≤
      1 / 2 + n / Fintype.card S + (shows F).adv (shows id) ((lockReduction n).around 𝒜) := by
  obtain ⟨B, c, e⟩ := lock_chain F n
  have := c.lift 𝒜
  rw [e, never_qu] at this; linarith

/-- A uniform secret of 128 bits, and 2^64 guesses by classical messages. -/
theorem lock_128 (𝒜 : Attacker (Option Bool) (Fin (2 ^ 128) × Bool)) :
    (keyedLock id (2 ^ 64)).qu 𝒜 ≤ 1 / 2 + 1 / 2 ^ 64 := by
  have := lock_bound id (2 ^ 64) 𝒜
  rw [Trial.adv, sub_self, abs_zero, Fintype.card_fin] at this
  exact this.trans_eq (by norm_num)

/-- A commitment that is proved to hold two values: the extractor errs, or its two witnesses collide. -/
theorem note_bound {K D M V Pf : Type} [Fintype K] [Nonempty K] [Fintype D] [Nonempty D] [Fintype M] [Nonempty M]
    [Fintype V] [Nonempty V] [Fintype Pf] [Nonempty Pf] (H : K → M → D) (value : M → V) (ok : K → D × V × Pf → Prop)
    {𝒳 : Attacker K ((D × V × Pf) × M)} {𝒜 : Attacker K (D × V × Pf)} (e : Extends 𝒳 𝒜 twoClaims) :
    𝒜.pr twoClaims (twoValues ok) ≤ (badWitness H value ok).qu 𝒳 + (collision H).qu (twoWitnesses.around 𝒳) := by
  obtain ⟨B, c, b⟩ := note_chain H value ok
  simpa [b, Trial.adv, abs_of_nonneg, Trial.qu_nonneg] using extractor_lift c e

/-- If the proof is the contents, and the verifier checks it, the extractor that copies it never errs. -/
theorem note_open {K D M V : Type} [Fintype K] [Nonempty K] [Fintype D] [Nonempty D] [Fintype M] [Nonempty M]
    [Fintype V] [Nonempty V] (H : K → M → D) (value : M → V) (𝒜 : Attacker K (D × V × M)) :
    (badWitness H value (opens H value)).qu (𝒜.mark (·.2.2)) = 0 ∧
      𝒜.pr twoClaims (twoValues (opens H value)) ≤ (collision H).qu (twoWitnesses.around (𝒜.mark (·.2.2))) :=
  ⟨opens_valid H value 𝒜, by
    simpa [opens_valid] using note_bound H value (opens H value) (𝒜 := 𝒜) ((𝒜.mark (·.2.2)).strip_extends _)⟩

/-- A reduction that guesses one of n + 1 candidates loses that factor. -/
theorem guess_instance {Y W : Type} [Fintype Y] [AddCommGroup Y] (f : W → Y) (n : ℕ) :
    Chain (several f n) .never fun 𝒜 => (n + 1) * (invert f).adv .never ((pick Y W n).around 𝒜) :=
  pick_chain f n

/-- A chain under a random table: a statistical step for each table, then a reduction that passes the queries on. -/
theorem oracle_chain_instance {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [AddCommGroup Y] (ρ : Law (X → Y))
    (𝒜 : OAttacker X Y Unit X) : ρ.ex (fun h => (𝒜.fix h).pr (reopenOr h) id) ≤
      (Fintype.card X : ℝ)⁻¹ + ρ.ex fun h => ((listen.around 𝒜).fix h).pr (collide h) id := by
  obtain ⟨e, p⟩ := oracle_reduce listen ρ id collide id
  have c := Chain.reduce listen.shown ⟨.drawn ρ id collide, id⟩ .never
  rw [e] at c
  have := chain_lift (((oracle_steps ρ id reopenOr reopen id id _).1 reopenOr_near).trans c) 𝒜.shown
  rw [reduction_lift, Trial.adv, never_qu, sub_zero, abs_of_nonneg (Trial.qu_nonneg _ _), p, zero_add] at this
  exact (oracle_joint ρ id reopenOr id 𝒜).ge.trans this

/-- Two openings under the oracle give a collision in the oracle, with the same number of queries. -/
theorem oracle_binding {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y] (𝒜 : OAttacker X Y Unit X) :
    (∀ h, (𝒜.fix h).pr (reopen h) id = ((listen.around 𝒜).fix h).pr (collide h) id) ∧
      ∀ t, 𝒜.Budget 2 t → (listen.around 𝒜).Budget 1 t :=
  ⟨listen_pr 𝒜, fun _ => listen_budget 𝒜⟩

/-- A reduction that supplies the oracle. It plants its challenge at x, and answers elsewhere by a uniform polynomial
with 2t coefficients. It inverts f as often as 𝒜 inverts f at the value of a uniform oracle at x. -/
theorem planted_polynomial {K W : Type} [Field K] [Fintype K] (𝒜 : OAttacker K K Unit W) {t : ℕ} (b : 𝒜.Budget 1 t)
    (f : W → K) (x : K) : (poly K (2 * t)).Agree (.unif _) (2 * t) ∧
      (Law.unif (K → K)).ex (fun h => (𝒜.fix h).pr (.ask () .done) fun w => f w = h x) =
        (invert f).qu ((plant (poly K (2 * t)) x).around 𝒜.shown) :=
  ⟨poly_agree K _, planted 𝒜 b (poly_agree K _) f x⟩

/-! ### Variants that fail -/

/-- Every strategy names a uniform bit with probability 1/2. A qubit that starts in the state of the bit always does. -/
theorem independence_needed : (∀ σ, (Law.unif Bool).ex (fun b => (once false b).cl σ) = 1 / 2) ∧
    (Law.unif Bool).ex (fun b => (once false b).qu (qubit b)) = 1 :=
  ⟨fun σ => by cases h : σ [] false <;> simp [Law.unif_ex, once_cl, h], by simp [qubit_once.2, Law.ex_const]⟩

/-- A relation that is not linear: p ≤ p² holds for every strategy, and fails for a qubit. -/
theorem linearity_needed : (∀ σ, (once true true).cl σ ≤ (once true true).cl σ ^ 2) ∧
    ¬(once true true).qu (qubit false) ≤ (once true true).qu (qubit false) ^ 2 :=
  ⟨fun σ => by rw [once_cl]; split_ifs <;> norm_num, by rw [qubit_once.1]; norm_num⟩

/-- A bound for strategies that do not know the table fails for an attacker with one query. -/
theorem each_table_needed :
    (∀ σ : Strategy Unit (ZMod 2), (Law.unif _).ex (fun h : ZMod 2 → ZMod 2 => σ.pr (.ask () .done) (· = h 0 + h 1)) = 1 / 2) ∧
    (Law.unif _).ex (fun h => (deutsch.fix h).pr (.ask () .done) (· = h 0 + h 1)) = 1 :=
  ⟨blind_half, by simp [deutsch_pr, Law.ex_const]⟩

/-- A bound that counts classical queries fails too: one read leaves h 0 + h 1 uniform. -/
theorem counted_reads_fail :
    (∀ σ : Strategy (Option (ZMod 2)) (ZMod 2), (Law.unif _).ex (fun h => σ.pr (oneRead h) (· = h 0 + h 1)) = 1 / 2) ∧
    deutsch.Budget 1 1 ∧ (Law.unif _).ex (fun h => (deutsch.fix h).pr (.ask () .done) (· = h 0 + h 1)) = 1 :=
  ⟨read_half, (deutsch_budget 1 1).2 le_rfl, each_table_needed.2⟩

/-- An extractor that disturbs the register extends the qubit for one turn. Over two turns it halves the chance that
the answers agree, so a bound for it is no bound for the qubit. -/
theorem extends_needed : (∀ x, Extends probe (qubit false) (.ask x .done)) ∧ ¬Extends probe (qubit false) twice ∧
    (qubit false).pr twice id = 1 ∧ probe.pr (twice.beside Bool) id = 1 / 2 :=
  ⟨probe_once, fun e => by have := e.pr id; rw [probe_twice.1, probe_twice.2] at this; norm_num at this, probe_twice⟩

/-- Two laws that agree on each point, and that one query in superposition tells apart. So 2t cannot be t. -/
theorem two_points_needed : constant.Agree balanced 1 ∧ constant.ex (fun h => (deutsch.fix h).pr (.ask () .done) (· = 1)) = 0 ∧
    balanced.ex (fun h => (deutsch.fix h).pr (.ask () .done) (· = 1)) = 1 :=
  ⟨constant_balanced, deutsch_tells⟩

/-- With a constant secret the lock is opened, so lock_bound needs its last term. -/
theorem lock_term_needed : ∃ 𝒜, (keyedLock (fun _ : Unit => (0 : Fin (2 ^ 128))) 1).qu 𝒜 = 1 :=
  ⟨_, (strategy_attacker _ _).trans (lock_constant _)⟩

/-- note_bound needs both terms. If all proofs are accepted, an attacker wins with valid witnesses under a constant
hash, and with no collision under an injective hash. -/
theorem note_terms_needed :
    (∃ 𝒳 : Attacker Unit ((Unit × Bool × Unit) × Bool), 𝒳.strip.pr twoClaims (twoValues fun _ _ => True) = 1 ∧
      (badWitness (fun _ _ => ()) id fun _ _ => True).qu 𝒳 = 0) ∧
    ∃ 𝒳 : Attacker Unit ((Bool × Bool × Unit) × Bool), 𝒳.strip.pr twoClaims (twoValues fun _ _ => True) = 1 ∧
      (collision fun _ m => m).qu (twoWitnesses.around 𝒳) = 0 :=
  ⟨⟨_, (((twoFaced ()).strip_extends _).pr _).trans (twoFaced_wins _), twoFaced_valid⟩,
    _, (((twoFaced true).strip_extends _).pr _).trans (twoFaced_wins _), no_collision _⟩

end OneRun

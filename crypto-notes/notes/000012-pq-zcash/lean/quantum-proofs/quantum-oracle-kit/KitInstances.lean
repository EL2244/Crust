import KitStatements
import OracleKit.ClassicRuns
import OracleKit.PartyRuns
import OracleKit.Guard
/-! Statements that pin the model: what a query does, runs that win when a term or a hypothesis is dropped, and the bounds at the page's parameters. The runs are defined in OracleKit/Games.lean, SlipDefs.lean, ViewDefs.lean and Runs.lean. -/
open Finset Classical Matrix DepthBound OracleKit
open scoped BigOperators
noncomputable section
namespace KitResults
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

/-! ### Queries -/
section
variable {M C : Type} {n T : ℕ} [Fintype M]
/-- Probabilities add up to 1. -/
theorem total [Inhabited M] [Inhabited C] (P : Prog X Y M C n T) (H H' : X → Y) : P.pr H H' (fun _ _ => True) = 1 := P.pr_true H H'
omit [Fintype X] in
/-- A round is linear. It adds the answers and the width to a basis state that fits, and does not act on the others. -/
theorem query_form (O : X → Y) (inp : M → Fin n → Option X) (a : ℂ) (u v : St Y M n T → ℂ) (w : St Y M n T) :
    query O inp (a • u + v) = a • query O inp u + query O inp v ∧ query O inp (ket w) = if h : Fits inp w then
      ket (⟨w.1 + wid (inp w.2.1), Nat.lt_succ_of_le h⟩, w.2.1, fun j => w.2.2 j + (inp w.2.1 j).elim 0 O) else 0 :=
  ⟨by funext w; simp only [query, Pi.add_apply, Pi.smul_apply]; split_ifs <;> simp, query_ket O inp w⟩
end
/-- Deutsch's algorithm finds H 0 + H 1 with one query. -/
theorem deutsch_wins (H H' : ZMod 2 → ZMod 2) : deutsch.Depth 1 ∧ deutsch.pr H H' (fun _ w => w.2.1 = H 0 + H 1) = 1 :=
  deutsch_eval H H'
/-- A run that permutes its registers between two rounds is classical, and Deutsch's algorithm is not. -/
theorem classic_steps {M C : Type} {n T : ℕ} [Fintype M] [Inhabited M] [Inhabited C] (σ : Equiv.Perm (M × (Fin n → Y)))
    (inp inp' : M → Fin n → Option X) :
    (.round inp ⨾ .perm σ ⨾ .round inp' ⨾ .stop : Prog X Y M C n T).Classic ∧ ¬ deutsch.Classic :=
  ⟨⟨nofun, fun _ => ⟨fun _ _ e _ => ⟨σ, fun v => funext fun u => by cases e; simp [mulVec, dotProduct]⟩,
      fun _ => ⟨nofun, fun _ => trivial⟩⟩⟩, fun h => by
    obtain ⟨σ, h⟩ := h.1 _ _ rfl 0
    have := congrFun (h (ket (0, fun _ => 0))) (0, fun _ => 0)
    simp only [mulVec, dotProduct, two_sum, ket, had, sgn, Function.comp, Prod.mk.injEq, funext_iff] at this
    split_ifs at this <;> simp_all <;> norm_num at this⟩
variable (a : X)
/-- With no budget a round is refused. -/
theorem refused (H H' : X → Y) :
    (.round (fun _ _ => some a) ⨾ .stop : Prog X Y Unit Unit 1 0).pr H H' (fun _ w => w.2.2 = 0) = 1 := refused_eval a H H'
/-- K2 is met with equality when there is no query. -/
theorem guess (J : Y → Prop) (H' : X → Y) :
    𝔼 H, (.stop : One X Y).pr H H' (fun _ _ => J (H a)) = #{y | J y} / Fintype.card Y := stop_eval a J H'
/-- Keeping the first w bits gives the strings that vanish from bit w on. -/
theorem first_bits (N w : ℕ) (z : Fin N → ZMod 2) : z ∈ (firstBits N w).range ↔ ∀ i : Fin N, w ≤ i → z i = 0 :=
  firstBits_range N w z
/-- The simulation of one query returns the cut value. -/
theorem cut_answer {Z : Type} [Fintype Z] [AddCommGroup Z] (π : X → Y →+ Z) (H H' : X → Y) :
    ((askAt a ⨾ .stop : One X Z).widen π).pr H H' (fun _ w => (down w).2.2 0 = π a (H a)) = 1 :=
  (widen_leaves π _ H H' fun _ _ w => w.2.2 0 = π a (H a)).trans (by run_it; rfl)

/-! ### Each term and hypothesis of K3 is needed -/
theorem alpha_needed : (askClosed a : One X Y).Legal ∧ (askClosed a : One X Y).prL agrees = 1 ∧
    (askClosed a : One X Y).prR agrees = 1 / Fintype.card Y ∧ (askClosed a : One X Y).alpha = 1 ∧
    (askClosed a : One X Y).Closes 1 ∧ (askClosed a : One X Y).beta 0 = 0 ∧ (askClosed a : One X Y).Coined 0 := by
  obtain ⟨l, p, q, r⟩ := askClosed_eval (Y := Y) a
  refine ⟨l, p, q, r, by unfold askClosed; run_it, beta_zero _ ?_, by unfold askClosed; run_it⟩
  simp [askClosed, Prog.All, Op.seq, askAt, callAt, Cfg.start]
theorem release_serves : (askReleased a : One X Y).Legal ∧ (askReleased a : One X Y).prL agrees = 1 ∧
    (askReleased a : One X Y).prR agrees = 1 ∧ (askReleased a : One X Y).alpha = 0 := askReleased_eval a
theorem beta_needed : (askEarly a : One X Y).Legal ∧ (askEarly a : One X Y).Coined 0 ∧ (askEarly a : One X Y).prL agrees = 1 ∧
    (askEarly a : One X Y).prR agrees = 1 / Fintype.card Y ∧ (askEarly a : One X Y).alpha = 0 := askEarly_eval a
theorem early_counts : (askEarly a : One X Y).Depth 1 ∧ (askEarly a : One X Y).Closes 1 ∧ ¬ (askEarly a : One X Y).Closes 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold askEarly <;> run_it
/-- Closing a point again costs nothing. -/
theorem closed_again : (.close {a} ⨾ askAt a ⨾ .close {a} ⨾ .stop : One X Y).beta 1 = 0 := by
  simp [Prog.beta, Prog.nodes, Prog.sum, Op.seq, askAt, Cfg.next, Cfg.start, compressed]
theorem coined_needed : (askCoined a : One X Y).Legal ∧ (askCoined a : One X Y).Closes 0 ∧
    (askCoined a : One X Y).Coined (1 / Fintype.card X) ∧ (askCoined a : One X Y).prL agrees = 1 ∧
    (askCoined a : One X Y).prR agrees = 1 - 1 / Fintype.card X * (1 - 1 / Fintype.card Y) ∧
    (askCoined a : One X Y).alpha = 0 := askCoined_eval a
theorem legal_needed : ¬ (noClose a : One X Y).Legal ∧ (noClose a : One X Y).Depth 0 ∧ (noClose a : One X Y).Closes 0 ∧
    (noClose a : One X Y).Coined 0 ∧ (noClose a : One X Y).prL (fun l _ H => l = some (H a)) = 1 ∧
    (noClose a : One X Y).prR (fun l _ H => l = some (H a)) = 1 / Fintype.card Y := noClose_eval a
/-- An open call lands on the closed point with probability 1/|X|. Halting there costs that, and not its square root. -/
theorem halting_pays (E : Option Y → St Y Unit 1 1 → (X → Y) → Prop) :
    Halts (· = none) (slip a False : One X Y) (slip a True) ∧ (slip a True : One X Y).Misses (fun _ => False) ∧
    (slip a False : One X Y).alpha = 1 / Fintype.card X ∧
    (slip a True : One X Y).prR (fun l _ _ => l = none) = 1 / Fintype.card X ∧
    |(slip a False : One X Y).prL E - (slip a False : One X Y).prR E| ≤ 1 / Fintype.card X :=
  ⟨slip_halts a, slip_misses a, (slip_eval a).1, (slip_eval a).2, slip_bound a E⟩
/-- A round at a closed point is not missed. -/
theorem not_missed : ¬ (askClosed a : One X Y).Misses fun _ => False := fun h => by
  have := alpha_le_from _ (fun _ _ => ()) (fun _ => False) (e := 0) le_rfl h (fun _ _ _ _ => by simp [Prog.passes, views_zero])
    le_rfl
  rw [(askClosed_eval a).2.2.2, mul_zero] at this
  exact absurd this (by norm_num)
/-- Resampling at a point that was asked shows, and a second resampling there is an overlap. -/
theorem resampling : (askAt a ⨾ .layer {a} ⨾ .stop : One X Y).Plain ∧ ¬ (askAt a ⨾ .layer {a} ⨾ .stop : One X Y).Depth 0 ∧
    (askAt a ⨾ .layer {a} ⨾ .stop : One X Y).prL (fun _ w H => w.2.2 0 = H a) = 1 ∧
    (askAt a ⨾ .layer {a} ⨾ .stop : One X Y).prF (fun _ w H _ => w.2.2 0 = H a) = 1 / Fintype.card Y ∧
    (.layer {a} ⨾ .stop : One X Y).prF (fun _ _ _ ov => ov) = 0 ∧
    (.layer {a} ⨾ .layer {a} ⨾ .stop : One X Y).prF (fun _ _ _ ov => ov) = 1 := by
  have k : ∀ (P : One X Y) E, P.prF E = 𝔼 H, P.resampled E default ∅ False H (ket (0, default, 0)) := fun P E => by
    unfold Prog.prF ket; congr!
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Prog.Plain, k, Op.layer, Op.seq, askAt, Prog.resampled] <;> run_it
/-- One party with the whole budget meets the hypotheses of S4. -/
theorem one_party {M C : Type} {n T D : ℕ} [Fintype M] [Inhabited M] [Inhabited C] (P : Prog X Y M C n T) (H' : X → Y)
    (depth : P.Depth D) : P.Numbers (fun _ => True) (·.rounds) D ∧ P.inputs H' (fun _ => True) ≤ T :=
  ⟨Prog.All.mono (fun c o d => ⟨fun e => by cases o <;> simp [Cfg.next], fun r _ => ⟨d r, fun e => by
      cases o <;> first | exact r.elim | simp [Cfg.next]⟩⟩) depth,
    expect_le univ_nonempty fun H _ => le_trans (Prog.sum_mono (fun c o => by cases o <;> simp) (fun _ => le_rfl) _ _) (P.budget H H')⟩

section
variable {M C S : Type} {n T D : ℕ} [Fintype M] [Inhabited M] [Inhabited C] [Fintype S] [Nonempty S] (pt pt' : S ↪ X)
  {Q : Y → Prog X Y M C n T} {O : S → Y → Prog X Y M C n T} (hQ : ∀ y, (Q y).Open)
include hQ
/-- The commitment, with its opening. -/
theorem commitment (hO : ∀ s y, (O s y).Open) (depth : (commit pt Q O).Depth D) (E : C → St Y M n T → (X → Y) → Prop) :
    (commit pt Q O).Hidden (fun _ _ => ()) (1 / Fintype.card S) ∧ Near ((commit pt Q O).prL E) ((commit pt Q O).prR E)
      (2 * √(min D T * T / Fintype.card S) + 2 * √(T / Fintype.card S)) :=
  ⟨commit_hidden pt hQ hO, commit_bound pt hQ hO depth E⟩
/-- Commitments to two messages look alike. -/
theorem commitment_hides (depth : (commit pt Q fun _ _ => .stop).Depth D) (depth' : (commit pt' Q fun _ _ => .stop).Depth D)
    (E : C → St Y M n T → Prop) :
    |((commit pt Q fun _ _ => .stop).prL fun l w _ => E l w) - (commit pt' Q fun _ _ => .stop).prL fun l w _ => E l w|
      ≤ 2 * (2 * √(min D T * T / Fintype.card S) + 2 * √(T / Fintype.card S)) := commit_hides pt hQ pt' depth depth' E
omit hQ
/-- A commitment, a round of the attacker, and an open call at a point that it names. The run halts where that point is
closed, the hypothesis on e holds for both parties in the run that does not halt, and the first term has depth 1. -/
theorem halting_beside_attacker (V hV inp) (f : St Y M n T → X) (j : Fin n) (E : Bool → St Y M n T → (X → Y) → Prop) :
    let P := unguarded pt V hV inp f j
    let P' := guarded pt V hV inp f j
    Halts (· = true) P P' ∧ P'.Misses (·.rounds < 1) ∧ P.HiddenFrom (fun _ _ => ()) (·.rounds < 1) (1 / Fintype.card S) ∧
    P.HiddenFrom (fun _ _ => ()) (¬ ·.rounds < 1) (1 / Fintype.card S) ∧
    |P.prL E - P.prR E| ≤ 2 * √(n / Fintype.card S) + 2 * √(T / Fintype.card S) + P'.prR fun l _ _ => l = true :=
  ⟨guard_halts pt V hV inp f j, guard_misses pt V hV inp f j, guard_hidden pt V hV inp f j (· < 1),
    guard_hidden pt V hV inp f j (¬ · < 1), guard_bound pt V hV inp f j E⟩
theorem late_close {A : Prog X Y M C n T} (hA : A.Open) : (late pt A).Unguessed (fun _ _ => ()) 0 (1 / Fintype.card S) :=
  late_unguessed pt hA
/-- A round that is told the salt has α = 1. -/
theorem salt_told : (Prog.step (salt pt) fun s => .step (.round fun _ _ => some (pt s)) fun _ => .stop :
    Prog X Y M C 1 (T + 1)).alpha = 1 := shown_alpha pt
/-- N runs of two layers, among rounds of the attacker. -/
theorem two_layer_runs (pt : Bool × Y ↪ X) (V hV inp) (N : ℕ)
    (E : C → St Y M n T → (X → Y) → Prop) : Near ((many pt V hV inp N ∅).prL E) ((many pt V hV inp N ∅).prR E)
      (2 * √(T * (N * (3 / Fintype.card Y)))) := two_layers pt V hV inp N E
end

/-! ### Two parties -/
section
variable {M C : Type} {n T : ℕ} [Fintype M] [Inhabited M] [Inhabited C]
/-- D rounds of the attacker, then l rounds with one input each, meet the hypotheses of S4. -/
theorem two_parties (P : Prog X Y M C n T) {D l : ℕ} (depth : P.Depth (D + l)) (room : D * n + l ≤ T)
    (one : P.All (fun c o => ∀ inp, o = .round inp → D ≤ c.rounds → ∀ m, wid (inp m) = 1) .start) (H H' : X → Y) :
    P.Numbers (·.rounds < D) (·.rounds) D ∧ P.Numbers (¬ ·.rounds < D) (·.rounds - D) l ∧
    P.Counts (·.rounds < D) (·.rounds - D) (D * n) l ∧ P.asked (·.rounds < D) H H' ≤ D * n ∧
    P.asked (¬ ·.rounds < D) H H' ≤ l :=
  have k := OracleKit.two_parties P depth room one
  ⟨k.1, k.2.1, k.2.2, asked_first P D H H', counted_inputs H' P k.2.2 H⟩
/-- Any round and then an open call is such a run. -/
theorem round_then_call (inp : M → Fin n → Option X) (x : X) (j : Fin n) :
    (.round inp ⨾ .ask x j (fun _ => .stop) .stop : Prog X Y M C n T).Depth (1 + 1) ∧
    (.round inp ⨾ .ask x j (fun _ => .stop) .stop : Prog X Y M C n T).All
      (fun c o => ∀ inp, o = .round inp → 1 ≤ c.rounds → ∀ m, wid (inp m) = 1) .start := round_then_ask inp x j
/-- Collisions with separate budgets, and the bound for 2^64 queries, 2^52 calls in 2^40 rounds and 256-bit digests. -/
theorem collisions_two_parties (P : Prog X Y M C n T) (H' : X → Y) {Dg : Type} {dig : Y → Dg} {p : ℝ} (flat : Flat dig p)
    (p0 : 0 ≤ p) (R : X → X → Prop) (mine : Cfg X Y M C n T → Prop) {cnt rC : Cfg X Y M C n T → ℕ} {TA DC l : ℕ}
    (counts : P.Counts mine cnt TA l) (numC : P.Numbers (¬ mine ·) rC DC) :
    √(P.cpr H' fun _ _ => Collide dig R) ≤ TA * √(6 * ((TA + l) * p)) + √(DC * l * (12 * T * p)) ∧
    (2 ^ 64 * √(6 * ((2 ^ 64 + 2 ^ 52) * (1 / 2 ^ 256))) + √(2 ^ 40 * 2 ^ 52 * (12 * 2 ^ 65 * (1 / 2 ^ 256))) : ℝ) ≤ 1 / 2 ^ 30 :=
  ⟨mixed_collisions H' P flat p0 R mine counts numC, by
    have a : √(6 * ((2 ^ 64 + 2 ^ 52) * (1 / 2 ^ 256)) : ℝ) ≤ 3 / 2 ^ 96 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
    have b : √(2 ^ 40 * 2 ^ 52 * (12 * 2 ^ 65 * (1 / 2 ^ 256)) : ℝ) ≤ 1 / 2 ^ 47 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
    linarith⟩
/-- Against a classical attacker, each run of two layers costs 2/|Y| for each query. -/
theorem two_layer_runs_classical (pt : Bool × Y ↪ X) (V hV inp) (N : ℕ) (cl : (many pt V hV inp N ∅ : Prog X Y M C n T).Classic)
    (E : C → St Y M n T → (X → Y) → Prop) :
    |(many pt V hV inp N ∅).prL E - (many pt V hV inp N ∅).prR E| ≤ T * (N * (2 / Fintype.card Y)) :=
  two_layers_classic pt V hV inp N cl E
/-- The hypotheses of k3c_classical hold for N runs of two layers on all of Bool × Y, among rounds of any attacker that
permutes its registers by σ. -/
theorem two_layer_runs_met (σ : ℕ → Finset (Bool × Y) → Equiv.Perm (M × (Fin n → Y))) (inp) (N : ℕ) :
    ∃ V hV, (∀ i U c v, V i U c *ᵥ v = v ∘ σ i U) ∧
      let P : Prog (Bool × Y) Y M C n T := many (Function.Embedding.refl _) V hV inp N ∅
      P.Classic ∧ P.Legal ∧ PaidList P .start (N * (2 / Fintype.card Y)) := by
  let V := fun i U (_ : Fin (T + 1)) => Matrix.of fun u' u => if σ i U u' = u then (1 : ℂ) else 0
  have e : ∀ i U c v, V i U c *ᵥ v = v ∘ σ i U := fun i U c v => funext fun u => by simp [V, mulVec, dotProduct]
  refine ⟨V, fun i U _ => ?_, e, ?_,
    (many_fits _ _ _ inp 0 0 N N ∅ .start rfl rfl (zero_add N).le).1.mono fun _ _ a => a.1, many_paidList _ _ _ inp N ∅ _ rfl⟩
  · ext u v
    rw [mul_apply, ← (σ i U).symm.sum_comp, one_apply]
    by_cases k : u = v <;> simp [V, k, eq_comm (a := v)]
  · unfold Prog.Classic
    generalize (∅ : Finset (Bool × Y)) = U
    generalize (Cfg.start : Cfg (Bool × Y) Y M C n T) = c
    induction N generalizing U c with
    | zero => exact ⟨fun _ _ k _ => by cases k; exact ⟨_, e _ _ 0⟩, fun _ => trivial⟩
    | succ N ih =>
      exact ⟨fun _ _ k _ => by cases k; exact ⟨_, e _ _ 0⟩, fun _ => ⟨nofun, fun _ => ⟨nofun, fun s =>
        Lay.all_prog (fun _ _ => nofun) (fun _ _ _ => nofun) (two_ok _ U s) (empty_subset _) fun _ => ⟨nofun, fun _ => ih _ _⟩⟩⟩⟩
end

/-! ### Keys -/
section
variable {K Ms : Type} [Fintype K] [Nonempty K] [Fintype Ms] (row : K × Ms ↪ X) (m : Ms)
/-- A run that is told the key wins with one query. -/
theorem key_told : 𝔼 k : Fin 1 → K, 𝔼 H : X → Y, (compare (row (k 0, m)) (rows row k H 0 m)).pr H 0 (agrees · · H) = 1 ∧
    𝔼 k : Fin 1 → K, 𝔼 H : X → Y, 𝔼 H' : X → Y, (compare (row (k 0, m)) (rows row k H' 0 m)).pr H 0 (agrees · · H)
      = 1 / Fintype.card Y := key_shown row m
/-- A run that guesses the key fits K3a and K5, and has advantage about 1/|K|. -/
theorem key_guessed (k₀ : K) :
    (𝔼 k : Fin 1 → K, 𝔼 H : X → Y, (compare (row (k₀, m)) (rows row k H 0 m)).pr H 0 (agrees · · H))
      - 𝔼 f : Fin 1 → Ms → Y, 𝔼 H : X → Y, (compare (row (k₀, m)) (f 0 m)).pr H 0 (agrees · · H)
      = 1 / Fintype.card K * (1 - 1 / Fintype.card Y) := key_guess row m k₀
end

/-! ### The database -/
theorem two_inputs_collide {a b : X} (ne : a ≠ b) (H' : X → Y) : (askTwo a b : Prog X Y _ _ 2 2).Depth 1 ∧
    1 - 4 / Fintype.card Y ≤ (askTwo a b).cpr H' fun _ _ => Collide (fun _ : Y => ()) fun _ _ => True := askTwo_eval ne H'
/-- A query can leave the database empty, so K4e needs its term. -/
theorem asked_empty (H' : X → Y) :
    (askAt a ⨾ .stop : One X Y).cpr H' (fun _ _ Γ => Γ = fun _ => none) = 1 / Fintype.card Y := OracleKit.asked_empty a H'
/-- The list of queries in classical runs. -/
theorem lists {b : X} (ne : a ≠ b) (H' : X → Y) : (askEarly a : One X Y).Classic ∧ (askEarly a : One X Y).betaList = 1 ∧
    (askClosed a : One X Y).betaList = 0 ∧ (askTwo a b : Prog X Y Unit _ 2 2).Classic ∧
    (askTwo a b : Prog X Y Unit _ 2 2).badList H' (fun _ => Collide id fun _ _ => True) = 1 / Fintype.card Y :=
  ⟨(list_eval a).1, (list_eval a).2.1, (list_eval a).2.2.2, two_collide a b ne H'⟩
theorem eta_needed (H' : X → Y) : (.note true ⨾ .stop : Prog X Y Unit Bool 1 1).Depth 0 ∧
    (.note true ⨾ .stop : Prog X Y Unit Bool 1 1).cpr H' (fun l _ _ => l = true) = 1 := note_eval H'
/-- η is 0 for a set that does not read the label. -/
theorem eta_zero {M C : Type} {n T : ℕ} [Fintype M] [Inhabited M] [Inhabited C] (P : Prog X Y M C n T) (H' : X → Y)
    (B : DB X Y → Prop) : P.eta H' (fun _ => B) = 0 := by
  rw [← nodes_zero P, Prog.eta]; congr 1; funext c o
  exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => if_neg fun k => k.2.elim fun _ a => k.1 a.2
omit [Fintype X] [Fintype Y] [AddCommGroup Y] in
/-- Collisions inside a component read only that component. -/
theorem collision_reads {Dg : Type} (dig : Y → Dg) (R : X → Prop) : Reads (Collide dig fun x x' => R x ∧ R x') R :=
  fun _ _ k ⟨x, x', y, y', n, r, e, e', d⟩ => ⟨x, x', y, y', n, r, k x r.1 ▸ e, k x' r.2 ▸ e', d⟩
/-- Collisions have flip density (s − 1) p, and any event reads the set of all cells. -/
theorem collision_flips {Dg : Type} {dig : Y → Dg} {p : ℝ} (flat : Flat dig p) (p0 : 0 ≤ p) (R : X → X → Prop) {s : ℕ}
    {Γ : DB X Y} {x : X} (hx : Γ x = none) (lt : entries Γ < s) (B : DB X Y → Prop) :
    Thin (Flips (Collide dig R) Γ x) ((s - 1 : ℕ) * p) ∧ Reads B fun _ => True :=
  ⟨collide_flip flat p0 R hx lt, fun Γ Γ' k => (funext fun x => k x trivial : Γ = Γ') ▸ id⟩
omit [Fintype X] in
theorem empty_cell {χ : AddChar Y ℂ} (ne : χ ≠ 1) (L : Y → Prop) :
    wt (In L) (cellU χ *ᵥ ket none) = #{y | L y} / Fintype.card Y ∧ cellU (1 : AddChar Y ℂ) = 1 := ⟨empty_enters ne L, cellU_one⟩
theorem digest_bits (A B : Type) [Fintype A] [Fintype B] [Nonempty A] : Flat (Prod.fst : A × B → A) (1 / Fintype.card A) :=
  flat_fst A B
omit [Fintype X] [AddCommGroup Y] in
/-- A hash chain with its positions in the inputs is a walk with m* = 1, and can be complete. The positions from L on are
not link cells, and can hold roots. -/
theorem chain_walk {Dg : Type} [Fintype Dg] (dig : Y → Dg) (N L : ℕ) (v d : Dg) (y : Y) :
    (chain dig N L v).Bounded (fun x => x.1 < L) L 1 ∧
    (chain dig 2 1 (dig y)).Finds (fun _ => some y) [(0, d)] ∧ (chain dig 2 1 (dig y)).nxt [(0, d)] = none :=
  ⟨chain_bounded dig N L v, chain_finds dig y d⟩
omit [AddCommGroup Y] in
/-- A hash chain with a class for each height has m = μ = 1. A lucky entry with all links filled is an event of both
kinds, of density at most that of J, and it can hold. -/
theorem ladder_links {Dg : Type} [Fintype Dg] (dig : Y → Dg) (h : ℕ) (J : Y → Prop) {ε : ℝ} (t : Thin J ε) (y : Y) :
    (ladder dig h).Bounded (fun x x' => x.1 = x'.1) 1 1 ∧ (ladder dig h).Full ((ladder dig h).Filled J) ∧
    (ladder dig h).Local ((ladder dig h).Filled J) ∧
    (∀ z Γ, Thin (fun y => (ladder dig h).Filled J z (Function.update Γ z (some y))) ε) ∧
    (J y → (ladder dig 2).Filled J (1, dig y) fun x => if x.2 = dig y then some y else none) := by
  haveI : Nonempty Y := ⟨y⟩
  refine ⟨ladder_bounded dig h, Links.filled_full _ J, (Links.filled_full _ J).local _, fun z Γ => t.mono fun y a => ?_,
    fun j => ⟨⟨y, if_pos rfl, j⟩, fun l a => ?_⟩⟩
  · obtain ⟨y', e, j⟩ := a.1
    rw [Function.update_self] at e
    exact Option.some.inj e ▸ j
  obtain ⟨w, r, a⟩ := (Links.mem_met _).1 a
  simp only [ladder] at a
  split_ifs at a with z
  · exact absurd a (notMem_empty _)
  obtain rfl := mem_singleton.1 a
  obtain rfl : w = (1, dig y) := (r.le _).resolve_right fun lt => by have : w.1.1 < 1 := lt; omega
  exact ⟨(0, dig y), by simp, y, if_pos rfl, rfl⟩
/-- An entry that is lucky for what an extractor reads below it, gaps included, is an event for (W). It can hold while a
link is empty, and is then no event for (F). -/
theorem lucky_links {Dg : Type} [Fintype Dg] {h : ℕ} (k : Links X Y Dg h) (J : X → DB X Y → Y → Prop) {ε : ℝ}
    (t : ∀ z Γ, Thin (J z Γ) ε) (dig : Y → Dg) (y : Y) (d : Dg) :
    k.Local (k.Lucky J) ∧ (∀ z Γ, Thin (fun y => k.Lucky J z (Function.update Γ z (some y))) ε) ∧
    ¬ (ladder dig 2).Full ((ladder dig 2).Lucky fun _ _ y' => y' = y) :=
  ⟨k.lucky_local J, k.lucky_thin J t, fun f => by
    obtain ⟨x, m, y', e, -⟩ := f.full (1, d) (fun x => if x.1 = 1 then some y else none) ⟨y, if_pos rfl, rfl⟩
      (d, univ.filter fun y => y.1.1 + 1 = 1) ((Links.mem_met _).2 ⟨_, .top, by simp [ladder]⟩)
    have : x.1 ≠ 1 := fun k => by simp [k] at m
    simp [this] at e⟩
omit [AddCommGroup Y] in
/-- Q holds outside collisions, and fails when two eligible cells have the digest. -/
theorem slots_Q {Dg ι : Type} (s : Slots X Y Dg ι) (Γ : DB X Y) : (¬ Collide s.dig (fun _ _ => True) Γ → s.Q Γ) ∧
    ∀ b x x' y, x ≠ x' → x ∈ s.El b → x' ∈ s.El b → s.dig y = s.v b → ¬ s.Q fun _ => some y :=
  ⟨fun n _ x x' ⟨_, y, e, d⟩ ⟨_, y', e', d'⟩ => by_contra fun ne => n ⟨x, x', y, y', ne, trivial, e, e', d.trans d'.symm⟩,
    fun b x x' y ne m m' d q => ne (q b x x' ⟨m, y, rfl, d⟩ ⟨m', y, rfl, d⟩)⟩
omit [AddCommGroup Y] in
/-- "Every slot is filled" meets the hypotheses of (W) and (F). -/
theorem all_filled {Dg ι : Type} (s : Slots X Y Dg ι) (Γ Γ' : DB X Y) :
    (s.SameCells Γ Γ' → (∀ b, ∃ x, s.Fills Γ b x) → ∀ b, ∃ x, s.Fills Γ' b x) ∧ (s.Same Γ Γ' → s.SameCells Γ Γ') :=
  ⟨fun e h b => (h b).imp fun x => (e b x).1, And.left⟩

/-! ### The page's parameters -/
/-- K3a and K5 for 2^40 keys of 256 bits. -/
theorem keys_256 : 2 * √((min (2 ^ 107) (2 ^ 107) : ℕ) * (2 ^ 107 : ℕ) * (2 ^ 40 : ℕ) / (2 ^ 256 : ℕ)) = (1 : ℝ) ∧
    2 * √((min (2 ^ 62) (2 ^ 152) : ℕ) * (2 ^ 152 : ℕ) * (2 ^ 40 : ℕ) / (2 ^ 256 : ℕ)) = (1 : ℝ) ∧
    2 * √((min (2 ^ 64) (2 ^ 64) : ℕ) * (2 ^ 64 : ℕ) * (2 ^ 40 : ℕ) / (2 ^ 256 : ℕ)) = (1 / 2 ^ 43 : ℝ) ∧
    (4 * (2 ^ 64 : ℕ) ^ 2 / (2 ^ 256 / 2 ^ 40 : ℕ) + (2 ^ 40 : ℕ) ^ 2 / (2 * (2 ^ 256 : ℕ)) : ℝ) = 1 / 2 ^ 86 + 1 / 2 ^ 177 :=
  ⟨by rw [sqrt_two_pow (b := 1 / 2) (by norm_num) (by norm_num)]; norm_num,
    by rw [sqrt_two_pow (b := 1 / 2) (by norm_num) (by norm_num)]; norm_num,
    by rw [sqrt_two_pow (b := 1 / 2 ^ 44) (by norm_num) (by norm_num)]; norm_num, by norm_num⟩
set_option exponentiation.threshold 400 in
/-- Collisions in the database, of 352-bit digests against 2^128 queries in 2^62 rounds, and of 256-bit digests against
2^64 queries. -/
theorem digests {M C B : Type} {n : ℕ} [Fintype M] [Inhabited M] [Inhabited C] [Fintype B] [AddCommGroup B] :
    (∀ (P : Prog X ((Fin 352 → ZMod 2) × B) M C n (2 ^ 128)) H', P.Depth (2 ^ 62) →
      P.cpr H' (fun _ _ => Collide Prod.fst fun _ _ => True) ≤ 1 / 2 ^ 30) ∧
    ∀ (P : Prog X ((Fin 256 → ZMod 2) × B) M C n (2 ^ 64)) H' D, P.Depth D →
      P.cpr H' (fun _ _ => Collide Prod.fst fun _ _ => True) ≤ 1 / 2 ^ 62 :=
  ⟨fun P H' d => (collision_bound P H' (flat_fst _ _) (by positivity) _ d).trans ((min_le_left _ _).trans (by simp; norm_num)),
    fun P H' _ d => (collision_bound P H' (flat_fst _ _) (by positivity) _ d).trans ((min_le_right _ _).trans (by simp; norm_num))⟩
set_option exponentiation.threshold 400 in
/-- The same for a collision of the oracle that the attacker outputs. -/
theorem digests_found {M B : Type} {n : ℕ} [Fintype M] [Inhabited M] [Fintype B] [AddCommGroup B] (j : Fin n)
    (P : Prog X ((Fin 352 → ZMod 2) × B) M (Finset (X × (Fin 352 → ZMod 2) × B)) n (2 ^ 128)) (H') (plain : P.Plain)
    (depth : P.Depth (2 ^ 62)) (out : St ((Fin 352 → ZMod 2) × B) M n (2 ^ 128) → X × X) :
    𝔼 H, P.pr H H' (fun _ w => (w.1 : ℕ) + 2 ≤ 2 ^ 128 ∧ (out w).1 ≠ (out w).2 ∧ (H (out w).1).1 = (H (out w).2).1)
      ≤ 1 / 2 ^ 30 := by
  have b : (4 : ℝ) / Fintype.card ((Fin 352 → ZMod 2) × B) ≤ 4 / 2 ^ 352 := by
    have : (1 : ℝ) ≤ Fintype.card B := by exact_mod_cast Fintype.card_pos
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact le_mul_of_one_le_right (by positivity) this
  have k := collision_in_oracle H' (flat_fst _ _) (by positivity) P plain depth j out
  exact k.trans ((add_le_add (min_le_left _ _) b).trans (by simp; norm_num))
theorem commitment_256 : 2 * √((min (2 ^ 64) (2 ^ 64) : ℕ) * (2 ^ 64 : ℕ) / (2 ^ 256 : ℕ)) + 2 * √((2 ^ 64 : ℕ) / (2 ^ 256 : ℕ))
    ≤ (1 / 2 ^ 62 : ℝ) := commit_numbers
theorem runs_256 : 4 * (2 ^ 128 : ℝ) * (2 ^ 40 * (3 / 2 ^ 256)) ≤ 1 ∧
    2 * √((2 ^ 128 : ℝ) * (2 ^ 40 * (3 / 2 ^ 256))) ≤ 1 / 2 ^ 42 := two_layers_numbers

end KitResults

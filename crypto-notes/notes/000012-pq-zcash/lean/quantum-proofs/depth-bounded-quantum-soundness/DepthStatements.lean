import DepthBound.Notions
import DepthBound.Pins
/-! Theorems 1 and 2, their consequences, and statements that pin the games. The definitions are in DepthBound/Game.lean
and SaltedGame.lean. Those of the examples are in Formats.lean, Attacks.lean, Deutsch.lean, Instances.lean, SaltedRun.lean,
LateDraw.lean and Pins.lean. -/
open Finset Classical Matrix DepthBound
noncomputable section
namespace DepthResults

section main
variable {Pos X Sym Dg Y Last Wit M : Type} {h R n : ℕ} [Fintype Pos] [Fintype X] [Fintype Y] [AddCommGroup Y] [Fintype M]
  {F : Format Pos X Sym Dg Y h R} {P : Iop F Last Wit} (A : Attacker M X Y n) {T D q : ℕ} {p ε : ℝ}

/-- The simulation does not change the attacker's view. -/
theorem view (E : St M X Y n → Prop) : compressed A.final (fun w _ => E w) = real A.final fun _ w => E w :=
  compressed_view _ E

omit [Fintype Pos] [Fintype X] [Fintype Y] [AddCommGroup Y] in
/-- A walk from the chain is complete if it is unambiguous and assigns every chain position below its start. -/
theorem complete_iff (Γ : DB X Y) (z : X) (hz : F.pos z ∈ F.chain) : F.Complete F.Names Γ z ↔
    (∀ x x', F.Reach F.Names Γ z x → F.Reach F.Names Γ z x' → F.pos x = F.pos x' → x = x') ∧
    ∀ c ∈ F.chain, F.Below c (F.pos z) → ∃ x, F.Reach F.Names Γ z x ∧ F.pos x = c := complete_plain hz

/-- The database has at most T entries. -/
theorem few_entries (k : A.Queries T) : compressed A.final (fun _ Γ => T < (univ.filter fun x => Γ x ≠ none).card) = 0 :=
  entries_le A k
/-- With no query, the final state does not depend on the oracle. -/
theorem no_query (k : A.Queries 0) (H H' : X → Y) : A.final H = A.final H' := A.state_free k H H' _ le_rfl

/-- Theorems 1 and 2 when position a returns only the part ct a y of a uniform value y, a part that fixes the digest.
The extractor simulates the long values and reads their short parts. -/
theorem short_outputs {ct : Pos → Y → Y} (keeps : ∀ a y, F.dig (ct a y) = F.dig y) (errors : P.ShortErrors ct ε)
    (flat : F.Flat p) (queries : A.Queries T) (small : T * p ≤ 1 / 2 ^ 20) (log : M → Finset (X × Y))
    (logged : A.Logged log) (size : ∀ m, (log m).card ≤ T) :
    (A.Depth D → compressed (fun H => A.final (F.short ct H)) (fun w Γ => P.Lost (log w.1) (F.shortDB ct Γ))
      ≤ boundA (Fintype.card Pos) h D T ε p) ∧
    compressed (fun H => A.final (F.short ct H)) (fun w Γ => P.Lost (log w.1) (F.shortDB ct Γ)) ≤ boundB T ε p ∧
    ∀ {K : Type} {L Q m : ℕ} {δ : ℝ} (σ : Salting F K) (Λ : Ledger Prod.fst A.stage K (Record Pos X Y Last) m δ),
      0 ≤ δ → 0 < D → A.Depth L → Λ.Records A.S Q →
      compressed (fun H => A.final (F.short ct H)) (fun w Γ => Λ.Lost σ P A.S D (log w.1) w.1 (F.shortDB ct Γ))
        ≤ boundS (Fintype.card Pos) h D T L Q m ε p δ :=
  ⟨short_a A log keeps errors.wide flat queries small logged size, short_b A log keeps errors.wide flat queries small logged size,
    fun σ Λ a b c d => short_salted Λ σ keeps errors.wide flat queries small a c b d log logged size⟩

/-- Soundness in that case, for any attacker and a verifier that makes at most q queries. -/
theorem sound_short {ct : Pos → Y → Y} (keeps : ∀ a y, F.dig (ct a y) = F.dig y) (errors : P.ShortErrors ct ε)
    (flat : F.Flat p) (queries : A.Queries T) (small : (T + q : ℕ) * p ≤ 1 / 2 ^ 20) (out : M → Record Pos X Y Last)
    (size : ∀ m, (out m).I.card ≤ q) :
    (∀ D, A.Depth D → real (fun H => A.final (F.short ct H))
      (fun H w => P.Verifies (F.short ct H) (out w.1) ∧ ∀ u, ¬ P.rel (F.claim (out w.1)) u)
        ≤ boundA (Fintype.card Pos) h (D + 1) (T + q) ε p) ∧
    real (fun H => A.final (F.short ct H))
      (fun H w => P.Verifies (F.short ct H) (out w.1) ∧ ∀ u, ¬ P.rel (F.claim (out w.1)) u) ≤ boundB (T + q) ε p :=
  have c := checked_short A (fun m => (out m).pairs) keeps errors.wide flat queries small
    fun m => card_image_le.trans (size m)
  ⟨fun D d => (cheat_out A ct out).trans (c.1 D d), (cheat_out A ct out).trans c.2⟩
omit [Fintype Pos] [Fintype X] [AddCommGroup Y] in
/-- With no challenge cut, the two notions of round error agree. -/
theorem short_errors (P : Iop F Last Wit) (ε : ℝ) {ct : Pos → Y → Y} (whole : ∀ r y, ct (F.e r) y = y) :
    P.ShortErrors ct ε ↔ P.RoundErrors ε :=
  exists_congr fun B => ⟨fun k => ⟨by simpa [whole] using k.1, k.2⟩, fun k => ⟨by simpa [whole] using k.few, k.wit⟩⟩

variable (errors : P.RoundErrors ε) (flat : F.Flat p) (queries : A.Queries T)
include errors flat queries
section logged
variable (small : T * p ≤ 1 / 2 ^ 20) (log : M → Finset (X × Y)) (logged : A.Logged log) (size : ∀ m, (log m).card ≤ T)
include small logged size
/-- Theorem 1(a). -/
theorem theorem_1a (depth : A.Depth D) : compressed A.final (fun w Γ => P.Lost (log w.1) Γ) ≤
    (√(6 * D * T * ε) + √((6.03 * Fintype.card Pos + 27 * h) * D * T ^ 2 * p)) ^ 2 + 2 * T * p :=
  logged_a A log errors flat queries small depth logged size
/-- Theorem 1(b). -/
theorem theorem_1b : compressed A.final (fun w Γ => P.Lost (log w.1) Γ) ≤ 6 * T ^ 2 * ε + 6.02 * T ^ 3 * p + 2 * T * p :=
  logged_b A log errors flat queries small logged size
/-- Theorem 2, for a window of D stages, lifetime depth L, Q records and m salts of min-entropy κ. -/
theorem theorem_2 {K : Type} {L Q m κ : ℕ} (σ : Salting F K)
    (Λ : Ledger Prod.fst A.stage K (Record Pos X Y Last) m (1 / 2 ^ κ)) (window : 0 < D) (depth : A.Depth L)
    (records : Λ.Records A.S Q) {c : ℝ} (hc : c = 6.03 * Fintype.card Pos + 27 * h) :
    compressed A.final (fun w Γ => Λ.Lost σ P A.S D (log w.1) w.1 Γ) ≤ (√(24 * D * T * ε) + √(4 * c * D * T ^ 2 * p)
      + m * √(T * (1 / 2 ^ κ)) + √(c * Q * L * T * p) + √(12 * L * T ^ 2 * p)) ^ 2 + 2 * T * p :=
  hc ▸ salted Λ σ errors flat queries small (by positivity) depth window records log logged size
/-- So a proof of a false statement is rarely accepted under a live salt. -/
theorem sound_salted {K : Type} {L Q m : ℕ} {δ : ℝ} (σ : Salting F K) (δ0 : 0 ≤ δ)
    (Λ : Ledger Prod.fst A.stage K (Record Pos X Y Last) m δ) (window : 0 < D) (depth : A.Depth L)
    (records : Λ.Records A.S Q) :
    real A.final (fun _ w => ∃ s ≤ A.S, ∃ π ∈ Λ.recs s w.1, σ.Accepting P π ∧ (∀ a ∈ π.I, (π.x a, π.y a) ∈ log w.1) ∧
      (∃ l s0 ρ, Λ.salt l w.1 = some (s0, ρ) ∧ s0 ≤ s ∧ s ≤ s0 + D ∧ σ.Under π ρ) ∧ ∀ u, ¬ P.rel (F.claim π) u)
      ≤ boundS (Fintype.card Pos) h D T L Q m ε p δ :=
  (compressed_view _ _).symm.trans_le ((compressed_mono _ fun _ _ ⟨s, a, π, b, c, d, e, f⟩ =>
    ⟨s, a, π, b, c, d, e, Or.inr (f _)⟩).trans (salted Λ σ errors flat queries small δ0 depth window records log logged size))
end logged

variable (small : (T + q : ℕ) * p ≤ 1 / 2 ^ 20)
include small
/-- Any log of q pairs, which a verifier checks at the end: one more batch, of q queries. -/
theorem checked (log : M → Finset (X × Y)) (size : ∀ m, (log m).card ≤ q) :
    (∀ D, A.Depth D → compressed (A.checked log) (fun w Γ => P.Lost (log w.1) Γ)
      ≤ boundA (Fintype.card Pos) h (D + 1) (T + q) ε p) ∧
    compressed (A.checked log) (fun w Γ => P.Lost (log w.1) Γ) ≤ boundB (T + q) ε p := by
  simpa only [shortDB_id, short_id] using checked_short A log (ct := fun _ y => y) (fun _ _ => rfl) errors flat queries small size
/-- Soundness: for a uniform H, the probability that the attacker outputs a proof of a false statement that the verifier accepts is at most boundA (depth D + 1) or boundB, with T + q queries. -/
theorem sound (out : M → Record Pos X Y Last) (size : ∀ m, (out m).I.card ≤ q) :
    (∀ D, A.Depth D → real A.final (fun H w => P.Verifies H (out w.1) ∧ ∀ u, ¬ P.rel (F.claim (out w.1)) u)
      ≤ boundA (Fintype.card Pos) h (D + 1) (T + q) ε p) ∧
    real A.final (fun H w => P.Verifies H (out w.1) ∧ ∀ u, ¬ P.rel (F.claim (out w.1)) u) ≤ boundB (T + q) ε p :=
  sound_short A (ct := fun _ y => y) (fun _ _ => rfl) ((short_errors P ε fun _ _ => rfl).2 errors) flat queries small out size
end main

/-! ### The bounds at the note's parameters, and a system that meets the hypotheses there -/
theorem row_depth {N h D T : ℕ} (hN : N ^ 2 ≤ 2 ^ 51) (hh : h ≤ 2 ^ 10) (hD : D ≤ 2 ^ 62) (hT : T ≤ 2 ^ 128) :
    boundA N h D T (1 / 2 ^ 193) (1 / 2 ^ 352) ≤ 0.991 * (T / 2 ^ 128) := boundA_pd hN hh hD hT
theorem row_any : boundB (2 ^ 128) (1 / 2 ^ 259) (1 / 2 ^ 392) ≤ 0.774 := boundB_any
theorem row_salted {N h : ℕ} (hN : N ≤ 92 * 10 ^ 6) (hh : h ≤ 45 * 10 ^ 6) : boundS N h (2 ^ 50) (2 ^ 128) (2 ^ 62) (2 ^ 48)
    (2 ^ 32) (1 / 2 ^ 184) (1 / 2 ^ 344) (1 / 2 ^ 256) ≤ 0.6 := boundS_days hN hh
set_option exponentiation.threshold 700 in
/-- Where the bounds reach 1 at the three sized parameter sets, and how far they stay under 2^(-20). At P1 the bound
passes 1 between 75·10^17 ≥ 2^62.7 and 76·10^17 < 2^63 queries. At 2^128 queries the other two are above 1/2. -/
theorem rows_reach :
    (2 ^ 627 ≤ (75 * 10 ^ 17) ^ 10 ∧ boundB (75 * 10 ^ 17) (1 / 2 ^ 128) (1 / 2 ^ 256) < 1 ∧
      1 < boundB (76 * 10 ^ 17) (1 / 2 ^ 128) (1 / 2 ^ 256) ∧ boundB (2 ^ 52) (1 / 2 ^ 128) (1 / 2 ^ 256) ≤ 1 / 2 ^ 20) ∧
    (1 / 2 < boundB (2 ^ 128) (1 / 2 ^ 259) (1 / 2 ^ 392) ∧ boundB (2 ^ 128) (1 / 2 ^ 259) (1 / 2 ^ 392) < 1 ∧
      1 < boundB (2 ^ 129) (1 / 2 ^ 259) (1 / 2 ^ 392) ∧ boundB (2 ^ 118) (1 / 2 ^ 259) (1 / 2 ^ 392) ≤ 1 / 2 ^ 20) ∧
    ∀ N h : ℕ, N ^ 2 ≤ 2 ^ 51 → h ≤ 2 ^ 10 →
      1 / 2 < boundA N h (2 ^ 62) (2 ^ 128) (1 / 2 ^ 193) (1 / 2 ^ 352) ∧
      boundA N h (2 ^ 62) (2 ^ 128) (1 / 2 ^ 193) (1 / 2 ^ 352) < 1 ∧
      1 < boundA N h (2 ^ 62) (2 ^ 129) (1 / 2 ^ 193) (1 / 2 ^ 352) ∧
      boundA N h (2 ^ 62) (2 ^ 108) (1 / 2 ^ 193) (1 / 2 ^ 352) ≤ 1 / 2 ^ 20 := by
  have low (N h D T : ℕ) {ε p : ℝ} (e : 0 ≤ ε) (k : 0 ≤ p) : 6 * D * T * ε ≤ boundA N h D T ε p := by
    have a := Real.sq_sqrt (show 0 ≤ 6 * (D : ℝ) * T * ε by positivity)
    have b := Real.sqrt_nonneg (6 * (D : ℝ) * T * ε)
    have c := Real.sqrt_nonneg ((6.03 * (N : ℝ) + 27 * h) * D * T ^ 2 * p)
    have d : 0 ≤ 2 * (T : ℝ) * p := by positivity
    unfold boundA; nlinarith [mul_nonneg b c, mul_nonneg c c]
  refine ⟨⟨by norm_num, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, fun N h hN hh => ⟨?_, ?_, ?_, ?_⟩⟩
  iterate 7 (unfold boundB; norm_num)
  · exact lt_of_lt_of_le (by norm_num) (low N h _ _ (by positivity) (by positivity))
  · exact (row_depth hN hh le_rfl le_rfl).trans_lt (by norm_num)
  · exact lt_of_lt_of_le (by norm_num) (low N h _ _ (by positivity) (by positivity))
  · exact (row_depth hN hh le_rfl (by norm_num)).trans (by norm_num)
/-- At the profile P1 the bound tracks search for a 128-bit key. -/
theorem row_p1 {N h D T : ℕ} (hN : N ^ 2 ≤ 2 ^ 51) (hh : h ≤ 2 ^ 10) (hD : 1 ≤ D) (hT : T ≤ 2 ^ 102) :
    boundA N h D T (1 / 2 ^ 128) (1 / 2 ^ 256) ≤ 25 * D * T / 2 ^ 128 := boundA_p1 hN hh hD hT
/-- Merkle trees of bit strings, one for each round, have p = 2^(-σ). So do the inputs of Section A.2 on the same tree. -/
theorem merkle_trees {Sym : Type} (R d : ℕ) {σ w : ℕ} (k : σ ≤ w) (s0 : Sym) :
    (merkle R d k s0).Flat (1 / 2 ^ σ) ∧ ((merkle R d k s0).tagged 0).Flat (1 / 2 ^ σ) :=
  ⟨merkle_flat R d k s0, merkle_flat R d k s0⟩
/-- Keeping the first k ≥ σ bits fixes the digest, and gives each k-bit value with probability 2^(-k). -/
theorem short_bits {σ k w : ℕ} (a : σ ≤ k) (b : k ≤ w) (y : Bits w) : first (a.trans b) (keepBits k y) = first (a.trans b) y ∧
    ((univ.filter fun y' => keepBits k y' = keepBits k y).card : ℝ) = 1 / 2 ^ k * Fintype.card (Bits w) :=
  ⟨first_keepBits _ a y, keepBits_card b y⟩
/-- A proof with a lucky class of density ε in each of its R + 1 rounds has round errors ε. -/
theorem many_rounds {Sym C : Type} (R d : ℕ) {σ w : ℕ} (k : σ ≤ w) (s0 : Sym) (rel a) (t : Bits w → C) (name : Sym → C)
    {ε : ℝ} (fl : ∀ c, ((univ.filter fun y => t y = c).card : ℝ) ≤ ε * Fintype.card (Bits w)) :
    (guess (F := merkle R d k s0) rel a (merkle R d k s0).e t name).RoundErrors ε :=
  guess_errors rel a (fun _ => .refl) name fl
/-- In any tree with the inputs of Section A.2, the honest proof for the symbols f is accepted, with any opening I that
holds the chain, the statement, the parents of its members and the symbols that the verifier reads. -/
theorem honest {Pos X Sym Dg Y Last Wit : Type} {h R : ℕ} (F : Format Pos X Sym Dg Y h R) (d0 : Dg)
    (P : Iop (F.tagged d0) Last Wit) (H : F.Input → Y) (f : Pos → Sym) (I : Finset Pos) (l : Last)
    (chain : F.chain ⊆ I) (stmt : F.stmt ⊆ I) (up : ∀ b ∈ I, b ≠ F.root → F.par b ∈ I)
    (acc : ∀ g, (∀ a ∈ I, g a = f a) → P.acc g (fun r => H (F.build H f (F.e r))) l) :
    ∃ π, π.I = I ∧ P.Verifies H π ∧ (F.tagged d0).claim π = fun b => f b.1 :=
  ⟨_, rfl, build_verifies F d0 P H f I l chain stmt up acc⟩
/-- A spot check of 193 leaves under 352-bit digests, against T ≤ 2^128 queries at depth 2^62. -/
theorem spot_check {Sym M : Type} [Fintype Sym] [Fintype M] {n T : ℕ} (s0 : Sym) (ok) (A : Attacker M _ _ n)
    (queries : A.Queries T) (hT : T ≤ 2 ^ 128) (depth : A.Depth (2 ^ 62)) (log) (logged : A.Logged log)
    (size : ∀ m, (log m).card ≤ T) :
    compressed A.final (fun w Γ => (pdIop s0 ok).Lost (log w.1) Γ) ≤ 0.991 * (T / 2 ^ 128) :=
  (logged_a A log (pd_errors s0 ok) (pd_flat s0) queries (pd_small hT) depth logged size).trans
    (boundA_pd pd_card (by norm_num) le_rfl hT)
/-- Its soundness when the hash returns only 352 bits off the chain, with the verifier's q queries counted. -/
theorem spot_sound {Sym M : Type} [Fintype Sym] [Fintype M] {n T q D : ℕ} (s0 : Sym) (ok) (A : Attacker M _ _ n)
    (queries : A.Queries T) (hT : T + q ≤ 2 ^ 128) (depth : A.Depth D) (hD : D < 2 ^ 62) (out : M → Record _ _ _ _)
    (size : ∀ m, (out m).I.card ≤ q) :
    real (fun H => A.final ((pdFormat s0).short pdCut H)) (fun H w => (pdIop s0 ok).Verifies ((pdFormat s0).short pdCut H)
      (out w.1) ∧ ∀ u, ¬ (pdIop s0 ok).rel ((pdFormat s0).claim (out w.1)) u) ≤ 0.991 * ((T + q : ℕ) / 2 ^ 128) :=
  ((sound_short A (pd_keeps s0) ((short_errors _ _ fun _ _ => rfl).2 (pd_errors s0 ok)) (pd_flat s0) queries
    (pd_small hT) out size).1 D depth).trans (boundA_pd pd_card (by norm_num) hD hT)
/-- If every leaf passes, the proof is accepted. -/
theorem spot_honest {Sym : Type} (s0 : Sym) (ok) (H) (f : _ → Sym) (k : ∀ l, ok (fun b => f b.1) l (f (leaf 15 16 l))) :
    ∃ π, (pdIop s0 ok).Verifies H π ∧ (pdFormat s0).claim π = fun b => f b.1 :=
  ⟨_, build_verifies (pdTree s0) 0 (pdIop s0 ok) H f univ () (subset_univ _) (subset_univ _) (fun _ _ _ => mem_univ _)
    fun g e i => by obtain rfl : g = f := funext fun a => e a (mem_univ _); exact k _⟩

/-! ### A proof of two symbols: the second is a witness for the first, or lies in the class t of the challenge -/
section two
variable {Y Dg C : Type} [Fintype Y] [AddCommGroup Y] [Fintype Dg] (dig : Y → Dg) (rel : Y → Y → Prop) (t : Y → C) (s u : Y)
theorem two_errors {ε : ℝ} (fl : ∀ c, ((univ.filter fun y => t y = c).card : ℝ) ≤ ε * Fintype.card Y) :
    (twoIop dig rel t).RoundErrors ε := twoIop_errors dig rel fl
/-- The prover fits the game with four queries at depth 2, and so does the cheater late. -/
theorem two_budget : (prover dig s u).Queries 4 ∧ (prover dig s u).Depth 2 ∧
    (prover dig s u).Logged (fun m => (proof dig s u m).pairs) ∧ (late dig s).Queries 4 ∧ (late dig s).Depth 2 :=
  ⟨(twoStep_budget _ _).1, (twoStep_budget _ _).2, prover_logged dig s u, twoStep_budget _ _⟩
/-- The budgets count both batches and all four queries. -/
theorem two_budget_tight : ¬ (prover dig s u).Queries 3 ∧ ¬ (prover dig s u).Depth 1 :=
  ⟨fun k => by simpa [prover, twoStep] using k 0, fun k => by simpa [prover, twoStep] using k 0⟩
/-- With a witness, the proof is accepted. -/
theorem two_honest (k : rel s u) :
    real (prover dig s u).final (fun H w => (twoIop dig rel t).Verifies H (proof dig s u w.1)) = 1 :=
  prover_true dig rel t s u k
/-- Without a witness, one try is accepted with probability ε exactly, so a large round error loses. -/
theorem two_lucky (k : ¬ rel s u) {ε : ℝ} (fl : ((univ.filter fun y => t y = t u).card : ℝ) = ε * Fintype.card Y) :
    real (prover dig s u).final (fun H w => (twoIop dig rel t).Verifies H (proof dig s u w.1)) = ε :=
  prover_false dig rel t s u k fl
/-- The walk is complete and the extractor outputs the committed symbol u, but for a small probability. So when u is
no witness, a lucky try is a failure, whether the statement is true or false. -/
theorem two_reads {p : ℝ} (flat : (two dig).Flat p) (small : (4 : ℕ) * p ≤ 1 / 2 ^ 20) :
    compressed (prover dig s u).final (fun w Γ => ¬ (two dig).Complete (two dig).Names Γ ((proof dig s u w.1).x none) ∨
      (twoIop dig rel t).extract (two dig).Names (proof dig s u w.1) Γ ≠ u) ≤ boundB 4 (1 / Fintype.card Y) p ∧
    ∀ ε : ℝ, ¬ rel s u → ((univ.filter fun y => t y = t u).card : ℝ) = ε * Fintype.card Y →
      ε - boundB 4 (1 / Fintype.card Y) p ≤
        compressed (prover dig s u).final fun w Γ => (twoIop dig rel t).Lost (proof dig s u w.1).pairs Γ :=
  ⟨prover_reads dig rel t s u flat small, fun _ => prover_lost dig rel t s u flat small⟩
/-- Without the check of the digests, a proof of any statement s is accepted. -/
theorem digests_needed :
    real (late dig s).final (fun H w => NoDigests (twoIop dig rel t) H (lateProof dig s w.1)) = 1 ∧
    ∀ m b, (two dig).claim (lateProof dig s m) b = s :=
  ⟨late_wins dig rel t s, fun _ ⟨_, k⟩ => by obtain rfl := mem_singleton.1 k; rfl⟩
/-- So it is if all values have one digest. -/
theorem flat_needed : real (late (fun _ : Y => ()) s).final
    (fun H w => (twoIop (fun _ => ()) rel t).Verifies H (lateProof (fun _ => ()) s w.1)) = 1 := by
  rw [← late_wins (fun _ => ()) rel t s]
  exact le_antisymm (real_mono _ fun _ _ ⟨a, b⟩ => ⟨a.chain, a.stmt, a.tag, a.up, a.acc, b⟩)
    (real_mono _ fun _ _ ⟨a, b, c, d, e, f⟩ => ⟨⟨a, b, c, d, fun _ _ _ => rfl, e⟩, f⟩)
/-- Without the check of the tags, a prover may hash its witness under another tag. It is accepted, and the extractor
reads the default symbol 0. -/
theorem tags_read (k : rel s u) : (retag dig s u none false).Queries 4 ∧
    real (retag dig s u none false).final (fun H w => NoTags (twoIop dig rel t) H (retagProof dig s u none false w.1)) = 1 ∧
    compressed (retag dig s u none false).final (fun w Γ =>
      (twoIop dig rel t).extract (two dig).Names (retagProof dig s u none false w.1) Γ ≠ 0) = 0 :=
  ⟨(twoStep_budget _ _).1, retag_wins dig rel t s u none false (fun _ y => y) (Or.inl k), retag_blank dig rel t s u⟩
/-- Without the check against the oracle, likewise, and with no query. -/
theorem oracle_needed : (twoIop dig rel t).Accepting (proof dig s u (0, fun _ => u)) :=
  (proof_acc dig rel t s u _).2 (Or.inr rfl)
/-- A record need not open a position that the verifier does not read. -/
theorem partial_opening (y0 y : Y) (k : rel s s) :
    (guess (F := two dig) (fun ξ => rel (ξ ⟨some false, mem_singleton_self _⟩)) (some false) (fun _ => some false) t t).Accepting
      ⟨{none, some false}, fun a => a.elim (rootIn dig y0 0) fun _ => leafIn dig false s, fun a => a.elim y fun _ => y0, ()⟩ := by
  refine ⟨by simp [two], by simp [two], by simp [two, rootIn, leafIn], by simp [two], by simp [two, rootIn], fun f e => ?_⟩
  have : f (some false) = s := e _ (by simp)
  exact Or.inl (by simpa [this] using k)

/-- The same proof over k + 1 salt positions. Stage 0 draws a uniform salt, and stage 2 appends a record under it. -/
theorem salted_budget (k : ℕ) : (proverS k dig s u).Queries 6 ∧ (proverS k dig s u).Depth 2 ∧
    (proverS k dig s u).Logged (logS k dig s u) ∧ (ledgerS k dig s u).Records 2 1 ∧
    ∀ ε : ℝ, (∀ c, ((univ.filter fun y => t y = c).card : ℝ) ≤ ε * Fintype.card Y) → (twoSIop k dig rel t).RoundErrors ε :=
  have b := proverS_budget k dig s u
  ⟨b.1, b.2.1, proverS_logged k dig s u, b.2.2, fun _ => twoSIop_errors k dig rel⟩
/-- The walk through the point of attachment is complete and yields u, and in a window of 2 a lucky try is a failure. -/
theorem salted_reads (k : ℕ) {p b : ℝ} (flat : (twoS k dig).Flat p) (small : (6 : ℕ) * p ≤ 1 / 2 ^ 20)
    (hb : b = boundS (k + 4) (k + 2) 2 6 2 1 1 (1 / Fintype.card Y) p (1 / Fintype.card Y)) :
    compressed (proverS k dig s u).final (fun w Γ =>
      ¬ (twoS k dig).Complete (twoSalting k dig).Names Γ ((proofS k dig s u w.1).x (.inl none)) ∨
        (twoSIop k dig rel t).extract (twoSalting k dig).Names (proofS k dig s u w.1) Γ ≠ u) ≤ b ∧
    ∀ ε : ℝ, ¬ rel s u → ((univ.filter fun y => t y = t u).card : ℝ) = ε * Fintype.card Y →
      ε - b ≤ compressed (proverS k dig s u).final fun w Γ => (ledgerS k dig s u).Lost (twoSalting k dig)
        (twoSIop k dig rel t) 2 2 (logS k dig s u w.1) w.1 Γ :=
  hb ▸ ⟨proverS_reads k dig rel t s u flat small, fun _ => proverS_lost k dig rel t s u flat small⟩
/-- A record may attach at any salt position j, and is under the fields ρ 0, …, ρ j. -/
theorem attach_any (k : ℕ) (j : Fin (k + 1)) (ρ a : ℕ → Y) (y : Option Bool → Y) (κ : Y) :
    (rel s u ∨ t (y none) = t u → (twoSalting k dig).Accepting (twoSIop k dig rel t) (proofAt k dig s u j ρ a y)) ∧
    ((twoSalting k dig).Under (proofAt k dig s u j ρ a y) κ ↔ ∃ i ≤ (j : ℕ), ρ i = κ) :=
  ⟨proofAt_acc k dig rel t s u j ρ a y, proofAt_under k dig s u j ρ a y κ⟩
/-- In a window of 1 the record does not count. -/
theorem salted_late (k : ℕ) (m Γ) :
    ¬ (ledgerS k dig s u).Lost (twoSalting k dig) (twoSIop k dig rel t) 2 1 (logS k dig s u m) m Γ :=
  proverS_late k dig rel t s u m Γ
/-- An incomplete walk is a failure, even if every output is a witness. -/
theorem incomplete_fails (k : ℕ) (m) : (twoSIop k dig (fun _ _ => True) t).Fail (twoSalting k dig).Names
    (proofS k dig s u m) fun _ => none := proofS_empty k dig t s u m
/-- A salt may be drawn after the queries. A proof of a false statement made under a guess ρ, with every challenge
lucky, counts exactly when the salt is ρ. -/
theorem salt_guessed (k : ℕ) (ρ : Y) (no : ∀ v, ¬ rel s v) :
    (guesser k dig s u ρ).Logged (fun m => logS k dig s u (ρ, m.2)) ∧
    compressed (guesser k dig s u ρ).final (fun w Γ => (guessLedger k dig s u ρ).Lost (twoSalting k dig)
      (twoSIop k dig rel fun _ => ()) 2 1 (logS k dig s u (ρ, w.1.2)) w.1 Γ) = 1 / Fintype.card Y :=
  ⟨guesser_logged k dig s u ρ, by simp only [guesser_lost k dig rel s u ρ no]; rw [compressed_view, guesser_pr]⟩
end two

/-- Let values be pairs of a digest and a class, and let the leaves return the digest alone. The hypotheses of
sound_short hold. Without the check of the tags, a cheater takes its challenge under the tag of a leaf, and a proof of any
statement s is accepted. -/
theorem tags_needed {Dg C : Type} [Fintype Dg] [AddCommGroup Dg] [Fintype C] [AddCommGroup C] (rel) (s : Dg × C)
    {ct : Option Bool → Dg × C → Dg × C} (hc : ct = fun a y => if a = none then y else (y.1, 0)) :
    (∀ a y, (two Prod.fst).dig (ct a y) = (two Prod.fst).dig y) ∧
    (twoIop Prod.fst rel Prod.snd).ShortErrors ct (1 / Fintype.card C) ∧ (two (Y := Dg × C) Prod.fst).Flat (1 / Fintype.card Dg) ∧
    (retag Prod.fst s 0 (some false) true).Queries 4 ∧
    real (fun H => (retag Prod.fst s 0 (some false) true).final ((two Prod.fst).short ct H)) (fun H w =>
      NoTags (twoIop Prod.fst rel Prod.snd) ((two Prod.fst).short ct H) (retagProof Prod.fst s 0 (some false) true w.1)) = 1 ∧
    ∀ m b, (two Prod.fst).claim (retagProof Prod.fst s 0 (some false) true m) b = s := by
  subst hc
  refine ⟨fun a y => ?_, (short_errors _ _ fun _ _ => rfl).2 (twoIop_errors _ _ fun c => ?_), fun v => ?_,
    (twoStep_budget _ _).1, retag_wins _ rel _ s 0 _ _ _ (Or.inr fun _ => rfl),
    fun _ ⟨_, k⟩ => by obtain rfl := mem_singleton.1 k; rfl⟩
  · cases a <;> rfl
  · rw [show (univ.filter fun y : Dg × C => y.2 = c) = univ ×ˢ {c} by ext; rw [mem_product]; simp]
    simp [field]
  · rw [show (univ.filter fun y : Dg × C => (two Prod.fst).dig y = v) = {v} ×ˢ univ by ext; rw [mem_product, mem_filter]; simp [two]]
    simp [field]
/-- A salt may be drawn at any stage t0 and used from then on. If the attackers B k agree before t0 and keep the same
weight there, one attacker draws a uniform salt k at t0 and runs B k. -/
theorem salt_used {M X Y K Rec : Type} {n t0 : ℕ} [Fintype M] [Fintype X] [Fintype Y] [AddCommGroup Y] [Fintype K]
    {B : K → Attacker M X Y n} {k0 : K} (f : Family B k0 t0) (recs : ℕ → M → Finset Rec) (keep) (H : X → Y) (t : ℕ)
    (l : t0 ≤ t) (w) : (useLedger f recs keep).salt 0 w.1 = some (t0, w.1.1) ∧
      (drawUse f).state H t w = (1 / √(Fintype.card K) : ℝ) * (B w.1.1).state H t (rest w) :=
  ⟨rfl, (drawUse_state f H t w).trans (by rw [if_neg l.not_gt])⟩
/-- For example, a first batch q0 precedes the draw, and the second depends on its answers and on the salt. -/
theorem salt_between {X Y K : Type} {n : ℕ} [Fintype X] [Fintype Y] [AddCommGroup Y] (q0 : Fin n → X) (q1 : K → _) (k0 : K) :
    Family (fun k => twoStep (Y := Y) q0 (q1 k)) k0 1 :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ t l => by obtain rfl : t = 0 := by omega
                                               rfl, fun _ v => by
    simp only [twoStep, perm_ap]
    exact (Equiv.sum_comp _ fun w => ‖v w‖ ^ 2).trans (Equiv.sum_comp _ fun w => ‖v w‖ ^ 2).symm⟩

/-- That proof over a century of salt positions, with 512-bit values, at the parameters of row_salted. -/
theorem salted_century {M : Type} [Fintype M] {n : ℕ} (rel : Bits 512 → Bits 512 → Prop)
    (A : Attacker M (SIn (443 * 10 ^ 5) (Bits 344) (Bits 512)) (Bits 512) n)
    (Λ : Ledger Prod.fst A.stage (Bits 512) _ (2 ^ 32) (1 / 2 ^ 256)) (queries : A.Queries (2 ^ 128))
    (depth : A.Depth (2 ^ 62)) (records : Λ.Records A.S (2 ^ 48)) (log) (logged : A.Logged log)
    (size : ∀ m, (log m).card ≤ 2 ^ 128) :
    compressed A.final (fun w Γ => Λ.Lost (twoSalting _ (first (by norm_num))) (twoSIop _ (first (by norm_num)) rel
      (first (show 184 ≤ 512 by norm_num))) A.S (2 ^ 50) (log w.1) w.1 Γ) ≤ 0.6 :=
  (salted Λ _ (twoSIop_errors _ _ rel fun c => by convert (first_card _ c).le) (fun c => by convert (first_card _ c).le; rfl)
    queries days_small (by positivity) depth (by norm_num) records log logged size).trans
    (boundS_days (by simp) (by norm_num))

/-! ### Queries in superposition -/
/-- One batch of width n acts on any superposition of n-tuples of inputs, within n queries and depth 1. -/
theorem batch_superposed {M X Y : Type} {n : ℕ} [Fintype M] [Fintype X] [Fintype Y] [AddCommGroup Y]
    (i : St M X Y n → ℂ) (hi V hV) : (oneBatch i hi V hV).Queries n ∧ (oneBatch i hi V hV).Depth 1 ∧
    ∀ H, (oneBatch i hi V hV).final H = V *ᵥ fun w => i (w.1, w.2.1, fun j => w.2.2 j - H (w.2.1 j)) :=
  ⟨fun _ => by simp [oneBatch], fun _ => (card_filter_le _ _).trans (by simp [oneBatch]), oneBatch_final i hi V hV⟩
/-- One query of such a batch may be logged while the others stay in superposition. -/
theorem logged_superposed {X Y : Type} {n : ℕ} [Fintype X] [Fintype Y] [AddCommGroup Y] (i : St Y X Y (n + 1) → ℂ) (hi)
    (x0 : X) (k : ∀ w, i w ≠ 0 → w.2.1 0 = x0 ∧ w.2.2 0 = 0) :
    (oneBatch i hi (perm keepFirst) (perm_con _)).Logged fun m => {(x0, m)} := keepFirst_logged i hi x0 k
/-- The width of a batch may be any function k of earlier answers. -/
theorem width_adaptive {X Y : Type} {n : ℕ} [Fintype X] [Fintype Y] [AddCommGroup Y] (q0 : Fin n → X) (q1)
    (k : (Fin n → Y) → ℕ) (H : X → Y) : ∃ w, (adaptive q0 q1 k).state H 1 = pt w ∧
      (adaptive q0 q1 k).wid 1 w.1 = k fun i => H (q0 i) := ⟨_, adaptive_wid q0 q1 k H, rfl⟩
/-- A batch answers the registers below its width and leaves the others alone. -/
theorem batch_width {M X Y : Type} {n : ℕ} [Fintype M] [Fintype X] [Fintype Y] [AddCommGroup Y] (A : Attacker M X Y n)
    (H s m x η) : A.batch H s (pt (m, x, η)) = pt (m, x, fun i : Fin n => if (i : ℕ) < A.wid s m then η i + H (x i) else η i) :=
  batch_basis A H s m x η
/-- Empty batches are free, and the budgets hold log by log: one batch at any of S times, in superposition, has depth 1. -/
theorem empty_free {X Y : Type} {n : ℕ} [Fintype X] [Fintype Y] [AddCommGroup Y] (S : ℕ) (i : St (Fin S) X Y n → ℂ) (hi) :
    (once S i hi).Queries n ∧ (once S i hi).Depth 1 ∧ (∀ m : Fin S, (once S i hi).wid m m = n) ∧
    ∀ H w, (once S i hi).final H w = i (w.1, w.2.1, fun j => w.2.2 j - H (w.2.1 j)) :=
  ⟨(once_budget S i hi).1, (once_budget S i hi).2, fun _ => if_pos rfl, fun H w => (once_state S i hi H S w).trans (if_pos w.1.2)⟩
/-- Deutsch's algorithm finds H 0 + H 1 with one query. -/
theorem deutsch_wins : deutsch.Queries 1 ∧ real deutsch.final (fun H w => w.2.1 0 = H 0 + H 1) = 1 :=
  ⟨(batch_superposed _ _ _ _).1, deutsch_pr⟩

end DepthResults

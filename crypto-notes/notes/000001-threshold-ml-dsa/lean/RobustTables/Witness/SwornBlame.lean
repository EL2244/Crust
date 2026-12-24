import RobustTables.Witness.SwornBlameCounts
import RobustTables.Witness.SwornBlameNamed
import RobustTables.Witness.SwornLedger
import RobustTables.Witness.Rows.Numbers
import RobustTables.Witness.Rows.Rule

/-! # Blame with accounts as messages: the premises hold together, and the bound in numbers -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger Rows
open MoulinCores (bits)
open Adaptive.Records (Scheme)
variable {p : Profile} {d : MoulinTables.Chains} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}

/-- **A scheme meets `Signs` with no failure.** Its signature passes on one text alone. It is not a secure scheme. -/
theorem signs_met : ∃ Γ : Scheme, Ledger.Signs Γ 0 ∧ ∀ k m m' σ, Γ.checks k m σ → Γ.checks k m' σ → m = m' := by
  refine ⟨{ PK := Unit, SK := Unit, Sig := Option Bytes, keygen := .pure ((), ()), sign _ m := .pure (some (some m)), checks _ m σ := σ = some m },
    ⟨le_rfl, fun _ _ m => ?_⟩, fun _ _ _ _ a b => Option.some.inj (a.symm.trans b)⟩
  rw [PMF.toOuterMeasure_pure_apply, if_neg fun h => h ⟨some m, rfl, rfl⟩]
  exact zero_le
/-- A signer that gives up on one of `n + 1` coins. -/
def capped (n : ℕ) : Scheme := { PK := Unit, SK := Unit, Sig := Option Bytes, keygen := .pure ((), ()), checks _ m σ := σ = some m
                                 sign _ m := (unif (Fin (n + 1))).map fun u => if u = 0 then none else some (some m) }
theorem capped_fails (n : ℕ) (k m) : ((capped n).sign k m).toOuterMeasure {o | ¬ ∃ σ ∈ o, (capped n).checks () m σ} = ((n + 1 : ℕ) : ENNReal)⁻¹ := by
  have one : mean (unif (Fin (n + 1))) (fun u => ind (u = 0)) = ((n + 1 : ℕ) : ENNReal)⁻¹ := by rw [mean_ind_eq, unif_apply, Fintype.card_fin]
  rw [← mean_ind, ← one]
  refine (mean_map ..).trans (mean_congr _ fun u _ => congrArg ind (propext ?_))
  by_cases e : u = 0
  · exact iff_of_true (fun ⟨_, h, _⟩ => by rw [if_pos e] at h; cases h) e
  · exact iff_of_false (fun h => h ⟨some m, if_neg e, rfl⟩) e
/-- **A signer that may give up meets `Signs` at its chance of giving up,** and at no smaller one. -/
theorem capped_signs (n : ℕ) (δ : ℝ) : Ledger.Signs (capped n) δ ↔ 1 / (n + 1) ≤ δ := by
  have e : ((n + 1 : ℕ) : ENNReal)⁻¹ = .ofReal (1 / (n + 1)) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ← Nat.cast_succ, ENNReal.ofReal_natCast]
  refine ⟨fun h => ?_, fun h => ⟨le_trans (by positivity) h, fun k _ m => (capped_fails n k.2 m).trans_le (e.trans_le (ENNReal.ofReal_le_ofReal h))⟩⟩
  have := h.2 ((), ()) ((PMF.mem_support_pure_iff _ _).2 rfl) []
  rwa [capped_fails n () [], e, ENNReal.ofReal_le_ofReal_iff h.1] at this
/-- Cheaters that name zero points, answer nothing and make no call. -/
def mute' (Y : X.Ledger) (C : Finset p.Party) : Y.Cheats C := ⟨Unit, (), fun w _ => pure (match w with
  | .word (.name _) => ({}, 0) | .word (.cover _) => 0 | .word (.pool _) => 0 | .word (.hear ..) => () | .word (.settle ..) => none
  | .word (.round ..) => fun _ => none | .word (.notice ..) => () | .word (.account ..) => fun _ => none | .word (.pair ..) => ()
  | .fix => ({}, 0, 0) | .prove .. => fun _ => none | .answer .. => fun _ => none | .sign .. => fun _ => none | .point .. => fun _ => none, ())⟩
theorem mute'_calls (c c' c'' : ℕ) : EachSworn (mute' Y C) c c' c'' := fun _ _ => ⟨trivial, trivial, trivial⟩
/-- Two levels of five blocks serve each ledger. -/
def shallow (Y : X.Ledger) : X.Ledger := { Y with deep := 2, blocks := fun _ => [5, 5] }
theorem shallow_ok (ok : Y.Ok C) : (shallow Y).Ok C :=
  ⟨ok.fine, ok.words, ok.residues, ⟨ok.room.1, ok.room.2.1, ok.room.2.2.1, fun k hk _ => ⟨by simp [shallow], by show k < 5 * (5 * 1); omega, le_rfl⟩⟩, ok.code, ok.away⟩
/-- The terms of `SwornProgress` beside those on forgeries. -/
def blameTerms (Y : X.Ledger) (ε δ : ℝ) (h' m : ℕ) : ℝ := h' * ε + 2 * (h' + (Y.deep + 3) * m) ^ 2 / Fintype.card Y.Dg +
  2 * (h' + m) ^ 2 / Fintype.card Y.Sm + (h' + (Y.deep + 3) * m) * Y.fooled + m * δ + X.slip ε (h' + m) ((Y.most + 2) * m)
/-- What the rows give for accounts: two levels, one dispute a summary, `2^256` residues for words, and digests of 48 bytes. -/
structure Sized (Y : X.Ledger) : Prop where
  (deep : Y.deep = 2) (most : Y.most = 1) (words : residues Y.Λ = 2 ^ 256)
  (digests : Fintype.card Y.Dg = 2 ^ (8 * 48)) (summaries : Fintype.card Y.Sm = 2 ^ (8 * 48))
set_option exponentiation.threshold 600 in
/-- **The term for lucky coins is under `2^-248` for each call.** The field `𝔽` with `q^11` elements gives most of it. -/
theorem fooled_numbers (h : Met p d X) (s : Sized Y) : Y.fooled < bits 248 := by
  have a := bits_nat 248
  have e : Y.fooled = 15 / (residues X.R.K : ℝ) + 15 / (residues X.R.L : ℝ) + 15 / (residues X.F : ℝ) + 15 / (residues Y.Λ : ℝ) := by
    rw [Ledger.fooled, show (univ : Finset Ring) = {.key, .wide, .lane, .word} from rfl, sum_insert (by simp), sum_insert (by simp), sum_insert (by simp),
      sum_singleton, add_assoc, add_assoc]
  rw [e, Ledgers.residues_field, Ledgers.residues_field, Ledgers.residues_field, h.rings.fields.1, h.rings.fields.2, h.laid.field, s.words,
    show prime = 506115506930881 by norm_num, show Common.q = 8380417 from rfl]
  push_cast at a ⊢
  rw [a]; norm_num
set_option exponentiation.threshold 600 in
/-- **The bound in numbers.** At `2^61` calls and moves, and where a signature fails with a chance of `2^-256`, these terms are under `2^-60`. From `h' + 52 m = 2^127` on
they are at least 1, since tags have 128 bits. -/
theorem blame_numbers (h : Met p d X) (hf : p.f ≤ 8) (s : Sized Y) : blameTerms Y (bits 256) (bits 256) (2 ^ 61) (2 ^ 61) < bits 60 ∧
    ∀ h' m : ℕ, 2 ^ 127 ≤ h' + 52 * m → 1 ≤ blameTerms Y (bits 256) (bits 256) h' m := by
  have a := bits_nat 60; have b := bits_nat 256; have c := bits_nat 248
  have f := fooled_numbers h s
  have f0 : 0 ≤ Y.fooled := sum_nonneg fun _ _ => by positivity
  push_cast at a b c
  refine ⟨?_, fun h' m le => ?_⟩
  · have u := slip_eq h.laid.field (2 ^ 61 + 2 ^ 61) ((1 + 2) * 2 ^ 61)
    have : (p.f : ℝ) ≤ 8 := by exact_mod_cast hf
    rw [blameTerms, s.deep, s.most, s.digests, s.summaries, u, a, b]
    rw [c] at f
    push_cast
    nlinarith
  · have le : (2 : ℝ) ^ 127 ≤ h' + 52 * m := by exact_mod_cast le
    have b0 : 0 ≤ bits 256 := by rw [b]; positivity
    have : 1 ≤ (((h' + m : ℕ) : ℝ) + 17 * ((1 + 2) * m : ℕ)) / 2 ^ 127 := (one_le_div (by positivity)).2 (by push_cast; linarith)
    have one : 1 ≤ X.slip (bits 256) (h' + m) ((1 + 2) * m) := by
      rw [slip_eq h.laid.field, add_assoc, add_assoc]
      exact this.trans (le_add_of_nonneg_right (by positivity))
    rw [blameTerms, s.most]
    exact one.trans (le_add_of_nonneg_left (by positivity))
/-- For each scheme for claims and each set of at most `f` cheaters with at most `2^20` calls of each kind for each word, under the rule and for at most `2^25` steps, the premises
of `SwornProgress` on settings and counts hold, and the terms beside those on forgeries are under `2^-60` at `δ = 2^-256`. -/
def BlameMet (X : Firm p) : Prop := ∀ (Γ : Scheme) (C : Finset p.Party), #C ≤ p.f → ∃ (C' : Finset p.Party) (Y : X.Ledger),
  X.Fine C C' (bits 256) ∧ Y.Ok C ∧ Y.Γ = Γ ∧ blameTerms Y (bits 256) (bits 256) (2 ^ 61) (2 ^ 61) < bits 60 ∧ EachSworn (mute' Y C) 0 0 0 ∧
    ∀ (Z : Y.Cheats C) (Q k : ℕ) (msg : Books p → Bytes) (n : ℕ), EachSworn Z (2 ^ 20) (2 ^ 20) (2 ^ 20) → n ≤ 2 ^ 25 →
      (Ledger.together Z Q (rule X k msg) n).Calls (2 ^ 61) (2 ^ 61) (2 ^ 61)
/-- **All premises of `SwornProgress` hold together** on the rows among 4 holders beside 1 and among 25 beside 8, also for a signer that may give up. -/
theorem blame_met : (∃ Γ : Scheme, Ledger.Signs Γ (bits 256) ∧ ¬ Ledger.Signs Γ 0) ∧ ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)],
    ∃ (p : Profile) (d : MoulinTables.Chains) (X : Firm p), (p.N, p.f, p.T₁, p.T₂, X.digits) = x ∧ Met p d X ∧ BlameMet X := by
  refine ⟨⟨capped (2 ^ 256 - 1), (capped_signs ..).2 (le_of_eq ?_), fun h => absurd ((capped_signs ..).1 h) (not_le.2 (by positivity))⟩, fun x hx => ?_⟩
  · have := bits_nat 256
    push_cast at this
    rw [this]; norm_num
  obtain ⟨p, d, X, e, h, led⟩ := ledger_met x hx
  have hf : p.f ≤ 8 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> have := (Prod.mk.inj (Prod.mk.inj e).2).1 <;> omega
  refine ⟨p, d, X, e, h, fun Γ C hC => ?_⟩
  obtain ⟨C', Y, fine, ok, scheme, most, -, words, -, a, b⟩ := led Γ 48 0 C hC
  refine ⟨C', shallow Y, fine, shallow_ok ok, scheme, (blame_numbers (Y := shallow Y) h hf ⟨rfl, most, words, a, b⟩).1, mute'_calls 0 0 0, fun Z Q k msg n hZ hn => ?_⟩
  exact sworn_counts_in_numbers fine (shallow_ok ok) Z Q _ n (by rw [h.ok.holders.1]; omega) le_rfl hn hZ fun B b a e => (rule_batches h.laid msg B b a e).1.le
/-- **The claim, read on such a row.** The run fails with a chance of at most `2^-60` beside one term of EUF-CMA for each holder. -/
theorem blame_on_rows_of (claim : SwornProgress) (h : Met p d X) (hf : p.f ≤ 8) {C' : Finset p.Party} (fine : X.Fine C C' (bits 256)) (ok : Y.Ok C) (s : Sized Y)
    (signs : Ledger.Signs Y.Γ (bits 256)) (Z : Y.Cheats C) (hZ : EachSworn Z (2 ^ 20) (2 ^ 20) (2 ^ 20)) (Q k : ℕ) (msg : Books p → Bytes) {n : ℕ} (hn : n ≤ 2 ^ 25)
    (H : Bytes → Out) (ν : Shares → PMF Pair) (key : Key) :
    let G := tested C' Q key (Ledger.together Z Q (rule X k msg) n) (fails C C' H key (rule X k msg)); let E := Y.oraclesBy C (fun z => pure (H z)) ν
    (Y.Γ.beside p.N False E).Pr G ≤ ∑ j, (Y.Γ.scheme Oracle.Val).euf E (Scheme.forger G j) + bits 60 := by
  have calls := sworn_counts_in_numbers fine ok Z Q (rule X k msg) n (by rw [h.ok.holders.1]; omega) s.deep.le hn hZ
    fun B b a e => (rule_batches h.laid msg B b a e).1.le
  have a := (claim p X Y C C' Z Q _ _ H ν key _ n _ _ _ fine ok signs calls).1
  have b := (blame_numbers h hf s).1
  unfold blameTerms at b
  intro G E
  linarith

end RobustTables.Witness

import RobustTables.Witness.BothBlameCounts
import RobustTables.Witness.SwornBlame
import RobustTables.Witness.BothMet
import RobustTables.Proof.Run.Numbers

/-! # Blame with accounts and the run for `u` as messages: the premises hold together, and the bounds in numbers -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Rows
open MoulinCores (bits)
open RobustTools (Committing)
open Adaptive.Records (Scheme)
variable {p : Profile} {d : MoulinTables.Chains} {X : Firm p}

/-- The part of the bounds on attempts that are not clean that reads no count. -/
theorem luck_part (h : Met p d X) (hf : p.f ≤ 8) : X.luck (bits 256) < 1 ∧ p.f * (35 + (36 : ℕ) * X.luck (bits 256)) / (1 - X.luck (bits 256)) ≤ 35 * p.f + 0.4 := by
  simpa using foul_numbers h.laid.field hf (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
theorem audits_met (h : Met p d X) (k : ℕ) (msg : Books p → Bytes) : X.Audits (rule X k msg) 36 35 := fun B b a e => (rule_batches h.laid msg B b a e).2.2.2
/-- At most `2^59` terms under `2^-60` add at most a half. -/
theorem times_cap {Q : ℕ} (hQ : Q ≤ 2 ^ 59) {x : ℝ} (hx : x < bits 60) : Q * x ≤ 0.5 := by
  have a := bits_nat 60
  push_cast at a
  have q : (Q : ℝ) ≤ 2 ^ 59 := by exact_mod_cast hQ
  rw [a] at hx
  nlinarith [Nat.cast_nonneg (α := ℝ) Q]

/-! ## Accounts, signatures and (D3) as messages -/
/-- The premises of `SwornFoul` beside those of `SwornProgress` hold under the rule. At a cap of at most `2^64` attempts, `2^61` calls and moves, `ε = 2^-256`,
one dispute a summary and at most `2^59` tests whose terms sum to under `2^-60` for each test, its bound beside
forgeries is at most `35 f + 1`. -/
def FoulMet (X : Firm p) : Prop := X.luck (bits 256) < 1 ∧ (∀ k msg, X.Audits (rule X k msg) 36 35) ∧ ∀ (Q L : ℕ) (x : ℝ), Q ≤ 2 ^ 64 → L ≤ 2 ^ 59 → x < bits 60 →
  p.f * (35 + (36 : ℕ) * X.luck (bits 256)) / (1 - X.luck (bits 256)) + L * x + (Q - L : ℕ) * levy (bits 256) (2 ^ 61 + 2 ^ 61) ((1 + 2) * 2 ^ 61) ≤ 35 * p.f + 1
set_option exponentiation.threshold 600 in
/-- The term for the cap is small at the cap of proofs/frazil-robust.md. -/
theorem levy_small {Q h' m : ℕ} (hQ : Q ≤ 2 ^ 64) (a : h' ≤ 2 ^ 100) (b : m ≤ 2 ^ 100) : Q * levy (bits 256) h' m ≤ bits 90 := by
  have c := bits_nat 256; have e := bits_nat 511; have f := bits_nat 90
  push_cast at c e f
  have q : (Q : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hQ
  have a : (h' : ℝ) ≤ 2 ^ 100 := by exact_mod_cast a
  have b : (m : ℝ) ≤ 2 ^ 100 := by exact_mod_cast b
  rw [levy, c, e, f]
  exact le_trans (by gcongr) (show (2 : ℝ) ^ 64 * ((2 ^ 100 + 2 ^ 100) * (1 / 2 ^ 256) + (2 ^ 100 + 1) ^ 2 * (1 / 2 ^ 511)) ≤ _ by norm_num)
theorem foulMet (h : Met p d X) (hf : p.f ≤ 8) : FoulMet X := ⟨(luck_part h hf).1, audits_met h, fun Q L _ hQ hL hx => by
  have a := levy_small (h' := 2 ^ 61 + 2 ^ 61) (m := (1 + 2) * 2 ^ 61) ((Nat.sub_le Q L).trans hQ) (by norm_num) (by norm_num)
  have b := bits_nat 90
  push_cast at b
  have c : bits 90 ≤ 0.1 := by rw [b]; norm_num
  refine (add_le_add (add_le_add (luck_part h hf).2 (times_cap hL hx)) (a.trans c)).trans (le_of_eq ?_)
  norm_num [add_assoc]⟩
theorem rows_few {x : ℕ × ℕ × ℕ × ℕ × ℕ} (hx : x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)]) (e : (p.N, p.f, p.T₁, p.T₂, X.digits) = x) : p.f ≤ 8 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> have := (Prod.mk.inj (Prod.mk.inj e).2).1 <;> omega
/-- **All premises of `SwornFoul` hold together** on the rows among 4 holders beside 1 and among 25 beside 8. -/
theorem foul_met : ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)],
    ∃ (p : Profile) (d : MoulinTables.Chains) (X : Firm p), (p.N, p.f, p.T₁, p.T₂, X.digits) = x ∧ Met p d X ∧ BlameMet X ∧ FoulMet X := fun x hx =>
  let ⟨p, d, X, e, h, b⟩ := blame_met.2 x hx
  ⟨p, d, X, e, h, b, foulMet h (rows_few hx e)⟩
/-- **The claim, read on such a row.** At a cap of at most `2^64` attempts and at most `2^25` steps, which give at most `36 n` attempts, at most `35 f + 1` attempts that are not clean are
given in the mean, beside the terms of EUF-CMA. -/
theorem foul_on_rows_of (claim : SwornFoul) (h : Met p d X) (hf : p.f ≤ 8) {Y : X.Ledger} {C C' : Finset p.Party} (fine : X.Fine C C' (bits 256)) (ok : Y.Ok C) (s : Sized Y)
    (signs : Ledger.Signs Y.Γ (bits 256)) (Z : Y.Cheats C) (hZ : EachSworn Z (2 ^ 20) (2 ^ 20) (2 ^ 20)) {Q : ℕ} (hQ : Q ≤ 2 ^ 64) (k : ℕ) (msg : Books p → Bytes) {n : ℕ}
    (hn : n ≤ 2 ^ 25) (H : Bytes → Out) (ν : Shares → PMF Pair) (key : Key) :
    let G (i : ℕ) := Ledger.tested C' Q key (Ledger.together Z Q (rule X k msg) n) (exceeds C C' key i (·.toNet)); let E := Y.oraclesBy C (fun z => pure (H z)) ν
    ∑ i ∈ range (36 * n), (Y.Γ.beside p.N False E).Pr (G i) ≤ ∑ i ∈ range (36 * n), ∑ j, (Y.Γ.scheme Ledger.Oracle.Val).euf E (Scheme.forger (G i) j) + (35 * p.f + 1) := by
  have calls := sworn_counts_in_numbers fine ok Z Q (rule X k msg) n (by rw [h.ok.holders.1]; omega) s.deep.le hn hZ
    fun B b a e => (rule_batches h.laid msg B b a e).1.le
  obtain ⟨l, au, num⟩ := foulMet h hf
  have a := (claim p X Y C C' Z Q (36 * n) _ _ 35 36 H ν key _ n _ _ _ fine ok signs calls l (by norm_num) (au k msg)).1
  have b := num Q (36 * n) _ hQ (by omega) (blame_numbers h hf s).1
  unfold blameTerms at b
  rw [show levy (bits 256) (2 ^ 61 + 2 ^ 61) ((Y.most + 2) * 2 ^ 61) = levy (bits 256) (2 ^ 61 + 2 ^ 61) ((1 + 2) * 2 ^ 61) by rw [s.most]] at a
  intro G E
  linarith

/-! ## With the run for `u` -/
variable {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {U : Sets p.Party p.f} {Γ : Scheme}
/-- Cheaters that name zero points, answer nothing and make no call. -/
def muteBoth (J : X.Joint) (C : Finset p.Party) : J.Cheats C := ⟨Unit, (), fun w _ => pure (match w with
  | .word (.name _) => ({}, 0) | .word (.cover _) => 0 | .word (.pool _) => 0 | .word (.hear ..) => () | .word (.settle ..) => none
  | .word (.round ..) => fun _ => none | .word (.notice ..) => () | .word (.account ..) => fun _ => none | .word (.pair ..) => ()
  | .fix => (({}, 0, 0), ⟨fun _ _ => 0, fun _ _ => 0, fun _ x _ => match x with | .inl _ => 0 | .inr _ => 0, 0⟩) | .offer _ => (⟨0, 0, 0⟩, []) | .say .. => fun _ => none | .commit .. => fun _ => none | .reveal .. => fun _ => none
  | .prove .. => fun _ => none | .answer .. => fun _ => none | .sign .. => fun _ => none | .point .. => fun _ => none, ())⟩
theorem muteBoth_calls (c c' c'' : ℕ) : EachBoth (muteBoth J C) c c' c'' := fun _ _ => ⟨trivial, trivial, trivial⟩
/-- **Caps with room meet `Room`,** for each rule. -/
theorem room_met (ok : J.Ok C) (room : Rowing.Roomy J) (next : Books p → Turn p) : J.Room C next := fun _ b _ _ j r e =>
  Rowing.roomyAdmitted p X J C b j r ok room (by
    have := congrArg List.length e
    rw [List.length_map, List.length_range] at this
    exact this.trans_le (rounds_le ok.course b).2)
theorem six_rounds (run : RunMet J.R) (b : Name) : Course.Sight.rounds J.R b ≤ 6 := by
  rw [Course.Sight.rounds, run.folds]; split_ifs <;> simp
theorem price_mono (Y : X.Course) (C : Finset p.Party) {h' m a b : ℕ} (least : 0 < Y.least) (ha : h' ≤ a) (hb : m ≤ b) : Y.price C h' m ≤ Y.price C a b := by
  have t : (Y.tallying C).commits.tries ⟨h', h', m, m, m⟩ ≤ (Y.tallying C).commits.tries ⟨a, a, b, b, b⟩ := by unfold Committing.tries; dsimp only; gcongr
  have u : (Y.tallying C).commits.all ⟨h', h', m, m, m⟩ ≤ (Y.tallying C).commits.all ⟨a, a, b, b, b⟩ := by unfold Committing.all; dsimp only; gcongr
  have top : (Y.tallying C).commits.bound ⟨a, a, b, b, b⟩ ≠ ⊤ := by
    have z (T : Type) [Fintype T] [Nonempty T] : (Fintype.card T : ENNReal) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    unfold Committing.bound
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.2 least.ne'),
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (z _)⟩, ENNReal.div_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) (z _)⟩
  have le : (Y.tallying C).commits.bound ⟨h', h', m, m, m⟩ ≤ (Y.tallying C).commits.bound ⟨a, a, b, b, b⟩ := by unfold Committing.bound; dsimp only; gcongr
  unfold Course.price
  gcongr
set_option exponentiation.threshold 600 in
theorem fooled_small (h : Met p d X) {l : ℕ} (s : JointFits J C U Γ l) : J.Y.fooled < bits 248 := by
  have c := bits_nat 248
  have k : J.Y.fooled = 15 / (residues X.R.K : ℝ) + 15 / (residues X.R.L : ℝ) + 15 / (residues X.F : ℝ) + 15 / (residues J.Y.Λ : ℝ) := by
    rw [Ledger.fooled, show (univ : Finset Ring) = {.key, .wide, .lane, .word} from rfl, sum_insert (by simp), sum_insert (by simp), sum_insert (by simp),
      sum_singleton, add_assoc, add_assoc]
  rw [k, Ledgers.residues_field, Ledgers.residues_field, Ledgers.residues_field, h.rings.fields.1, h.rings.fields.2, h.laid.field, s.large.1,
    show prime = 506115506930881 by norm_num, show Common.q = 8380417 from rfl]
  push_cast at c ⊢
  rw [c]; norm_num
set_option exponentiation.threshold 600 in
/-- **The bound in numbers.** At `2^61` calls and moves, with digests of 64 bytes, and where a signature fails with a chance of `2^-256`, the terms beside forgeries are under `2^-60`.
From `h' + 52 m = 2^127` on they are at least 1, since tags have 128 bits. -/
theorem passes_numbers (h : Met p d X) (hf : p.f ≤ 8) (s : JointFits J C U Γ 64) : J.toll C (bits 256) (bits 256) (2 ^ 61) (2 ^ 61) < bits 60 ∧
    ∀ h' m : ℕ, 2 ^ 127 ≤ h' + 52 * m → 1 ≤ J.toll C (bits 256) (bits 256) h' m := by
  have a := bits_nat 60; have b := bits_nat 256; have c := bits_nat 248; have e := bits_nat 123
  have f := fooled_small h s
  have f0 : 0 ≤ J.Y.fooled := sum_nonneg fun _ _ => by positivity
  push_cast at a b c e
  refine ⟨?_, fun h' m le => ?_⟩
  · have u := slip_eq h.laid.field (2 ^ 61 + 2 ^ 61) ((1 + 2) * 2 ^ 61)
    have r : J.R.price C (2 ^ 61 + 2 ^ 61) ((1 + 2) * 2 ^ 61) ≤ bits 123 :=
      (price_mono J.R C s.ok.least (by norm_num) (by norm_num)).trans (Run.price_le J.R C (by rw [h.ok.holders.1]; omega) s.run.least.1.ge s.run.digests.ge)
    have : (p.f : ℝ) ≤ 8 := by exact_mod_cast hf
    simp only [Joint.toll, s.most]
    rw [s.caps.2.2.1, s.digests.1, s.digests.2, s.run.least.1, s.run.digests, u, a, b]
    rw [c] at f
    rw [e] at r
    push_cast at r ⊢
    nlinarith
  · have le : (2 : ℝ) ^ 127 ≤ h' + 52 * m := by exact_mod_cast le
    have b0 : 0 ≤ bits 256 := by rw [b]; positivity
    have : 1 ≤ (((h' + m : ℕ) : ℝ) + 17 * ((1 + 2) * m : ℕ)) / 2 ^ 127 := (one_le_div (by positivity)).2 (by push_cast; linarith)
    have one : 1 ≤ X.slip (bits 256) (h' + m) ((1 + 2) * m) := by
      rw [slip_eq h.laid.field, add_assoc, add_assoc]
      exact this.trans (le_add_of_nonneg_right (by positivity))
    have r : 0 ≤ J.R.price C (h' + m) ((1 + 2) * m) := by unfold Course.price; positivity
    simp only [Joint.toll, s.most]
    exact one.trans (le_add_of_nonneg_left (by positivity))
theorem passes_counts (h : Met p d X) (hf : p.f ≤ 8) {l : ℕ} (s : JointFits J C U Γ l) (Z : J.Cheats C) (hZ : EachBoth Z (2 ^ 20) (2 ^ 20) (2 ^ 20)) (Q k : ℕ)
    (msg : Books p → Bytes) {n : ℕ} (hn : n ≤ 2 ^ 25) : (Joint.together Z Q (rule X k msg) n).Calls (2 ^ 61) (2 ^ 61) (2 ^ 61) :=
  both_counts_in_numbers s.fine s.ok s.roomy Z Q _ n (by rw [h.ok.holders.1]; omega) s.caps.2.2.1.le (six_rounds s.run) hn hZ
    fun B b a e => (rule_batches h.laid msg B b a e).1.le
variable (X) in
/-- For each scheme for claims and each set of at most `f` cheaters with at most `2^20` calls of each kind for each word, under the rule and for at most `2^25` steps, the premises of
`BothProgress` on settings, caps and counts hold, and the terms beside those on forgeries are under `2^-60` at `δ = 2^-256`. -/
def PassesMet : Prop := ∀ (Γ : Scheme) (C : Finset p.Party), #C ≤ p.f → ∃ (U : Sets p.Party p.f) (J : X.Joint),
  JointFits J C U Γ 64 ∧ (∀ next, J.Room C next) ∧ J.toll C (bits 256) (bits 256) (2 ^ 61) (2 ^ 61) < bits 60 ∧ EachBoth (muteBoth J C) 0 0 0 ∧
    ∀ (Z : J.Cheats C) (Q k : ℕ) (msg : Books p → Bytes) (n : ℕ), EachBoth Z (2 ^ 20) (2 ^ 20) (2 ^ 20) → n ≤ 2 ^ 25 →
      (Joint.together Z Q (rule X k msg) n).Calls (2 ^ 61) (2 ^ 61) (2 ^ 61)
/-- **All premises of `BothProgress` and `BothFoul` hold together** on the rows among 4 holders beside 1 and among 25 beside 8, also for a signer that may give up. -/
theorem passes_met : (∃ Γ : Scheme, Ledger.Signs Γ (bits 256) ∧ ¬ Ledger.Signs Γ 0) ∧ ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)],
    ∃ (p : Profile) (d : MoulinTables.Chains) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁),
      (p.N, p.f, p.T₁, p.T₂, X.digits) = x ∧ Met p d X ∧ PassesMet X ∧ FoulMet X := by
  refine ⟨blame_met.1, fun x hx => ?_⟩
  obtain ⟨p, d, X, i, k, e, h, all⟩ := joint_met x hx
  have hf := rows_few hx e
  refine ⟨p, d, X, i, k, e, h, fun Γ C hC => ?_, foulMet h hf⟩
  obtain ⟨U, J, s⟩ := all Γ 64 C hC
  exact ⟨U, J, s, room_met s.ok s.roomy, (passes_numbers h hf s).1, muteBoth_calls 0 0 0, fun Z Q k msg n hZ hn => passes_counts h hf s Z hZ Q k msg hn⟩
section Read
variable (h : Met p d X) (hf : p.f ≤ 8) (s : JointFits J C U Γ 64) (signs : Ledger.Signs J.Y.Γ (bits 256)) (Z : J.Cheats C) (hZ : EachBoth Z (2 ^ 20) (2 ^ 20) (2 ^ 20))
include h hf s signs hZ
/-- **The claim on progress, read on such a row.** The run fails, or a party passes on a false `e_u`, with a chance of at most `2^-60` beside one term of EUF-CMA for each holder. -/
theorem passes_on_rows_of (claim : BothProgress) (Q k : ℕ) (msg : Books p → Bytes) {n : ℕ} (hn : n ≤ 2 ^ 25) (H : Bytes → Out) (ν : Shares → PMF Pair) (key : Key) :
    let G := Joint.looked U Q key (Joint.together Z Q (rule X k msg) n) (Joint.fails C U.1 H key (rule X k msg)); let E := J.oracles C (fun z => pure (H z)) ν
    (J.Y.Γ.beside p.N False E).Pr G ≤ ∑ j, (J.Y.Γ.scheme Joint.Oracle.Val).euf E (Scheme.forger G j) + bits 60 := by
  have a := (claim p X J C U Z Q _ _ H ν key _ n _ _ _ s.fine s.ok (room_met s.ok s.roomy _) signs (passes_counts h hf s Z hZ Q k msg hn)).1
  have b := (passes_numbers h hf s).1
  intro G E
  linarith
/-- **The claim on attempts that are not clean, read on such a row,** at a cap of at most `2^64` attempts and at most `2^25` steps, which give at most `36 n` attempts. -/
theorem both_foul_on_rows_of (claim : BothFoul) {Q : ℕ} (hQ : Q ≤ 2 ^ 64) (k : ℕ) (msg : Books p → Bytes) {n : ℕ} (hn : n ≤ 2 ^ 25) (H : Bytes → Out) (ν : Shares → PMF Pair)
    (key : Key) : let G (i : ℕ) := Joint.looked U Q key (Joint.together Z Q (rule X k msg) n) (exceeds C U.1 key i (·.toNet)); let E := J.oracles C (fun z => pure (H z)) ν
    ∑ i ∈ range (36 * n), (J.Y.Γ.beside p.N False E).Pr (G i) ≤ ∑ i ∈ range (36 * n), ∑ j, (J.Y.Γ.scheme Joint.Oracle.Val).euf E (Scheme.forger (G i) j) + (35 * p.f + 1) := by
  obtain ⟨l, au, num⟩ := foulMet h hf
  have a := (claim p X J C U Z Q (36 * n) _ _ 35 36 H ν key _ n _ _ _ s.fine s.ok (room_met s.ok s.roomy _) signs (passes_counts h hf s Z hZ Q k msg hn) l (by norm_num) (au k msg)).1
  have b := num Q (36 * n) _ hQ (by omega) (passes_numbers h hf s).1
  rw [s.most] at a
  intro G E
  linarith
end Read

end RobustTables.Witness

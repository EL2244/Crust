import RobustTables.Witness.JoinedBlame.Counts
import RobustTables.Witness.JoinedBlame.Reader
import RobustTables.Witness.Joined.Allowed
import RobustTables.Witness.BothBlame

/-! # Blame with joined accounts: the premises hold together at five levels, and the bounds in numbers -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Rows
open MoulinCores (bits)
open Adaptive.Records (Scheme)
variable {p : Profile} {d : MoulinTables.Chains} {X : Firm p}
variable {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {U : Sets p.Party p.f} {Γ : Scheme} {θ : Name → List J.Bundle}

/-- Cheaters that name zero points, answer nothing and make no call. -/
def muteJoined (J : X.Knit) (C : Finset p.Party) : J.Cheats C := ⟨Unit, (), fun w _ => pure (match w with
  | .word (.name _) => ({}, 0) | .word (.cover _) => 0 | .word (.pool _) => 0 | .word (.hear ..) => () | .word (.settle ..) => none
  | .word (.round ..) => fun _ => none | .word (.notice ..) => () | .word (.account ..) => fun _ => none | .word (.pair ..) => ()
  | .fix => (({}, 0, 0), ⟨fun _ _ => 0, fun _ _ => 0, fun _ x _ => match x with | .inl _ => 0 | .inr _ => 0, 0⟩) | .offer _ => (⟨0, 0, 0⟩, []) | .say .. => fun _ => none | .commit .. => fun _ => none | .reveal .. => fun _ => none
  | .prove .. => fun _ => none | .answer .. => fun _ => none | .sign .. => fun _ => none | .point .. => fun _ => none, ())⟩
theorem muteJoined_calls (c c' c'' : ℕ) : EachJoined (muteJoined J C) c c' c'' := fun _ _ => ⟨trivial, trivial, trivial⟩
/-- **Caps of `2^16` rows, 9 inputs and 5 levels meet `Room`,** for each rule and each list of at most 9,216 bundles a batch. -/
theorem joined_room_met {l : ℕ} (s : KnitFits J θ C U Γ l) (next : Books p → Turn p) : J.Room C next := fun _ b _ _ j r e =>
  s.allowed b j r (by
    have := congrArg List.length e
    rw [List.length_map, List.length_range] at this
    exact this.trans_le (s.rounds b))
set_option exponentiation.threshold 600 in
theorem joined_fooled_small (h : Met p d X) {l : ℕ} (s : KnitFits J θ C U Γ l) : J.Y.fooled < bits 248 := by
  have c := bits_nat 248
  have k : J.Y.fooled = 15 / (residues X.R.K : ℝ) + 15 / (residues X.R.L : ℝ) + 15 / (residues X.F : ℝ) + 15 / (residues J.Y.Λ : ℝ) := by
    rw [Ledger.fooled, show (univ : Finset Ring) = {.key, .wide, .lane, .word} from rfl, sum_insert (by simp), sum_insert (by simp), sum_insert (by simp),
      sum_singleton, add_assoc, add_assoc]
  rw [k, Ledgers.residues_field, Ledgers.residues_field, Ledgers.residues_field, h.rings.fields.1, h.rings.fields.2, h.laid.field, s.large.1,
    show prime = 506115506930881 by norm_num, show Common.q = 8380417 from rfl]
  push_cast at c ⊢
  rw [c]; norm_num
set_option exponentiation.threshold 600 in
/-- **The bound in numbers, at five levels.** At `2^61` calls and moves, with digests of 64 bytes, and where a signature fails with a chance of `2^-256`, the terms beside forgeries are under `2^-60`.
From `h' + 52 m = 2^127` on they are at least 1, since tags have 128 bits. -/
theorem joined_passes_numbers (h : Met p d X) (hf : p.f ≤ 8) (s : KnitFits J θ C U Γ 64) : J.toll C (bits 256) (bits 256) (2 ^ 61) (2 ^ 61) < bits 60 ∧
    ∀ h' m : ℕ, 2 ^ 127 ≤ h' + 52 * m → 1 ≤ J.toll C (bits 256) (bits 256) h' m := by
  have a := bits_nat 60; have b := bits_nat 256; have c := bits_nat 248; have e := bits_nat 123
  have f := joined_fooled_small h s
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
theorem joined_passes_counts [J.Reader] (h : Met p d X) (hf : p.f ≤ 8) {l : ℕ} (s : KnitFits J θ C U Γ l) (Z : J.Cheats C) (hZ : EachJoined Z (2 ^ 20) (2 ^ 20) (2 ^ 20))
    (Q k : ℕ) (msg : Books p → Bytes) {n : ℕ} (hn : n ≤ 2 ^ 25) : (Knit.together Z Q (rule X k msg) n).Calls (2 ^ 61) (2 ^ 61) (2 ^ 61) :=
  joined_counts_in_numbers s.fine s.ok s.allowed Z Q _ n (by rw [h.ok.holders.1]; omega) s.caps.2.2.1.le s.rounds hn hZ
    fun B b a e => (rule_batches h.laid msg B b a e).1.le
variable (X) in
/-- For each scheme for claims and each set of at most `f` cheaters there are data with a reader whose batches have a bundle of `w` elements, at caps of five levels. For cheaters with at most
`2^20` calls of each kind for each word, under the rule and for at most `2^25` steps, the premises of `JoinedProgress` on settings, caps and counts hold, and the terms beside those on forgeries are
under `2^-60` at `δ = 2^-256`. -/
def JoinedMet (w : ℕ) : Prop := ∀ (Γ : Scheme) (C : Finset p.Party), #C ≤ p.f → ∃ (U : Sets p.Party p.f) (J : X.Knit) (r : J.Reader),
  KnitFits J r.bundles C U Γ 64 ∧ (∀ b, ∃ B ∈ r.bundles b, B.length = w) ∧ (∀ next, J.Room C next) ∧ J.toll C (bits 256) (bits 256) (2 ^ 61) (2 ^ 61) < bits 60 ∧
    EachJoined (muteJoined J C) 0 0 0 ∧ ∀ (Z : J.Cheats C) (Q k : ℕ) (msg : Books p → Bytes) (n : ℕ), EachJoined Z (2 ^ 20) (2 ^ 20) (2 ^ 20) → n ≤ 2 ^ 25 →
      (Knit.together Z Q (rule X k msg) n).Calls (2 ^ 61) (2 ^ 61) (2 ^ 61)
theorem joinedMet_of (h : Met p d X) (hf : p.f ≤ 8) {w : ℕ} (all : ∀ (Γ : Scheme) (C : Finset p.Party), #C ≤ p.f → ∃ (U : Sets p.Party p.f) (J : X.Knit) (r : J.Reader),
    KnitFits J r.bundles C U Γ 64 ∧ ∀ b, ∃ B ∈ r.bundles b, B.length = w) : JoinedMet X w := fun Γ C hC =>
  let ⟨U, J, r, s, e⟩ := all Γ C hC
  ⟨U, J, r, s, e, joined_room_met s, (joined_passes_numbers h hf s).1, muteJoined_calls 0 0 0, fun Z Q k msg _ hZ hn => joined_passes_counts h hf s Z hZ Q k msg hn⟩
/-- **All premises of `JoinedProgress` and `JoinedFoul` hold together at five levels,** on the rows among 4 holders beside 1 and among 25 beside 8, once where
each batch has a bundle of one element and once where it has a bundle
of eight, also for a signer that may give up. -/
theorem joined_passes_met : (∃ Γ : Scheme, Ledger.Signs Γ (bits 256) ∧ ¬ Ledger.Signs Γ 0) ∧ ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)], ∀ w ∈ [1, 8],
    ∃ (p : Profile) (d : MoulinTables.Chains) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁),
      (p.N, p.f, p.T₁, p.T₂, X.digits) = x ∧ Met p d X ∧ JoinedMet X w ∧ FoulMet X := by
  refine ⟨blame_met.1, fun x hx => ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  constructor
  · obtain ⟨p, d, X, i, k, e, h, all⟩ := knit_met x hx
    have hf := rows_few hx e
    refine ⟨p, d, X, i, k, e, h, joinedMet_of h hf fun Γ C hC => ?_, foulMet h hf⟩
    obtain ⟨U, J, fit⟩ := all Γ 64 C hC
    have len := (singles_cover (J := J) h.ok).2.2.2
    have s := fit.2 (fun _ => singles J) fun _ => by rw [len, fit.1]
    refine ⟨U, ⟨J, _⟩, singleReader h.ok fit.run.ok rfl, s, fun _ => ?_⟩
    obtain ⟨B, hB⟩ := List.exists_mem_of_length_pos (l := singles J) (by rw [len, fit.1]; norm_num)
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hB
    exact ⟨_, hB, rfl⟩
  · obtain ⟨p, d, X, i, k, z, e, h, -, all⟩ := bundles_met x hx
    have hf := rows_few hx e
    refine ⟨p, d, X, i, k, e, h, joinedMet_of h hf fun Γ C hC => ?_, foulMet h hf⟩
    obtain ⟨U, J, s, full, cover, met⟩ := all Γ 64 C hC
    exact ⟨U, ⟨J, _⟩, chosenReader (fun _ => along J z) rfl (fun _ => cover) met, s, fun _ => full⟩
section Read
variable [J.Reader] (h : Met p d X) (hf : p.f ≤ 8) (s : KnitFits J θ C U Γ 64) (signs : Ledger.Signs J.Y.Γ (bits 256)) (Z : J.Cheats C) (hZ : EachJoined Z (2 ^ 20) (2 ^ 20) (2 ^ 20))
include h hf s signs hZ
/-- **The claim on progress, read on such a row.** The run fails, or a party passes on a false `e_u`, with a chance of at most `2^-60` beside one term of EUF-CMA for each holder. -/
theorem joined_passes_on_rows_of (claim : JoinedProgress) (Q k : ℕ) (msg : Books p → Bytes) {n : ℕ} (hn : n ≤ 2 ^ 25) (H : Bytes → Out) (ν : Shares → PMF Pair) (key : Key) :
    let G := Knit.looked U Q key (Knit.together Z Q (rule X k msg) n) (Joint.fails C U.1 H key (rule X k msg)); let E := J.oracles C (fun z => pure (H z)) ν
    (J.Y.Γ.beside p.N False E).Pr G ≤ ∑ j, (J.Y.Γ.scheme Knit.Oracle.Val).euf E (Scheme.forger G j) + bits 60 := by
  have a := (claim p X J C U Z Q _ _ H ν key _ n _ _ _ s.fine s.ok (joined_room_met s _) signs (joined_passes_counts h hf s Z hZ Q k msg hn)).1
  have b := (joined_passes_numbers h hf s).1
  intro G E
  linarith
/-- **The claim on attempts that are not clean, read on such a row,** at a cap of at most `2^64` attempts and at most `2^25` steps, which give at most `36 n` attempts. -/
theorem joined_foul_on_rows_of (claim : JoinedFoul) {Q : ℕ} (hQ : Q ≤ 2 ^ 64) (k : ℕ) (msg : Books p → Bytes) {n : ℕ} (hn : n ≤ 2 ^ 25) (H : Bytes → Out) (ν : Shares → PMF Pair)
    (key : Key) : let G (i : ℕ) := Knit.looked U Q key (Knit.together Z Q (rule X k msg) n) (exceeds C U.1 key i (·.toNet)); let E := J.oracles C (fun z => pure (H z)) ν
    ∑ i ∈ range (36 * n), (J.Y.Γ.beside p.N False E).Pr (G i) ≤ ∑ i ∈ range (36 * n), ∑ j, (J.Y.Γ.scheme Knit.Oracle.Val).euf E (Scheme.forger (G i) j) + (35 * p.f + 1) := by
  obtain ⟨l, au, num⟩ := foulMet h hf
  have a := (claim p X J C U Z Q (36 * n) _ _ 35 36 H ν key _ n _ _ _ s.fine s.ok (joined_room_met s _) signs (joined_passes_counts h hf s Z hZ Q k msg hn) l (by norm_num) (au k msg)).1
  have b := num Q (36 * n) _ hQ (by omega) (joined_passes_numbers h hf s).1
  rw [s.most] at a
  intro G E
  linarith
end Read

end RobustTables.Witness.Knitted

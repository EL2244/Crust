import ExactSeeds.Joined.Witness.PartSigns
import ExactSeeds.Joined.Witness.PartOneRun
import ExactSeeds.Joined.Witness.KeyIssues
/-! # A key is made among nine holders, and a signature comes out under it at the cap 16 -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common Suite
open Completes (GatedRate gated)
open Further (Regular)
open Keygen (make fails)
open Prep.Design (program)
set_option maxRecDepth 4000

namespace Signing
section Any
variable {Γ : Profile} {G : Shares.Engine Γ} {J : Setup Γ G} (C : Finset G.H) (U : SeedEngine.Sets G.H Γ.f) (x : J.Session)
open Proof.Deploy Moving in
theorem moved_turns {k m g t} (f : x.Turns k m g t) (read : ∀ r e, J.X.read (program x.y) r (x.write r e) = some e) :
    Setup.Session.Turns (J := J.under C U) (moved C U x) k m g t := by
  refine ⟨⟨fun ν => ?_, fun r e _ _ _ => ?_, f.unpacked, disjoint_empty_right _, f.sets, f.attempts⟩, f.sizes⟩
  · obtain ⟨z, e, salts, get, onl⟩ := f.parse ν
    exact ⟨⟨Move.program (E := J.E) _ z.prog, z.salt, z.source⟩, congrArg (Option.map _) e, salts,
      (get_move _ _ J.π z.prog).trans (congrArg (Option.map _) get), onl⟩
  · rw [moved_program]
    have back := program_back (E := J.E) (C := C.map J.holder.toEmbedding) (program x.y)
    refine Eq.trans (congrArg (fun P => (J.X.read P r _).map (Move.msg (E := J.E) (C.map J.holder.toEmbedding))) back) ?_
    exact (congrArg (Option.map _) (read r _)).trans (congrArg some (msg_forth (E := J.E) _ e))
theorem moved_turnsLoss (n m t k') : (Moving.moved C U x).turnsLoss n m t k' = x.turnsLoss n m t k' := by
  have e := Moving.moved_loss C U x n 0 k'
  simp only [Setup.Session.loss, Nat.cast_zero, zero_mul, add_zero] at e
  unfold Setup.Session.turnsLoss
  rw [e]
  rfl
end Any
/-- The runs in turn under another pair of sets lie near the loops, on all known streams and points. -/
theorem near_of (h : SignsInTurn) {Γ : Profile} (P : Deployment Γ) (ok : P.Ok (q ^ 11)) {A : Mat}
    {C : Finset P.G.H} {U : SeedEngine.Sets P.G.H Γ.f} (within : C ⊆ U.1) {L : ℕ}
    (last : ∀ y z, (P.J A).X.parse y = some z → z.prog.last ≤ L) (x : (P.J A).Session) {k m g n l : ℕ} (X : x.Turns k m g n)
    (read : ∀ r e, (P.J A).X.read (program x.y) r (x.write r e) = some e) (lv : ∀ one, P.G.levels one ≤ l) {ε : ℝ}
    (loss : x.turnsLoss (flat ((L + 6) * ((Γ.N + 1) * stepCalls (P.J A)) + n * ((10 + m * (l + 7)) * (Γ.N + 1)))) m n (q ^ 11) ≤ ε)
    (H : Bytes → Out) (rho : Rho) {s : Pair} (t u y) (h₁ : size s.1 ≤ 4) (h₂ : size s.2 ≤ 4) (lead salt) :
    statDist (Setup.outcome (J := P.under C U A) H C (rho, A) s (signWith C ((rho, A), image A s)
      { Moving.moved C U x with table := t, streams := u, key := y } lead salt (turnsRun H _ m g n)))
      (Completes.expected H (rho, A) s x.msg fun mu => firstSome (gated (LowerBounds.Exact.fixedHash H) Γ.σ A s mu m g) n) ≤ ε := by
  obtain ⟨e, f, -⟩ := (Proof.deploys _ _ _ ok).1 C U within
  have Y := moved_turns C U x X read
  have keeps := keeps_flat (signInTurn_calls (J := P.under C U A) H C ((rho, A), image A s)
    { Moving.moved C U x with table := t, streams := u, key := y } m g lead salt lv (L := L) n fun ν z h => shapes_of P ok within last _ z h)
  exact (h H _ _ (P.under C U A) C (rho, A) s { Moving.moved C U x with table := t, streams := u, key := y } lead salt k m g n _ _ (f A).1 e
    ⟨⟨Y.parse, Y.read, Y.unpacked, Y.honest, Y.sets, Y.attempts⟩, Y.sizes⟩ h₁ h₂ keeps).trans
    ((moved_turnsLoss C U x _ _ _ _).trans_le loss)

/-! ## The instance -/

variable (e : Rho → Mat)
/-- The suite and the deployment at the cap 16, written for no corrupt holder. -/
abbrev lowSuite := Cap.suite 16 (calm e)
abbrev lowered : Deployment (nine true) := ⟨_, fun A => Cap.setup 16 (setup true ∅ four (empty_subset _) A)⟩
theorem lowered_ok : lowered.Ok (q ^ 11) := ⟨Cap.engine_fits 16 (runs_fits ..), fun _ => Cap.setup_fits 16 (setup_fits ..)⟩
theorem low_full : (lowSuite e).Full e := Cap.suite_full 16 (calm_full e) (by norm_num)
theorem low_cap : (lowSuite e).AtCap := fun A => ⟨setup_atCap ∅ four (empty_subset _) A, fun x y h => by
  obtain ⟨b, e⟩ := order_eq ∅ four (empty_subset _) A h
  rw [show y.r = Prep.Witness.Full.request b from e]
  cases b <;> decide⟩
variable (H : Bytes → Out) (msg : Bytes) (C : Finset (Fin 9)) (U : SeedEngine.Sets (Fin 9) 4) (lead : Fin 9) (m g n : ℕ)
/-- The session under the sets `C` and `U`, the coordinator of key generation, and both in turn. -/
def lowSessions (A : Mat) : (((lowSuite e).under C U).J A).Session :=
  Moving.moved (J := lowered.J A) C U (atCap ∅ four (empty_subset _) A msg)
abbrev lowMaker := make (S := (lowSuite e).under C U) (movedPlan e C U lead)
def lowLeads (κ : (kid : ((lowSuite e).under C U).Kid) → kid.J.E.Table × (toward lowered.G U).Streams)
    (k : ((lowSuite e).under C U).Kid × (Fin 9 → (toward lowered.G U).Wires) → Fin 9 → (toward lowered.G U).Wires) :
    ((lowSuite e).under C U).Forger :=
  lowMaker e C U lead >>= second (S := (lowSuite e).under C U) C (lowSessions e msg C U) lead (turnsRun H _ m g n) κ k
variable {C U m g n}
theorem low_fits (within : C ⊆ U.1) : ((lowSuite e).under C U).Fits e C (q ^ 11) := Proof.Moved.fits_move (low_full e).2.1 within
theorem low_fails (within : C ⊆ U.1) : fails (S := (lowSuite e).under C U) H C (lowMaker e C U lead) ≤ 1 / 2 ^ 68 :=
  (Keygen.fails_make (S := (lowSuite e).under C U) (fun _ _ => rfl) (moved_target e C U lead) (low_fits e within) (movedPlan_fits e C U lead)
    ⟨rfl, rfl⟩).trans (moved_small e C U lead)
theorem low_any (κ₀) : fails (S := (lowSuite e).under ∅ U) H ∅
    (call (R := ((lowSuite e).under ∅ U).Answers) (.inr (.fix fun _ => κ₀)) >>= fun _ => lowMaker e ∅ U lead) ≤ 1 / 2 ^ 68 :=
  (Keygen.fails_any (S := (lowSuite e).under ∅ U) (fun _ _ => rfl) (moved_target e ∅ U lead) (movedPlan_fits e ∅ U lead) ⟨rfl, rfl⟩
    (low_fits e (empty_subset _)) κ₀).trans (moved_small e ∅ U lead)
theorem low_apart : (lowMaker e C U lead).Calls (onKeys fun _ => true) 0 := Keygen.make_under Keygen.on_keys
theorem low_moved (within : C ⊆ U.1) : (lowSuite e).Moved e C U :=
  let ⟨a, b, _⟩ := (Proof.deploys _ _ _ lowered_ok).1 C U within
  ⟨low_fits e within, fun A => (b A).1, a⟩
theorem low_keeps (within : C ⊆ U.1) (one : 1 ≤ m) (all : n * m ≤ 32) (κ k) :
    Suite.Keeps (lowLeads e H msg C U lead m g n κ k) fewKeys fewUnder := by
  have made : Suite.Keeps (lowMaker e C U lead) ⟨2 ^ 21, 2 ^ 21, 2 ^ 21, 2 ^ 21, 1⟩ ⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0⟩ := by
    refine Keygen.make_keeps ((low_fits e within).programs (fun _ => 0) _ rfl).2.2.1 ?_
    have a : Fintype.card ((s : ((lowSuite e).under C U).E.S) × ((lowSuite e).under C U).E.Las s) = 0 :=
      Fintype.card_eq_zero_iff.2 ⟨fun l => l.2.elim⟩
    have l : (movedPlan e C U lead).prog.last ≤ 78 := Keygen.last_le (key ∅ four (empty_subset _) 0) e
    rw [a, show Fintype.card ((lowSuite e).under C U).E.H = 9 from Fintype.card_fin 9, show ((lowSuite e).under C U).E.deep = 19 from rfl, one_mul]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ l)) _).trans (by decide)
  refine keeps_mono (both_keep (n := 2 ^ 23) made (low_apart e lead) (fun _ _ => rfl) fun a => ?_) (by norm_num) (by norm_num)
  have calls := signInTurn_calls (G := toward lowered.G U) H C a.1.pk { lowSessions e msg C U (e a.1.2.1) with key := a.2 } m g lead
    (fun _ => Classical.arbitrary _) (l := 4) (fun one => levels_le true ∅ four (empty_subset _) one) (L := 151) n
    fun ν z h => shapes_of lowered lowered_ok within (batch_rounds true ∅ four (empty_subset _) _) _ z h
  rw [← signWith_turns, sign_eq] at calls
  exact (calls.2 .done).mono ((Nat.sub_le ..).trans (turns_count ∅ four (empty_subset _) (e a.1.2.1) one all))
variable {H msg lead} (h : SignsInTurn) (gr : GatedRate) (one : 1 ≤ g) (le : g ≤ m) (hm : m ≤ 16) (pos : 1 ≤ n) (all : n * m ≤ 32)
include h one le hm pos all
theorem low_near (within : C ⊆ U.1) (rho) (s : Pair) (t u y) (h₁ : size s.1 ≤ 4) (h₂ : size s.2 ≤ 4) :
    statDist (Setup.outcome H C (rho, e rho) s (signWith C ((rho, e rho), image (e rho) s)
      { lowSessions e msg C U (e rho) with table := t, streams := u, key := y } lead (fun _ => Classical.arbitrary _) (turnsRun H _ m g n)))
      (Completes.expected H (rho, e rho) s msg fun mu => firstSome (gated (LowerBounds.Exact.fixedHash H) design (e rho) s mu m g) n) ≤
      1 / 2 ^ 63 :=
  near_of h lowered lowered_ok within (batch_rounds true ∅ four (empty_subset _) _) (atCap ∅ four (empty_subset _) (e rho) msg)
    (atCap_turns ∅ four _ (e rho) msg one le hm pos all) (fun r z => read_write (key ∅ four (empty_subset _) (e rho)) _ r z)
    (levels_le true ∅ four (empty_subset _)) (turns_loss ∅ four _ (e rho) msg
      (capped_flat ((turns_count ∅ four _ (e rho) (one.trans le) all).trans (by norm_num))) (one.trans le) all).le H rho t u y h₁ h₂ lead _
include gr
/-- **A short key that is not odd signs often,** on all known streams and points. -/
theorem low_rated (within : C ⊆ U.1) (rid rho) (s : Pair) (t u y) (h₁ : size s.1 ≤ 4) (h₂ : size s.2 ≤ 4)
    (even : ¬ Odd (S := (lowSuite e).under C U) H (rid, rho, image (e rho) s) msg) :
    1 - Completes.fails 0.132 0.196 m g ^ n - 1 / 2 ^ 63 ≤ rated H C { lowSessions e msg C U (e rho) with table := t, streams := u, key := y }
      lead (fun _ => Classical.arbitrary _) (turnsRun H _ m g n) (rho, e rho) s :=
  have r : Regular ((4 + 1) * 1023) (e rho) := not_not.1 (not_or.1 even).1
  turns_rate (a := (rho, e rho)) gr _ h₁ h₂ (by norm_num) (pass_calm r H _ h₁ h₂ (not_lt.1 fun l => (not_or.1 even).2 ⟨_, rfl, l⟩))
    (gate_le r) (by norm_num) (low_near e h one le hm pos all within rho s t u y h₁ h₂)
/-- After a first phase that seldom fails, the parties run, and a signature comes out or the key is odd. -/
theorem low_after (within : C ⊆ U.1) (out : lead ∉ C) {B κ k} (first : fails (S := (lowSuite e).under C U) H C B ≤ 1 / 2 ^ 68)
    (same : ∀ j ∈ C, ∀ kid : ((lowSuite e).under C U).Kid, κ kid = ((lowSessions e msg C U (e kid.2.1)).table,
      (lowSessions e msg C U (e kid.2.1)).streams)) :
    let P := B >>= second (S := (lowSuite e).under C U) C (lowSessions e msg C U) lead (turnsRun H _ m g n) κ k
    1 - 1 / 2 ^ 60 ≤ keysChance H C P (Begun (S := (lowSuite e).under C U) C msg) ∧
      Completes.rate 0.132 m g n ≤ keysChance H C P (Answered (S := (lowSuite e).under C U) H C msg) := by
  have f : 0 ≤ Completes.fails 0.132 0.196 m g ^ n := pow_nonneg (fails_nonneg (by norm_num) m g) n
  have small : (1 : ℝ) / 2 ^ 68 + 1 / 2 ^ 63 ≤ 1 / 2 ^ 60 := by norm_num
  refine ⟨le_trans (by linarith) (chance_ge H C B _ _ (by positivity) (δ := 1 - (1 - 1 / 2 ^ 63)) (by norm_num) (first_le first)
    fun a _ _ w g => begun_often g ⟨lead, out⟩ (fun _ => rfl) same (fun rho s t u y h₁ h₂ =>
      turns_signed (low_near e h one le hm pos all within rho s t u y h₁ h₂)) w), le_trans (by rw [Completes.rate]; linarith)
    (chance_ge H C B _ _ (by positivity) (δ := 1 - (1 - Completes.fails 0.132 0.196 m g ^ n - 1 / 2 ^ 63))
      (by linarith [show (0 : ℝ) ≤ 1 / 2 ^ 63 by positivity]) (first_le first) fun a _ _ w g =>
      issued_often g ⟨lead, out⟩ (fun _ => rfl) same (low_rated e h gr one le hm pos all within) w)⟩
omit h gr in
theorem low_turns : InTurn (lowLeads e H msg C U lead m g n
    (fun kid => ((lowSessions e msg C U (e kid.2.1)).table, (lowSessions e msg C U (e kid.2.1)).streams)) fun a => a.2) H C msg 32 m g n :=
  in_turn (S := (lowSuite e).under C U) (x := lowSessions e msg C U) (low_apart e lead) (fun _ => rfl) fun A =>
    moved_turns (J := lowered.J A) C U _ (atCap_turns ∅ four _ A msg one le hm pos all)
    fun r z => read_write (key ∅ four (empty_subset _) A) _ r z
/-- Among honest holders the chances hold on all known streams. -/
theorem low_leads (none : C = ∅) {κ' k} (κ₀ κ) :
    1 - 1 / 2 ^ 60 ≤ keysChance H ∅ (onKnown κ₀ κ (lowLeads e H msg C U 0 m g n κ' k))
      (Begun (S := (lowSuite e).under C U) ∅ msg) ∧
    Completes.rate 0.132 m g n ≤ keysChance H ∅ (onKnown κ₀ κ (lowLeads e H msg C U 0 m g n κ' k))
      (Answered (S := (lowSuite e).under C U) H ∅ msg) := by
  subst none
  rw [lowLeads, onKnown_eq (low_apart e 0) fun _ _ => rfl]
  exact low_after e h gr one le hm pos all (empty_subset _) (notMem_empty _) (low_any e H 0 κ₀) fun _ c => (notMem_empty _ c).elim
end Signing
open Signing

theorem keySignsPart_of (h : SignsInTurn) (gr : GatedRate) : KeySignsPart := by
  refine ⟨nine true, ⟨rfl, rfl, rfl, rfl⟩, fun e => ⟨_, lowSuite e, low_full e, low_cap e,
    fun H msg C U m g n within one le hm pos all => ⟨low_moved e within, ?_⟩⟩⟩
  have few : #C < #(univ : Finset (Fin 9)) := ((card_le_card within).trans_eq U.2).trans_lt (by decide : 4 < #(univ : Finset (Fin 9)))
  obtain ⟨lead, -, out⟩ := exists_mem_notMem_of_card_lt_card few
  have both := low_after e (msg := msg) (k := fun a => a.2) h gr one le hm pos all within out (low_fails e H lead within) fun _ _ _ => rfl
  refine ⟨lowLeads e H msg C U lead m g n _ fun a => a.2, low_keeps e H msg lead within (one.trans le) all _ _,
    low_turns e one le hm pos all, both.1, both.2, ?_⟩
  have f : 0 ≤ Completes.fails 0.132 0.196 m g ^ n := pow_nonneg (fails_nonneg (by norm_num) m g) n
  have small : (1 : ℝ) / 2 ^ 63 ≤ 1 / 2 ^ 60 := by norm_num
  by_cases c : 0 ≤ Completes.rate 0.132 m g n
  · exact issues_after (S := (lowSuite e).under C U) (x := lowSessions e msg C U) out (low_fails e H lead within)
      ⟨c, by rw [Completes.rate]; linarith [show (0 : ℝ) ≤ 1 / 2 ^ 60 by positivity]⟩ (fun _ => rfl) (fun _ _ _ => rfl)
      fun rid rho s t u y h₁ h₂ even => le_trans (sub_le_sub_left small _) (low_rated e h gr one le hm pos all within rid rho s t u y h₁ h₂ even)
  · exact le_trans (sub_nonpos.2 ((mul_nonpos_of_nonpos_of_nonneg (not_le.1 c).le ENNReal.toReal_nonneg).trans (by positivity)))
      ENNReal.toReal_nonneg
end ExactSeeds.Joined.Witness

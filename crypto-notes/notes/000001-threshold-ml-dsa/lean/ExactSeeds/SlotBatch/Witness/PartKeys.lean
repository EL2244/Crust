import ExactSeeds.SlotBatch.Witness.PartSigns
import ExactSeeds.SlotBatch.Witness.PartOneRun
import ExactSeeds.SlotBatch.Witness.PlayedKeySigns
/-! # A key is made among 25 holders, and runs within the cap of 16 sign under it -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness.Part
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open Completes (onePass rate)
open Setup (Session)
open Keygen (make fails)
open SlotBatch.Witness SlotBatch.Witness.Join Signing
set_option maxRecDepth 4000

section Any
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {A : Mat} {k' : ℕ} (f₀ : J.Fits A ∅ k') {C : Finset G.H}
  {U : SeedEngine.Sets G.H Γ.f} (within : C ⊆ U.1) {L : ℕ} (last : ∀ y z, J.X.parse y = some z → z.prog.last ≤ L)
theorem moved_turns (x : J.Session) {k m g t : ℕ} {p : ℕ → G.Plan} (X : x.Fits ∅ k) (held : ∀ i < t, Lowered.Held x (x.turn m g i) (p i))
    (hm : t * m ≤ k ∧ m ≤ 16) (hg : 0 < g ∧ g ≤ m) (ht : 0 < t) (read : ∀ r e, J.X.read (Prep.Design.program x.y) r (x.write r e) = some e) :
    Session.Turns (J := (J.lowered 16).under C U) (Lowered.moved 16 C U x) k m g t fun i => ⟨(p i).attempts, (p i).gates⟩ :=
  Lowered.turns 16 (Moving.moved_fits C U x X read) (fun i hi => (held i hi).moved C U) hm hg ht
include f₀ within last
theorem low_shapes (y z) (h : ((J.lowered 16).under C U).X.parse y = some z) :
    z.prog.Shape ((J.lowered 16).under C U).X ∧ z.prog.last ≤ L := by
  refine ⟨((Proof.Deploy.fits_move (Lowered.setup_fits 16 f₀) within).programs _ z h).2.2.1, ?_⟩
  obtain ⟨z', e', rfl⟩ := Option.map_eq_some_iff.1 h
  exact last _ z' e'
/-- Runs in turn under another pair of sets, on all known streams and points: the message is signed, and a key with calm challenges signs. -/
theorem low_near (h : SignsInTurn) (g₀ : G.Fits ∅ k') (slots : Γ.σ = design) (x : J.Session) {k l m g t : ℕ} {p : ℕ → G.Plan}
    (X : x.Fits ∅ k) (held : ∀ i < t, Lowered.Held x (x.turn m g i) (p i)) (hm : t * m ≤ k ∧ m ≤ 16) (hg : 0 < g ∧ g ≤ m) (ht : 0 < t)
    (read : ∀ r e, J.X.read (Prep.Design.program x.y) r (x.write r e) = some e) (deep : 1 ≤ G.deep) (lv : ∀ one, G.levels one ≤ l)
    (loss : x.loss (flat ((L + 6) * ((Γ.N + 1) * stepCalls J) + t * ((10 + m * (l + 7)) * (Γ.N + 1)))) k k' + Setup.short x.y k +
      (t * (7 + m * (l + 7)) : ℕ) * G.nodeChance < 1 / 2 ^ 63)
    (H : Bytes → Out) (rho : Rho) {s : Pair} (table u y) (h₁ : size s.1 ≤ 4) (h₂ : size s.2 ≤ 4) (lead salt) :
    let z : ((J.lowered 16).under C U).Session := { Lowered.moved 16 C U x with table := table, streams := u, key := y }
    let P := Setup.outcome (J := (J.lowered 16).under C U) H C (rho, A) s (Session.signInTurn (J := (J.lowered 16).under C U) H C
      ((rho, A), image A s) z m g (fun i => ⟨(p i).attempts, (p i).gates⟩) t lead salt)
    1 - 1 / 2 ^ 63 ≤ (P.toOuterMeasure {o | x.msg ∈ o.2.2}).toReal ∧ (Further.Regular ((8 + 1) * 1023) A →
      (∀ mu, digest (LowerBounds.Exact.fixedHash H) (.of (rho, A) (image A s)) x.msg = pure mu → 3 / 4 ≤ Further.calm H (image A s) mu) →
      1 - Completes.fails 0.132 0.196 m g ^ t - 1 / 2 ^ 63 ≤ (P.toOuterMeasure {o | Delivered H (rho, A) s x.msg o}).toReal) := by
  intro z P
  have Y := moved_turns (C := C) (U := U) x X held hm hg ht read
  have keeps := keeps_flat (inTurn_calls (J := (J.lowered 16).under C U) H C ((rho, A), image A s) z m g lv
    (fun i => ⟨(p i).attempts, (p i).gates⟩) t lead salt (L := L) fun ν w e => low_shapes f₀ within last _ w e)
  have near := (h H _ _ ((J.lowered 16).under C U) C (rho, A) s z lead salt k m g t k' _ _
    (Proof.Deploy.fits_move (Lowered.setup_fits 16 f₀) within) (Proof.Deploy.runs_move (Lowered.engine_fits 16 g₀) within)
    ⟨⟨Y.parse, Y.read, Y.back, Y.honest, Y.sets, Y.attempts⟩, Y.held, Y.sizes⟩ h₁ h₂ keeps).trans
    ((Lowered.turnsLoss_le 16 (x := Moving.moved C U x) hm.1 deep lv _ _).trans
      (le_of_eq_of_le (congrArg (· + _ + _) (Moving.moved_loss C U x _ _ _)) loss.le))
  rw [slots] at near
  have both := Proof.rate_turns (p := 0.132) (b := 0.196) ((8 + 1) * 1023) h₁ h₂ near
  refine ⟨both.2, fun r c => both.1 (by norm_num) ?_ (gate_le r).1 (gate_le r).2⟩
  have q := onePass_ge (H := H) (mu := ExactSeeds.Proof.muOf H (.of (rho, A) (image A s)) x.msg) r h₁ h₂
  have calm := c _ rfl
  have : (0.132 : ℝ) ≤ 0.177 * (3 / 4) - 1 / 2 ^ 30 := by norm_num
  exact this.trans (le_trans (by gcongr; exact calm) q)
end Any

variable (z : Choice) (e : Rho → Mat) (H : Bytes → Out) (msg : Bytes) (C : Finset (Fin 25)) (U : SeedEngine.Sets (Fin 25) 8) (lead : Fin 25)
  (m g t : ℕ)
/-- The suite at the cap 16, the coordinator of key generation and the session under the sets `C` and `U`. -/
abbrev lowSuite := (calm z e).lowered 16
abbrev lowMaker := make (S := (lowSuite z e).under C U) (movedPlan z e C U lead)
def lowSessions (A : Mat) : (((lowSuite z e).under C U).J A).Session :=
  Lowered.moved (J := setup nobody z.lever z.brief A) 16 C U (session nobody z.lever z.brief A msg)
/-- The runs in turn, in the slots of the instance. -/
abbrev lowRuns (A : Mat) : Follow (((lowSuite z e).under C U).J A) C := .turns H _ m g
  (fun i => ⟨(plans nobody z.lever z.brief A msg m g i).attempts, (plans nobody z.lever z.brief A msg m g i).gates⟩) t
/-- The coordinator: key generation, and the session on the known streams `κ`. -/
def lowLeads (κ : (kid : ((lowSuite z e).under C U).Kid) → kid.J.E.Table × (toward (lowered (engine nobody z.lever z.brief) 16) U).Streams)
    (k : ((lowSuite z e).under C U).Kid × (Fin 25 → (toward (lowered (engine nobody z.lever z.brief) 16) U).Wires) → Fin 25 →
      (toward (lowered (engine nobody z.lever z.brief) 16) U).Wires) : ((lowSuite z e).under C U).Forger :=
  lowMaker z e C U lead >>= second (S := (lowSuite z e).under C U) C (lowSessions z e msg C U) lead (lowRuns z e H msg C U m g t) κ k
variable {C U m g t}
theorem low_suite : (calm z e).AtCap e z.lever z.brief z.again :=
  ⟨calm_full z e, low_atCap nobody z.lever z.brief, Lowered.sized 16 (calm_full z e).2.2.2⟩
theorem low_moved (within : C ⊆ U.1) : (lowSuite z e).Moved e C U (Engine.least z.brief) :=
  ⟨Proof.Moved.fits_move (Lowered.suite_fits 16 (suite_fits nobody ..)) within,
    fun A => Proof.Deploy.fits_move (Lowered.setup_fits 16 (setup_fits nobody _ _ A)) within,
    Proof.Deploy.runs_move (Lowered.engine_fits 16 (engine_fits nobody ..)) within⟩
theorem lowMaker_fails (within : C ⊆ U.1) : fails (S := (lowSuite z e).under C U) H C (lowMaker z e C U lead) ≤ 1 / 2 ^ 68 :=
  (Keygen.fails_make (S := (lowSuite z e).under C U) (p := movedPlan z e C U lead) (fun _ _ => rfl) (moved_target z e C U lead)
    (low_moved z e within).1 (movedPlan_fits z e C U lead)
    (moved_out z e C U lead) ⟨rfl, rfl⟩).trans (moved_small z e C U lead)
theorem lowMaker_any (κ₀) : fails (S := (lowSuite z e).under ∅ U) H ∅
    (call (R := ((lowSuite z e).under ∅ U).Answers) (.inr (.fix fun _ => κ₀)) >>= fun _ => lowMaker z e ∅ U lead) ≤ 1 / 2 ^ 68 :=
  (Keygen.fails_any (S := (lowSuite z e).under ∅ U) (p := movedPlan z e ∅ U lead) (fun _ _ => rfl) (moved_target z e ∅ U lead)
    (movedPlan_fits z e ∅ U lead) (moved_out z e ∅ U lead) ⟨rfl, rfl⟩
    (low_moved z e (empty_subset _)).1 κ₀).trans (moved_small z e ∅ U lead)
theorem lowMaker_apart : (lowMaker z e C U lead).Calls (onKeys fun _ => true) 0 := Keygen.make_under Keygen.on_keys
theorem lowMaker_keeps (within : C ⊆ U.1) :
    Suite.Keeps (lowMaker z e C U lead) ⟨2 ^ 26, 2 ^ 26, 2 ^ 26, 2 ^ 26, 1⟩ ⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0⟩ := by
  refine Keygen.make_keeps ((low_moved z e within).1.programs (fun _ => 0) _ rfl).2.2.1 ?_
  have a : Fintype.card ((s : ((lowSuite z e).under C U).E.S) × ((lowSuite z e).under C U).E.Las s) = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun l => l.2.elim⟩
  have l : (movedPlan z e C U lead).prog.last ≤ 70 := Prep.Key.Wide.last_le nobody e z.again (given z.lever)
  rw [a, show Fintype.card ((lowSuite z e).under C U).E.H = 25 from Fintype.card_fin 25,
    show ((lowSuite z e).under C U).E.deep = 19 from rfl, one_mul]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ l)) _).trans (by decide)
theorem lowLeads_keeps (within : C ⊆ U.1) (ht : t * m ≤ 36) (one : 1 ≤ m) (κ k) :
    Suite.Keeps (lowLeads z e H msg C U lead m g t κ k) fewKeys fewUnder := by
  refine keeps_mono (both_keep (n := 2 ^ 26) (lowMaker_keeps z e lead within) (lowMaker_apart z e lead) (fun _ _ => rfl) fun a => ?_)
    (by norm_num) (by norm_num)
  have all := inTurn_calls (J := ((lowSuite z e).under C U).J (e a.1.2.1)) H C a.1.pk
    { lowSessions z e msg C U (e a.1.2.1) with key := a.2 } m g (levels_le nobody z.lever z.brief)
    (fun i => ⟨(plans nobody z.lever z.brief (e a.1.2.1) msg m g i).attempts, (plans nobody z.lever z.brief (e a.1.2.1) msg m g i).gates⟩) t
    lead (fun _ => Classical.arbitrary _) (L := 142) fun ν y h =>
      low_shapes (setup_fits nobody z.lever z.brief _) within (batch_rounds nobody z.lever z.brief _) _ y h
  rw [turns_whole, sign_eq] at all
  exact (all.2 .done).mono ((Nat.sub_le ..).trans (turns_count nobody z.lever z.brief (e a.1.2.1) ht one))
variable (h : SignsInTurn) (hg : 1 ≤ g) (gm : g ≤ m) (hm : m ≤ 16) (one : 1 ≤ t) (ht : t * m ≤ 36)
include h hg gm hm one ht
omit h in
theorem low_turns (A : Mat) : Session.Turns (J := ((setup nobody z.lever z.brief A).lowered 16).under C U) (lowSessions z e msg C U A) 36 m g t
    fun i => ⟨(plans nobody z.lever z.brief A msg m g i).attempts, (plans nobody z.lever z.brief A msg m g i).gates⟩ :=
  moved_turns (session nobody z.lever z.brief A msg) (session_fits ..) (plans_held nobody z.lever z.brief A msg gm ht) ⟨ht, hm⟩ ⟨hg, gm⟩ one
    fun r m => read_write nobody z.lever A _ r m
omit h in
theorem lowLeads_turns : InTurn (S := (lowSuite z e).under C U) (lowLeads z e H msg C U lead m g t
    (fun kid => ((lowSessions z e msg C U (e kid.2.1)).table, (lowSessions z e msg C U (e kid.2.1)).streams)) fun a => a.2) H C msg 36 m g t :=
  in_turn (S := (lowSuite z e).under C U) (x := lowSessions z e msg C U) (l := fun A i =>
    ⟨(plans nobody z.lever z.brief A msg m g i).attempts, (plans nobody z.lever z.brief A msg m g i).gates⟩) (lowMaker_apart z e lead)
    (fun _ => rfl) (low_turns z e msg hg gm hm one ht)
/-- On all known streams and points the message is signed under each short key, and a key that is not odd signs at the rate. -/
theorem low_meets (within : C ⊆ U.1) (rho) (s : Pair) (table u y) (h₁ : size s.1 ≤ 4) (h₂ : size s.2 ≤ 4) :
    1 - 1 / 2 ^ 63 ≤ meets (S := (lowSuite z e).under C U) H C (lowSessions z e msg C U) lead (lowRuns z e H msg C U m g t)
      (msg ∈ ·.2.2) rho s table u y ∧ ∀ rid, ¬ Odd (S := (lowSuite z e).under C U) H (rid, rho, image (e rho) s) msg →
    1 - Completes.fails 0.132 0.196 m g ^ t - 1 / 2 ^ 63 ≤
      gets (S := (lowSuite z e).under C U) H C (lowSessions z e msg C U) lead (lowRuns z e H msg C U m g t) rho s table u y :=
  (low_near (setup_fits nobody z.lever z.brief _) within (batch_rounds nobody z.lever z.brief _) h (engine_fits nobody ..) rfl
    (session nobody z.lever z.brief (e rho) msg) (session_fits ..) (plans_held nobody z.lever z.brief (e rho) msg gm ht) ⟨ht, hm⟩ ⟨hg, gm⟩ one
    (fun r m => read_write nobody z.lever (e rho) _ r m) (by decide : 1 ≤ 4) (levels_le nobody z.lever z.brief)
    (turns_small nobody z.lever z.brief (e rho) msg ht (hg.trans gm)
      ((turns_count nobody z.lever z.brief (e rho) ht (hg.trans gm)).trans (by norm_num))) H rho table u y h₁ h₂ lead _).imp_right
    fun k _ even => k (not_not.1 (not_or.1 even).1) fun mu d => not_lt.1 fun l => (not_or.1 even).2 ⟨mu, d, l⟩
/-- The two chances, after any first phase that seldom fails. -/
theorem low_after (within : C ⊆ U.1) (out : lead ∉ C) {B κ k} (first : fails (S := (lowSuite z e).under C U) H C B ≤ 1 / 2 ^ 68)
    (same : ∀ j ∈ C, ∀ kid : ((lowSuite z e).under C U).Kid,
      κ kid = ((lowSessions z e msg C U (e kid.2.1)).table, (lowSessions z e msg C U (e kid.2.1)).streams)) :
    let P := B >>= second (S := (lowSuite z e).under C U) C (lowSessions z e msg C U) lead (lowRuns z e H msg C U m g t) κ k
    1 - 1 / 2 ^ 60 ≤ keysChance H C P (Begun (S := (lowSuite z e).under C U) C msg) ∧
      rate 0.132 m g t ≤ keysChance H C P (Answered (S := (lowSuite z e).under C U) H C msg) := by
  have range := (rate_range hg gm one).2
  have small : (1 : ℝ) / 2 ^ 63 + 1 / 2 ^ 68 ≤ 1 / 2 ^ 60 := by norm_num
  have pos : (0 : ℝ) ≤ 1 / 2 ^ 63 := by positivity
  rw [Completes.rate] at range
  refine ⟨le_trans (by linarith) (begun_after out first (c := 1 - 1 / 2 ^ 63) (by linarith) (fun _ => rfl) same
    fun rho s table u y h₁ h₂ => (low_meets z e H msg lead h hg gm hm one ht within rho s table u y h₁ h₂).1),
    le_trans (by rw [Completes.rate]; linarith) (after_first out first (c := 1 - Completes.fails 0.132 0.196 m g ^ t - 1 / 2 ^ 63) (by linarith)
      (fun _ => rfl) same fun rid rho s table u y h₁ h₂ =>
        (low_meets z e H msg lead h hg gm hm one ht within rho s table u y h₁ h₂).2 rid).2⟩
/-- Among honest holders the chances hold on all known streams. -/
theorem lowLeads_any (none : C = ∅) {κ' k} (κ₀ κ) :
    1 - 1 / 2 ^ 60 ≤ keysChance H ∅ (onKnown κ₀ κ (lowLeads z e H msg C U 0 m g t κ' k))
      (Begun (S := (lowSuite z e).under C U) ∅ msg) ∧
    rate 0.132 m g t ≤ keysChance H ∅ (onKnown κ₀ κ (lowLeads z e H msg C U 0 m g t κ' k))
      (Answered (S := (lowSuite z e).under C U) H ∅ msg) := by
  subst none
  rw [lowLeads, onKnown_eq (lowMaker_apart z e 0) fun _ _ => rfl]
  exact low_after z e H msg 0 h hg gm hm one ht (empty_subset _) (notMem_empty _) (lowMaker_any z e H 0 κ₀)
    fun _ c => (notMem_empty _ c).elim
omit hg gm hm one ht
theorem keySignsPart_of : KeySignsPart := fun lever brief again => by
  let z : Choice := ⟨lever, brief, again⟩
  refine ⟨profile lever, Join.wide lever, fun e => ⟨_, calm z e, low_suite z e, fun H msg C U m g t within hg gm hm one ht => ?_⟩⟩
  obtain ⟨lead, out⟩ := exists_lead within
  have made := lowMaker_fails (C := C) (U := U) z e H lead within
  have both := low_after z e H msg lead h hg gm hm one ht within out (k := fun a => a.2) made fun _ _ _ => rfl
  have range := rate_range hg gm one
  exact ⟨low_moved z e within, lowLeads z e H msg C U lead m g t _ fun a => a.2, lowLeads_keeps z e H msg lead within ht (hg.trans gm) _ _,
    lowLeads_turns z e H msg lead hg gm hm one ht, both.1, both.2, issues_after (S := (lowSuite z e).under C U) (x := lowSessions z e msg C U) out made
      ⟨range.1, (le_add_of_nonneg_right (by positivity)).trans range.2⟩ (fun _ => rfl) (fun _ _ _ => rfl)
      fun rid rho s table u y h₁ h₂ even => le_trans (sub_le_sub_left (by norm_num) _)
        ((low_meets z e H msg lead h hg gm hm one ht within rho s table u y h₁ h₂).2 rid even)⟩
end ExactSeeds.SlotBatch.Joined.Witness.Part

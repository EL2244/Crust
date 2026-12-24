import Refine.Yedoma.Proof.Code.Reach
import Refine.Yedoma.Proof.Code.Calls
import Refine.SeedEngine.Proof.Run.Tells
import Refine.SeedEngine.Proof.Plan.Getters
/-! # What a caller reads of a party's run -/
noncomputable section
namespace Refine.Yedoma.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Classical Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open _root_.seed_engine (run.Run)
open _root_.seed_engine.program (Plan Wire Public)
variable [seed_engine.Ext] {aes : Cipher} {r : run.Run} {x : Seen}

/-! ## The two machines -/
theorem runs_cases (h : (sight aes).Runs r x) : (x.net.run = false ∧ ∃ y, Reached aes y ∧ Batch.Runs r y ∧ At y x) ∨
    x.net.run = true ∧ ∃ y, Online.Reached aes y ∧ Drives r y ∧ At y.toParty x := by
  dsimp only [sight] at h
  split at h
  exacts [.inr ⟨‹_›, h⟩, .inl ⟨Bool.eq_false_iff.2 ‹_›, h⟩]
theorem in_batch (e : x.net.run = false) {y} (h : Reached aes y) (R : Batch.Runs r y) (a : At y x) : (sight aes).Runs r x :=
  (if_neg (by simp [e])).mpr ⟨y, h, R, a⟩
theorem in_run (e : x.net.run = true) {y} (h : Online.Reached aes y) (R : Drives r y) (a : At y.toParty x) : (sight aes).Runs r x :=
  (if_pos e).mpr ⟨y, h, R, a⟩
omit [seed_engine.Ext] in
theorem stage_inj {a b : Stage} : stage a = stage b ↔ a = b := by cases a <;> cases b <;> simp [stage]
omit [seed_engine.Ext] in
theorem At.is {y : Party} (a : At y x) (s : Stage) : y.stage = stage s ↔ x.stage = s := a.2.2.2.1 ▸ stage_inj
omit [seed_engine.Ext] in
theorem At.live {y : Party} (a : At y x) : y.stage ≠ .Stopped ∧ y.stage ≠ .Prepared := by
  rw [a.2.2.2.1]; cases x.stage <;> simp [stage]

/-- What both machines tell of a state of the code. -/
structure View (r : run.Run) (y : Party) (x : Seen) : Prop where
  seen : At y x
  fixed : r.plan = y.plan ∧ r.stage = y.stage ∧ r.done.val = y.done ∧ y.done ≤ rounds y.plan
  store : Stands y.plan r.store y.mem
  ended : x.stage = .passed → y.done = rounds y.plan
  replies : x.stage ≠ .joined → ∀ s ∈ y.plan.steps.val, s.round.val ≤ y.done → s.mask = none → ∀ u ∈ s.public, (y.mem.publics u.val).There
  points : ∀ w, ∀ z ∈ x.net.node w, x.Stands z → z.ring ≠ .Bit ∨ z.output → (y.mem.points w.val).There
  values : ∀ w, ∀ z ∈ x.net.node w, z.made = .drawn → x.stage ≠ .joined → ((y.mem.values w.val).There ↔ x.Knows z)

theorem view (W : Words64) (D : Dense) (h : (sight aes).Runs r x) : ∃ y, View r y x := by
  rcases runs_cases h with ⟨b, y, h, R, a⟩ | ⟨b, y, h, R, a⟩
  · have whole (e : x.stage = .passed) := (Dry.reached_wet W D h).2 (.inr ((a.is .passed).2 e))
    have joined (s : x.stage ≠ .joined) : y.stage ≠ .Joined := mt (a.is .joined).1 s
    refine ⟨y, a, ⟨R.fixed.1, R.view.2.1, R.view.2.2.1, R.bounds.2.1⟩, R.store, fun e => (whole e).1, fun s t ht le ma u hu => ?_,
      fun w z hz st out => ?_, fun w z hz dr s => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := Safe.exists_step ht
      exact Safe.reached_public W h (joined s) a.live.1 hp le (.inl ma) hu
    · obtain ⟨own, sb, src⟩ := (a.1.batch b).2.2.2 w z hz
      obtain ⟨wire, -, -, ready, output, comes⟩ := a.1.plan.1.nodes w z hz
      have out : (node y.plan w.val).ring ≠ .Bit ∨ (node y.plan w.val).output = true := out.imp (wire.2.1 ▸ ·) output
      have stands (le : z.ready ≤ x.done) : StandsBy y.plan w.val y.done := ⟨sb.1, by rw [ready, a.2.2.2.2]; exact le, sb.2.2⟩
      rcases st.2 with dr | ⟨le, kept | passed⟩
      · simp only [Comes, dr] at comes
        obtain ⟨⟨G, i, op⟩, -⟩ := comes
        have N := (a.1.plain.nodes _ wire.1).2.2.2.2
        rw [op] at N
        exact Safe.reached_points W h (joined st.1) a.live.1 a.2.1 own (stands (by rw [← ready, N.2.2.1]; omega)) (.inl ⟨G, i, .inl op⟩) out
      · simp only [Comes, kept] at comes
        exact Safe.reached_points W h (joined st.1) a.live.1 a.2.1 own (stands le) (.inr comes) out
      · exact (whole passed).2 a.2.1 _ own (stands le) out
    · obtain ⟨own, sb, src⟩ := (a.1.batch b).2.2.2 w z hz
      have comes := (a.1.plan.1.nodes w z hz).2.2.2.2.2
      simp only [Comes, dr] at comes
      have e : x.Knows z ↔ Knows y.plan w.val y.me := by rw [Seen.Knows, Knows, comes.2, a.2.2.1]
      exact Iff.trans ⟨Safe.reached_knows W h (joined s) a.live.1 sb.1, Safe.reached_values W h (joined s) a.live.1 own sb.1 (src dr)⟩ e.symm
  · obtain ⟨C, G⟩ := SafeRun.reached_good h
    have M : x.stage ≠ .passed ∧ ∃ c s, SafeRun.Mems y.plan y.mem y.done c s := by
      have e : y.stage = stage x.stage := a.2.2.2.1
      rw [e] at G
      revert G
      cases x.stage <;> intro G
      exacts [G.elim, ⟨nofun, _, _, G.mems⟩, ⟨nofun, _, _, G.2.mems⟩, G.elim, G.elim]
    obtain ⟨ne, c, s, M⟩ := M
    refine ⟨y.toParty, a, ⟨R.fixed.1, R.view.2.1, R.view.2.2.1, R.bounds.2⟩, R.store, fun e => absurd e ne, fun _ t ht le ma u hu => ?_,
      fun w z hz st _ => ?_, fun w z hz dr => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := Safe.exists_step ht
      exact M.publics p hp le (fun c => by simp [ma] at c) u hu
    · obtain ⟨stays, made⟩ := (a.1.run b).2.2.2.2 w z hz
      obtain ⟨-, -, -, ready, -, comes⟩ := a.1.plan.1.nodes w z hz
      rcases st.2 with dr | ⟨le, kept | passed⟩
      · simp [dr] at made
      · simp only [Comes, kept] at comes
        exact M.wires _ stays (.inr ⟨comes, by rw [ready, a.2.2.2.2]; exact le⟩)
      · exact absurd passed ne
    · simpa [dr] using ((a.1.run b).2.2.2.2 w z hz).2

/-! ## The laws that read -/
open Play
variable {y : Party} (V : View r y x)
include V
theorem View.state : x.done ≤ x.rounds ∧ x.net.last ≤ x.rounds ∧ x.rounds < 2 ^ 40 ∧ (x.net.run → x.rounds < 256) ∧
    (x.stage = .passed → x.done = x.rounds) ∧ Valid x.net.terms ∧ x.me < x.net.terms.n.val ∧ x.net.parties.preparers.val.testBit x.me ∧
    Reads done r (· = x.done) ∧ Reads rid r (fun _ => True) ∧ Reads waits r (· = decide (x.stage = .verdict)) ∧
    Reads terms r (· = x.net.terms) ∧ Reads Play.preparers r (· = x.net.parties.preparers) ∧
    (x.stage ≠ .joined → (Yedoma.replies r).Stand x.net x.done) := by
  obtain ⟨P, prep, me, -, dn⟩ := id V.seen
  obtain ⟨plan, st, done, le⟩ := V.fixed
  obtain ⟨⟨⟨terms, parties, -⟩, -⟩, ro, last⟩ := id P.plan
  have small := P.small
  rw [Party.Prepares, me] at prep
  refine ⟨by omega, last, small, fun b => (P.run b).2.2.1, fun e => by have := V.ended e; omega, terms ▸ P.plain.terms, ?_, parties ▸ prep,
    reads_of (p := (· = r.done)) ((spec_ok _).2 rfl) fun b e => ⟨b.val, if_pos (by rw [e]; omega), by rw [e]; omega⟩,
    reads_of (p := fun _ => True) ((spec_ok _).2 trivial) fun b _ => ⟨b, rfl, trivial⟩,
    reads_of (waits_spec r) fun b e => ⟨b, rfl, e.trans (decide_eq_decide.2 (st ▸ V.seen.is .verdict))⟩,
    reads_of (p := (· = r.plan.terms)) (spec_bind ((spec_ok _).2 rfl) fun _ e => e ▸ (spec_ok _).2 rfl) fun b e => ⟨b, rfl, by rw [e, plan, terms]⟩,
    reads_of (p := (· = r.plan.parties)) (spec_bind ((spec_ok _).2 rfl) fun _ e => e ▸ (spec_ok _).2 rfl) fun b e =>
      ⟨_, rfl, by rw [e, plan, parties]⟩,
    fun s => stand P.plan.1 V.store.publics (fun u hu => ?_) (dn ▸ V.replies s)⟩
  · exact terms ▸ (Nat.pow_lt_pow_iff_right (by decide)).1 ((Nat.ge_two_pow_of_testBit prep).trans_lt P.plain.preparers_lt)
  · have p := public_any V.store u hu
    exact ⟨spec_bind p fun _ => Tells.shownBits, spec_bind p fun _ => Tells.shownResidues⟩
variable {w : Wire} {z : Node} (hz : x.net.node w = some z) (hc : z.count < lanes)
include hz hc
theorem View.point : Reads (count w) r (· = z.count) ∧ (x.Stands z →
    (z.ring = .Residue ∨ z.ring = .Short → Reads (residues (modulus z.ring) w) r (·.length = z.count)) ∧
    (z.ring = .Bit → z.output → degreeOf x.net.terms * ((z.count + 63) / 64) < lanes →
      Reads (bits w) r (·.length = degreeOf x.net.terms * ((z.count + 63) / 64)))) := by
  obtain ⟨⟨lt, ring, count⟩, -⟩ := V.seen.1.plan.1.nodes w z hz
  have p := point_is V.store w lt
  have is := V.store.point lt
  rw [ring, count] at p is
  refine ⟨reads_of (p := (·.val = z.count)) (spec_bind (Pₘ := (· = y.plan)) ((spec_ok _).2 V.fixed.1) fun _ e =>
    e ▸ spec_mono (count_spec _ w lt) fun _ e => e ▸ count)
    fun b e => ⟨_, if_pos (e ▸ hc), e⟩, fun st => ⟨fun e => ?_, fun e out small => ?_⟩⟩
  · exact reads_of (spec_bind p fun _ => Tells.asResidues) fun _ =>
      residues_there is (V.points w z hz st (.inl (by rcases e with e | e <;> simp [e]))) e hc
  · refine reads_of (spec_bind p fun _ => Tells.asBits) fun l a => ?_
    rw [AsBits, if_pos ⟨e, V.points w z hz st (.inr out)⟩] at a
    have len := a.1
    rw [deg, V.seen.1.plan.1.fixed.1] at len
    exact some_words (len ▸ small) len
theorem View.value (dr : z.made = .drawn) (s : x.stage ≠ .joined) :
    (z.ring = .Residue ∨ z.ring = .Short → Reads (knownResidues (modulus z.ring) w) r (·.length = if x.Knows z then z.count else 0)) ∧
    (z.ring = .Bit → Reads (knownBits w) r fun l => if x.Knows z then Filled z.count l else l = []) := by
  obtain ⟨⟨lt, ring, count⟩, -⟩ := V.seen.1.plan.1.nodes w z hz
  have p := value_is V.store w lt
  have is := V.store.value lt
  have there := V.values w z hz dr s
  rw [ring, count] at p is
  refine ⟨fun e => reads_of (spec_bind p fun _ => Tells.asResidues) fun l a => ?_,
    fun e => reads_of (spec_bind p fun _ => Tells.asBits) fun l a => ?_⟩ <;> split <;> rename_i k
  · exact residues_there is (there.2 k) e hc a
  · exact residues_none (not_not.1 (mt there.1 k) ▸ a)
  · exact bits_there (e ▸ a) (there.2 k) hc
  · rw [AsBits, if_neg fun c => k (there.1 c.2)] at a
    exact some_words (by simp [a, lanes]) a

end Refine.Yedoma.Joined

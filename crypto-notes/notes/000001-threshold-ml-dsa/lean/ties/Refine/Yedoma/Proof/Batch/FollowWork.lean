import Refine.Yedoma.Proof.Batch.FollowStart
import Refine.Yedoma.Proof.Batch.FollowGates
import Refine.Yedoma.Proof.Batch.FollowDigits
import Refine.Yedoma.Proof.Batch.FollowNonces
import Refine.Yedoma.Proof.Batch.FollowRound
import Refine.Yedoma.Proof.Batch.FollowMade
/-! # The code follows the work of each round -/
namespace Refine.Yedoma.Proof.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points Refine.Yedoma.Play
open Common (q)
variable [X : Engine]

open Classical
/-- The fixed lists go out from the last one on. -/
theorem first_loop_spec (c : batch.Batch) {r} (e : (c.layout.lists.val.map fun y => (y.1, nats y.2.val)).reverse.forM
      (fun x => givePicks x.1 x.2) c.run = some ((), r)) :
    batch.Batch.first_loop c ⦃ x => ∃ v : alloc.vec.Vec _, v.val = [] ∧ x = (r, c.layout.profile, c.layout.order, c.layout.dealing, c.layout.slots,
      c.layout.powers, c.layout.gates, v, c.layout.rounds, c.me, c.held, c.named, c.gates) ⦄ := by
  refine loop.spec_decr_nat (fun x => x.layout.lists.val.length) (fun x => (∃ s v, x = { c with run := s, layout.lists := v }) ∧
    (x.layout.lists.val.map fun y => (y.1, nats y.2.val)).reverse.forM (fun x => givePicks x.1 x.2) x.run = some ((), r)) _ _ _ ?_
    ⟨⟨_, _, rfl⟩, e⟩
  rintro _ ⟨⟨s, v, rfl⟩, e⟩
  unfold batch.Batch.first_loop.body
  step as ⟨o, w, ho, hw⟩
  rcases v.val.eq_nil_or_concat with h | ⟨l, ⟨p, lanes⟩, h⟩
  · simp only [h, List.getLast?_nil] at ho e hw
    cases e
    simp [ho, hw]
  · simp only [List.concat_eq_append] at h
    simp only [h, List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat] at ho hw
    simp only [h, List.map_append, List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.forM_cons] at e
    obtain ⟨_, t, e1, e⟩ := run_bind.1 e
    obtain ⟨-, e1⟩ := run_changes.1 e1
    simp only [words_of_nats, vec_of_val] at e1
    simp only [ho, yedoma.seed_engine.run.Run.give_picks, e1, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨⟨_, _, rfl⟩, by rw [hw]; exact e, by simp [hw, h]⟩

theorem only_follows {α γ : Type} {p p' : Prop} [Decidable p'] {a a' : α} {x : Plays α} {r r'} {call : Result γ} {c : γ}
    {P : γ → X.Run → α → Prop} (e : Mind.onlyIf p a x r = some (a', r')) (same : p' ↔ p) (yes : x r = some (a', r') → call ⦃ y => P y r' a' ⦄)
    (no : P c r a) : (if p' then call else ok c) ⦃ y => P y r' a' ⦄ := by
  unfold Mind.onlyIf at e
  by_cases h : p
  · rw [if_pos h] at e; rw [if_pos (same.2 h)]; exact yes e
  · rw [if_neg h] at e; rw [if_neg (h ∘ same.1)]; cases e; simpa using no

variable (B : Below)
include B
theorem first_follows {c b b' r} (h : Is c b) (hg : b.layout.gates.length ≤ 32) (e : b.first c.run = some (b', r)) :
    batch.Batch.first c ⦃ c' => c'.run = r ∧ Is c' b' ∧ b'.layout.gates = b.layout.gates ⦄ := by
  simp only [Mind.first, run_bind, run_pure, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨_, r1, e1, _, r2, e2, _, _, e3, rfl, rfl⟩ := e
  obtain ⟨-, ⟨hd, hL⟩, hme, rest⟩ := h.is
  unfold batch.Batch.first
  apply spec_bind (first_loop_spec c (by rw [hL] at e1; exact e1)); rintro _ ⟨v, hv, rfl⟩
  simp only [uncurry_apply_pair]
  step as ⟨s, hs⟩
  apply spec_bind ((B.plays B.words _ _ hd r1 ⟨true, 0#usize, 0#usize, .new _, .new _⟩ c.me s).2.2.1 false r2 (by simpa [hs, hme, Deal.secrets, Std.Array.empty] using e2))
  rintro s2 rfl
  have h' : Is { c with run := s2, layout.lists := v } { b with layout.lists := [] } :=
    ⟨⟨rfl, no_lists h.is.2.1 v hv, hme, rest⟩, h.formed, h.small⟩
  refine spec_mono (gate_terms_follows B h' hg e3) ?_
  rintro _ rfl
  exact ⟨rfl, h'.run _⟩

theorem work_follows {g G c b b' r} (hg : IsGroup g G) (h : IsBatch c ⟨c.run, b⟩) (e : b.work G.A c.run = some (b', r)) :
    batch.Batch.work c g ⦃ c' => IsBatch c' ⟨r, b'⟩ ⦄ := by
  have ha : Mldsa.IsMatrix g.a G.A := hg.2 ▸ hg.1.matrix.1
  have hL := h.2.1.2
  have hr : b.layout.rounds = nats c.layout.rounds.val := by rw [hL]
  have hp : b.p = .of c.layout.profile := by rw [Mind.p, hL]
  have len : c.layout.rounds.val.length = 4 := c.layout.rounds.property
  simp only [Mind.work, run_bind, run_need, run_pure, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨_, _, ⟨⟨hf, hme, hgates, hslots, hlate⟩, -, rfl⟩, d, _, ed, b1, r1, e1, b2, r2, e2, b3, r3, e3, _, r4, e4, _, r5, e5,
    _, r6, e6, _, r7, e7, rfl, rfl⟩ := e
  obtain ⟨d', ed', hd, rfl⟩ := run_reads.1 ed
  obtain rfl : d'.val = d := by unfold under at hd; split at hd <;> cases hd; rfl
  clear hL
  have valid : (Profile.of c.layout.profile).Valid := hp ▸ hf.1
  have H : Is c b := ⟨h, hf, hme, hslots⟩
  have : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, B.words]
  unfold batch.Batch.work
  simp only [yedoma.seed_engine.run.Run.impl.done, ed', bind_tc_ok]
  apply spec_bind (((B.profiles B.words).2.2 c.layout.profile).2.2.2 valid).1; intro code ⟨hc, known⟩
  apply spec_bind (B.codes.2.2 code _ hc known).2.2.1; intro n hn
  have hn' : n.val = b.p.leaders := by rw [hp]; exact hn
  step as ⟨opens, ho⟩
  have ho' : opens.val = if b.p.leaders = 0 then 1 else 0 := by rw [ho, ← hn']; split <;> simp_all <;> scalar_tac
  rw [← ho'] at e4 e5
  apply spec_bind (only_follows (P := fun c1 r1 b1 => c1.run = r1 ∧ Is c1 b1 ∧ b1.layout.gates = b.layout.gates) e1 (by constructor <;> intro <;> scalar_tac)
    (first_follows B H hgates) ⟨rfl, H, rfl⟩)
  rintro c1 ⟨rfl, H1, g1⟩
  apply spec_bind (only_follows (P := fun c r b => c.run = r ∧ Is c b) e2 (by constructor <;> intro <;> scalar_tac) ?_ ⟨rfl, H1⟩)
  swap
  · intro e
    obtain ⟨_, _, x, ⟨⟩⟩ := run_map.1 e
    refine spec_mono (gate_sides_follows B H1 (g1 ▸ hgates) x) ?_
    rintro _ ⟨z, rfl, hz⟩
    obtain ⟨-, a1, a2, a3, a4, -⟩ := H1.is
    exact ⟨rfl, ⟨rfl, a1, a2, a3, a4, hz⟩, H1.formed, H1.small⟩
  rintro c2 ⟨rfl, H2⟩
  step as ⟨k0, hk0⟩
  have v0 : k0.val = b.layout.rounds[0]! := by simp [hr, hk0, nats, len]
  rw [← ite_and]
  apply spec_bind (only_follows (P := fun c r b => c.run = r ∧ Is c b) e3 (by constructor <;> intro <;> scalar_tac) ?_ ⟨rfl, H2⟩)
  swap
  · intro e
    obtain ⟨_, _, x, ⟨⟩⟩ := run_map.1 e
    refine spec_mono (nonces_follows B H2 x) ?_
    rintro _ ⟨z, rfl, hz⟩
    obtain ⟨-, a1, a2, -, a4, a5⟩ := H2.is
    exact ⟨rfl, ⟨rfl, a1, a2, hz, a4, a5⟩, H2.formed, H2.small⟩
  rintro c3 ⟨rfl, H3⟩
  step as ⟨k1, hk1⟩
  have v1 : k1.val = b.layout.rounds[1]! := by simp [hr, hk1, nats, len]
  have keep {c r} (H : Is c b3) {x : Result batch.Batch} (hx : x ⦃ c' => c' = { c with run := r } ⦄) : x ⦃ c' => c'.run = r ∧ Is c' b3 ⦄ :=
    spec_mono hx fun _ e => e ▸ ⟨rfl, H.run r⟩
  rw [← ite_and]
  apply spec_bind (only_follows (P := fun (x : batch.Batch × key.Group) r _ => (x.1.run = r ∧ Is x.1 b3) ∧ x.2 = g) e4
    (by constructor <;> intro <;> scalar_tac) (fun e => spec_bind (keep H3 (differences_follows B H3 ha e)) fun _ h => by simpa using h)
    ⟨⟨rfl, H3⟩, rfl⟩)
  rintro ⟨c4, _⟩ ⟨⟨rfl, H4⟩, rfl⟩
  step as ⟨k1', hk1'⟩
  have v1' : k1'.val = b.layout.rounds[1]! := by simp [hr, hk1', nats, len]
  have : opens.val ≤ 1 := by rw [ho']; split <;> simp
  step as ⟨k4, hk4⟩
  apply spec_bind (only_follows (P := fun c r _ => c.run = r ∧ Is c b3) e5 (by constructor <;> intro <;> scalar_tac)
    (fun e => keep H4 (late_follows B H4 ha e)) ⟨rfl, H4⟩)
  rintro c5 ⟨rfl, H5⟩
  step as ⟨k2, hk2⟩
  have v2 : k2.val = b.layout.rounds[2]! := by simp [hr, hk2, nats, len]
  apply spec_bind (only_follows (P := fun c r _ => c.run = r ∧ Is c b3) e6 (by constructor <;> intro <;> scalar_tac)
    (fun e => keep H5 (picks_follows B H5 e)) ⟨rfl, H5⟩)
  rintro c6 ⟨rfl, H6⟩
  step as ⟨k3, hk3⟩
  have v3 : k3.val = b.layout.rounds[3]! := by simp [hr, hk3, nats, len]
  refine spec_mono (only_follows (P := fun c r _ => c.run = r ∧ Is c b3) e7 (by constructor <;> intro <;> scalar_tac)
    (fun e => keep H6 (digits_follows B H6 e)) ⟨rfl, H6⟩) ?_
  rintro c7 ⟨rfl, H7⟩
  exact H7.is

theorem batchFollows : BatchFollows := by
  intro W X g G hg k
  refine ⟨fun salt r o parts places l ho hp e => start_follows B hg k salt r o parts places l ho hp e,
    fun c ⟨run, b⟩ h => ?_⟩
  obtain rfl : c.run = run := h.1
  refine ⟨fun w e => ?_, fun reply => ⟨fun res b' e => ?_, fun res e => ?_⟩⟩
  · obtain ⟨x, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨y, e2, hy, -⟩ := run_reads.1 e1
    simp [batch.Batch.waits_for_verdict, yedoma.seed_engine.run.Run.waits_for_verdict, show X.run_waits_for_verdict c.run = _ from e2,
      ← Option.some.inj hy]
  · obtain ⟨⟨o, r⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨x, y, e1, ⟨⟩⟩ := run_map.1 e1
    unfold batch.Batch.step
    simp only [yedoma.seed_engine.run.Run.take, (run_answers.1 e1).2, bind_tc_ok, uncurry_apply_pair]
    cases x with
    | Err _ => cases e2; simp [SeedEngine.Matches]; exact ⟨rfl, h.2⟩
    | Ok _ =>
      simp only [outcome, id, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e2
      obtain ⟨⟨m, r1⟩, ew, ⟨out, r2⟩, es, rfl, rfl⟩ := e2
      obtain ⟨x, y, es, ⟨⟩⟩ := run_map.1 es
      simp only [branch_ok, bind_tc_ok]
      apply spec_bind (work_follows B (c := { c with run := r }) hg ⟨rfl, h.2⟩ ew); intro c1 h1
      simp only [yedoma.seed_engine.run.Run.send, h1.1, (run_answers.1 es).2, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨by cases x <;> simp [SeedEngine.Matches, outcome, bytesOf], rfl, h1.2⟩
  · obtain ⟨⟨o, r⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨x, y, e1, ⟨⟩⟩ := run_map.1 e1
    unfold batch.Batch.finish
    simp only [yedoma.seed_engine.run.Run.finish, (run_answers.1 e1).2, bind_tc_ok, uncurry_apply_pair]
    cases x with
    | Err _ => cases e2; simp [SeedEngine.Matches]
    | Ok d =>
      obtain ⟨⟨out, r'⟩, em, rfl⟩ := Option.map_eq_some_iff.1 e2
      simp only [branch_ok, bind_tc_ok]
      apply spec_bind (made_follows B (c := { c with run := r }) ⟨rfl, h.2⟩ em); intro m hm
      simpa [SeedEngine.Matches] using hm

end Refine.Yedoma.Proof.Batch

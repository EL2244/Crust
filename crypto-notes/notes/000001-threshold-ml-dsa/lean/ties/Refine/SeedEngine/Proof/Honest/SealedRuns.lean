import Refine.SeedEngine.Proof.Honest.SealedSteps
import Refine.SeedEngine.Proof.Honest.LinkRunBatch
/-! # Sealed runs and plain runs are twins, and an honest sealed batch passes -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Twins
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {aes : Cipher} {T : Table}

/-- The state after start. -/
def opening (k : keys.Keys) (id : Bytes) (P : Plan) : Party :=
  ⟨P, k.me.val, bytes k.«name».val, id, id, .Joined, 0, ⟨fun _ => .none, fun _ => .none, fun _ => .none, fun _ => .none, []⟩, none, [], none,
    ((allTargets P).erase k.me.val).foldl (fun sum v => xorBytes sum (joinMac k id v v k.me.val)) (List.replicate 32 0), [],
    (List.range (rounds P + 1)).map (waitsAt P), printOf k, List.replicate 32 0⟩
theorem start_ok {k s q held x m} (h : start k s q held P = .ok (x, m)) : x = opening k (rid q held) P ∧ Admits q k s ∧ P.terms = k.terms ∧
    P.parties.preparers = q.preparers ∧ P.parties.outsiders = q.outsiders := by
  unfold start at h
  split at h
  · rename_i c
    exact ⟨(Prod.mk.inj (Except.ok.inj h)).1.symm, c.1, c.2.1, c.2.2.1, c.2.2.2.1⟩
  · cases h
theorem opening_takes {k id y} (h : P.terms = k.terms) : (opening k id P).take aes k (opening k id P).kept = .ok (.ok (), y) ↔
    ∃ w, (opening k id P).begun aes (bareKeys k) = .ok (.ok (), w) ∧ y = { w with stage := .Ready } :=
  Party.join_ok ⟨rfl, rfl, h.symm, rfl⟩ rfl (Join.kept_length _ (fun _ => Join.mac_length ..) _ _ (by simp))
theorem opening_pair (k id) : Pair P k (opening k id P) (opening (bareKeys k) id (barePlan P)) := ⟨⟨_, _, rfl⟩, _, _, rfl⟩
theorem _root_.Refine.SeedEngine.Batch.Twin.ready {σ τ x y} (h : Twin σ τ x y) : Twin σ τ { x with stage := .Ready } { y with stage := .Ready } :=
  h.map (fun x => { x with stage := .Ready }) fun _ _ _ _ => rfl

/-- Twins take the reply with its sum of tags and without it. -/
theorem take_twins {k x y all reply} (tw : Pair P k x y) (on : x.On k) (hs : x.stage = .Sent)
    (hu : x.untagged (repliedTo x.plan (x.done + 1) x.me) all = .ok reply) :
    (∀ x', x.take aes k all = .ok (.ok (), x') → ∃ y', y.take aes (bareKeys k) reply = .ok (.ok (), y') ∧ Pair P k x' y') ∧
    ∀ y', y.take aes (bareKeys k) reply = .ok (.ok (), y') → ∃ x', x.take aes k all = .ok (.ok (), x') ∧ Pair P k x' y' := by
  obtain ⟨t0, -, t1, -, t2, -, t3, -⟩ := tw.same
  have hy := fun y' => Party.take_ok (aes := aes) (y := y') (tw.on on) (t3 ▸ hs)
    (Party.untagged_plain (reply := reply) (by rw [t0]) (by rw [t0, t1, t2]; exact Party.untagged_length hu))
  refine ⟨fun x' e => ?_, fun y' e => ?_⟩
  · obtain ⟨w, e1, rfl⟩ := (Party.take_ok on hs hu).1 e
    obtain ⟨w', e2, t⟩ := tw.step (F := (·.taken reply)) (fun x σ a b => x.dressed_taken σ a b _) e1
    exact ⟨_, (hy _).2 ⟨w', e2, rfl⟩, t.ready⟩
  · obtain ⟨w, e1, rfl⟩ := (hy _).1 e
    obtain ⟨w', e2, t⟩ := tw.symm.step (F := (·.taken reply)) (fun x σ a b => x.dressed_taken σ a b _) e1
    exact ⟨_, (Party.take_ok on hs hu).2 ⟨w', e2, rfl⟩, t.symm.ready⟩

variable {k : ℕ → keys.Keys}
/-- All targets are twins after one round, and the coordinator waits for the next. -/
def Abreast (P : Plan) (k : ℕ → keys.Keys) (x y : ℕ → Party) (c : Coordinator) : Prop :=
  ∃ d, c.next = some (d + 1) ∧ ∀ j ∈ allTargets P, Pair P (k j) (x j) (y j) ∧ (x j).done = d
theorem Abreast.update {x y c j a b} (h : Abreast P k x y c) (t : Pair P (k j) a b) (e : a.done = (x j).done) :
    Abreast P k (Function.update x j a) (Function.update y j b) c := h.imp fun _ h => ⟨h.1, fun i hi => by
  by_cases c : i = j
  · subst c; simp only [Function.update_self]; exact ⟨t, e.trans (h.2 i hi).2⟩
  · simp only [Function.update_of_ne c]; exact h.2 i hi⟩
theorem Abreast.left {x y c j a} (h : Abreast P k x y c) (hj : j ∉ allTargets P) : Abreast P k (Function.update x j a) y c :=
  h.imp fun _ h => ⟨h.1, fun i hi => by rw [Function.update_of_ne fun c : i = j => hj (c ▸ hi)]; exact h.2 i hi⟩
theorem Abreast.right {x y c j a} (h : Abreast P k x y c) (hj : j ∉ allTargets P) : Abreast P k x (Function.update y j a) c :=
  h.imp fun _ h => ⟨h.1, fun i hi => by rw [Function.update_of_ne fun c : i = j => hj (c ▸ hi)]; exact h.2 i hi⟩
theorem gift_done {x y : Party} (e : Gift x y) : y.done = x.done := by cases e <;> rfl
theorem settle_done {x : Party} (e : x.settle.1 = .ok ()) : x.settle.2.done = x.done := by rw [(Party.settle_ok e).2]; rfl
theorem some_target (G : GuardedFields P) : ∃ j, j ∈ allTargets P :=
  (Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) G.regular.preparers_card)).imp fun _ => Whole.target_of

theorem to_plain {x c} (h : GoingSealed aes P k T x c) :
    ∃ y, Going aes (barePlan P) (fun j => bareKeys (k j)) T y c ∧ Abreast P k x y c := by
  induction h with
  | join s q held x m x' u h cov =>
    have : Nonempty Party := ⟨x 0⟩
    have each (j) (hj : j ∈ allTargets P) : ∃ m' y', (start (bareKeys (k j)) { s j with print := none } q held (barePlan P) =
        .ok (opening (bareKeys (k j)) (rid q held) (barePlan P), m') ∧ (opening (bareKeys (k j)) (rid q held) (barePlan P)).take aes
          (bareKeys (k j)) (opening (bareKeys (k j)) (rid q held) (barePlan P)).kept = .ok (.ok (), y')) ∧ Pair P (k j) (x' j) y' := by
      obtain ⟨e, c1, c2, c3, c4⟩ := start_ok (h j hj).1
      obtain ⟨w, e1, e2⟩ := (opening_takes c2).1 (e ▸ (h j hj).2)
      obtain ⟨w', e3, t⟩ := (opening_pair (k j) _).step (F := (·.begun aes (bareKeys (k j)))) (fun x σ a b => x.dressed_begun σ a b ..) e1
      exact ⟨_, _, ⟨if_pos ⟨c1, c2, c3, c4, rfl, .inl rfl⟩, (opening_takes (by exact c2)).2 ⟨w', e3, rfl⟩⟩, e2 ▸ t.ready⟩
    choose! m' y' e t using each
    exact ⟨y', .join _ q held _ m' y' u e fun j hj => (t j hj).same.2.2.2.2.2.2.2.1 ▸ cov j hj, 0, rfl,
      fun j hj => ⟨t j hj, (LinkRun.joined (h j hj).1 (h j hj).2).2.2.1⟩⟩
  | gift x c j a _ e ih =>
    obtain ⟨y, go, h⟩ := ih
    by_cases hj : j ∈ allTargets P
    · obtain ⟨b, e', t⟩ := (h.choose_spec.2 j hj).1.gift e
      exact ⟨_, .gift y c j b go e', h.update t (gift_done e)⟩
    · exact ⟨y, go, h.left hj⟩
  | settle x c j _ e ih =>
    obtain ⟨y, go, h⟩ := ih
    by_cases hj : j ∈ allTargets P
    · obtain ⟨e', t⟩ := (h.choose_spec.2 j hj).1.settle e
      exact ⟨_, .settle y c j go e', h.update t (settle_done e)⟩
    · exact ⟨y, go, h.left hj⟩
  | round x c z x' x'' m reply c' r _ e S hr ec took ih =>
    obtain ⟨y, go, d, nx, h⟩ := ih
    have : Nonempty Party := ⟨x 0⟩
    choose! w p1 p2 using fun j hj => (h j hj).1.step (F := Party.prepare) Party.dressed_prepare (e j hj).1
    obtain rfl : d + 1 = r := by
      obtain ⟨j, hj⟩ := some_target S.plan
      rw [← (S.state j hj).2.1, Places.prepare_done (e j hj).1, (h j hj).2]
    obtain ⟨g, _, u⟩ := c
    obtain rfl := nx
    obtain ⟨b, rp, y', c₀, S', -, c1, c2, n, f⟩ := S.twins hr p2 u
    obtain ⟨e1, rfl⟩ := Prod.mk.inj (ec.symm.trans c2)
    have rq := List.map_inj_left.1 (Except.ok.inj e1)
    choose! y'' q1 q2 using fun j hj => by
      obtain ⟨t, -, -, f1, f2, f3, f4, f5, f6, -⟩ := f j hj
      exact (take_twins (aes := aes) t f1 f2 (by rw [f3, f4, f5]; exact f6)).1 _ (rq j hj ▸ (took j hj).1)
    exact ⟨y'', .round y _ w y' y'' b rp _ _ go (fun j hj => ⟨p1 j hj, (p2 j hj).same.2.2.2.2.2.2.2.1 ▸ (e j hj).2⟩) S' hr c1
      fun j hj => ⟨q1 j hj, (q2 j hj).same.2.2.2.2.2.2.2.1 ▸ (took j hj).2⟩, _, n,
      fun j hj => ⟨q2 j hj, ((f j hj).2.2.2.2.2.2.2.2.2 _ (rq j hj ▸ (took j hj).1)).2.1⟩⟩

theorem guarded_as (G : GuardedFields P) {key : keys.Keys} (h : key.«seal».isSome) : GuardedAs P key := by
  unfold GuardedAs
  split
  · exact absurd (guards_none ‹_›) G.guards.1
  · exact ⟨h, G.fields.whole.1, G.fields.whole.2.1, fun _ n hn => .inl (G.fields.fields.1 n hn)⟩
/-- The twins of plain senders send too. -/
theorem sealed_sends (G : GuardedFields P) {setup seed} (A : AgreeSealed P.terms setup seed k) {r g z w y b} (hr : r ≤ rounds P)
    (S : Sending aes (barePlan P) (fun j => bareKeys (k j)) r g w y b) (tw : ∀ j ∈ allTargets P, Pair P (k j) (z j) (w j)) :
    ∃ x m, SendingSealed aes P k r g z x m := by
  have : Nonempty Party := ⟨z 0⟩
  have st (j) (hj : j ∈ allTargets P) : (z j).plan = P ∧ (z j).done + 1 = r ∧ (z j).g = g ∧ (z j).stage = .Prepared ∧ Typed P (z j).mem := by
    obtain ⟨s0, s1, s2, s3, s4⟩ := S.state j hj
    obtain ⟨-, -, -, -, t1, t2, t3, t4, -⟩ := (tw j hj).same
    exact ⟨(tw j hj).plan.2 s0, t1 ▸ s1, t2 ▸ s2, t3 ▸ s3, t4 ▸ ⟨s4.points, s4.values, s4.publics, s4.handed⟩⟩
  have each (j) (hj : j ∈ allTargets P) : ∃ x m, (z j).send aes (k j) = .ok (.ok m, x) := by
    obtain ⟨s0, s1, -, s3, -⟩ := S.state j hj
    obtain ⟨b', v, e, -⟩ := (Party.send_ok (S.on hj) s3 (by rw [s0]; show _ ≠ rounds P; omega)).1 (S.sent j hj)
    obtain ⟨v', e', -⟩ := (tw j hj).symm.step (F := (·.round (bareKeys (k j)))) (fun x σ a b => bare_round x σ a b _) e
    exact ⟨_, _, (Party.send_ok ((tw j hj).on' (S.on hj)) (st j hj).2.2.2.1 (by have := st j hj; rw [this.1]; omega)).2 ⟨b', v', e', rfl, rfl⟩⟩
  choose! x m e using each
  exact ⟨x, m, G, ⟨_, _, A⟩, st, e⟩

theorem to_sealed (G : GuardedFields P) {setup seed} (A : AgreeSealed P.terms setup seed k) {y c}
    (h : Going aes (barePlan P) (fun j => bareKeys (k j)) T y c) : ∃ x, GoingSealed aes P k T x c ∧ Abreast P k x y c := by
  induction h with
  | join s q held y m y' u h cov =>
    have : Nonempty Party := ⟨y 0⟩
    have each (j) (hj : j ∈ allTargets P) : ∃ m' x', (start (k j) { s j with print := (k j).«seal».map fun a => ⟨a.print⟩ } q held P =
        .ok (opening (k j) (rid q held) P, m') ∧ (opening (k j) (rid q held) P).take aes (k j) (opening (k j) (rid q held) P).kept =
          .ok (.ok (), x')) ∧ Pair P (k j) x' (y' j) := by
      obtain ⟨e, c1, c2, c3, c4⟩ := start_ok (h j hj).1
      obtain ⟨w, e1, e2⟩ := (opening_takes c2).1 (e ▸ (h j hj).2)
      obtain ⟨w', e3, t⟩ := (opening_pair (k j) _).symm.step (F := (·.begun aes (bareKeys (k j)))) (fun x σ a b => x.dressed_begun σ a b ..) e1
      exact ⟨_, _, ⟨if_pos ⟨c1, c2, c3, c4, by simp [printOf, saltPrint, Function.comp_def],
        guarded_as G (A.sealed j (G.regular.target_lt hj)).2⟩, (opening_takes (by exact c2)).2 ⟨w', e3, rfl⟩⟩, e2 ▸ t.symm.ready⟩
    choose! m' x' e t using each
    exact ⟨x', .join _ q held _ m' x' u e fun j hj => (t j hj).same.2.2.2.2.2.2.2.1 ▸ cov j hj, 0, rfl,
      fun j hj => ⟨t j hj, (LinkRun.joined (e j hj).1 (e j hj).2).2.2.1⟩⟩
  | gift y c j b _ e ih =>
    obtain ⟨x, go, h⟩ := ih
    by_cases hj : j ∈ allTargets P
    · obtain ⟨a, e', t⟩ := (h.choose_spec.2 j hj).1.symm.gift e
      exact ⟨_, .gift x c j a go e', h.update t.symm (gift_done e')⟩
    · exact ⟨x, go, h.right hj⟩
  | settle y c j _ e ih =>
    obtain ⟨x, go, h⟩ := ih
    by_cases hj : j ∈ allTargets P
    · obtain ⟨e', t⟩ := (h.choose_spec.2 j hj).1.symm.settle e
      exact ⟨_, .settle x c j go e', h.update t.symm (settle_done e')⟩
    · exact ⟨x, go, h.right hj⟩
  | round y c w y' y'' b reply c' r _ e S hr ec took ih =>
    obtain ⟨x, go, d, nx, h⟩ := ih
    have : Nonempty Party := ⟨x 0⟩
    choose! z p1 p2 using fun j (hj : j ∈ allTargets P) => (h j hj).1.symm.step (F := Party.prepare) Party.dressed_prepare (e j hj).1
    obtain ⟨x', m, S'⟩ := sealed_sends G A hr S fun j hj => (p2 j hj).symm
    obtain rfl : d + 1 = r := by
      obtain ⟨j, hj⟩ := some_target G
      rw [← (S'.state j hj).2.1, Places.prepare_done (p1 j hj), (h j hj).2]
    obtain ⟨g, _, u⟩ := c
    obtain rfl := nx
    obtain ⟨b₀, rp, y₀, c₀, S₀, -, c1, c2, n, f⟩ := S'.twins hr (fun j hj => (p2 j hj).symm) u
    have same (j) (hj : j ∈ allTargets P) := Prod.mk.inj (Except.ok.inj ((S₀.sent j hj).symm.trans (S.sent j hj)))
    rw [List.map_congr_left fun j hj => Except.ok.inj (same j hj).1] at c1
    obtain ⟨e1, rfl⟩ := Prod.mk.inj (ec.symm.trans c1)
    have rq := List.map_inj_left.1 (Except.ok.inj e1)
    choose! x'' q1 q2 using fun j (hj : j ∈ allTargets P) => by
      obtain ⟨t, -, -, f1, f2, f3, f4, f5, f6, -⟩ := f j hj
      exact (take_twins (aes := aes) t f1 f2 (by rw [f3, f4, f5]; exact f6)).2 _ ((same j hj).2 ▸ rq j hj ▸ (took j hj).1)
    exact ⟨x'', .round x _ z x' x'' m _ _ _ go (fun j hj => ⟨p1 j hj, (p2 j hj).same.2.2.2.2.2.2.2.1 ▸ (e j hj).2⟩) S' hr c2
      fun j hj => ⟨q1 j hj, (q2 j hj).same.2.2.2.2.2.2.2.1 ▸ (took j hj).2⟩, _, n,
      fun j hj => ⟨q2 j hj, ((f j hj).2.2.2.2.2.2.2.2.2 _ (q1 j hj)).2.1⟩⟩

theorem sealedRuns_holds : SealedRuns := fun _ _ _ _ _ _ _ G A =>
  ⟨fun _ h => (to_plain h).imp fun _ h => ⟨h.1, fun j hj => (h.2.choose_spec.2 j hj).1.1⟩,
    fun _ h => (to_sealed G A h).imp fun _ h => ⟨h.1, fun j hj => (h.2.choose_spec.2 j hj).1.1⟩⟩

theorem sealedBatch_holds : SealedBatch := by
  intro aes P k T c x z x' m ⟨⟨ok, F, pl, pa, dl, wi⟩, bl, go, e, S, cl, ti⟩
  obtain ⟨y, go, d, -, h⟩ := to_plain go
  have : Nonempty Party := ⟨x 0⟩
  choose! w p1 p2 using fun j hj => (h j hj).1.step (F := Party.prepare) Party.dressed_prepare (e j hj).1
  have me (j) (hj : j ∈ allTargets P) : (bareKeys (k j)).me.val = j := (S.matched j hj).1
  have pre (j) (hj : j ∈ allTargets P) : (y j).prepare = .ok (.ok (), w j) ∧ T.Covers j (w j).mem :=
    ⟨p1 j hj, (p2 j hj).same.2.2.2.2.2.2.2.1 ▸ (e j hj).2.1⟩
  have lk (j) (hj : j ∈ allTargets P) : (w j).link = (z j).link := (p2 j hj).same.2.2.2.2.2.2.2.2.2.2
  obtain ⟨so, gap⟩ := LinkRun.sound_after ok S.plan.fields F pl pa dl wi bl me go pre
    (fun j hj => by rw [(p2 j hj).same.2.2.2.2.1, (p2 j hj).same.2.2.2.2.2.1]; exact ⟨(S.state j hj).2.1, (S.state j hj).2.2.1⟩) cl
    fun l => (ti l).imp fun _ t => ⟨⟨t.1.1, fun j hj => lk j (Whole.target_of hj) ▸ t.1.2 j hj⟩, fun j hj => lk j hj ▸ t.2.1 j hj, t.2.2⟩
  obtain ⟨nx, si⟩ := Whole.verdict_after (z' := fun j => (z j).dressed (none, (z j).print) (z j).kept (z j).sum) (k' := k) ok S.plan.fields pl so me go pre
    (fun j hj => by obtain ⟨a, b, t⟩ := (p2 j hj).1; rw [t]; exact ⟨_, _, _, rfl⟩)
    (fun j hj => ⟨(e j hj).2.2, fun l hl => gap j hj l (lk j hj ▸ hl)⟩) S.outgoing
  obtain ⟨reply, e1, e2⟩ := verdict_passes c.publics S.outgoing si
  refine ⟨reply, ?_, fun j hj => (Party.finish_dressed (e2 j hj)).1⟩
  have := verdict_bare.trans e1
  rw [show some (rounds P + 1) = c.next from nx.symm] at this
  exact congrArg Prod.fst this

end Refine.SeedEngine.Batch.Proof.Twins

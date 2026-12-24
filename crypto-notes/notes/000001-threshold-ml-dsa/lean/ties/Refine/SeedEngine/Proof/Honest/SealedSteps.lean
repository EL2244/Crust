import Refine.SeedEngine.Proof.Honest.Twin
import Refine.SeedEngine.Proof.Honest.Join
import Refine.SeedEngine.Proof.Honest.Pads
import Refine.SeedEngine.Proof.Honest.Round
import Refine.SeedEngine.Proof.Honest.Verdict
import Refine.SeedEngine.Proof.Relay.Unsealing
/-! # Join, a round and Verdict pass under seals -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Honest Relay
variable {P : Plan} {k : ℕ → keys.Keys} {aes : Cipher} {r : ℕ} {g : Bytes} {x x' : ℕ → Party} {m : ℕ → Bytes}

theorem GuardedFields.regular (h : GuardedFields P) : Regular P :=
  let f := h.fields
  ⟨⟨f.terms, f.parties, f.lengths, f.nodes, f.steps, f.publics, f.rounds⟩, f.batch, f.rings, f.kind.1, h.guards.2⟩
theorem GuardedFields.batch (h : GuardedFields P) : P.run = false := h.fields.simple.batch
theorem GuardedFields.node_ring (h : GuardedFields P) {w} (hw : w < P.nodes.val.length) : PlainRing (node P w).ring := h.fields.node_ring hw
theorem AgreeSealed.matched {setup seed} (A : AgreeSealed P.terms setup seed k) (h : Framed P) : Matched P k := fun j hj =>
  let M := A.bare.matched h j hj
  ⟨M.1, fun l hl ne => ⟨(M.2 l hl ne).1, (M.2 l hl ne).2.1, A.marks j (h.target_lt hj) l (h.target_lt hl) ne⟩⟩
theorem Typed.bare {y : Mem} (h : Typed P y) : Typed (barePlan P) y := ⟨h.points, h.values, h.publics, h.handed⟩
/-- The guards and the print of a target on sealed keys, and those of its plain twin. -/
abbrev Pair (P : Plan) (k : keys.Keys) := Twin (P.seals, printOf k) (none, none)
theorem Pair.on {k x y} (h : Pair P k x y) (on : x.On k) : y.On (bareKeys k) := by
  obtain ⟨a, b, c, d, -⟩ := h.same
  exact ⟨c ▸ on.1, d ▸ on.2.1, a ▸ on.2.2.1, b.symm⟩
theorem Pair.on' {k x y} (h : Pair P k x y) (on : y.On (bareKeys k)) : x.On k := by
  obtain ⟨a, b, c, d, -⟩ := h.symm.same
  exact ⟨c ▸ on.1, d ▸ on.2.1, a ▸ on.2.2.1, b.symm⟩
theorem Pair.plan {k x y} (h : Pair P k x y) : x.plan = P ↔ y.plan = barePlan P :=
  ⟨fun e => by rw [h.same.1, e]; rfl, fun e => by rw [h.symm.same.1, e]; rfl⟩
theorem bare_round (x : Party) (σ a b) (k : keys.Keys) : (x.dressed σ a b).round (bareKeys k) =
    (fun o => (o.1, o.2.dressed σ a b)) <$> x.round (bareKeys k) := x.dressed_round σ a b _

namespace SendingSealed
variable (S : SendingSealed aes P k r g x x' m)
include S
theorem matched : Matched P k := S.keys.elim fun _ h => h.elim fun _ A => A.matched S.plan.regular
theorem on {j} (hj : j ∈ allTargets P) : (x j).On (k j) ∧ (x j).me = j :=
  have := (Party.sent (S.state j hj).2.2.2.1 (S.sent j hj)).1
  ⟨this, by rw [← this.1, (S.matched j hj).1]⟩

/-- The plain twins send the messages under the seals, and both sides read one reply. -/
theorem twins (hr : r ≤ rounds P) {y : ℕ → Party} (tw : ∀ j ∈ allTargets P, Pair P (k j) (x j) (y j)) (u) :
    ∃ (b reply : ℕ → Bytes) (y' : ℕ → Party) (c : Coordinator), let T := allTargets P
      Sending aes (barePlan P) (fun j => bareKeys (k j)) r g y y' b ∧
      unsealed P r g (T.map m) = T.map b ∧ coordinate (barePlan P) ⟨g, some r, u⟩ (T.map b) = (.ok (T.map reply), c) ∧
      coordinate P ⟨g, some r, u⟩ (T.map m) = (.ok (T.map fun j => reply j ++ keptSum P r x' j), c) ∧ c.next = some (r + 1) ∧
      ∀ j ∈ T, Pair P (k j) (x' j) (y' j) ∧ (y' j).kept = (y j).kept ∧ (y' j).sum = (y j).sum ∧
        (x' j).On (k j) ∧ (x' j).stage = .Sent ∧ (x' j).plan = P ∧ (x' j).me = j ∧ (x' j).done + 1 = r ∧
        (x' j).untagged (repliedTo P r j) (reply j ++ keptSum P r x' j) = .ok (reply j) ∧
        ∀ a, (x' j).take aes (k j) (reply j ++ keptSum P r x' j) = .ok a →
          a.2.g = c.g ∧ a.2.done = r ∧ (a.1 = .ok () ∨ a.1 = .error .Test ∧ (x j).claims ≠ []) := by
  have : Nonempty Party := ⟨x 0⟩
  have G := S.plan
  have nd (j) (hj : j ∈ allTargets P) : (x j).done ≠ rounds (x j).plan := by have := S.state j hj; rw [this.1]; omega
  choose! b z e1 e2 e3 using fun j hj => (Party.send_ok (S.on hj).1 (S.state j hj).2.2.2.1 (nd j hj)).1 (S.sent j hj)
  choose! w f1 f2 using fun j hj => (tw j hj).step (F := (·.round (bareKeys (k j)))) (fun x σ a b => bare_round x σ a b _) (e1 j hj)
  have yp (j) (hj : j ∈ allTargets P) : (y j).plan = barePlan P := (tw j hj).plan.1 (S.state j hj).1
  have zs (j) (hj : j ∈ allTargets P) : (z j).plan = P ∧ (z j).me = j ∧ (z j).g = g ∧ (z j).done + 1 = r ∧ (z j).On (k j) := by
    obtain ⟨_, _, _, e⟩ := Party.round_keeps (e1 j hj)
    rw [show z j = _ from e]
    exact ⟨(S.state j hj).1, (S.on hj).2, (S.state j hj).2.2.1, (S.state j hj).2.1, (S.on hj).1⟩
  have S' : Sending aes (barePlan P) (fun j => bareKeys (k j)) r g y (fun j => (w j).gone) b := by
    refine ⟨G.fields, S.keys.imp fun _ h => h.imp fun _ A => A.bare, fun j hj => ?_, fun j hj => ?_⟩ <;>
      obtain ⟨-, -, -, -, t1, t2, t3, t4, -⟩ := (tw j hj).same <;> obtain ⟨-, s1, s2, s3, s4⟩ := S.state j hj
    · exact ⟨yp j hj, t1 ▸ s1, t2 ▸ s2, t3 ▸ s3, t4 ▸ s4.bare⟩
    · have pl : (w j).plan.seals = none := by rw [(f2 j hj).same.1]
      refine (Party.send_ok ((tw j hj).on (S.on hj).1) (t3 ▸ s3) ?_).2 ⟨b j, w j, f1 j hj, ?_, ?_⟩
      · rw [t1, yp j hj]; show _ ≠ rounds P; omega
      all_goals rw [Party.seal_plain pl]
  obtain ⟨h1, pass, -, -, rd⟩ := round_reads padsCancel_holds S' hr
  have len (j) (hj : j ∈ allTargets P) : (b j).length = sentIn P r j := by
    obtain ⟨v1, v2⟩ := holder_idx hj
    have := (pass.1 _ v1).1
    rwa [show (barePlan P |> allTargets) = allTargets P from rfl, message_at b v1, show holder (barePlan P) = holder P from rfl, v2] at this
  obtain ⟨un, tg⟩ := unseals_holds P k z b r g G.regular (fun _ => G.guards.1) S.matched fun j hj =>
    ⟨(zs j hj).1, (zs j hj).2.1, (zs j hj).2.2.1, (zs j hj).2.2.2.1, len j hj⟩
  rw [← List.map_congr_left e2] at un tg
  have xs (j) (hj : j ∈ allTargets P) : ∃ s, ((z j).seal (k j) (b j)).2 = { z j with sum := s } ∧ x' j = Party.gone { z j with sum := s } := by
    obtain ⟨s, e⟩ := (z j).seal_state (k j) (b j)
    exact ⟨s, e, by rw [e3 j hj, e]⟩
  have tag (j) (hj : j ∈ allTargets P) (c : Bytes) : (x' j).untagged c.length
      (c ++ sumTo P r ((allTargets P).map m) ((allTargets P).idxOf j)) = .ok c := by
    obtain ⟨v1, v2⟩ := holder_idx hj
    have := tg _ v1 c
    rw [v2] at this
    rw [e3 j hj]
    exact this
  have kept (j) (hj : j ∈ allTargets P) : sumTo P r ((allTargets P).map m) ((allTargets P).idxOf j) = keptSum P r x' j := by
    have t := tag j hj []
    obtain ⟨s, -, e⟩ := xs j hj
    obtain ⟨z1, z2, -, z3, -⟩ := zs j hj
    have p : (x' j).plan = P ∧ (x' j).me = j ∧ (x' j).done + 1 = r := by rw [e]; exact ⟨z1, z2, z3⟩
    rw [Party.untagged, p.1, p.2.1, p.2.2, sumBytes] at t
    rw [keptSum]
    split_ifs at t ⊢ with c d f <;> simp_all
  have co := answers_round G.regular G.batch (u := u) h1 hr un pass
  have co' := answers_round (P := barePlan P) G.fields G.batch (g := g) (u := u) (m := b) h1 hr (unsealed_plain rfl ..) pass
  simp only [sumTo_plain (P := barePlan P) rfl, List.append_nil] at co'
  refine ⟨b, replyOf P r ((allTargets P).map b), _, _, S', un, co', ?_, rfl, fun j hj => ?_⟩
  · rw [co, List.map_congr_left fun j hj => by rw [kept j hj]]; rfl
  obtain ⟨s, -, e⟩ := xs j hj
  obtain ⟨z1, z2, z3, z4, z5⟩ := zs j hj
  have tw' : Pair P (k j) (x' j) (w j).gone := e ▸ ((f2 j hj).sum s).map Party.gone fun _ _ _ _ => rfl
  have p : (x' j).On (k j) ∧ (x' j).stage = .Sent ∧ (x' j).plan = P ∧ (x' j).me = j ∧ (x' j).done + 1 = r ∧ (x' j).g = g := by
    rw [e]; exact ⟨z5, rfl, z1, z2, z4, z3⟩
  obtain ⟨r1, r2, r3⟩ := rd j hj
  have t := tag j hj (replyOf P r ((allTargets P).map b) j)
  rw [kept j hj, show (replyOf P r ((allTargets P).map b) j).length = repliedTo P r j from r1] at t
  obtain ⟨_, _, _, ew⟩ := Party.round_keeps (f1 j hj)
  refine ⟨tw', by rw [show w j = _ from ew]; rfl, by rw [show w j = _ from ew]; rfl, p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, t, fun a ea => ?_⟩
  obtain ⟨⟨a1, a2, ey⟩, -⟩ := id tw'
  have := take_ok p.1 p.2.1 (by rw [p.2.2.1, p.2.2.2.1, p.2.2.2.2.1]; exact t) (by
    rw [p.2.2.1, p.2.2.2.2.1]; intro i hi; have := r3 i hi; rw [ey] at this; exact this) ea
  rw [p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, ← tw'.same.2.2.2.2.2.2.2.2.1, ← tw'.same.2.2.2.2.2.2.2.2.2.1,
    (sent_state S'.outgoing hr hj).2.2.2.2.2.2.2, (tw j hj).same.2.2.2.2.2.2.2.2.2.1] at this
  exact ⟨this.1.trans (congrArg (fun c => digest "seed-engine/chain" (le 2 r ++ g ++ c)) r2), this.2⟩

omit S in
/-- The messages of Verdict go out on the bare plan too. -/
theorem outgoing (S : SendingSealed aes P k (rounds P + 1) g x x' m) : Outgoing aes (barePlan P) k (rounds (barePlan P) + 1) g
    (fun j => (x j).dressed (none, (x j).print) (x j).kept (x j).sum) (fun j => (x' j).dressed (none, (x j).print) (x' j).kept (x j).sum) m := by
  refine ⟨S.plan.fields, S.matched, fun j hj => ?_, fun j hj => ?_⟩ <;> obtain ⟨s0, s1, s2, s3, s4⟩ := S.state j hj
  · exact ⟨congrArg barePlan s0, s1, s2, s3, s4.bare⟩
  · obtain ⟨on, y, e1, e2⟩ := Party.sent s3 (S.sent j hj)
    have d : (x j).done = rounds (x j).plan := by rw [s0]; omega
    rw [if_pos d] at e1 e2
    rw [Party.last_ok (by exact on) (by exact s3) (by exact d) (by rw [Party.dressed_verdict, e1]; rfl), e2]
    rfl
end SendingSealed

namespace Proof
theorem sealedJoin_holds : SealedJoin := fun aes _ _ _ _ _ _ _ _ _ u h A => join_passes aes u h.regular h.batch (A.matched h.regular)
theorem sealedRound_holds : SealedRound := fun aes P k r g x x' m u S hr => by
  obtain ⟨b, reply, y', c, S', un, c1, c2, -, h⟩ := S.twins hr (y := fun j => (x j).bare) (fun j hj => by
    have := Twin.of (x j) (none, none) (x j).kept (x j).sum
    rwa [(S.state j hj).1, ← (S.on hj).1.2.2.2] at this) u
  refine ⟨b, reply, c, ⟨S'.plain, S'.keys, S'.state, fun j hj => ?_⟩, un, c1, c2, fun j hj => (h j hj).2.2.2.2.2.2.2.2⟩
  obtain ⟨⟨⟨a1, a2, e⟩, -⟩, t1, t2, -⟩ := h j hj
  obtain ⟨b', z, e1, -, e2⟩ := (Party.send_ok (S.on hj).1 (S.state j hj).2.2.2.1 (by have := S.state j hj; rw [this.1]; omega)).1 (S.sent j hj)
  obtain ⟨_, _, _, e3⟩ := Party.round_keeps e1
  obtain ⟨_, e4⟩ := z.seal_state (k j) b'
  have e5 : (x' j).kept = (x j).kept := by rw [e2, e4, show z = _ from e3]; rfl
  rw [S'.sent j hj, e] at *
  obtain rfl : a1 = (x' j).kept := t1.trans e5.symm
  obtain rfl : a2 = (x j).sum := t2
  rfl
/-- At Verdict the coordinator reads no guards. -/
theorem verdict_bare {P : Plan} {g u M} : coordinate P ⟨g, some (rounds P + 1), u⟩ M = coordinate (barePlan P) ⟨g, some (rounds P + 1), u⟩ M := by
  unfold coordinate
  dsimp only
  rw [if_neg (show ¬ (1 ≤ rounds P + 1 ∧ rounds P + 1 ≤ rounds P) by omega),
    if_neg (show ¬ (1 ≤ rounds P + 1 ∧ rounds P + 1 ≤ rounds (barePlan P)) from fun c => Nat.not_succ_le_self _ c.2)]
  rfl
theorem sealedVerdict_holds : SealedVerdict := fun aes P k g x x' m u S hs => by
  obtain ⟨reply, e1, e2⟩ := verdict_passes u S.outgoing fun v hv i hi => by
    have := hs v hv i hi
    dsimp only at this ⊢
    exact this
  exact ⟨reply, verdict_bare.trans e1, fun j hj => Party.finish_dressed (e2 j hj)⟩
end Proof

end Refine.SeedEngine.Batch

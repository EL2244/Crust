import Refine.SeedEngineFirm.Proof.Claiming.Work
import Refine.SeedEngineFirm.Proof.Claiming.Lengths
import Refine.SeedEngineFirm.Proof.Dispute.Spots
import Refine.SeedEngineFirm.Proof.Crew.Sums
/-! # The answer of a party to one question -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute hiding Next
open SeedEngineFirm.Proof (Below)
open Common (Bytes)
variable {d : Dying} {r : run.Run} {aes : Cipher} [X : Ext]

/-- The claims on parties, the search, replays, spots and signers. -/
structure Needs : Prop where
  others : Batch.Proof.Others
  below : Below
  responds : Responds
  replays : Replays
  spots : Spots
  signers : Signers

variable (N : Needs) (W : Words64) (A : Aes X aes)
include N W A
theorem ringK {P} (h : Valid P.terms) : InRing deadK k.K.Insts.Seed_engineFirmDisputeFieldWhole P :=
  ⟨lawsK W h, (N.responds X aes A W).1.1, (N.replays W P).1, fun n a v h th => by
    obtain ⟨a, rfl, rfl, l⟩ := IsVec.k h th
    exact ⟨⟨a, rfl, fun _ _ => trivial, rfl⟩, by simpa [deadK, fieldK, Check.checkK, Vec.ks, elsK] using l⟩, rfl⟩
theorem ringF {P} (h : Valid P.terms) : InRing (fun _ => deadF) fq.F.Insts.Seed_engineFirmDisputeFieldWhole P :=
  ⟨lawsF W h, (N.responds X aes A W).1.2.1, (N.replays W P).2.1, fun n a v h th => by
    obtain ⟨a, rfl, rfl, l, g⟩ := IsVec.f h th
    exact ⟨⟨a, rfl, g, rfl⟩, by simpa [deadF, fieldF, Check.checkF, Vec.fs, elsF] using l⟩, rfl⟩
theorem ringP {P} (h : Valid P.terms) : InRing (fun _ => deadP) fp.P.Insts.Seed_engineFirmDisputeFieldWhole P :=
  ⟨lawsP W h, (N.responds X aes A W).1.2.2.1, (N.replays W P).2.2.1, fun n a v h th => by
    obtain ⟨a, rfl, rfl, l, g⟩ := IsVec.p26 h th
    exact ⟨⟨a, rfl, g, rfl⟩, by simpa [deadP, fieldP, Check.checkP, Vec.ts, elsP] using l⟩, rfl⟩
theorem ringL {P} (h : Valid P.terms) (w : firmBits P = 22) : InRing deadL lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole P :=
  ⟨lawsL W h w, (N.responds X aes A W).1.2.2.2, (N.replays W P).2.2.2 22 (by omega) (by omega), fun n a v h th => by
    obtain ⟨u, rfl, rfl, -, l, -⟩ := IsVec.lam (n := 32#usize) h th
    refine ⟨⟨u, rfl, fun _ _ => trivial, ?_⟩, by simpa [deadL, fieldL, Vec.ls] using l⟩
    simp only [deadL, fieldL, Vec.ls, List.map_map]
    exact List.map_congr_left fun y _ => (Proof.readAt_elL (show 22 ≤ 32 by omega) y).symm, rfl⟩
omit N W A X in
/-- The ring of a test. -/
theorem ring_cases (ok : d.Ok) {i} (hi : i < (ringsOf d.b.P 0).length) : (ringsOf d.b.P 0)[i]! = .K ∨ (ringsOf d.b.P 0)[i]! = .F ∨
    (ringsOf d.b.P 0)[i]! = .P26 ∨ (ringsOf d.b.P 0)[i]! = (deadL (deg d.b.P)).whole ∧ firmBits d.b.P = 22 := by
  have F := ok.rules.1.plan.1
  have one : 0 < (tallies d.b.P).length := by rw [tally_one ok]; omega
  have s := ((F.tallies.2 (tallies d.b.P)[0]! (by rw [getElem!_pos (tallies d.b.P) 0 one]; exact List.getElem_mem _)).rings.2).subset
    (show (ringsOf d.b.P 0)[i]! ∈ ringsOf d.b.P 0 by rw [getElem!_pos (ringsOf d.b.P 0) i hi]; exact List.getElem_mem _)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at s
  rcases s with e | e | e | e
  exacts [.inl e, .inr (.inl e), .inr (.inr (.inl e)), by
    have e' : (testAt d.b.P 0 i).ring = .L (Build.word (firmBits d.b.P)) := by
      rw [← e, testAt, getElem!_pos _ i (by simpa [ringsOf] using hi), getElem!_pos (ringsOf d.b.P 0) i hi]; simp [ringsOf]
    have := (Proof.wide_bits F (Proof.test_in F one hi) e').2.1
    have b : firmBits d.b.P = 22 := (F.batch ok.rules.1.plan.2.1).alone.2.2.2.resolve_left (by omega)
    exact .inr (.inr (.inr ⟨e.trans (by rw [b]; rfl), b⟩))]

theorem in_ring_spec (h : Acts r d.x) (ok : d.Ok) (s : d.Sent) {H} {J : Held H} {held y} (hh : HoldsAll d J held y)
    (p : Passes (deadK (deg d.b.P)) d ∧ Passes deadF d ∧ Passes deadP d ∧ Passes (deadL (deg d.b.P)) d) {a} (ha : IsDead aes d a) (q : asks.Ask)
    (hq : ∀ n ∈ q.n.val, n.val < 2 ^ 32) (hi : q.test.val < (ringsOf d.b.P 0).length) : run.dead.Run.in_ring J r (d.k, held) a q ⦃ o a' =>
      o.map (bytes ·.val) = respond aes d y (askOf q) ∧ IsDead aes d a' ∧ a'.asked = a.asked ⦄ := by
  have hP := ok.rules.1.plan.1.terms
  have lt : q.test.val < (tallies d.b.P)[0]!.tests.val.length := by simpa [ringsOf] using hi
  obtain ⟨a1, a2, a3, a4, a5⟩ := ha
  unfold run.dead.Run.in_ring
  rw [plan_eq h ok]
  refine spec_bind (tests_spec (s.facts ok)) fun l el => ?_
  step as ⟨t, et⟩
  have er : t.ring = (ringsOf d.b.P 0)[q.test.val]! := by rw [getElem!_pos (ringsOf d.b.P 0) _ hi, et]; simp [ringsOf, el]
  rcases ring_cases ok hi with e | e | e | ⟨e, b⟩ <;> rw [er, e] <;> unfold respond <;> simp only [askOf, e]
  · exact spec_bind (claims_spec N.others N.below W A h ok s (ringK N W A hP) p.1 hh.1 hh.2.1 a1 a2 q hq hi e) fun ⟨_, _, _⟩ k =>
      (spec_ok _).2 ⟨k.1, ⟨k.2.1, k.2.2, a3, a4, a5⟩, rfl⟩
  · exact spec_bind (claims_spec N.others N.below W A h ok s (ringF N W A hP) p.2.1 hh.1 hh.2.2.1 a1 a3 q hq hi e) fun ⟨_, _, _⟩ k =>
      (spec_ok _).2 ⟨k.1, ⟨k.2.1, a2, k.2.2, a4, a5⟩, rfl⟩
  · exact spec_bind (claims_spec N.others N.below W A h ok s (ringP N W A hP) p.2.2.1 hh.1 hh.2.2.2.1 a1 a4 q hq hi e) fun ⟨_, _, _⟩ k =>
      (spec_ok _).2 ⟨k.1, ⟨k.2.1, a2, a3, k.2.2, a5⟩, rfl⟩
  · exact spec_bind (claims_spec N.others N.below W A h ok s (ringL N W A hP b) p.2.2.2 hh.1 hh.2.2.2.2 a1 a5 q hq hi e) fun ⟨_, _, _⟩ k =>
      (spec_ok _).2 ⟨k.1, ⟨k.2.1, a2, a3, a4, k.2.2⟩, rfl⟩

omit N A in
/-- The test on a kept key passes just if the seeds give this key. -/
theorem again_spec (k : keys.Keys) (hk : Keyed k) (kid : Array U8 64#usize) (B : U32) (key : Array U8 32#usize) :
    run.dead.again k kid B key ⦃ r => (r = true ↔ bytes key.val = setKey k (bytes kid.val) B.val) ⦄ := by
  unfold run.dead.again
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (Proof.Crew.sums_spec W k kid _ hk (by simp [Array.to_slice, Array.make])) fun v hv => ?_
  have e : keyList v = [setKey k (bytes kid.val) B.val] := by simpa [Array.to_slice, Array.make, nats] using hv
  have lv : v.val.length = 1 := by simpa [keyList] using congrArg List.length e
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step as ⟨a, ea⟩
  have e0 : bytes a.val = setKey k (bytes kid.val) B.val := by
    obtain ⟨x, ex⟩ := List.length_eq_one_iff.1 lv
    simp only [keyList, ex, List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
    simpa [ea, ex] using e
  step as ⟨r, er⟩
  rw [er, ← e0]
  simp only [Array.val_to_slice]
  exact ⟨fun h => by rw [h], fun h => (bytes_injective h).symm⟩

theorem sworn_claim (h : Acts r d.x) (ok : d.Ok) (sn : d.Sent) {s p} (hs : IsSigner s p) (kid : Array U8 64#usize) (q : asks.Ask)
    (hq : ∀ n ∈ q.n.val, n.val < 2 ^ 32)
    (g : ∀ a ∈ sworn d (askOf q), ∃ n sig, p.Gives (claimText (bytes kid.val) .Claim p.me (spotDigest d.x.setup a.1) a.2) n sig) :
    run.dead.Run.sworn r d.k (s, kid) q ⦃ o s' => match sworn d (askOf q) with
      | some a => ∃ out n sig, o = some out ∧ p.Gives (claimText (bytes kid.val) .Claim p.me (spotDigest d.x.setup a.1) a.2) n sig ∧
          bytes out.val = a.2 ++ sig ∧ IsSigner s' { p with uses := n }
      | none => o = none ∧ s' = s ⦄ := by
  have um := umax W
  obtain ⟨⟨st, es, S⟩, -⟩ := h.firm
  have F := sn.facts ok
  have on := sn.1
  unfold run.dead.Run.sworn sworn at *
  simp only [uncurry_apply_pair, Proof.state_eq es, bind_tc_ok, S.fixed.1]
  cases ec : d.x.crew with
  | none => exact (spec_ok _).2 ⟨rfl, rfl⟩
  | some c =>
    simp only [ec, Option.bind_some, view_eq h ok, bind_tc_ok] at g ⊢
    step as ⟨i0, e0⟩; step as ⟨i1, e1⟩; step as ⟨i2, e2⟩
    refine spec_bind (((N.responds X aes A W).2.2 (seenBy r d) d.b (sees h ok) ok.rules.1 (sn.shown ok)).2.2 _ _ (by
      simp only [Array.make, Array.from_val, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp]
      exact ⟨hq _ (by simp [*]), hq _ (by simp [*]), fun _ e => e ▸ hq _ (by simp [*])⟩)) fun o ho => ?_
    have en : (askOf q).n[0]! = i0.val ∧ (askOf q).n[1]! = i1.val ∧ (askOf q).n[2]! = i2.val := by simp [askOf, nats, e0, e1, e2]
    simp only [deref_val, Array.make, Array.from_val, nats, List.map_cons, List.map_nil, List.getElem!_cons_zero, List.getElem!_cons_succ] at ho
    rw [en.1, en.2.1, en.2.2, nats, ← ho] at g ⊢
    cases o with
    | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
    | some u =>
      have bd : Bounded (siteIn u) := by
        have := ho.symm
        unfold quarrel at this
        split at this
        · next pd =>
          obtain ⟨c, ec, e'⟩ := Option.bind_eq_some_iff.1 this
          exact Option.some.inj (Option.ite_none_right_eq_some.1 e').2 ▸ F.sites _ _ _ pd c ec
        · cases this
      simp only [branch_some, bind_tc_ok, Option.map_some, Option.bind_some] at g ⊢
      refine spec_bind ((N.below.crewed W).2.2 d.k d.kid _ c u.set ⟨ok.keys.1.keyed, ok.keys.1.fit.sets⟩
        (by rw [on.2.2.1, ← ok.seen.1]; exact F.plan.2.2.1) (ok.keys.2 c ec)) fun o1 h1 => ?_
      rw [show (siteIn u).set = u.set.val from rfl] at g ⊢
      split at h1
      swap
      · next k =>
        obtain rfl : o1 = none := by simpa using h1
        simp [k, core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
      next k =>
      obtain ⟨key, rfl, ek⟩ := Option.map_eq_some_iff.1 h1
      obtain ⟨-, s2, -, s4⟩ := (N.spots W).2.2.2 u r.setup
      simp only [if_pos k, branch_some, bind_tc_ok] at g ⊢
      obtain ⟨n, sig, gv⟩ := g _ rfl
      refine spec_bind (again_spec W d.k ok.keys.1.keyed c.kid u.set key) fun good eg => ?_
      rw [(ok.keys.2 c ec).names.2.1, ek] at eg
      simp only [eg.2 rfl, if_true]
      refine spec_bind ((s4 bd).2.1 key) fun out eo => ?_
      rw [h.fixed.2.2.1, ek] at eo
      have lo : out.val.length ≤ 1472 := by
        have := congrArg List.length eo
        rw [spotValue_length] at this
        exact (by simpa [bytes] using this : out.val.length = _) ▸ bd.inside.2
      simp only [ct.open_slice, bind_tc_ok]
      refine spec_bind s2 fun a ea => ?_
      rw [h.fixed.2.2.1] at ea
      refine spec_bind (((N.signers W).2 s p hs).2.2.2 kid a .Claim out.deref n sig (by simp; omega) (by rw [ea, deref_val, eo]; exact gv)) ?_
      rintro ⟨sg, s'⟩ ⟨e1, e2⟩
      have ls : sg.val.length = 4627 := by rw [← Proof.gives_length gv, ← e1]; simp [bytes]
      step as ⟨out', eo'⟩
      · simp; omega
      exact ⟨out', n, sig, rfl, gv, by rw [eo', ← eo, ← e1]; simp [bytes], e2⟩

end Refine.SeedEngineFirm.Dispute

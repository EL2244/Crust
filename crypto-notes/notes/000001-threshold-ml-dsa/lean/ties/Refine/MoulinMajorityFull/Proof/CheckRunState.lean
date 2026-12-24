import Refine.MoulinMajorityFull.Proof.CheckCame
import Refine.MoulinMajorityFull.Proof.CheckFollow
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateEarly
import Refine.MoulinMajorityFull.Proof.CoordinatorEarlyRunState
open Refine.MoulinMajorityFull.Coordinator.AtRunState' Refine.MoulinMajorityFull.Coordinator.Lifted MoulinMajority MoulinMajority.ByteBlame
open moulin_majority_full.coordinator
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
open Classical Refine.MoulinMajorityFull.Coordinator Refine.MoulinMajorityFull.Coordinator.Early
open Common (Bytes)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} (t : MoulinMajority.Task G) (J : RunState G → Prop)

structure OnRunState (c : ℕ) (d : Relay) (D : RunState G) : Prop where
  (runState : RunStateIn t d D) (task : D.l.task = t) (count : D.l.n = 10 + c) (attempts : D.l.attempts = 0) (start : D.l.start = 0)
  (party : D.l.party ∈ t.parties) (small : D.l.live ≤ 32 ∧ D.l.taken ≤ 32) (rest : J D)
def landedOn (D : RunState G) (c : Cargo) (dg : Bytes) (r : Broadcast G) : RunState G :=
  { D with l := { D.l with n := D.l.n + 1, digest := dg }, past := D.past ++ [c], form := firstForm D.l.fields, shares := r.list }
def Stays : Prop := ∀ D c dg r, J D → J (landedOn D c dg r)
variable {t J}
theorem boards_one (hC : Checks t 11) (hb : Road.Batch t) (hJ : Stays J) {c d D} (h : OnRunState t J c d D) (hc : c < 6) {f : MoulinMajority.Field G}
    (hf : (checkRounds t).getD c [] = [f]) (some' : ∃ j ∈ t.parties, j ∈ f.senders t) (plain : ¬ Added f) {m : Outgoing G (PartyState G)}
    (h1 : m.spread = false) (h2 : m.step = .other) {fs} (hfs : List.Forall₂ (FieldIs t D.l.n false) fs.val [f]) :
    Lands role (runStateLine t) X.toTables (Relay.exchange d fs) m D (runStateLine t d) fun y d' r l D' =>
      OnRunState t J (c + 1) d' D' ∧ Came t f y r l := by
  obtain ⟨hd, rfl, hn, z, st, seat, small, rest⟩ := h
  have hfl : D.l.fields = [f] := by rw [Link.fields, if_pos z, ← hf, ← hC.fields c hc, hn]
  have k0 := hC.zero
  have on := boardAt_on D.l []
  have w : Road.WordFits D.l [] := ⟨fun n u => by rw [hfl, List.mem_singleton] at u; subst u; exact absurd trivial plain,
    fun n u => by rw [hfl, List.mem_singleton] at u; subst u; exact absurd trivial plain, fun n u => nomatch unpacked k0 _ u⟩
  have np : Packs f = false := unpacked k0 f (hfl ▸ List.mem_singleton_self _)
  have cf : codeFields [f] = [f] := code_plain fun e m => by rw [← List.mem_singleton.1 m] at np; cases np
  have n11 (m) : Field.packed m ∉ [f] := fun m => by rw [← List.mem_singleton.1 m] at np; cases np
  have kp := (hd.fresh (by omega)).1
  have kept : (boardAt D.l []).summed = false := by simp [Board.summed, boardAt]; omega
  have bf : (boardAt D.l []).fields = [f] := hfl
  have cb : Computes X.toTables (D.lively .other).boarding (boardAt D.l []) := by
    have e : (D.lively .other).word = pure [] := by
      simp only [RunState.word, RunState.lively, z, ne_eq, not_true, if_false, k0]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [RunState.boarding, e, map_pure]
    convert computes_pure _ using 2 <;> simp [boardAt, RunState.lively, Link.fields, st, z, k0, kp]
  have thin : ∀ y ∈ fs.val, y.other_entry.val.length ≤ 4 ∧ y.entry.val.length ≤ 5 := fun y hy => by
    generalize fs.val = u at hfs hy
    cases hfs with | cons a b => cases b; exact List.mem_singleton.1 hy ▸ ⟨(hC.thin hc hf a).2.1, by have := (hC.thin hc hf a).1; omega⟩
  have fly := send_meets hd (by omega) (fields := fs) (spread := false) (step := .other) (b := boardAt D.l []) ⟨cb, ⟨by show D.l.n < 32; omega,
    by simpa [Board.Awaits, boardAt, hfl] using some', D.l, rfl, on, w, by omega, small.1, small.2, fun m _ u => (n11 m (bf ▸ u)).elim⟩,
    ⟨by rw [hd.staged, st, kp]; rfl, rfl, by rw [hd.logged (by omega)]; simp [boardAt, z, k0]; omega, hd.kept.trans kp, by rw [kept, bf, cf]; exact hfs,
    fun k g u a => by
      rw [bf, cf] at u
      exact absurd (List.mem_singleton.1 (List.mem_of_getElem? u) ▸ a) plain, fun _ => by rw [bf, if_neg (n11 _)]; rfl, by rw [if_neg (by simp [k0]), bf, cf],
    absurd k0, ⟨by simp [boardAt, k0], nofun⟩,
    by rw [bf, cf]; exact tabled_plain hfs.length_eq n11, by rw [bf, cf]; exact fun k m u => (n11 m (List.mem_of_getElem? u)).elim,
    fun _ => ⟨rfl, rfl⟩⟩, by omega, fun y u => (thin y u).1, fun y u => (thin y u).2⟩
  unfold Lands stepP
  simp only [runState_send, runState_after, h1, h2, StateT.run_bind, StateT.run_get, pure_bind]
  rw [show Relay.exchange d fs = Relay.exchange d fs >>= fun x => ok (x.1, x.2) from (bind_pure _).symm]
  refine meets_bind (k := fun r L' => ok (r, L')) fly ?_ fun r L' h he => ⟨r, rfl, he⟩
  rintro _ d' v ⟨y, rfl, cg, _, hy, hd', -, hv⟩
  replace hy := hy.plain (flat_of hd cb (.inl k0))
  obtain ⟨ms, hm, rfl⟩ := hy.brings
  have hm : Road.Fitted D.l ms := fun j => (hm j).imp_left fun ⟨e, u⟩ => ⟨e, (on.parts j e).symm.trans u⟩
  have cut := Road.cut_formed hb hm w (l' := D.l) (given := 0) rfl rfl
  have ec : ((boardAt D.l []).cargo D.l.task ms).common = (ByteBlame.formReply D.l ms []).common :=
    (common_said on ms).trans (by rw [said_plain fun _ u => Bool.noConfusion (unpacked (l := D.l) k0 _ u)]; rfl)
  have cc := cutCommon_formed (given := 0) hb hm w
  rw [← ec] at cut cc
  generalize (boardAt D.l []).cargo D.l.task ms = cg at hy hv cut cc
  let dg := X.toTables.hashed "view" [D.l.digest, cg.common]
  let r := ({ D.l with n := D.l.n + 1, digest := dg } : Link G).common (cutCommon D.l cg.common) ⟨fun _ => [], [], [], [], []⟩ 0 cg.common
  have ev : Computes X.toTables ((RunState.landing (boardAt D.l []) false cg.got).run D)
      (.done (r, r.list), landedOn D cg dg r) := by
    unfold RunState.landing Cargo.got
    simp only [StateT.run_bind, StateT.run_get, pure_bind, unstow_stow]
    rw [if_neg (not_not.2 hy.brings), if_neg (show ¬ (boardAt D.l []).last = true from Bool.false_ne_true)]
    simp only [show D.l.n ≠ 0 by omega, show D.l.n + 1 ≠ 3 by omega, show D.l.n + 1 ≠ 2 by omega, if_false]
    exact Lifted.computes_up (computes_pure _) (Lifted.computes_up (Lifted.computes_hashAt _ _) (Lifted.computes_up (computes_pure _) (computes_pure _)))
  obtain rfl : v = _ := Except.ok.inj (Exit.ok.inj (Prod.mk.inj ((hv (runStateLine D.l.task d)).symm.trans (ev _))).1)
  have ea : (RunState.after m.lists false).run (landedOn D cg dg r) = pure ((), landedOn D cg dg r) := by
    simp only [RunState.after, StateT.run_bind, StateT.run_get, pure_bind]
    rw [if_pos ⟨z, by show D.l.n + 1 ≤ _; split_ifs <;> omega⟩, if_neg (by show ¬ D.l.n + 1 = 4; omega)]; rfl
  simp only [StateT.run_bind, ea, pure_bind, StateT.run_pure]
  refine meets_pure rfl rfl ⟨y, _, rfl, rfl, ⟨hd', rfl, by show D.l.n + 1 = _; omega, z, st, seat, small, hJ _ _ _ _ rest⟩,
    _, _, cg.common, [], _, false, D.l, _, { D.l with n := D.l.n + 1, digest := dg }, ⟨fun _ => [], [], [], [], []⟩, 0,
    cg.common, (show (boardAt D.l []).fields = [f] from hfl) ▸ hy.is, rfl, hfl,
    (cutAt_false ..).trans cut, rfl, ?_, rfl⟩
  show Link.common _ (cutCommon D.l cg.common) _ _ _ = _
  rw [cc]; rfl
theorem boards (hC : Checks t 11) (hb : Road.Batch t) (hJ : Stays J) (i : Party G) :
    Boards t.plan t i 11 role (runStateLine t) X.toTables (OnRunState t J) := by
  obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos (show 0 < t.dealers.length by have := dealers_ge hC.ok hC.task; omega)
  have old := dealers_subset t (List.mem_toFinset.2 hj)
  refine ⟨fun _ D _ h => ?_, fun c _ D _ hc h => ?_, fun c m k _ D _ hc hk h => ?_, fun _ D _ h => ?_⟩
  · exact spec_mono (coins_spec t D.l.n false true) fun _ hfs => meets_weaken
      (boards_one hC hb hJ h (by decide) rfl ⟨j, old, hj⟩ id rfl rfl hfs) (fun _ _ a => a)
      fun _ _ _ ⟨d, x, a, b, c, e⟩ => ⟨d, x, a, b, c, listed1_of hC.ok hC.task hC.new (e.lists (.inl ⟨_, rfl⟩))⟩
  · exact spec_mono (coins_spec t D.l.n false false) fun _ hfs => meets_weaken
      (boards_one hC hb hJ h (by omega) (f := .list [(false, 8)]) (by rcases hc with rfl | rfl <;> rfl) ⟨j, old, hj⟩ id rfl rfl hfs) (fun _ _ a => a)
      fun _ _ _ ⟨d, x, a, b, c, e⟩ => ⟨d, x, a, b, c, listed_of hC.ok hC.task hC.new (e.lists (.inl ⟨_, rfl⟩))⟩
  · have := (fits_plan hC.task hC.new).sized.bounds
    exact spec_mono (summed_spec t D.l.n false k (by omega)) fun _ hfs => meets_weaken
      (boards_one hC hb hJ h (by omega) (f := .sum t.dealers [(false, m)]) (by rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
        ⟨j, old, hj⟩ id rfl rfl (hk ▸ hfs)) (fun _ _ a => a) fun _ _ _ ⟨d, x, a, b, c, _⟩ => ⟨d, x, a, b, c⟩
  · exact spec_mono (gate_spec t D.l.n false hC.zero) fun _ hfs => meets_weaken
      (boards_one hC hb hJ h (by decide) rfl ⟨j, old, (mem_sort _).2 old⟩ id rfl rfl hfs) (fun _ _ a => a)
      fun _ _ _ ⟨d, x, a, b, c, e⟩ => ⟨d, x, a, b, c, gated_of hC.ok hC.task hC.new hC.zero (e.lists (.inr ⟨_, _, _, rfl⟩))⟩
theorem follow_spec (hC : Checks t 11) (hb : Road.Batch t) (hJ : Stays J) {d : Relay} {D : RunState G} (h : OnRunState t J 0 d D)
    {prog : program.Program} {m : Prog} (hp : Prog.Is prog m) (e : m.Closed) (hm : m.products = t.plan.products) (i : Party G)
    (seen : List OpenedRelation) : Meets X.toTables (runStateLine t) endKind (check.follow d prog) ((earlyP role (t.plan.check t i seen 11)).run D)
      (runStateLine t d) fun r d' v => r = .Ok () ∧ v.1 = .done () ∧ OnRunState t J 6 d' v.2 :=
  follow_meets (fits_plan hC.task hC.new).sized (apart_dealers hC.ok hC.task) (boards hC hb hJ i) h (hm ▸ Prog.closed_spec hp e) seen
end Refine.MoulinMajorityFull.Check

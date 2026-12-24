import Refine.MoulinMajorityFull.Proof.CoordinatorPackedAt
import Refine.MoulinMajorityFull.Proof.CoordinatorPackedFields
import Refine.MoulinMajorityFull.Proof.PackedCheckCame
import Refine.MoulinMajorityFull.Proof.PackedCheckTop
open Refine.MoulinMajorityFull.Packed MoulinMajority MoulinMajority.Packed
open moulin_majority_full.coordinator moulin_majority_full.coordinator.Relay.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {d : Relay} {D D₀ : RunState G} {first : link.received.Received} {i : Party G}
open Refine.MoulinMajorityFull.Coordinator.AtRunState' Refine.MoulinMajorityFull.PackedRun
variable [X : MoulinMajority.Rust.Ext]

omit X in
theorem keeps_refl {n} : (views (G := G)).Keeps n D D := ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
omit X in
theorem keeps_late {E E' : RunState G} {n} (a : views.Keeps 12 D E) (b : views.Keeps n E E') (h : 12 ≤ n) : views.Keeps 12 D E' :=
  ⟨b.sid.trans a.sid, fun u => (b.nu (by omega)).trans (a.nu u), fun u => (b.r3 (by omega)).trans (a.r3 u), fun u => (b.word (by omega)).trans (a.word u),
    fun u => (b.told (by omega)).trans (a.told u), fun u => (b.dy (by omega)).trans (a.dy u), fun u => (b.read (by omega)).trans (a.read u)⟩
theorem check_send (z : D₀.l.task.slots ≠ 0) {n fs data f} {m : Outgoing G (PartyState G)} (A : PackedAt D₀ first n d D) (h : 12 ≤ n ∧ n ≤ 17)
    (ef : D₀.l.task.rounds.getD (n - 1) [] = [f]) (na : ¬ Added f) (fi : ∀ kept, List.Forall₂ (FieldIs D₀.l.task (n - 1) kept) (fs : alloc.vec.Vec wire.Field).val [f])
    (th : FieldsThin fs) (hm : m.spread = false ∧ m.step = .other) :
    Check.Lands role (runStateLine D₀.l.task) X.toTables (d.exchange_with fs data) m D (runStateLine D₀.l.task d)
      fun y x' r l s' => PackedAt D₀ first (n + 1) x' s' ∧ views.Keeps n D s' ∧ Check.Came D₀.l.task f y r l := by
  obtain ⟨e, et, -⟩ := id A.1.runState
  have nx : D.l.n = n - 1 := by have := A.1.next; omega
  rw [← et, ← nx] at ef fi
  have hw : Computes X.toTables D.word [] := by
    unfold RunState.word; dsimp only
    rw [if_neg (by simp [A.1.before.attempts]), if_neg (by omega), if_neg (by omega), if_pos (et ▸ z), if_neg (by omega), if_neg (by omega)]
    exact computes_pure _
  obtain ⟨c₀, m₀⟩ := List.exists_mem_of_length_pos (show 0 < fs.val.length by rw [(fi false).length_eq]; simp)
  have bo := (runState_round (dt := data) e A.1.before (by rw [if_neg (et ▸ z)]; omega) (by omega) (ef ▸ fi _) (fun c u => (th c u).2.1) hw
    (by rw [ef]; exact fun k g u a => (na (List.mem_singleton.1 (List.mem_of_getElem? u) ▸ a)).elim)
    (read_of ⟨c₀, m₀, (th _ m₀).2.2⟩ (by
      obtain ⟨S, key, ⟨K, _ | k, v⟩, q⟩ := e.group.batch.form
      · exact (z (by rw [← et, q]; rfl)).elim
      obtain ⟨a, b⟩ := h
      rw [nx, q]; interval_cases n <;> simp [Task.rounds]))).1
  refine meets_weaken (pk_send (whole := true) A.1 (by omega) (by omega) hm bo) (fun _ _ u => u) ?_
  rintro _ d' _ ⟨y, c, r, rfl, la, rfl, A', -⟩
  have kp := keeps_landed X.toTables c A.1.next A.1.past (by omega)
  replace la := la.plain (flat_of e bo.1 (.inr ⟨A.1.before.start, by omega⟩))
  have hfl : D.l.fields = [f] := (if_pos A.1.before.attempts).trans ef
  obtain ⟨ms, hm, ec⟩ := la.brings
  have on : (earlyBoard D []).On D.l := on_early (if_pos A.1.before.attempts).symm rfl
  have ft := fitted_of on hm
  have wf := said_fits on (word_fits e.group.batch A.1.before (by omega) hw) ms
  have cut := ByteBlame.Road.cut_formed e.group.batch ft wf (l' := D.l) (given := 0) rfl rfl
  have cc := cutCommon_formed (given := 0) e.group.batch ft wf
  rw [← common_said on, show (earlyBoard D []).common D.l.task ms = c.common by rw [ec]; rfl] at cut cc
  refine ⟨y, _, rfl, rfl, A.step A' kp (by omega) (by omega), kp,
    _, _, c.common, [], _, false, D.l, _, { D.l with n := D.l.n + 1, digest := X.hashed "view" [D.l.digest, c.common] }, ⟨fun _ => [], [], [], [], []⟩, 0, c.common, by rw [← et, ← ef]; exact la.is, et, hfl,
    (cutAt_false ..).trans cut, et, ?_, rfl⟩
  simp only [landed, cc, show D.l.n ≠ 0 by omega, show D.l.n + 1 ≠ 3 by omega, if_false]
  rfl
theorem runState_pk_checks (ok' : Packed.Ok D₀.l.task) (laws : ring.HeldLaws X) {γ : ℕ → Broadcast G} {c : packed.program.Packed} (A : PackedAt D₀ first 12 d D)
    (h3 : Packed.Test D₀.l.task γ 3) {v vq} (hc : ReadyCheck c D₀.l.task v vq (checked D₀.l.task γ) (Packed.spent D₀.l.task γ) false false) :
    Meets X.toTables (fun z : Relay × packed.program.Packed => runStateLine D₀.l.task z.1) endKind
      (packed.check.check_packed Moulin_majority_fullPrepRunning d c)
      ((earlyP role (Packed.check D₀.l.task i (checked D₀.l.task γ) (Packed.spent D₀.l.task γ))).run D) (runStateLine D₀.l.task d)
      fun r z w => r = .Ok () ∧ w.1 = .done () ∧ PackedAt D₀ first 18 z.1 w.2 ∧ views.Keeps 12 D w.2 ∧ role.own w.2 = role.own D := by
  let At (n : ℕ) (x : Relay) (s : RunState G) : Prop := PackedAt D₀ first n x s ∧ views.Keeps 12 D s
  have hb : ByteBlame.Road.Batch D₀.l.task := A.1.runState.2.1 ▸ A.1.runState.1.group.batch
  have F (n) (h : 12 ≤ n ∧ n ≤ 17) : D₀.l.task.rounds.getD (n - 1) [] = [if n = 12 then .list [(false, 8), (false, 8), (true, 16)]
      else if n = 13 then .sum D₀.l.task.partyList [(false, 16 * (plan D₀.l.task).k1 - 16)] else if n = 15 then .sum D₀.l.task.partyList [(false, 16 * (plan D₀.l.task).k2)]
      else if n = 17 then .echo "gate" D₀.l.task.partyList (holders D₀.l.task true) [(false, 16), (false, 8)] [(false, 24), (false, 8), (true, 16)]
      else .list [(false, 8)]] := by
    obtain ⟨S, key, ⟨K, _ | k, v⟩, q⟩ := hb.form
    · exact (ok'.packed (by rw [q]; rfl)).elim
    obtain ⟨a, b⟩ := h
    rw [q]; interval_cases n <;> rfl
  have one {n x s fs data f} {m : Outgoing G (PartyState G)} (a : At n x s) (h : 12 ≤ n ∧ n ≤ 17) (ef : D₀.l.task.rounds.getD (n - 1) [] = [f]) (na : ¬ Added f)
      (fi : ∀ kept, List.Forall₂ (FieldIs D₀.l.task (n - 1) kept) (fs : alloc.vec.Vec wire.Field).val [f]) (th : FieldsThin fs)
      (hm : m.spread = false ∧ m.step = .other) : Check.Lands role (runStateLine D₀.l.task) X.toTables (x.exchange_with fs data) m s (runStateLine D₀.l.task x)
        fun y x' r l s' => At (n + 1) x' s' ∧ Check.Came D₀.l.task f y r l :=
    meets_weaken (check_send ok'.packed a.1 h ef na fi th hm) (fun _ _ u => u) fun _ _ _ ⟨y, z, u1, u2, u3, u4, u5⟩ =>
      ⟨y, z, u1, u2, ⟨u3, keeps_late a.2 u4 h.1⟩, u5⟩
  have hL : CheckLaws Moulin_majority_fullPrepRunning (runStateLine D₀.l.task) role At D₀.l.task i false :=
    { link := fun _ _ _ _ => ⟨none, rfl, rfl⟩
      group := fun _ x _ a => ⟨x.quorum, rfl, a.1.1.runState.2.1 ▸ a.1.1.runState.1.group.is⟩
      first := fun x s fs data xf a e th _ _ => meets_weaken (one (m := Packed.listSent i _ ∅ xf) a (by decide) (F 12 (by decide)) id (fun k => by have := of_spec e (first_coins_is D₀.l.task (12 - 1) k); exact this) th ⟨rfl, rfl⟩)
        (fun _ _ u => u) fun _ _ _ ⟨y, z, u1, u2, u3, u4⟩ => ⟨y, z, u1, u2, u3, rfl, came_coins1 ok' hb.old.new u4⟩
      coin := fun n x s fs data xf a hn e th _ _ => meets_weaken (one (f := .list [(false, 8)]) (m := Packed.listSent i _ ∅ xf) a (by omega) ((F n (by omega)).trans (by rcases hn with rfl | rfl <;> rfl)) id
        (fun k => by have := of_spec e (coin_is D₀.l.task (n - 1) k); exact this) th ⟨rfl, rfl⟩) (fun _ _ u => u) fun _ _ _ ⟨y, z, u1, u2, u3, u4⟩ => ⟨y, z, u1, u2, u3, rfl, came_listed ok' hb.old.new u4⟩
      sum := fun n x s count len fs data xf a hn ec el e th _ => by
        obtain ⟨-, -, -, -, -, ks, -⟩ := pack_small a.1.1.runState.1.group (a.1.1.runState.2.1 ▸ ok'.packed)
        rw [a.1.1.runState.2.1] at ks
        have big := Code.usize_big
        refine meets_weaken (one (f := .sum D₀.l.task.partyList [(false, len)]) (m := sumSent _ i n len xf) a (by omega) ((F n (by omega)).trans (by rcases hn with rfl | rfl <;> simp_all)) id
          (fun _ => by rw [← ec]; have := of_spec e (summed_is D₀.l.task (n - 1) ‹_› count (by split_ifs at el <;> omega)); exact this) th ⟨rfl, rfl⟩) (fun _ _ u => u)
          fun _ _ _ ⟨y, z, u1, u2, u3, u4⟩ => ⟨y, z, u1, u2, u3, rfl, came_summed u4⟩
      gate := fun x s fs data xf a e th _ _ => meets_weaken (one (m := Packed.listSent i _ _ xf) a (by decide) (F 17 (by decide)) id (fun k => by have := of_spec e (gate_is _ (17 - 1) k ok'.packed); exact this) th ⟨rfl, rfl⟩)
        (fun _ _ u => u) fun _ _ _ ⟨y, z, u1, u2, u3, u4⟩ => ⟨y, z, u1, u2, u3, came_gated ok' hb.old.new u4⟩
      party := fun _ _ _ _ _ e => by simp [prep.Running.link.default] at e
      pads := fun _ _ _ _ _ _ _ _ e => by simp [prep.Running.link.default] at e }
  refine meets_weaken (check_packed_meets ok' laws hL (x := d) (s := D) ⟨A, keeps_refl⟩ nofun hc nofun
    (let L := lists (shaped ok' γ h3); ⟨L.1, L.2⟩)) (fun _ _ u => u) ?_
  exact fun _ _ _ ⟨u1, u2, u3⟩ => ⟨u1, u2, u3.1, u3.2, rfl⟩
end Refine.MoulinMajorityFull.Coordinator

import Coordinator.BatchCode
import Honest.BFollow
/-! The program text follows the batch. -/
namespace Threshold.Moulin.Out.G
open E2E hiding Head PartySlot Job
open E2E.RO Spec Hon L Lang Classical
variable {O : Oracle} {o : Ops} {x : Mixed} {J : Job} {i : Place}
attribute [local irreducible] Hon.coordinator marks JCode.entry call hello

theorem gc_entry (n : Nat) : entryAt n ∈ [Entry.first, .step, .begin, .assist] := by unfold entryAt; split <;> simp
theorem gc_bytes (b : ∀ m j, IsBytes (x.bad m j)) : ∀ n j, IsBytes ((x.run o n).2.1 j) ∧ Seeded ((x.run o n).1 j)
  | 0, j => ⟨iteInduction (fun _ => (start_facts ..).1) fun _ => b _ _, (start_facts o x.c.U x.C j).2.1⟩
  | n + 1, j => by
    have s := (gc_bytes b n j).2
    rw [Mixed.run]
    dsimp only
    by_cases h : Hears x.c.R (n + 1) j
    · rw [if_pos h]; exact ⟨iteInduction (fun _ => (call_facts o _ s (gc_entry n) ..).1) fun _ => b _ _, (call_facts o _ s (gc_entry n) ..).2.1⟩
    · rw [if_neg h]; exact ⟨iteInduction (fun _ => ib_nil) fun _ => b _ _, s⟩
theorem gc_start (T : Tied O o) (ok : x.c.R.Ok) (kb : J.C.hd.kind = .batch) (hd : J.C.hd = x.c.hd) (F : J.Fit O x.c.W o x.c.U)
    (k : ∀ j, Octs 64 (J.C.kem j) ∧ Octs 64 (J.C.hedge j) ∧ J.C.per j < 2 ^ 64) (a : i ∈ x.c.R.places) :
    Tie x.c.W x.c.U o J i (J.start O x.c.W i) (J.C.start o x.c.U i).2 (J.C.start o x.c.U i).1 none := by
  obtain ⟨bi, room, F⟩ := F
  obtain ⟨g1, g2, g3, g4⟩ := F i (hd ▸ a)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 g2
  have lt : i.val < 128 := place_old ok (by rw [show x.c.R.kind = _ from hd ▸ kb]; decide) a
  have en : J.entry i = .batch := by rw [Job.entry, kb]
  have md : ∀ j, J.made O j = ((Kem.keyGen (J.C.kem j)).1, secretOf (Kem.keyGen (J.C.kem j)).2 (J.C.hedge j)) := fun j => by
    obtain ⟨⟨l1, b1⟩, ⟨l2, b2⟩, -⟩ := k j
    have := repJ.make O (J.C.kem j ++ J.C.hedge j) ⟨by rw [List.length_append, l1, l2], ib_app b1 b2⟩
    dsimp only at this
    rw [List.take_left' l1, List.drop_left' l1] at this
    rw [Job.made, this]; rfl
  have ke : J.keys O (128 ≤ i.val) (Fin.ofNat 128 i.val).val = (Kem.keyGen (J.C.kem i)).1 := by
    rw [Job.keys, decide_eq_false (by omega), show Fin.ofNat 256 ((Fin.ofNat 128 i.val).val + if false = true then 128 else 0) = i from
      Fin.ext (by show (i.val % 128 + 0) % 256 = _; omega), md]
  have oc : ∀ nw j, Octs 1568 (J.keys O nw j) := fun nw j => by rw [Job.keys, md]; exact octs_ek
  have A := repJ.start x.c.W x.c.fit O o T (J.own i) (J.other i) (Fin.ofNat 128 i.val) (J.entry i) (J.C.kem i) (J.C.hedge i) (J.keys O (128 ≤ i.val))
    (J.keys O (i.val < 128)) (J.C.file i) y J.a J.b J.inp _ g1 (k i).1 (k i).2.1 ke (fun j _ => oc _ j) (fun j _ => oc _ j) g3 hy bi
    (ib_app (ib_bytesOf (J.C.seed i)) (ib_le 8 (J.C.per i)))
  have kp : ∀ j, keyPlaces ((setup x.c.W x.c.fit).par J.C.hd) j = [] := fun j => by unfold keyPlaces; rw [show (Setup.par _ J.C.hd).kind = _ from kb]
  have ly := length_bytesOf (J.C.seed i)
  have pa : partyAt J.C.hd i = J.partySlot i := by
    rw [partyAt, dif_pos lt, Job.partySlot, (task_facts g4).2.1 en]; exact congrArg _ (Fin.ext (Nat.mod_eq_of_lt lt).symm)
  rw [if_neg (by rw [en]; decide)] at g4
  dsimp only at A
  rw [if_neg (show ¬ J.entry i = .leave by rw [en]; decide), show taskOf _ (Fin.ofNat 128 i.val).val _ _ _ _ _ _ _ = _ from g4] at A
  dsimp only at A
  rw [kp, if_pos ⟨by rw [List.length_append, ly, length_le], room.1, nofun⟩, List.drop_left' ly, num_le, Nat.mod_eq_of_lt (by have := (k i).2.2; omega),
    yAt_bytes, ke, show hello o _ _ _ _ _ _ _ _ _ _ _ = J.C.start o x.c.U i by
      rw [Crew.start, pa]; exact hello_congr rfl (by rw [kp]; nofun)] at A
  have s := start_facts o x.c.U J.C i
  rw [Job.start, hy, md]
  exact tie_of (J := J) (i := i) (x := { store := (.replicate J.a 0, .replicate J.b 0) }) (fl := none) A trivial rfl nofun s.2.1 (s.2.2.trans pa)
theorem gc_close (P : SP) : let r := call o x.c.U P .close [] []; r.2.1.seeds = P.seeds ∧ r.2.1.p = P.p := by
  unfold call Spec.close
  dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl⟩
end Threshold.Moulin.Out.G
namespace Threshold.Moulin.Out
open G Spec Hon
attribute [local irreducible] Hon.coordinator Lang.marks JCode.entry call
/-- **The program text of an honest place follows the batch.** -/
theorem obeys : Obeys := by
  refine ⟨RepJ, repJ, fun O o x J i n T ok kb hd e F k sa b a v => ?_⟩
  have t : ∀ n, ∃ r fl, Tie x.c.W x.c.U o J i (x.partyCode O o J i n) ((x.run o n).1 i) r fl ∧ outOf r = (x.run o n).2.1 i := fun n => by
    induction n with
    | zero => exact ⟨_, _, e ▸ gc_start T ok (e ▸ hd ▸ kb) (e ▸ hd) F (e ▸ k) a, (if_pos v).symm⟩
    | succ n ih =>
      obtain ⟨r, fl, t, -⟩ := ih
      have B := coordinator_bytes o x.c.U x.c.hd x.C.name (n + 1) (x.run o n).2.2.1 sa (fun j _ => (gc_bytes (o := o) b n j).1) i
      rw [Mixed.partyCode, Mixed.run]
      dsimp only
      rw [if_pos v]
      split
      · exact ⟨_, _, t.act T (.tail _ (.tail _ (gc_entry n))) B ib_nil, rfl⟩
      · exact ⟨.quiet, fl, ⟨t.rep, t.clean, rfl, t.file, t.ok, nofun, t.seeded, t.party⟩, rfl⟩
  obtain ⟨r, fl, t, m⟩ := t n
  have c := gc_close (o := o) (x := x) ((x.run o n).1 i)
  have z := tie_of ((repJ.call x.c.W x.c.fit O o T .close (by simp) [] [] _ ib_nil ib_nil).2 _ t.rep) t.clean t.file t.ok
    (fun s u => t.seeded s (c.1 ▸ u)) (c.2.trans t.party)
  exact ⟨z.clean, t.out.trans m, z.out.trans (if_pos v).symm, t.rep⟩
end Threshold.Moulin.Out

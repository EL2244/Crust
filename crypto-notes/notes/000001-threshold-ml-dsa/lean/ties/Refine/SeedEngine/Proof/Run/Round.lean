import Refine.SeedEngine.Proof.Run.Gather
import Refine.SeedEngine.Proof.Run.Padding
import Refine.SeedEngine.Proof.Run.Write
import Refine.SeedEngine.Proof.Run.Seal
/-! # A run: the message of a round -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Proof
variable {r : run.Run} {x : Party}
namespace Write
variable {P : Plan}

theorem cuttable (h : Framed P) {p : ℕ} (hp : p < P.steps.val.length) : Cuttable (step P p) := fun c e => by
  have := (h.steps p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp only [e] at this
  exact ⟨this.1, this.2.2.2.2.1⟩
theorem packed (h : Framed P) {p : ℕ} (hp : p < P.steps.val.length) (e : (step P p).packed.isSome) :
    1 < P.terms.slots.val ∧ (step P p).senders.val = preparers P ∧ (step P p).form.isSome ∧
      ((step P p).kind = .Kept ∨ (step P p).kind = .Open) := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 e
  obtain ⟨-, a, b, d, -, c⟩ := (h.steps p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk
  exact ⟨a, b, d, c⟩
theorem prepares (h : Regular P) {j : ℕ} (hj : j ∈ allTargets P) (hs : 1 < P.terms.slots.val) : (preparers P).testBit j := by
  rw [h.parties.2.2.2 hs h.kind.1, Nat.testBit_two_pow_sub_one]
  simpa using h.target_lt hj

/-- The loop that appends the parts. -/
theorem loop_spec (W : Words64) (h : Framed x.plan) {l : List ℕ} {v : List Vec} {m : run.Mine} (G : Gathered x l v m)
    (hl : ∀ p ∈ l, p < x.plan.steps.val.length ∧ Sends (step x.plan p) x.me)
    (lists out : alloc.vec.Vec U8) (e : lists.val = []) (n : Usize) (hn : n.val = l.length) :
    let bs := List.zipWith (Party.written x.plan) (l.map (step x.plan)) v
    out.val.length + bs.flatten.length < 2 ^ 58 →
    run.Run.places_loop ⟨0#usize, n⟩ x.plan lists m.places m.parts out ⦃ P a o => P = x.plan ∧ bytes o.val = bytes out.val ++ bs.flatten ∧
      bytes a.val = (List.zipWith (fun b p => b.take (ownBytes (step x.plan p) x.me)) bs l).flatten ⦄ := by
  intro bs big
  obtain ⟨p1, p2, p3⟩ := G.parts
  have p0 : m.places.val.length = l.length := by rw [← G.places, nats_length]
  have lb : bs.length = l.length := by simp [bs, p2]
  unfold run.Run.places_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec U8 × alloc.vec.Vec U8) => bytes s.2.val = bytes out.val ++ (bs.take k).flatten ∧
    bytes s.1.val = ((List.zipWith (fun b p => b.take (ownBytes (step x.plan p) x.me)) bs l).take k).flatten ∧
    s.1.val.length ≤ s.2.val.length) _ _ _ _ (by simp) (by simp [e]) ?_ ?_
  · rintro i it it' ⟨a, o⟩ hi e ⟨I1, I2, I3⟩
    dsimp only at I1 I2 I3
    have hi : i.val < l.length := hn ▸ hi
    have lo : o.val.length < 2 ^ 58 := by
      have a1 := congrArg List.length I1
      have a2 := congrArg (fun u => u.flatten.length) (List.take_append_drop i.val bs)
      simp only [List.flatten_append, List.length_append, bytes_length] at a1 a2
      omega
    simp only [run.Run.places_loop.body, e, bind_tc_ok]
    step as ⟨p, hp⟩
    have ep : p.val = l[i.val] := by simp [← G.places, nats, hp]
    obtain ⟨q1, q2⟩ := hl _ (List.getElem_mem hi)
    step with step_at p (ep ▸ q1) as ⟨s, es⟩
    step as ⟨u, hu⟩
    have part := p3 i.val (by omega)
    rw [getElem!_pos l _ hi, getElem!_pos v _ (by omega), ← hu] at part
    rw [es, ep]
    step with write_spec W h.degree (h.sized q1) (cuttable h q1) q2 part o a lo (by omega) as ⟨o', a', e1, e2⟩
    have eb : bs[i.val] = Party.written x.plan (step x.plan l[i.val]) v[i.val] := by simp [bs]
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · rw [e1, I1, List.take_add_one, List.getElem?_eq_getElem (by omega), eb]; simp
    · rw [e2, I2, List.take_add_one, List.getElem?_eq_getElem (by simp; omega), List.getElem_zipWith, eb]; simp
    · have a1 := congrArg List.length e1
      have a2 := congrArg List.length e2
      simp only [List.length_append, bytes_length, List.length_take] at a1 a2
      dsimp only
      omega
  · rintro it it' ⟨a, o⟩ e ⟨I1, I2, -⟩
    simp only [run.Run.places_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by omega)] at I1
    rw [List.take_of_length_le (by simp; omega)] at I2
    exact (spec_ok _).2 ⟨_, rfl, rfl, I1, I2⟩

/-- The own lists stand in the message where ownLists reads them. -/
theorem lists_eq (h : Regular x.plan) (me : x.me ∈ allTargets x.plan) (hd : x.done < rounds x.plan) {v : List Vec} {m : run.Mine}
    (G : Gathered x x.mine v m) {pre : Bytes} (hp : pre.length = bundled x.plan (x.done + 1)) :
    let bs := List.zipWith (Party.written x.plan) (x.mine.map (step x.plan)) v
    let os := (List.zipWith (fun b p => b.take (ownBytes (step x.plan p) x.me)) bs x.mine).flatten
    ownLists x.plan (x.done + 1) x.me (pre ++ bs.flatten) = os ∧
      os.length = ((places x.plan (x.done + 1)).map fun p => ownBytes (step x.plan p) x.me).sum ∧
      pre.length + bs.flatten.length < 2 ^ 44 := by
  intro bs os
  have mem {p} (hp : p ∈ places x.plan (x.done + 1)) := ((h.mem_places (by omega) hd).1 hp).1
  have front : (if (preparers x.plan).testBit x.me then bundled x.plan (x.done + 1) else 0) = pre.length := by
    split
    · exact hp.symm
    · rename_i c
      have one : x.plan.terms.slots.val = 1 := by
        have := h.slots_bounds.1
        by_contra d
        exact c (prepares h me (by omega))
      simp [hp, bundled, bundledFirst, ringBundles, ringBundled, h.bundle_one (r := x.done + 1) (by omega) hd one, ringBytes]
  obtain ⟨p1, p2, p3⟩ := G.parts
  obtain ⟨a, b, c⟩ := heads (fun p => decide (Sends (step x.plan p) x.me ∧ (step x.plan p).packed = none))
    (fun p => if Sends (step x.plan p) x.me then sent (step x.plan p) else 0) (fun p => ownBytes (step x.plan p) x.me)
    (places x.plan (x.done + 1)) (fun p hp => by
      by_cases s : Sends (step x.plan p) x.me
      swap
      · simp [ownBytes, s]
      cases k : (step x.plan p).packed
      · refine ⟨?_, by simp [s]⟩
        simp only [ownBytes, sent, s, k, if_true, Option.isSome_none, Bool.false_eq_true, if_false]
        split
        · rfl
        · rfl
        · rename_i e; simp [size, e, listBytes]
        · omega
      · rcases (packed h (mem hp) (by simp [k])).2.2.2 with e | e <;> simp [ownBytes, sent, k, e]) pre bs (by
      refine List.ext_getElem (by simp [bs, p2, Party.mine]) fun i h1 h2 => ?_
      have hi : i < x.mine.length := by simpa [bs, p2] using h1
      obtain ⟨q1, q2⟩ := List.mem_filter.1 (List.getElem_mem hi)
      obtain ⟨q2, q3⟩ := of_decide_eq_true q2
      have part := has_of_part (p3 i (by omega))
      rw [getElem!_pos x.mine _ hi, getElem!_pos v _ (by omega)] at part
      have := written_length (P := x.plan) (h.sized (mem q1)) (cuttable h (mem q1)) part
      simp only [bs, List.getElem_map, List.getElem_zipWith, this]
      exact (by simp [sent, q2, q3] : size (step x.plan x.mine[i]) =
        if Sends (step x.plan x.mine[i]) x.me then sent (step x.plan x.mine[i]) else 0))
  refine ⟨?_, b, ?_⟩
  · simp only [ownLists, sentBy, front]
    exact a
  · have := h.sentBy_lt (r := x.done + 1) (by omega) hd x.me (List.Sublist.refl _)
    rwa [sentBy, front, ← c] at this

/-- The places gave the message and the state of the machine, or its refusal. -/
def Placed (x : Party) (a : Move Bytes) (o : core.result.Result (alloc.vec.Vec U8) Abort) (r : run.Run) : Prop := match o, a.1 with
  | .Ok u, .ok v => Same u v ∧ v.length < 2 ^ 44 ∧
      a.2.lists.length = ((places x.plan (x.done + 1)).map fun p => ownBytes (step x.plan p) x.me).sum ∧ Core r a.2 ∧
      a.2 = { x with mem := a.2.mem, lists := a.2.lists }
  | .Err e, .error e' => e = e' ∧ a.2 = x ∧ Gather.Left r x
  | _, _ => False
theorem places_core (O : Others) (W : Words64) (h : Regular x.plan) (R : Core r x) (hz : Powers x.plan r.z.val) {k : keys.Keys} (F : Paired k)
    (fit : x.On k) (hd : x.done < rounds x.plan) {a : Move Bytes} (e : x.round k = .ok a) :
    run.Run.places r k ⦃ o r' => Frame r r' ∧ Placed x a o r' ⦄ := by
  have um := umax W
  have rc := h.lengths.2.2.2.2.2.1
  rw [cap_eq] at rc
  have ed := R.view.2.1
  have mem {p} (hp : p ∈ places x.plan (x.done + 1)) := ((h.mem_places (by omega) hd).1 hp).1
  have G0 : Gathered x [] [] ⟨.new Usize, .new terms.Part, 0#u32, 0#usize⟩ := ⟨rfl, ⟨rfl, rfl, fun i h => by simp at h⟩, by simp, by simp⟩
  unfold run.Run.places
  step as ⟨n, hn⟩
  rw [ed] at hn
  unfold Party.round at e
  obtain ⟨⟨need, few⟩, e⟩ := need_bind.1 e
  dsimp only at e need
  split at e
  · rename_i c
    obtain rfl := halts_pure.1 e
    step with gather_all_spec W h R hz hd need few _ G0 as ⟨o, r1, m, f1, hg⟩
    rw [if_pos c] at hg
    obtain ⟨rfl, M⟩ := hg
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    exact (spec_ok _).2 ⟨f1, rfl, rfl, M⟩
  rename_i c
  obtain ⟨parts, ep, e⟩ := draws_bind.1 e
  split at e
  swap
  · cases e
  rename_i cd
  obtain rfl := halts_pure.1 e
  step with gather_all_spec W h R hz hd need few _ G0 as ⟨o, r1, m, f1, hg⟩
  rw [if_neg c] at hg
  obtain ⟨rfl, R1, G⟩ := hg
  obtain ⟨e1, e2, -⟩ := R1.fixed
  replace e1 : r1.plan = x.plan := e1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, rule.ROUND_VIEW, rule.COVERS]
  step as ⟨u⟩
  step as ⟨b, hb⟩
  simp only [hb, if_true, bind_tc_ok]
  step with pad_round_spec W h R.me F fit hd r1.plan.steps.deref (by rw [deref_val, e1]) n hn r1.g R1.view.1 G ep as ⟨m', G'⟩
  rw [e1]
  step with sent_spec W x.plan n r.me h (by omega) (by omega) (R.me_lt32 h) as ⟨c1⟩
  step as ⟨u'⟩
  step as ⟨b', hb'⟩
  simp only [hb', if_true, bind_tc_ok]
  have eg : bytes r1.g.val = x.g := R1.view.1
  have B := fun out => O.bundles W x.plan k r1.store (Gather.cleared x x.mine).mem n r1.g out h (by omega) (by omega)
  simp only [hn, eg] at B
  have there : PackedThere x.plan (Gather.cleared x x.mine).mem (x.done + 1) :=
    fun p hp pk => by
      obtain ⟨a, b, d, -⟩ := packed h (mem hp) pk
      obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 d
      refine ⟨(not_not.1 fun d => c ⟨p, hp, d⟩ : x.Owed p).1 pk, ?_⟩
      rw [hf]
      exact fun w hw => need p hp (by rw [Sends, b]; exact prepares h R.me a) f hf w (List.mem_append_left _ hw)
  step with (B (.with_capacity U8 c1)).2.2 F fit.2.2.1 R1.store there cd.1 cd.2 (by simp) as ⟨o1, ho1⟩
  have ho1 : bytes o1.val = bundles k x.plan x.mem (x.done + 1) x.g := by
    rw [ho1, with_capacity_val]; rfl
  have lf : (bundles k x.plan x.mem (x.done + 1) x.g).length = bundledFirst x.plan (x.done + 1) := (B o1).2.1.1
  have lr : (ringBundleBytes k x.plan x.mem (x.done + 1) x.g).length = ringBundled x.plan (ringBundles x.plan (x.done + 1)) := (B o1).2.1.2
  have small := h.bundledFirst_lt (r := x.done + 1) (by omega) hd
  have ls : r1.store.stars.val.length < 2 ^ 58 := by
    have := Gather.cleared_le (x := x) x.mine
    have : x.mine.length < cap :=
      ((List.length_filter_le _ _).trans (h.places_le (r := x.done + 1) (by omega) hd)).trans_lt h.lengths.2.1
    rw [cap_eq] at this
    rw [R1.store.stars.length_eq]
    omega
  step with (B o1).1 F fit.2.2.1 R1.store there (by rw [← bytes_length, ho1]; omega) ls as ⟨s1, o2, ho2, hs1⟩
  have ho2 : bytes o2.val = bundles k x.plan x.mem (x.done + 1) x.g ++ ringBundleBytes k x.plan x.mem (x.done + 1) x.g := ho1 ▸ ho2
  obtain ⟨l1, l2, l3⟩ := lists_eq h R.me hd G' (pre := bytes o2.val) (by rw [ho2, List.length_append, lf, lr]; rfl)
  rw [bytes_length] at l3
  rw [ho2] at l1
  have C2 {m} (S : Stands x.plan s1 m) : Core { r1 with plan := x.plan, store := s1 } { x with mem := m } :=
    ⟨⟨rfl, R1.fixed.2⟩, R1.view, S, R1.panels, R.me⟩
  refine spec_bind (room_spec W (by exact h) (C2 hs1) hd) fun r2 ⟨f2, _⟩ => ?_
  rw [f2]
  simp only [alloc.vec.Vec.clear, bind_tc_ok]
  step with loop_spec W h G' (fun p hp => ⟨mem (List.mem_filter.1 hp).1, (of_decide_eq_true (List.mem_filter.1 hp).2).1⟩)
    (.new U8) o2 rfl m'.places.len (by simp [← G'.places]) (by omega) as ⟨P, a, o3, eP, h1, h2⟩
  subst eP
  refine ⟨f1.trans (by unfold Frame; rw [← e1]), by rw [Same, h1, ho2], ?_, ?_,
    ⟨⟨rfl, R1.fixed.2⟩, ⟨eg, R1.view.2.1, by rw [h2, l1]⟩, hs1, R1.panels, R.me⟩, rfl⟩
  · rw [← ho2, List.length_append, bytes_length]; exact l3
  · rw [l1, l2]

end Write

theorem round_message [seed_engine.Ext] (O : Others) (W : Words64) (h : Basic x.plan) (R : Runs r x) {k : keys.Keys} (F : Paired k) (fit : x.On k)
    (hd : x.done < rounds x.plan) {a : Move Bytes} (e : x.sealedRound k = .ok a) :
    run.after.Run.round r k ⦃ o r' => Ends Same o { r' with stage := .Sent } (a.1, { a.2 with stage := .Sent }) ⦄ := by
  have um := umax W
  have rc := h.plain.lengths.2.2.2.2.2.1
  rw [cap_eq] at rc
  obtain ⟨⟨u, z⟩, e', rfl⟩ := halts_map.1 e
  clear e
  unfold run.after.Run.round
  step with Write.places_core O W h.plain R.core R.unused.1 F fit hd e' as ⟨o, r', f, g⟩
  cases o <;> cases u <;> simp only [Write.Placed] at g <;>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
  · rename_i out v
    obtain ⟨g1, lo, g2, C, ez⟩ := g
    obtain ⟨m, l, rfl⟩ : ∃ m l, z = { x with mem := m, lists := l } := ⟨_, _, ez⟩
    have ed : r'.done.val = x.done := C.view.2.1
    step as ⟨i⟩
    rw [show r'.plan = x.plan from C.fixed.1]
    step with verdict_in_spec x.plan i as ⟨u, hu⟩
    rw [h.plain.verdictIn_batch h.batch, Option.map_eq_none_iff] at hu
    simp only [hu, bind_tc_ok]
    step with seal_spec W (x := { x with mem := m, lists := l }) h.plain C (by rw [f]; exact R.seals.2.2) F fit hd out
      (by rw [← bytes_length, g1]; omega) as ⟨r2, o2, f2, e2, s2⟩
    rw [show bytes out.val = v from g1] at e2 s2
    refine ⟨e2, ?_⟩
    rw [seal_frame, f2, f]
    exact ⟨R.fixed, ⟨R.view.1, rfl, R.view.2.2.1, R.view.2.2.2.1, C.view.2.2⟩, C.store, R.link, R.claims, R.coins, R.waiting, R.tables,
      C.panels, ⟨R.bounds.1, R.bounds.2.1, nofun, fun _ => ⟨hd, g2⟩⟩, R.unused, R.seals.1, R.seals.2.1, s2⟩
  · obtain ⟨g1, rfl, m, e, C⟩ := g
    have M := R.remains_of f C e
    exact (spec_ok _).2 ⟨g1, M.fixed, M.view, M.publics, M.coins, M.waiting, M.tables, M.panels, M.bounds, M.unused, M.seals⟩

end Refine.SeedEngine.Batch.Proof

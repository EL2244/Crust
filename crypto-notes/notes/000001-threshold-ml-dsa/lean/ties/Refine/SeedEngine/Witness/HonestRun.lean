import Refine.SeedEngine.Witness.HonestSteps
import Refine.SeedEngine.Witness.Dealing
import Refine.SeedEngine.Witness.Panels
import Refine.SeedEngine.Witness.Placed
import Refine.SeedEngine.Proof.Honest
/-! # A whole honest run on the plan flat -/
noncomputable section
namespace Refine.SeedEngine.Batch.Witness
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Common (Bytes)
variable {aes : Cipher} {setup : Bytes} {seed : ℕ → Bytes} {k : ℕ → keys.Keys} {id : Bytes} (A : Agree flat.terms setup seed k)

theorem holder_in {j : ℕ} (hj : j ∈ allTargets flat) : j ∈ members 31 ∧ j < flat.terms.n.val := by revert j; decide +kernel
include A
theorem typed {g j d L x} (hj : j ∈ allTargets flat) (h : At (table aes setup seed k id) (k j) id g j d L x) : Typed flat x.mem := by
  refine ⟨fun w hw t => ?_, fun w hw t => ?_, fun u hu t => ?_, fun p _ t => absurd (congrFun h.bare.2.2.1 p) t⟩
  · rw [h.covers.points w t]; exact (table_shares aes id A hw).2.1 j (holder_in hj).1
  · rw [h.covers.values w t]; exact (table_shares aes id A hw).1
  · have : ∀ u < flat.publics.val.length, u < 2 ∧ (shown flat u).ring = .Bit ∧ (shown flat u).count.val = 70000 := by decide +kernel
    rw [h.covers.publics u t, (this u hu).2.1, (this u hu).2.2]
    have lt := (this u hu).1
    have := (table_bits aes id A (w := 4 + 2 * u) (by omega)).1.sub flat_deg (.inl rfl) (table_bits aes id A (w := 3 + 2 * u) (by omega)).1
    obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
    all_goals exact this

theorem table_typed : Typed flat (table aes setup seed k id).mem := by
  refine ⟨fun w hw _ => (table_shares aes id A hw).1.up flat_deg, fun w hw _ => (table_shares aes id A hw).1, fun u hu _ => ?_,
    fun p _ t => absurd rfl t⟩
  have : ∀ u < flat.publics.val.length, u < 2 ∧ (shown flat u).ring = .Bit ∧ (shown flat u).count.val = 70000 := by decide +kernel
  rw [(this u hu).2.1, (this u hu).2.2]
  have lt := (this u hu).1
  have := (table_bits aes id A (w := 4 + 2 * u) (by omega)).1.sub flat_deg (.inl rfl) (table_bits aes id A (w := 3 + 2 * u) (by omega)).1
  obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
  all_goals exact this

/-- The state of a run after round d. -/
def Stage (aes : Cipher) (T : Table) (k : ℕ → keys.Keys) (id : Bytes) (d : ℕ) (L : List ℕ) : Prop := ∃ x c, Going aes flat k T x c ∧
  c.next = some (d + 1) ∧ ∀ j ∈ allTargets flat, At T (k j) id c.g j d L (x j) ∧ (x j).stage = .Ready ∧ (x j).claims = [] ∧
    (0 < d → (x j).coins.isSome)

theorem next_stage {d : ℕ} (hd : d < 2) {L L' : List ℕ} (h : Stage aes (table aes setup seed k id) k id d L)
    (hL : ∀ p ∈ places flat (d + 1), ∀ w ∈ (step flat p).mask.toList.map (·.val) ++ (step flat p).form.elim [] reads, w ∈ L)
    (hL' : 3 + 2 * d ∈ L ∧ ∀ w ∈ L', w = 4 + 2 * d ∨ w ∈ L ∧ w ≠ 3 + 2 * d ∧ w ≠ 4 + 2 * d) : Stage aes (table aes setup seed k id) k id (d + 1) L' := by
  obtain ⟨x, c, go, nx, h⟩ := h
  have : Nonempty Party := ⟨x 0⟩
  have rd : rounds flat = 2 := by decide +kernel
  have crews : ∀ j ∈ allTargets flat, (k j).crews.val = [] := fun j hj => by
    have F := A.fit j (holder_in hj).2
    have := F.1.crews
    rw [F.2.1] at this
    simpa [coversOf, covers, nats, show flat.terms.slots.val = 1 by decide +kernel] using this
  have st : ∀ d < 2, places flat (d + 1) = [d] ∧ (step flat d).kind = .Kept ∧ (step flat d).ring = .Bit ∧ (step flat d).count.val = 70000 ∧
      (step flat d).slot.val = 0 ∧ (step flat d).senders.val = 14 ∧ (step flat d).voids = none ∧
      (∃ a ∈ (step flat d).mask, a.val = 3 + 2 * d) ∧ (∃ o ∈ (step flat d).out, o.val = 4 + 2 * d) ∧ (∃ u ∈ (step flat d).public, u.val = d) ∧
      (∃ f ∈ (step flat d).form, (f.linear = none ∧ f.star = none) ∧ f.products.val.map (fun p => (p.1.val, p.2.val)) = [(4 * d, 1 + d)]) ∧
      ∀ w ∈ (step flat d).mask.toList.map (·.val) ++ (step flat d).form.elim [] formWires, w < 7 := by decide +kernel
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, ⟨a, s7, ea⟩, ⟨o, s8, eo⟩, ⟨u, s9, eu⟩, ⟨f, s10, f1, f2⟩, s11⟩ := st d hd
  rw [Option.mem_def] at s7 s8 s9 s10
  choose! z z1 z2 z3 z4 _ using fun j (hj : j ∈ allTargets flat) => prepares (h j hj).1 (h j hj).2.1 (h j hj).2.2.1 (by omega)
  choose! m x' sent using fun j (hj : j ∈ allTargets flat) => sends (aes := aes) (z2 j hj) (z3 j hj) hd (crews j hj) hL
  have S : Sending aes flat k (d + 1) c.g z x' m := ⟨flat_fields, ⟨_, _, A⟩, fun j hj => ⟨(z2 j hj).fixed.1,
    by rw [(z2 j hj).fixed.2.2.2.2.2], (z2 j hj).fixed.2.2.2.2.1, z3 j hj, typed A hj (z2 j hj)⟩, sent⟩
  obtain ⟨reply, c', e, r1, r2, -, r4⟩ := roundPasses_holds aes flat k _ _ z x' m c.publics S (by omega)
  have b (w) (hw : w < 7) := table_bits aes id A hw
  have val : (table aes setup seed k id).shown flat d = (table aes setup seed k id).publics d := by
    obtain ⟨p, ep⟩ : ∃ p, f.products.val = [p] := List.length_eq_one_iff.1 (by simpa using congrArg List.length f2)
    simp only [ep, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at f2
    simp only [Table.shown, s1, masked, s10, s7, Option.elim, flat_fields.pointsAt (show d < _ from hd.trans_le (by decide +kernel)), evaluate, ep, f1.1, f1.2, List.foldl_cons, List.foldl_nil, f2.1, f2.2, s2, s3, ea]
    rw [(((b (4 * d) (by omega)).1.mul flat_deg (.inl rfl) (b (1 + d) (by omega)).1).has.2).zero_add]
    obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
    all_goals rfl
  have shows := repliesShow_holds aes flat k _ _ z x' m _ _ reply c' S (by omega) (fun j hj => (z2 j hj).covers) (fun p hp _ => by
    obtain rfl : p = d := by simpa [s0] using hp
    refine ⟨fun w hw => ?_, 2, by rw [s5]; decide +kernel, by decide +kernel, by rw [s10]; exact fun _ => by decide +kernel⟩
    rw [s2, s3, s4, s5]
    exact (b w (s11 w hw)).subset (by decide +kernel)) r1 0 (by simp [s0]) (.inl (.inl (by simp [s0, s1])))
  have each : ∀ j ∈ allTargets flat, ∃ y, (x' j).take aes (k j) (reply j) = .ok (.ok (), y) ∧
      At (table aes setup seed k id) (k j) id c'.g j (d + 1) L' y ∧ y.stage = .Ready ∧ y.claims = [] ∧ y.coins.isSome := fun j hj => by
    obtain ⟨⟨e1, e2, on, e3, e4, e5⟩, ⟨b1, b2, b3⟩, cov, th⟩ := z2 j hj
    obtain ⟨y, y1, y2⟩ := S.round hj (by omega)
    obtain ⟨-, -, -, parts, -, -, y3⟩ := Party.round_ok (e1 ▸ flat_fields) (by rw [e1, e5]; omega) y1
    rw [no_drops (by omega), y3] at y2
    have op := shows j hj fun ⟨t, ht⟩ => by simp [s0, s1] at ht
    obtain ⟨q, t1, t2⟩ := takes (aes := aes) (y := x' j) (by rw [y2]; exact e1 ▸ flat_fields.unguarded) (by rw [y2]; exact on) (by rw [y2]) (by rw [y2]; exact b1)
      (by rw [y2]; exact z4 j hj (by omega)) (reply j)
    obtain ⟨g1, g2, g3⟩ := r4 j hj q t1
    have ok := g3.resolve_right fun c => c.2 (z4 j hj (by omega))
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := t2 ok
    have p1 : (x' j).plan = flat := by rw [y2]; exact e1
    have p2 : (x' j).me = j := by rw [y2]; exact e2
    have p3 : (x' j).done = d := by rw [y2]; exact e5
    have p4 : (x' j).mem.points = (z j).mem.points := by rw [y2]; simp
    have cov' : (table aes setup seed k id).Covers j (x' j).mem := by
      have := (keepsTable_holds aes (k j) (z j) (table aes setup seed k id) (e1 ▸ flat_fields) (by rw [e1, e2]; exact hj)
        (by rw [e2]; exact cov)).2.2.1 _ (z3 j hj)
        (by rw [e1, e5]; omega) (sent j hj)
      rwa [e2] at this
    simp only [s0, List.getElem!_cons_zero, val] at op
    have mem : q.2.mem = Party.shows flat d ((table aes setup seed k id).publics d, .none) (x' j).mem := by
      simp [a6, Party.afterReply, p1, p3, s0, op]
    refine ⟨q.2, by rw [t1, ← ok], ⟨⟨a1.trans p1, a2.trans p2, a3, by rw [a4, y2]; exact e3, g1, g2⟩, ⟨a7, by rw [a8, y2]; exact b2, ?_⟩, ?_,
      fun w hw => ?_⟩, a5, a9, a10⟩
    · rw [mem]
      simp only [Party.shows, s7, s8, s9, reduceCtorEq, if_false]
      split <;> rw [y2] <;> exact ⟨funext fun p => by simp [b3.1], b3.2⟩
    · have := (keepsTable_holds aes (k j) (x' j) (table aes setup seed k id) (p1 ▸ flat_fields) (by rw [p1, p2]; exact hj)
        (by rw [p2]; exact cov')).2.2.2 _ q (by rw [y2]) t1 ?_
      · rwa [p2] at this
      · rw [p1, p2, p3, s0]
        intro i hi e' he
        obtain rfl : i = 0 := by simpa using hi
        obtain rfl := Option.some.inj (op.symm.trans he)
        simp only [Table.Takes, List.getElem!_cons_zero, s6, s7, s8, s9, Option.mem_def, Option.some.injEq, forall_eq', ea, eo, eu]
        refine ⟨?_, trivial, nofun⟩
        obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
        all_goals rfl
    · rcases hL'.2 w hw with rfl | ⟨c1, c2, c3⟩
      · rw [mem, ← eo, shows_out s7 s8 (flat_fields.also _), p4, ea, cov.points _ (th _ hL'.1)]
        have := (b (4 + 2 * d) (by omega)).1.sub flat_deg (.inl rfl) (b (3 + 2 * d) (by omega)).1
        refine (((b (3 + 2 * d) (by omega)).2.1 j (holder_in hj).1).add flat_deg (.inr rfl) (.up flat_deg ?_)).there
        obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
        all_goals exact this
      · rw [mem]
        simp only [Party.shows, s7, s8, s9, reduceCtorEq, if_false, ea, eo, flat_fields.also, List.foldl_nil]
        split <;> simp only [Function.update_of_ne c3, Function.update_of_ne c2, p4] <;> exact th w c1
  choose! y y1 y2 y3 y4 y5 using each
  have ec : c = ⟨c.g, some (d + 1), c.publics⟩ := by rw [← nx]
  exact ⟨y, c', .round x c z x' y m reply c' _ go (fun j hj => ⟨z1 j hj, (z2 j hj).covers⟩) S (by omega) (ec ▸ r1)
    fun j hj => ⟨y1 j hj, (y2 j hj).covers⟩, r2, fun j hj => ⟨y2 j hj, y3 j hj, y4 j hj, fun _ => y5 j hj⟩⟩

omit A
theorem drawn_there {P : Plan} {k s rid z w} (h : (∃ r a, (node P w).op = .Drawn r a ∧ (region P r.val).stream = s) ∨ (z.points w).There) :
    ((drawn aes P k s rid z).points w).There := by
  have all (G n a b x y) : (total aes k rid G n a b x y).There := by unfold total; dsimp only; split <;> simp [Vec.There]
  simp only [drawn, drawnOn]
  rcases h with ⟨r, a, o1, o2⟩ | h
  · simp only [o1, o2, if_true, all]
  · split
    · split
      · exact all _ _ _ _ _ _
      · exact h
    · split
      · exact all _ _ _ _ _ _
      · exact h
    · exact h
theorem first_wires : ∀ w ∈ [0, 1, 2, 3, 5], (∃ r a, (node flat w).op = .Drawn r a ∧ (region flat r.val).stream = .Source) ∨
    ∃ r a, (node flat w).op = .Drawn r a ∧ (region flat r.val).stream = .Mask := by decide +kernel
/-- All targets join one request. -/
theorem first_stage (aes : Cipher) : ∃ setup seed k id, Agree flat.terms setup seed k ∧ (∀ j, (k j).«seal» = none) ∧
    Stage aes (table aes setup seed k id) k id 0 [0, 1, 2, 3, 5] := by
  obtain ⟨k, n, A, hn, hp⟩ := agree flat.terms flat_ok.plain.terms
  let q : name.Request := ⟨n, n, flat.parties.preparers, flat.parties.outsiders, .new U8, v (List.replicate 5 n)⟩
  have tg : targets q = members 31 := by
    show members flat.parties.preparers.val ∪ members flat.parties.outsiders.val = _
    decide +kernel
  have sl : q.salts.val = List.replicate 5 n := by simp [q, v]
  have ad : ∀ j ∈ allTargets flat, Admits q (k j) ⟨n, n, n, none⟩ ∧ flat.terms = (k j).terms ∧ flat.parties.preparers = q.preparers ∧
      flat.parties.outsiders = q.outsiders ∧ printOf (k j) = saltPrint ⟨n, n, n, none⟩ ∧ GuardedAs flat (k j) := fun j hj => by
    obtain ⟨F, e1, e2, -⟩ := A.fit j (holder_in hj).2
    refine ⟨⟨⟨rfl, rfl, (hn j (holder_in hj).2).symm, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, e1.symm, rfl, rfl, printOf_plain F.plain, .inl F.plain⟩
    · show Disjoint (members flat.parties.preparers.val) (members flat.parties.outsiders.val)
      decide +kernel
    · rw [tg, e1]; decide +kernel
    · rw [tg, e2]; exact (holder_in hj).1
    · rw [e1]
      show _ ≤ (members flat.parties.preparers.val).card
      decide +kernel
    · rw [tg, sl]; simp only [List.length_replicate]; decide +kernel
    · have : ∀ j ∈ allTargets flat, ((members 31).filter (· < j)).card < 5 := by decide +kernel
      rw [sl, place, tg, e2, List.getElem?_replicate, if_pos (this j hj)]
  have st : ∀ j, ∃ x m, j ∈ allTargets flat → start (k j) ⟨n, n, n, none⟩ q [] flat = .ok (x, m) ∧ x.plan = flat ∧ x.me = j ∧ x.On (k j) ∧
      x.rid = rid q [] ∧ x.g = rid q [] ∧ x.done = 0 ∧ x.stage = .Joined ∧ x.link = none ∧ x.claims = [] ∧ x.mem = empty ∧
      x.kept.length = 32 ∧ x.waiting = (List.range (rounds flat + 1)).map (waitsAt flat) := fun j =>
    ⟨_, _, fun hj => ⟨if_pos (ad j hj), rfl, (A.fit j (holder_in hj).2).2.2.1, ⟨rfl, rfl, (ad j hj).2.1.symm, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      List.foldlRecOn (motive := fun b : Bytes => b.length = 32) _ _ (by simp) fun b hb a _ => by simp [xorBytes, hb, joinMac, Refine.Mldsa.read],
      rfl⟩⟩
  choose x m st using st
  have wt : ∀ r, waitsAt flat r = [] := fun r => List.filter_eq_nil_iff.2 fun w hw => by
    have : ∀ w < flat.nodes.val.length, (∃ r a, (node flat w).op = .Drawn r a) ∨ (node flat w).op = .Shown := by decide +kernel
    rcases this w (List.mem_range.1 hw) with ⟨r, a, e⟩ | e <;> simp [e, Local]
  have each : ∀ j ∈ allTargets flat, let y := { x j with
      stage := .Ready, mem := drawn aes flat (k j) .Mask (rid q []) (drawn aes flat (k j) .Source (rid q []) empty) }
      (x j).take aes (k j) (x j).kept = .ok (.ok (), y) ∧
      At (table aes _ (fun _ => List.replicate 32 0) k (rid q [])) (k j) (rid q []) (rid q []) j 0 [0, 1, 2, 3, 5] y := fun j hj => by
    obtain ⟨-, e1, e2, on, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := st j hj
    have me := (A.fit j (holder_in hj).2).2.2.1
    refine ⟨?_, ⟨e1, e2, on, e3, e4, e5⟩, ⟨e7, fun i => ?_, rfl, rfl⟩, ?_, fun w hw => ?_⟩
    · rw [Party.take, if_pos ⟨on, e6⟩, Party.joined, if_neg (not_not.2 e10), if_neg (not_not.2 rfl)]
      simp only [e1, e3, e9, show flat.link.isSome = false from rfl, Bool.false_eq_true, if_false]
      rfl
    · simp only [e11, List.getElem!_eq_getElem?_getD, List.getElem?_map, funext wt]
      cases (List.range _)[i]? <;> rfl
    · have D := fun s => table_draws aes (setup := bytes n.val) (seed := fun _ => List.replicate 32 0) (rid q []) me s
      have step (s) (z : Mem) (h : (table aes (bytes n.val) (fun _ => List.replicate 32 0) k (rid q [])).Covers j z) :
          (table aes (bytes n.val) (fun _ => List.replicate 32 0) k (rid q [])).Covers j (drawn aes flat (k j) s (rid q []) z) :=
        ⟨fun w t => (D s z w).1.elim (fun e => e.trans (h.points w (e ▸ t))) fun e => e.trans (by rw [me]),
          fun w t => (D s z w).2.elim (fun e => e.trans (h.values w (e ▸ t))) fun e => e, h.publics⟩
      exact step _ _ (step _ _ ⟨fun _ t => absurd rfl t, fun _ t => absurd rfl t, fun _ t => absurd rfl t⟩)
    · exact (first_wires w hw).elim (fun o => drawn_there (.inr (drawn_there (.inl o)))) fun o => drawn_there (.inl o)
  exact ⟨_, _, k, _, A, hp, _, ⟨rid q [], some 1, fun _ => .none⟩,
    .join (fun _ => ⟨n, n, n, none⟩) q [] x m _ _ (fun j hj => ⟨(st j hj).1, (each j hj).1⟩) fun j hj => (each j hj).2.covers, rfl,
    fun j hj => ⟨(each j hj).2, rfl, (st j hj).2.2.2.2.2.2.2.2.2.1, nofun⟩⟩

/-- **The premises of BatchPasses can be met**, by a run of four preparers and an outsider through two rounds of products. -/
theorem batch_met (aes : Cipher) : ∃ (k : ℕ → keys.Keys) (T : Table) (x : ℕ → Party) (c : Coordinator) (z x' : ℕ → Party) (m : ℕ → Bytes),
    RunOk flat ∧ Placed flat ∧ T.Sound flat ∧ Going aes flat k T x c ∧
    (∀ j ∈ allTargets flat, (x j).prepare = .ok (.ok (), z j) ∧ T.Covers j (z j).mem ∧ T.Covers j ((z j).withBlinds aes (k j)).mem ∧
      ∀ y ∈ (z j).link, ∑ s ∈ Finset.range flat.terms.slots.val, gapOf flat y T.mem s = 0) ∧
    Sending aes flat k (rounds flat + 1) c.g z x' m ∧ rounds flat = 2 ∧ Typed flat T.mem ∧ (∀ j, (k j).«seal» = none) ∧
    ∃ id L, ∀ j ∈ allTargets flat, At T (k j) id c.g j 2 L (z j) ∧ ((z j).Prepares → (z j).claims.length = 1) := by
  obtain ⟨setup, seed, k, id, A, hp, h⟩ := first_stage aes
  obtain ⟨x, c, go, -, h⟩ := next_stage A (d := 1) (L' := [0, 1, 2, 4, 6]) (by omega)
    (next_stage A (d := 0) (L' := [0, 1, 2, 4, 5]) (by omega) h (by decide +kernel) (by decide)) (by decide +kernel) (by decide)
  have : Nonempty Party := ⟨x 0⟩
  have rd : rounds flat = 2 := by decide +kernel
  choose! z z1 z2 z3 _ z5 using fun j (hj : j ∈ allTargets flat) =>
    prepares (h j hj).1 (h j hj).2.1 (h j hj).2.2.1 fun _ => ⟨(h j hj).2.2.2 (by omega), rfl⟩
  choose! m x' sent using fun j (hj : j ∈ allTargets flat) => sends_last (aes := aes) (z2 j hj) (z3 j hj) (z5 j hj rfl)
  refine ⟨k, _, x, c, z, x', m, flat_ok, placed_met flat (by simp [plans]), table_sound aes id A, go, fun j hj => ⟨z1 j hj, (z2 j hj).covers, ?_,
    by rw [(z2 j hj).bare.1]; nofun⟩, ⟨flat_fields, ⟨_, _, A⟩, fun j hj => ⟨(z2 j hj).fixed.1,
      by rw [(z2 j hj).fixed.2.2.2.2.2, rd], (z2 j hj).fixed.2.2.2.2.1, z3 j hj, typed A hj (z2 j hj)⟩, sent⟩, rd, table_typed A, hp, _, _,
      fun j hj => ⟨z2 j hj, z5 j hj rfl⟩⟩
  obtain ⟨⟨e1, e2, on, e3, -⟩, -, cov, -⟩ := z2 j hj
  have := (keepsTable_holds aes (k j) (z j) (table aes setup seed k id) (e1 ▸ flat_fields) (by rw [e1, e2]; exact hj)
        (by rw [e2]; exact cov)).1 .Blind on.1
    (by rw [e1, e3]; exact table_draws aes id (on.1.trans e2) _)
  rwa [e2] at this
theorem claims_hold {P : Plan} {T : Table} (h : T.Sound P) : ClaimsHold P T.mem := fun f hf i hi => by
  intro L _ _
  have := h.rows f hf
  split <;> rename_i r <;> simp only [r, if_true, if_false] at this <;> exact this i hi
theorem batchMet_holds : BatchMet := fun aes => by
  obtain ⟨k, T, x, c, z, x', m, a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := batch_met aes
  have mem : flat ∈ plans := by simp [plans]
  exact ⟨flat, k, T, x, c, z, x', m, a1, a2, a3, a4, a5, a6, a7, by decide +kernel, (rules_met flat mem).2.1, panels_met flat mem,
    dealing_met.1 flat mem, ⟨a3.shared, a3.spread, a8⟩, claims_hold a3, rfl⟩

end Refine.SeedEngine.Batch.Witness

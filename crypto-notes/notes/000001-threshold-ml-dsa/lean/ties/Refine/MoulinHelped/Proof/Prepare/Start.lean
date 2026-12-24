import Refine.MoulinHelped.Proof.Batch.Plain
import Refine.MoulinHelped.Proof.Committee.Batch
import Refine.MoulinHelped.Proof.Packed.All
import Refine.MoulinHelped.Proof.Prepare.Follows
import Refine.MoulinHelped.Proof.Prepare.Send
open Common Refine.Moulin MoulinHelped
/-! # The start of a batch, its two programs, and the disclosure -/
noncomputable section
namespace Refine.Helped.Prep
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ
variable {G : Setup} {X : Tables} {role : Role} {P : Type} {inst : prepare.Program P} {s : prepare.Prepare P} {H : Here G} {key : KeyInfo}
  {t : MoulinHelped.Task G} {At : P → Here G → EarlyRest G → Prop}

/-- The state in which the first message of a batch has left. -/
structure First (role : Role) (key : KeyInfo) (H : Here G) : Prop where
  (batch : IsBatch H.l.task key) (n : H.l.n = 0) (start : H.l.start = 0) (attempts : H.l.attempts = 0) (left : H.l.runBelow.isLeft) (past : H.past = [])
  (lists : H.lists = false) (spread : H.spread = false) (handed : H.handed = 0) (long : H.l.fast = false)
  seeds : H.seeds.length = (if H.l.party ∈ H.l.task.rounders then H.l.task.candidates else 0) ∧ ∀ y ∈ H.seeds, y.length = 64
  (nonce : role ≠ .follower → H.l.nonce.length = 64) (keyed : role = .live → H.Keyed)
/-- The batch has sent its first message. -/
def Begun (X : Tables) (role : Role) (key : KeyInfo) (At : P → Here G → EarlyRest G → Prop) (k : fips.PublicKey) (s : prepare.Prepare P) (H : Here G) : Prop :=
  s.key = k ∧ (show alloc.vec.Vec U8 from s.draw).val = [] ∧
    (∃ p, s.stage = .Early p ∧ At p H fun _ _ => afterFirst H.l.task H.l.party) ∧ Waiting' X role key s.early H

theorem flatten_length {sd : List Bytes} (h : ∀ y ∈ sd, y.length = 64) : sd.flatten.length = 64 * sd.length := by
  rw [List.length_flatten, List.map_congr_left h]; simp [Nat.mul_comm]
theorem commitments_spec (seeds nonce : Slice U8) (number : Array U8 2#usize) {sd : List Bytes} (e : bytes seeds.val = sd.flatten)
    (h : ∀ y ∈ sd, y.length = 64) (hl : sd.length ≤ 64) : prepare.seed_commitments (X := X.ext) seeds nonce number ⦃ r =>
      bytes (show alloc.vec.Vec U8 from r).val = sd.zipIdx.flatMap fun (x, c) => (X.gOf "seed" [x, bytes nonce.val, bytes number.val, le 2 c]).read 0 192 ⦄ := by
  have := usize_big; have kv := key_val
  have len : seeds.val.length = 64 * sd.length := by rw [← bytes_length, e, flatten_length h]
  unfold prepare.seed_commitments prepare.seed_commitments_loop
  simp only [empty_eq, bind_tc_ok]
  step as ⟨n, en⟩
  have en : n.val = sd.length := by rw [en, kv]; simp [len]
  refine index_loop _ (fun k (v : alloc.vec.Vec U8) => bytes v.val = (sd.take k).zipIdx.flatMap fun (x, c) =>
    (X.gOf "seed" [x, bytes nonce.val, bytes number.val, le 2 c]).read 0 192) _ _ _ _ (by simp) rfl (fun c it it' v hc e' I => ?_) fun it it' v e' I => ?_
  · simp only [prepare.seed_commitments_loop.body, e', bind_tc_ok, Std.lift]
    have lc : c.val < sd.length := by omega
    step as ⟨a, ea⟩; step as ⟨b, eb⟩; step as ⟨d, ed⟩; step as ⟨y, ey⟩
    have ey : bytes y.val = sd[c.val] := by
      rw [ey, ea, ed, eb, kv, blockAt_slice, e, ← List.flatMap_id]; exact blockAt_flat (f := id) h _ lc
    refine spec_bind (Audit.seed_commitment_spec X y nonce number c (by omega)) fun z ez => ?_
    have lv : v.val.length = 192 * c.val := by
      rw [← bytes_length, I, length_flat (n := 192) fun _ _ => by simp [Stream.read]]; simp; omega
    refine spec_bind (Code.secret_extend_spec _ _ (by simp; omega)) fun v' ev => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [show v'.val = _ from ev, bytes_append, I, List.take_succ_eq_append_getElem lc, List.zipIdx_append, List.flatMap_append]
    simp [ez, ey, Nat.min_eq_left lc.le]
  · simp only [prepare.seed_commitments_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [en, List.take_length] at I⟩
theorem cands_spec {c : committee.Task} {parts} (hc : BatchTaskIs c t parts) : rounding.candidates c ⦃ r => r.val = t.candidates ⦄ := by
  have := hc.group.sound.attempts_le; have := hc.group.sound.audits_le; have := hc.attempts; have := hc.audits; have := usize_big
  unfold rounding.candidates
  step as ⟨r, e⟩
  rw [Task.candidates]; omega
/-- The new state, and the first message. -/
theorem new_spec (hP : Programs X role t inst.new inst.step inst.outputs At) (ht : H.l.task = t) (F : First role key H) {c : committee.Task}
    (hc : BatchTaskIs c H.l.task H.l.parts) {ch : channel.Channel} (hch : ChannelIs role (keysStand role H) 0 ch H) (k : fips.PublicKey)
    {nonce : Slice U8} (hn : role ≠ .follower → bytes nonce.val = H.l.nonce) {seeds : alloc.vec.Vec U8}
    (hs : bytes seeds.val = if role = .follower then [] else H.seeds.flatten) :
    prepare.Prepare.new (X := X.ext) inst c ch k nonce seeds ⦃ z => Begun X role key At k z.1 H ∧ (show alloc.vec.Vec U64 from z.1.share).val = [] ∧
      (show alloc.vec.Vec U32 from z.1.share_q).val = [] ∧ bytes z.2.val = sentAt X role H H.l.last ⦄ := by
  have T := hc.group.sound
  have cn := F.batch.cands T
  have lock : 0 < lockAt H.l.task := by unfold lockAt; split <;> omega
  obtain ⟨-, -, f0, -⟩ := rounds_facts F.batch 0 lock
  have fs : H.l.fields = [.nonces, .octets (H.l.task.rounders.sort (· ≤ ·))] := by rw [Link.fields, if_pos F.attempts, F.n]; exact f0 rfl
  have sl : H.seeds.length ≤ 64 := by rw [F.seeds.1]; split <;> omega
  have cm : channel.COMMITMENT.val = 192 := by unfold channel.COMMITMENT; rfl
  have := usize_big
  unfold prepare.Prepare.new
  simp only [Moulin.secret_deref, bind_tc_ok, Moulin.secret_new, empty_eq, to_vec_eq, hc.unsealed, Bool.false_eq_true, if_false,
    rounding.Audit.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  refine spec_bind (Pₘ := fun a : Array U8 2#usize => role ≠ .follower → bytes a.val = le 2 (H.l.task.number H.l.party)) ?_ fun a ha => ?_
  · by_cases r : role = .follower
    exacts [spec_mono (hc.group.number_any _) fun _ _ u => absurd r u, spec_mono (hc.group.number_spec hch.member (hch.me_eq r)) fun _ e _ => e]
  refine spec_bind (commitments_spec (X := X) _ nonce a (sd := if role = .follower then [] else H.seeds) (by rw [deref_val, hs]; split <;> rfl)
    (by split; exacts [nofun, F.seeds.2]) (by split; exacts [by simp, sl])) fun cm' ec => ?_
  refine spec_bind (nonces_spec (l := H.l) hc.group) fun f hf => spec_bind (single_spec _ _) fun ⟨fields, entries⟩ ⟨g1, g2⟩ => ?_
  refine spec_bind (hP.new c _ (ht ▸ hc)) fun p hp => spec_bind (Audit.new_spec T c hc.params hc.group.f _) fun d ⟨_, _, hd⟩ => ?_
  dsimp only at g1 g2
  unfold prepare.committed_seeds
  simp only [LawfulMonad.bind_assoc, Std.lift, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (cands_spec hc) fun i ei => ?_
  step as ⟨i1, e1⟩
  step as ⟨v, ev⟩
  refine spec_bind (hc.group.rounders_spec F.batch.new) fun r er => spec_bind (plain_spec (l := H.l) (f := .octets (H.l.task.rounders.sort (· ≤ ·))) hc.group rfl rfl
    (by rw [deref_val]; exact er) fun _ _ => .cons (by simp only [F.n, if_true]; show OctetsIs _ _; simpa [e1, ei, cm] using ev) .nil) fun f1 hf1 =>
    spec_bind (push_eq _ _ (by simp [g1])) fun fields2 q1 => spec_bind (push_eq _ _ (by simp [g2])) fun entries2 q2 => ?_
  have mi : MessageIs X role H H.l.last (fields2, entries2) := by
    refine ⟨by rw [FieldsAre, fs, q1, g1]; exact .cons hf (.cons hf1 .nil), ?_⟩
    rw [fs, q2, g2]
    refine .cons (fun r _ => hn r) (.cons (fun r _ => ?_) .nil)
    rw [ec, if_neg r, hn r, ha r]; simp only [Here.entryAt, F.n, if_true]
  have nt (f) (m : f ∈ H.l.fields) : ¬ isTagged f := by rw [fs] at m; simp at m; rcases m with rfl | rfl <;> simp [isTagged]
  have fl : Flies role H := ⟨roundOk_session T F.attempts (.inl F.batch.new), fun _ ⟨f, m, u⟩ => absurd u (nt f m), fun f m u => absurd u (nt f m),
    fun _ w x m => by rw [fs] at m; simp at m⟩
  refine spec_bind (hch.send_spec fl (fun r f m hm _ => ?_) mi) fun ⟨v, ch'⟩ ⟨u1, u2⟩ => (spec_ok _).2 ?_
  · rw [fs] at m; simp at m
    rcases m with rfl | rfl
    · simpa [Here.entryAt, entryShape, routeOf, shapeSize] using F.nonce r
    · simp only [Here.entryAt, entryShape, F.n, if_true, routeOf, reduceCtorEq, if_false, shapeSize]
      rw [length_flat (n := 192) fun _ _ => by simp [Stream.read], List.length_zipIdx, F.seeds.1, if_pos ((mem_sort _).1 hm)]; simp
  dsimp only at u2; subst u2
  have z := F.n
  exact ⟨⟨rfl, rfl, ⟨p, rfl, ht ▸ hp H ht F.n F.handed⟩, ⟨⟨hc.batch, hc.group, hc.attempts, hc.extra, hc.audits, hc.params, hc.few, hc.parts, rfl⟩,
    hc.params, ⟨F.start, F.attempts, F.left, by rw [F.past, F.n]; rfl⟩, hs, F.seeds, fun u => absurd z u, by omega, hd, fun u => absurd z u, F.keyed,
    by omega, by omega, F.long⟩, F.batch, hch.fields _ _, ⟨mi, by rw [fs]; simp⟩, fl, fun _ => back_of_quiet X F.lists, F.spread, z ▸ lock⟩, rfl, rfl, u1⟩

theorem read_split (u : MoulinHelped.Stream) (a n : ℕ) : u.read a (64 * n) = ((List.range n).map fun c => u.read (a + 64 * c) 64).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ← ih, Nat.mul_succ]
    simp only [Stream.read, List.range_add, List.map_append, List.map_map, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, Function.comp_def, Nat.add_assoc]
theorem _root_.Refine.Helped.HoldsIn.take' {F : Type} {I : field.Scalar F} {b : Bool} {L : Laws I (modulus b)} {l : List F} {n m : ℕ} {z : MoulinMajority.Vals}
    (h : HoldsIn L b l n z) (hm : m ≤ n) : HoldsIn L b (l.take m) m z := by
  obtain ⟨g, e⟩ := holdsIn_iff.1 h
  exact holdsIn_iff.2 ⟨fun a ha => g a (List.mem_of_mem_take ha), by rw [List.map_take, e, ← List.map_take, List.take_range, Nat.min_eq_left hm]⟩
/-- The start of a party on its share. -/
theorem start_on_spec (hG : Laid G) {S K} (hP : Programs X .live (.batch S key K) inst.new inst.step inst.outputs At) {share : committee.Share} {j y x}
    (hs : ShareIs X share j key y x) (hj : j ∈ S) {c : committee.Task}
    (hc : TaskIs c (.batch S key K : MoulinHelped.Task G) (taskParts X y [] x.view (.batch S key K : MoulinHelped.Task G))) (seed : Array U8 64#usize) {l : Line}
    (hl : Given none 2 [seed] l) : prepare.Prepare.start_on (X := X.ext) inst share c seed ⦃ r =>
      let H := begun X { share := x.share, keys := fun i => x.keys (G.point i) } l.host j (.batch S key K) (taskParts X y [] x.view (.batch S key K : MoulinHelped.Task G))
      ∃ s v, r = .Ok (s, v) ∧ Begun X .live key At share.public.key s H ∧ PointsP .live (show alloc.vec.Vec U64 from s.share).val 2944 x.share ∧
        PointsQ .live (show alloc.vec.Vec U32 from s.share_q).val 1280 x.share ∧ bytes v.val = H.messageAt X {} ⦄ := by
  generalize eH : begun X { share := x.share, keys := fun i => x.keys (G.point i) } l.host j (.batch S key K) (taskParts X y [] x.view (.batch S key K : MoulinHelped.Task G)) = H
  have hg := hc.group; have T := hg.sound
  have hb : IsBatch (.batch S key K : MoulinHelped.Task G) key := ⟨S, K, rfl⟩
  have cn := hb.cands T; have tr := hb.attempts T
  have hm : j ∈ partyList (.batch S key K : MoulinHelped.Task G) := mem_partiesOf.2 (.inl hj)
  have lt := placeOf_lt hm
  have := usize_big; have kv := key_val
  have src : X.gOf "source" [bytes seed.val, [], le 8 suite.FOR_BATCH.val] = l.host.source X := by
    rw [Host.source, hl.2.2.2.2 0 (by simp), hl.2.2.2.1, ofFn_fixed _ _ (by simp)]; unfold suite.FOR_BATCH; rfl
  have u0 : (if (Task.batch S key K : MoulinHelped.Task G).attempts = 0 then l.host.later.source X else l.host.source X) = l.host.source X := if_neg (by omega)
  have e1 : H.l.task = .batch S key K := eH ▸ rfl
  have e2 : H.l.party = j := eH ▸ rfl
  have e3 : H.l.nonce = (l.host.source X).read 0 64 := by rw [← eH, ← u0]; rfl
  have e4 : H.seeds = (List.range (if j ∈ (Task.batch S key K : MoulinHelped.Task G).rounders then (Task.batch S key K : MoulinHelped.Task G).candidates else 0)).map fun c =>
      (l.host.source X).read (64 + 64 * c) 64 := by rw [← eH, ← u0]; rfl
  have e5 : H.keys = fun i => x.keys (G.point i) := eH ▸ rfl
  have ne (i) : H.keys i ≠ [] := fun e => by have := hs.sized (G.point i); rw [e5] at e; rw [show x.keys _ = [] from e] at this; cases this
  have F : First .live key H := ⟨e1 ▸ hb, eH ▸ rfl, eH ▸ rfl, eH ▸ rfl, eH ▸ rfl, eH ▸ rfl, eH ▸ rfl, eH ▸ rfl, eH ▸ rfl, eH ▸ rfl,
    by rw [e4, e1, e2]; simp [Stream.read], fun _ => by simp [e3, Stream.read], fun _ i _ _ => ne i⟩
  unfold prepare.Prepare.start_on
  refine spec_bind (place_of_spec hg _) fun me ⟨hme, _⟩ => spec_bind hg.size_spec fun n hn => ?_
  have hme := hme j hj hs.index.symm
  rw [if_pos (by scalar_tac)]
  refine spec_bind (suits_spec X hG hs.shared hc) ?_
  rintro _ rfl
  simp only [require_eq, if_true, branch_ok, bind_tc_ok]
  refine spec_bind (hg.rounders_spec rfl) fun v ev => spec_bind (has_spec _ _) fun b eb => ?_
  rw [deref_val, ev, hme, placeOf_mem hm, mem_sort] at eb
  refine spec_bind (Pₘ := fun r : Usize => r.val = if j ∈ (Task.batch S key K : MoulinHelped.Task G).rounders then (Task.batch S key K : MoulinHelped.Task G).candidates else 0) ?_
    fun count ec => spec_bind (source_spec X seed _) fun st hst => ?_
  · split
    · next u => rw [if_pos (eb.1 u)]; exact cands_spec (hc.batchTask)
    · next u => rw [if_neg (mt eb.2 u)]; exact (spec_ok _).2 rfl
  have c64 : count.val ≤ 64 := by rw [ec]; split <;> omega
  rw [src] at hst
  step as ⟨i1, h1⟩
  step as ⟨z, hz⟩
  simp only [Moulin.secret_new, Moulin.secret_deref_mut, Moulin.secret_deref, bind_tc_ok, Std.lift, group_clone, Fips.key_clone]
  refine spec_bind (hst.at.bytes 64#usize (by simp)) fun ⟨nonce, st1⟩ ⟨q1, q2⟩ => ?_
  simp only [Std.uncurry_apply_pair, alloc.vec.Vec.deref_mut]
  have lz : z.slice.val.length = 64 * count.val := by show z.val.length = _; rw [hz]; simp [h1, kv]
  refine spec_bind (q2.fill _ (by rw [lz]; simp; omega)) fun ⟨_, sd⟩ ⟨q3, _⟩ => spec_bind (placed_spec X hG hs hg rfl) fun ks hk => ?_
  obtain ⟨k1, k2⟩ := hk H.keys (fun i _ => by rw [e5]) (by simp [Task.receivers]) j
  refine spec_bind (new_live (H := H) (e1 ▸ hg) (e1 ▸ e2 ▸ hm) (e1 ▸ e2 ▸ hme) ⟨F.n, F.start⟩ (e1 ▸ k1) (e1 ▸ e2 ▸ k2) fun e => absurd e (ne _))
    fun ch ⟨hch, _⟩ => spec_bind (new_spec hP e1 F (by rw [e1, ← eH]; exact hc.batchTask) (by simpa [keysStand, F.n] using hch) _
      (fun _ => by rw [e3]; simpa using q1) (by rw [if_neg nofun, e4, ← ec, ← read_split, ← lz]; exact q3))
      fun ⟨party, m⟩ ⟨B, _, _, msg⟩ => ?_
  have lp : (show alloc.vec.Vec U64 from share.mod_p).val.length = 5912 := by simpa using congrArg List.length hs.modP
  have lq : (show alloc.vec.Vec U32 from share.mod_q).val.length = 2608 := by simpa using congrArg List.length hs.modQ
  have sh : committee.SHARE.val = 2944 := by unfold committee.SHARE; rfl
  simp only [Std.uncurry_apply_pair]
  step as ⟨a, ea⟩
  refine spec_bind (to_vec' _ (fun _ => rfl) _) fun a' ea' => ?_
  simp only [Steer.LEN_L_eq, bind_tc_ok]
  step as ⟨b', eb'⟩
  refine spec_bind (to_vec' _ (fun _ => rfl) _) fun b'' eb'' => (spec_ok _).2 ⟨_, _, rfl, B, ?_, ?_, by rw [msg, ← eH]; rfl⟩
  · show HoldsP a'.val _ _
    rw [ea', ea, List.slice, List.drop_zero, sh]
    have a : HoldsIn fpLaws false (show alloc.vec.Vec U64 from share.mod_p).val 5912 x.share := holdsIn_p.2 hs.modP
    exact holdsIn_p.1 (HoldsIn.take' (b := false) (L := fpLaws) a (show 2944 ≤ 5912 by omega))
  · show HoldsQ b''.val _ _
    rw [eb'', eb', List.slice, List.drop_zero]
    have a : HoldsIn fqLaws true (show alloc.vec.Vec U32 from share.mod_q).val 2608 x.share := holdsIn_q.2 hs.modQ
    exact holdsIn_q.1 (HoldsIn.take' (b := true) (L := fqLaws) a (show 1280 ≤ 2608 by omega))
/-- The start on the bytes of a task. -/
theorem start_spec (hG : Laid G) (hw : System.Platform.numBits = 64) {share : committee.Share} {j y x} (hs : ShareIs (G := G) X share j key y x)
    (task : Slice U8) (seed : Array U8 64#usize) :
    (∀ S K {At}, Programs X .live (.batch S key K : MoulinHelped.Task G) (either X).new (either X).step (either X).outputs At → (Task.batch S key K : MoulinHelped.Task G).Ok → j ∈ S →
      bytes task.val = encode (taskParts X y [] x.view (.batch S key K : MoulinHelped.Task G)) → ∀ l, Given none 2 [seed] l →
      moulin_helped.deposit.Prepare.start (X := X.ext) share task seed ⦃ r =>
        let H := begun X { share := x.share, keys := fun i => x.keys (G.point i) } l.host j (.batch S key K) (taskParts X y [] x.view (.batch S key K : MoulinHelped.Task G))
        ∃ s v, r = .Ok (s, v) ∧ Begun X .live key At share.public.key s H ∧ PointsP .live (show alloc.vec.Vec U64 from s.share).val 2944 x.share ∧
          PointsQ .live (show alloc.vec.Vec U32 from s.share_q).val 1280 x.share ∧ bytes v.val = H.messageAt X {} ⦄) ∧
    ((∀ S K, ¬ ((Task.batch S key K : MoulinHelped.Task G).Ok ∧ j ∈ S ∧ bytes task.val = encode (taskParts X y [] x.view (.batch S key K : MoulinHelped.Task G)))) →
      moulin_helped.deposit.Prepare.start (X := X.ext) share task seed ⦃ r => r = .Err .Task ⦄) := by
  obtain ⟨w1, w2⟩ := Own.ShareIs.whole X hG hs
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (Own.whole_spec share w2)
  obtain rfl := hb.2 w1
  unfold moulin_helped.deposit.Prepare.start
  simp only [eb, bind_tc_ok, require_eq, if_true, branch_ok]
  refine ⟨fun S K At hP a b e l hl => spec_bind (Own.read_batch_spec X hw hG hs.shared task) fun o ⟨yes, _⟩ => ?_,
    fun no => spec_bind (Own.read_batch_spec X hw hG hs.shared task) fun o ⟨yes, some'⟩ => ?_⟩
  · obtain ⟨c, rfl, hc⟩ := yes S K ⟨a, e⟩
    refine spec_bind (start_on_spec hG hP hs b hc seed hl) ?_
    rintro _ ⟨s, v, rfl, q⟩
    simp only [branch_ok, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, v, rfl, q⟩
  cases o with
  | none => exact (spec_ok _).2 rfl
  | some c =>
  obtain ⟨S, K, a⟩ := some' rfl
  obtain ⟨_, ⟨⟩, hc⟩ := yes S K a
  unfold prepare.Prepare.start_on
  simp only [LawfulMonad.bind_assoc]
  refine spec_bind (place_of_spec hc.group _) fun me ⟨_, hme⟩ => spec_bind hc.group.size_spec fun n hn => ?_
  have := hme fun i hi e => no S K ⟨a.1, (point_injOn hG.ok key.committee (a.1.1 hi) (by simp [Setup.members, hs.home]) (e.trans hs.index) : i = j) ▸ hi, a.2⟩
  rw [if_neg (by simp only [partyList, Task.receiverList, Task.receivers, sort_empty, List.append_nil] at hn; scalar_tac)]
  simp only [bind_tc_ok, require_eq, Bool.false_eq_true, if_false, branch_err, residual_err, spec_ok]
/-- The follower of party i. -/
theorem follow_spec (hP : Programs X .follower t inst.new inst.step inst.outputs At) (hb : IsBatch t key) {c : committee.Task} {parts}
    (hc : BatchTaskIs c t parts) (k : fips.PublicKey) {i} (hi : i ∈ t.parties) : prepare.Prepare.follow (X := X.ext) inst c k ⦃ s => ∃ H,
      Begun X .follower key At k s H ∧ (show alloc.vec.Vec U64 from s.share).val = [] ∧ (show alloc.vec.Vec U32 from s.share_q).val = [] ∧
      H.l = (Here.begin i t parts).l ⦄ := by
  let H : Here G := { Here.begin i t parts with seeds := List.replicate (if i ∈ t.rounders then t.candidates else 0) (List.replicate 64 0) }
  have F : First .follower key H := ⟨hb, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨List.length_replicate, fun y m => by
    rw [List.eq_of_mem_replicate m]; simp⟩, fun u => absurd rfl u, nofun⟩
  unfold prepare.Prepare.follow
  simp only [task_clone, group_clone, Fips.key_clone, bind_tc_ok, Std.lift, Moulin.secret_new]
  exact spec_bind (follower_spec (H := H) hc.group (mem_partiesOf.2 (.inl hi)) ⟨rfl, rfl⟩) fun ch ⟨hch, _⟩ => spec_bind (new_spec hP rfl F hc
    ⟨hch.group, hch.member, hch.me, hch.session, hch.view, hch.round, hch.small, hch.keys, hch.own, fun u => absurd rfl u,
      fun _ => hch.erased (.inl rfl), hch.tail⟩ k (fun u => absurd rfl u) rfl) fun ⟨p, _⟩ ⟨B, a, b, _⟩ => (spec_ok _).2 ⟨H, B, a, b, rfl⟩
/-- The replay of party i on its nonce and on what it disclosed. -/
theorem replay_spec' (hP : Programs X .replay t inst.new inst.step inst.outputs At) (hb : IsBatch t key) {c : committee.Task} {parts}
    (hc : BatchTaskIs c t parts) (k : fips.PublicKey) {i} (hi : i ∈ t.parties) {place : Usize} (hp : place.val = placeOf t i) {nonce seeds keys : Slice U8}
    {sd : List Bytes} {runs : Party G → Bytes} (h1 : nonce.val.length = 64) (h2 : bytes seeds.val = sd.flatten)
    (h3 : sd.length = if i ∈ t.rounders then t.candidates else 0) (h4 : ∀ y ∈ sd, y.length = 64) (h5 : bytes keys.val = (t.partners i).flatMap runs)
    (h6 : ∀ j ∈ t.partners i, (runs j).length = 64) : prepare.Prepare.replay (X := X.ext) inst c k place nonce seeds keys ⦃ s => ∃ H,
      Begun X .replay key At k s H ∧ (show alloc.vec.Vec U64 from s.share).val = [] ∧ (show alloc.vec.Vec U32 from s.share_q).val = [] ∧
      H.l = { (Here.begin i t parts).l with nonce := bytes nonce.val } ∧ H.seeds = sd ∧ H.runs = runs ∧ H.handed = 0 ⦄ := by
  let H : Here G := { Here.begin i t parts with l := { (Here.begin i t parts).l with nonce := bytes nonce.val }, seeds := sd, runs := runs }
  have F : First .replay key H := ⟨hb, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨h3, h4⟩, fun _ => (bytes_length _).trans h1, nofun⟩
  unfold prepare.Prepare.replay
  simp only [task_clone, group_clone, Fips.key_clone, bind_tc_ok, Std.lift, Moulin.secret_new, to_vec_eq]
  exact spec_bind (replay_spec (H := H) hc.group (mem_partiesOf.2 (.inl hi)) hp ⟨rfl, rfl⟩ (by rw [← bytes_length, h5, length_flat h6]; exact le_rfl)
    fun n hn => by rw [h5]; exact (blockAt_flat h6 n hn).symm) fun ch ⟨hch, _⟩ => spec_bind (new_spec hP rfl F hc hch k (fun _ => rfl) h2)
      fun ⟨p, _⟩ ⟨B, a, b, _⟩ => (spec_ok _).2 ⟨H, B, a, b, rfl, rfl, rfl, rfl⟩

/-- A program inside the sum of the two. -/
theorem Goes.lift {Q : Type} {A : Q → Here G → EarlyRest G → Prop} {out : Q → Result prepare.Outputs} (c : Q → prepare.Either)
    (e : ∀ q, (either X).outputs (c q) = out q) {f r q} (h : Goes X role A out H f (r, q)) :
    Goes X role (fun p H k => ∃ q, p = c q ∧ A q H k) (either X).outputs H f (r, c q) := by
  cases f with
  | send s k =>
    simp only [Goes] at h ⊢
    split_ifs at h ⊢
    · rw [show prepare.Either.Insts.Moulin_majorityPrepareProgram.outputs (c q) = out q from e q]; exact h
    · obtain ⟨m, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
      exact ⟨m, a1, a2, a3, a4, a5, a6, a7, q, rfl, a8⟩
  | ask x => exact nomatch x
  | _ => exact h
theorem either_programs (X : Tables) (role : Role) (T : Sound t) (hb : IsBatch t key) :
    ∃ At, Programs X role t (either X).new (either X).step (either X).outputs At ∧ ∀ p H k, At p H k → H.l.n < lockAt t := by
  obtain ⟨S, K, et⟩ := hb
  by_cases k0 : t.slots = 0
  · obtain ⟨A, hA, b⟩ := Plain.plain_programs X role (Plain.isPlain T et k0)
    refine ⟨fun p H k => ∃ q, p = .Plain q ∧ A q H k, ⟨fun c parts hc => ?_, by rintro _ H k ⟨q, rfl, a⟩; exact hA.bound q H k a, ?_⟩,
      by rintro _ H k ⟨q, rfl, a⟩; rw [lockAt, if_pos k0]; exact b q H k a⟩
    · show prepare.Either.Insts.Moulin_majorityPrepareProgram.new c ⦃ _ ⦄
      unfold prepare.Either.Insts.Moulin_majorityPrepareProgram.new
      rw [if_pos (show c.group.k = 0#usize from UScalar.eq_of_val_eq (hc.group.k.trans k0))]
      exact spec_bind (hA.new c parts hc) fun q hq => (spec_ok _).2 fun H a b c => ⟨q, rfl, hq H a b c⟩
    · rintro _ H k e d x common H' ⟨q, rfl, a⟩ L Tk E
      exact spec_bind (hA.step q H k e d x common H' a L Tk E) fun ⟨r, q'⟩ h => (spec_ok _).2 (Goes.lift .Plain (fun _ => rfl) h)
  · have hA := Packed.programs X role t k0
    refine ⟨fun p H k => ∃ q, p = .Packed q ∧ Packed.At role t q H k, ⟨fun c parts hc => ?_, by rintro _ H k ⟨q, rfl, a⟩; exact hA.bound q H k a, ?_⟩,
      by rintro _ H k ⟨q, rfl, a⟩; rw [lockAt, if_neg k0]; exact (hA.bound q H k a).2⟩
    · show prepare.Either.Insts.Moulin_majorityPrepareProgram.new c ⦃ _ ⦄
      unfold prepare.Either.Insts.Moulin_majorityPrepareProgram.new
      rw [if_neg fun u => k0 (hc.group.k.symm.trans (congrArg (·.val) u))]
      exact spec_bind (hA.new c parts hc) fun q hq => (spec_ok _).2 fun H a b c => ⟨q, rfl, hq H a b c⟩
    · rintro _ H k e d x common H' ⟨q, rfl, a⟩ L Tk E
      exact spec_bind (hA.step q H k e d x common H' a L Tk E) fun ⟨r, q'⟩ h => (spec_ok _).2 (Goes.lift .Packed (fun _ => rfl) h)

/-- Between the first reply and the commit point a party discloses its seeds and session keys. -/
theorem disclose_early (h : Waiting' X .live key s.early H) {p} (hs : s.stage = .Early p) : prepare.Prepare.disclose inst s ⦃ r =>
    r.map (bytes ·.val) = if H.l.n = 0 then none else some (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs) ⦄ := by
  have rd := h.ch.round; have st := h.early.1
  unfold prepare.Prepare.disclose prepare.Prepare.is_early
  simp only [hs, bind_tc_ok, if_true]
  by_cases c : H.l.n = 0
  · rw [if_pos (by scalar_tac), if_pos c]; exact (spec_ok _).2 rfl
  rw [if_neg (by scalar_tac), if_neg c]
  have ch : ChannelIs .live true 0 s.early.ch H := by simpa [keysStand, c] using h.ch
  have T := ch.group.sound; have cn := h.batch.cands T; have := T.max
  have sd : bytes (show alloc.vec.Vec U8 from s.early.seeds).val = H.seeds.flatten := h.seeds
  simp only [Moulin.secret_deref, Moulin.secret_new, to_vec_eq, bind_tc_ok]
  refine spec_bind ch.session_keys_spec fun ks ek => ?_
  rw [if_pos ⟨nofun, rfl⟩] at ek
  have l1 := congrArg List.length sd; have l2 := congrArg List.length ek
  have l3 : (H.l.task.partners H.l.party).length ≤ 256 := (T.partners_nodup.1.subperm partners_sub).length_le.trans T.size_le
  have l4 : H.seeds.length ≤ 64 := by rw [h.seedsSized.1]; split <;> omega
  rw [bytes_length, flatten_length h.seedsSized.2] at l1
  rw [bytes_length, length_flat fun j hj => ch.runs_length nofun hj] at l2
  refine spec_bind (Code.secret_extend_spec _ _ (by simp only [deref_val, vec_mk_val]; erw [l1, l2]; omega)) fun v ev => (spec_ok _).2 ?_
  simp [show v.val = _ from ev, sd, ek]
theorem disclose_late (hs : ¬ s.stage matches .Early _) : prepare.Prepare.disclose inst s = ok none := by
  unfold prepare.Prepare.disclose prepare.Prepare.is_early
  cases e : s.stage <;> simp_all
end Refine.Helped.Prep

import Refine.ChainBoard.Witness
import Refine.ChainBoard.Witness.Steps
import Refine.ChainBoard.Proof.Boards
import Refine.ChainBoard.Proof.FormWrite
import Refine.ChainBoard.Proof.FormRead
import Refine.Seed.Witness

/-! # The run on the translated code -/

noncomputable section
namespace Refine.ChainBoard.Witness

open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_prepared Finset Spec Rust Proof
open Refine.Seed (dig SetupOk)
open Refine.Seed.Witness (standIn zero)

/-! ## Stand-ins -/

abbrev outside (accept : Bool) (base : varve_keys.Ext) : chain_prepared.Ext where
  toVarveKeys := { base with
    hash_part _ := zero _, hash_post _ _ _ := zero _, hash_node _ _ := zero _, hash_leaf _ _ _ := zero _
    hash_root _ _ := zero _, hash_capsules _ := zero _, hash_shown _ _ := zero _
    ext_sign _ _ _ _ := ok none, ext_verify _ _ _ _ := ok accept }
  hash_head _ := zero _
  hash_bundle _ := zero _
  hash_signing _ := zero _
  hash_secret _ := zero _

def values (accept : Bool) : Calls where
  part _ := 0
  post _ _ _ := 0
  sign _ _ _ _ := none
  verify _ _ _ _ := accept
  node _ _ := 0
  leaf _ _ _ := 0
  root _ _ := 0
  capsules _ := 0
  shown _ _ := 0

theorem dig_repeat (x : U8) : dig (Array.repeat 48#usize x) = fun _ => .ofNat 256 x.val := by
  funext i
  have : x.val < 256 := by scalar_tac
  apply Fin.ext
  have e : (Array.repeat 48#usize x).val[i.val]! = x := by
    rw [Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos (show i.val < (48#usize).val from i.isLt)]; rfl
  simp only [dig, e, byte_val, Fin.val_ofNat, Nat.mod_eq_of_lt this]

theorem dig_zero : dig (Array.repeat 48#usize 0#u8) = 0 := dig_repeat _

theorem calls_are (accept base) : @CallsAre (outside accept base).toVarveKeys (values accept) := by
  have z : zero 48#usize ⦃ d => dig d = 0 ⦄ := ret dig_zero
  exact ⟨⟨fun _ => z, fun _ _ _ => z, fun _ _ _ _ _ => ret rfl, fun _ _ _ _ _ => ret rfl⟩,
    ⟨fun _ _ => z, fun _ _ _ => z, fun _ _ => z, fun _ => z⟩, fun _ _ => z⟩

@[simp] theorem vec_val {T : Type} (l : List T) (h) : (vec l h).val = l := by simp [vec]
theorem slice_val {T : Type} (l : List T) (h) : (vec l h).slice.val = l := vec_val l h

def four (vk : mldsa.verify.PublicKey) : varve.setup.Setup :=
  ⟨.repeat _ 0#u8, 4#usize, 1#usize, 3#usize, ⟨1#usize, 0#usize, 1#usize, 1#usize, 1#usize, false⟩,
    ⟨vec [1#u16, 2#u16, 3#u16, 4#u16], vec [vk, vk, vk, vk]⟩, vec []⟩

theorem four_set {vk} (h : Refine.Seed.Log.PublicOk vk) : SetUp (four vk) :=
  ⟨by simp [SetupOk, Refine.Seed.PlanOk, four], by simp [four, alloc.vec.Vec.length], by simp [four, h]⟩

theorem signed_four (vk accept) (j : ℕ) (c m s) : Refine.Seed.Log.signedBy (values accept).toCalls (four vk).keys j c m s =
    (accept && decide (j ∈ Steps.all)) := by
  rcases j with _ | _ | _ | _ | _ | j <;>
    simp [Refine.Seed.Log.signedBy, four, values, nats, Steps.all, List.idxOf?, List.findIdx?_cons]

theorem cover_nats : nats cover.val = List.replicate 96 0 ++ 15 :: List.replicate 496 0 := by
  rw [cover, slice_val]; decide +kernel

theorem proof_nats : nats proof.val = [1, 2, 3].flatMap fun j => j :: List.replicate 3309 0 := by
  rw [proof, slice_val]
  simp only [nats, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_replicate, List.map_nil]
  rfl

theorem head_reads (vk) (b : List U8) (h1 : b.length = 545) (h2 : nats (b.take 48) = List.replicate 48 0)
    (h3 : Refine.Seed.setOf b 96 = [1, 2, 3, 4]) (h4 : Refine.Seed.setOf b 112 = [])
    (h5 : (Refine.Seed.unpack12 (nats ((b.drop 128).take 369)) 246).isSome) : (Refine.Seed.headOf (four vk) b).isSome := by
  unfold Refine.Seed.headOf
  simp only [h1, h2, h3, h4]
  rw [if_pos, Option.isSome_map]
  · exact h5
  · exact ⟨trivial, (by decide +kernel : List.replicate 48 0 = nats (Array.repeat 48#usize 0#u8).val),
      (by decide : ∀ x ∈ [1, 2, 3, 4], x ≤ 4), by simp, (by decide : 3 ≤ 4), (if_pos (by decide +kernel :
        (List.range' 1 4).filter (· ∉ [1, 2, 3, 4]) = [])).symm⟩

theorem sized (vk) (c : Bytes) (h : c = List.replicate 96 0 ++ 15 :: List.replicate 496 0) :
    ((rulesOf (four vk) (values true)).tableSize 0 c).isSome := by
  show (tableSize (four vk) (values true).toDigests 0 c).isSome
  unfold tableSize
  dsimp only
  rw [if_pos ⟨by rw [h]; decide +kernel, rfl⟩, Option.isSome_map]
  apply head_reads <;> rw [h] <;> decide +kernel

theorem proves (vk step root) : Proves (four vk) (values true).toCalls step root (nats proof.val) := by
  refine ⟨by rw [proof_nats]; show _ = 3 * 3310; decide +kernel,
    by rw [proof_nats]; show List.IsChain _ (0 :: (List.range 3).map _); decide +kernel, fun k (hk : k < 3) => ?_⟩
  rw [signed_four, proof_nats]
  interval_cases k <;> decide +kernel

theorem small (vk) : Steps.Small (rulesOf (four vk) (values true)) 0 (nats cover.val) (nats proof.val) where
  n := rfl
  f := rfl
  t := rfl
  keys := rfl
  plain := by simp [rulesOf, maxPart]
  part := by simp only [rulesOf, maxPart, if_true]; omega
  head step := by simp only [rulesOf, maxHead]; omega
  signs e h x hx := by
    have := h x hx
    rw [signed_four]
    simp only [Steps.all, Bool.true_and, decide_eq_true_eq, mem_insert, mem_singleton]
    omega
  size := sized vk _ cover_nats
  signed := proves vk _ _
  other h := absurd (congrFun h 0) (by decide)
  keyed := proves vk _ _

/-! ## Blocks as the specification reads them -/

theorem sets : parties 0#u128 = ∅ ∧ parties 1#u128 = {1} ∧ parties 2#u128 = {2} ∧ parties 14#u128 = {2, 3, 4} ∧
    parties 15#u128 = Steps.all ∧ parties 31#u128 = {1, 2, 3, 4, 5} := by decide +kernel

theorem empty_nats : nats empty.val = [] := by rw [empty, slice_val]; rfl

theorem sig_nats : nats sig.val = Steps.sig := by
  rw [sig, slice_val, nats, List.map_replicate]; rfl

theorem posted_entry (r t j : U8) : entry (posted r t j) = Steps.posted r.val t.val j.val := by
  simp [posted, entry, post, Steps.posted, Steps.named, dig_repeat, sig_nats]

theorem block_record (l h) : record (block l h) = ⟨0, 0, [], {}, l.map entry⟩ := by
  simp [record, block, roots, noRoots]

theorem blocks_record (k : ℕ) :
    record (blocks k) = ⟨0, 0, [], {}, Steps.entries 0 (nats cover.val) (nats proof.val) k⟩ := by
  unfold blocks Steps.entries
  split <;> simp only [block_record, List.map_cons, List.map_nil, posted_entry]
  all_goals try simp only [entry, empty_nats, sig_nats, sets, dig_zero, Steps.bundle]
  all_goals first | (rw [dig_repeat]; rfl) | rfl

theorem height_val {k : ℕ} (h : k ≤ 17) : (height k).val = 10 + k := by
  show (BitVec.ofNat 64 (10 + k)).toNat = _
  rw [BitVec.toNat_ofNat]; omega

theorem size_le {e : Entry} (h : e.Capped) : e.size ≤ 2 ^ 19 := by
  cases e <;> simp only [Entry.Capped, Entry.sig] at h <;> simp only [Entry.size]
  any_goals (rw [h]; have := counted_le (n := 3309) (by norm_num); omega)
  rename_i c p
  have := counted_le (n := c.length) (by omega)
  have := counted_le (n := p.length) (by omega)
  omega

theorem reads_back (hw : Wide) (k : ℕ) : (record (blocks k)).Capped ∧
    ∃ v, form.Record.to_bytes (blocks k) = .ok v ∧ service.record v.slice = .ok (some (blocks k)) := by
  obtain ⟨few, caps⟩ := Steps.capped (root := 0) (cover := nats cover.val) (proof := nats proof.val)
    (by rw [cover_nats]; decide +kernel) (by rw [proof_nats]; decide +kernel) k
  have cap : (record (blocks k)).Capped := by
    rw [blocks_record]
    exact ⟨by simp, by simp, few.trans (by norm_num), caps⟩
  have short : (record (blocks k)).bytes.length < 2 ^ 64 := by
    rw [blocks_record]
    have a := List.sum_le_card_nsmul ((Steps.entries 0 (nats cover.val) (nats proof.val) k).map Entry.size) (2 ^ 19)
      fun x hx => by obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; exact size_le (caps e he)
    have b := roots_length {}
    have c := short_length (n := 0) (by omega)
    have d := short_length (few.trans (by norm_num))
    rw [List.length_map, smul_eq_mul] at a
    simp only [Record.bytes, List.length_append, entries_length, be, List.length_map, List.length_range, List.length_nil,
      List.flatMap_nil]
    omega
  obtain ⟨v, e, hv⟩ := spec_imp_exists (record_to_bytes hw _ short)
  obtain ⟨o, e', ho⟩ := spec_imp_exists (record_from_head hw v.slice)
  exact ⟨cap, v, e, e'.trans (congrArg ok ((ho _).2 ⟨cap, hv ▸ List.prefix_rfl⟩))⟩

/-! ## From the specification's blocks to the code's -/

section
variable [chain_prepared.Ext] {H : Calls} {st : alloc.sync.Arc varve.setup.Setup}

/-- The board holds a formed session of the set-up st that reads as s. -/
def Has (H : Calls) (st : alloc.sync.Arc varve.setup.Setup) (b : board.Board) (s : Session) : Prop :=
  ∃ c, b.session = some c ∧ Formed c ∧ c.setup = st ∧ session H c = s

theorem opens (hw : Wide) (hH : CallsAre H) (hs : SetUp st.val) : ∃ b,
    board.Board.step ⟨noRoots, none⟩ 2#u64 (height 0) false (some st) (blocks 0) = ok (some b) ∧
      Has H st b (Session.start (rulesOf st.val H) 10) := by
  obtain ⟨o, e, h1, h2⟩ := spec_imp_exists ((boards_claim hw H hH ⟨noRoots, none⟩ (by simp)).2 2#u64 (height 0) false
    (some st) (blocks 0) (by simpa using hs) (by rw [height_val (by omega)]; simp) (by simp))
  rw [blocks_record, height_val (by omega)] at h1
  simp only [Board.step, boardOf, Steps.entries, Bool.false_eq_true, if_false, if_true, Option.map_none, Option.map_some,
    Option.some_or] at h1
  obtain ⟨b, rfl, hb⟩ := Option.map_eq_some_iff.1 h1
  obtain ⟨c, hc, ec⟩ := Option.map_eq_some_iff.1 (Board.mk.inj hb).2
  exact ⟨b, e, c, hc, (h2 b rfl c hc).1, by simpa using (h2 b rfl c hc).2, ec⟩

theorem tested (hw : Wide) (hH : CallsAre H) {b s k} (hb : Has H st b s) (hk : k < 17) (hs : s.since ≤ 26) (r)
    (hr : (record r).next = {}) : ∃ o, test b k r = ok o ∧
      (s.block 2 (10 + k + 1) (record r).entries = none → o = none) ∧
      ∀ s' ∈ s.block 2 (10 + k + 1) (record r).entries, ∃ b', o = some b' ∧ Has H st b' s' := by
  obtain ⟨c, hc, fc, rfl, rfl⟩ := hb
  obtain ⟨o, e, h1, h2⟩ := spec_imp_exists ((boards_claim hw H hH b (by simp [hc, fc])).2 2#u64 (height (k + 1)) false
    none r (by simp) (by rw [height_val (by omega)]; simp; omega) (by
      have : c.since.val ≤ 26 := hs
      simp [hc]; omega))
  rw [height_val (by omega)] at h1
  simp only [Board.step, boardOf, hr, hc, Bool.false_eq_true, if_false, if_true, Option.map_none, Option.map_some,
    Option.none_or] at h1
  change _ = Option.map _ (Option.map _ (Session.block _ 2 (10 + k + 1) _)) at h1
  refine ⟨o, e, fun h => by simpa [h] using h1, fun s' h => ?_⟩
  rw [Option.mem_def.1 h] at h1
  obtain ⟨b', rfl, hb⟩ := Option.map_eq_some_iff.1 h1
  obtain ⟨c', hc', ec⟩ := Option.map_eq_some_iff.1 (Board.mk.inj hb).2
  exact ⟨b', rfl, c', hc', (h2 b' rfl c' hc').1, by simpa [hc] using (h2 b' rfl c' hc').2, ec⟩

theorem refused (hw : Wide) (hH : CallsAre H) {b s k} (hb : Has H st b s) (hk : k < 17) (hs : s.since ≤ 26) {l h}
    (hn : s.block 2 (10 + k + 1) (l.map entry) = none) : test b k (block l h) = ok none := by
  obtain ⟨o, e, h1, -⟩ := tested hw hH hb hk hs (block l h) (by rw [block_record])
  rw [e, h1 (by rw [block_record]; exact hn)]

theorem last_block (hw : Wide) (hH : CallsAre H) {b : board.Board} {c} (hc : b.session = some c) (fc : Formed c)
    (hs : c.since.val ≤ 26) : board.Board.step b 2#u64 (height 17) true none { block [] with next := c.roots } =
      .ok (some ⟨c.roots, none⟩) := by
  obtain ⟨o, e, h1, -⟩ := spec_imp_exists ((boards_claim hw H hH b (by simp [hc, fc])).2 2#u64 (height 17) true
    none { block [] with next := c.roots } (by simp) (by rw [height_val (by omega)]; simp) (by simp [hc]; omega))
  rw [Board.step, if_pos rfl, if_pos ⟨by simp [record, block], by simp [record, boardOf, Board.next, hc, session]⟩] at h1
  obtain ⟨⟨x, y⟩, rfl, hb⟩ := Option.map_eq_some_iff.1 h1
  obtain ⟨h1, h2⟩ := Board.mk.inj hb
  obtain rfl : x = c.roots := roots_inj h1
  obtain rfl : y = none := by simpa using h2
  exact e

end

theorem reaches : Reaches := by
  intro hw
  obtain ⟨vk, sk, _, _, -, -, hvk, -⟩ := Mldsa.Witness.keys_exist .MlDsa65
  let X := outside true (standIn sk vk)
  have hH := calls_are true (standIn sk vk)
  have hs := four_set ⟨_, hvk⟩
  have hR := small vk
  set R := rulesOf (four vk) (values true)
  set S := Steps.states R 0 (nats cover.val) with hS
  obtain ⟨b0, e0, h0⟩ := opens (st := ⟨four vk⟩) hw hH hs
  have since : ∀ k ≤ 16, (S k).since ≤ 26 := fun k hk => by
    interval_cases k <;> simp [hS, Steps.states, Steps.state, Session.start]
  have next : ∀ k < 16, ∀ x, Has (values true) ⟨four vk⟩ x (S k) →
      ∃ y, test x k (blocks (k + 1)) = ok (some y) ∧ Has (values true) ⟨four vk⟩ y (S (k + 1)) := by
    intro k hk x h
    obtain ⟨o, e, -, h2⟩ := tested hw hH h (show k < 17 by omega) (since k hk.le) (blocks (k + 1)) (by rw [blocks_record])
    obtain ⟨y, rfl, h'⟩ := h2 _ (by rw [blocks_record]; exact Steps.passes hR k hk)
    exact ⟨y, e, h'⟩
  have : Nonempty board.Board := ⟨b0⟩
  have : Nonempty board.Session := ⟨h0.choose⟩
  choose! f hf using next
  let b : ℕ → board.Board := Nat.rec b0 f
  have run : ∀ k ≤ 16, Has (values true) ⟨four vk⟩ (b k) (S k) := by
    intro k hk
    induction k with
    | zero => exact h0
    | succ k ih => exact (hf k hk _ (ih (by omega))).2
  choose! c hc using id run
  have read : ∀ k ≤ 16, session (values true) (c k) = S k := fun k hk => (hc k hk).2.2.2
  have es : (fun k => (record (blocks k)).entries) = Steps.entries 0 (nats cover.val) (nats proof.val) :=
    funext fun k => by rw [blocks_record]
  refine ⟨X, values true, hH, ⟨four vk⟩, b, c, ?_⟩
  intro R' es' s
  have r : ∀ k ≤ 16, s k = S k := read
  have round : (c 16).round.val = 6 := congrArg Session.round (read 16 le_rfl)
  have e' : es' = _ := es
  refine ⟨reads_back hw, ⟨hs, rfl, e0⟩, by simp [Ring, four, nats]; rfl, fun k => height_val,
    fun k hk => (hf k hk _ (run k hk.le)).1, fun k hk => (hc k hk).1, by omega,
    ⟨rules_fit hs.1 _, r 0 (by omega), fun k hk => ?_, by show (c 16).round.val < _; omega⟩,
    ⟨by show _ ⊆ Icc 1 4; decide, by show #(Icc 1 4 \ {2, 3, 4}) ≤ 1; decide⟩, fun k hk => ?_, fun k hk => ?_,
    fun k hk => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r k hk.le, r (k + 1) hk, e']; exact Steps.passes hR k hk
  · rw [r k hk.le, e']; exact Steps.truthful k hk
  · rw [r k hk.le, e']; exact Steps.timely hR k hk
  · rw [r k hk.le, e']; exact Steps.roots_late k hk
  · have one : ¬ BoundRound 16 s 1 := fun ⟨k, hk, a, b⟩ => by
      rw [r k hk] at a b
      exact b (Steps.first_unbound hR k hk a)
    have two : BoundRound 16 s 2 := ⟨3, by omega, by
      rw [r 3 (by omega)]
      exact ⟨rfl, by simp [hS, Steps.states, Steps.bound_places hR, Steps.all]⟩⟩
    rw [show Ico 1 3 = ({1, 2} : Finset ℕ) by decide, filter_insert, if_neg one, filter_singleton, if_pos two]
  · rw [List.map_congr_left (g := fun k => ((S k).round, (S k).stage)) fun k hk => by
      rw [r k (by have := List.mem_range.1 hk; omega)]]
    rfl
  · rw [r 4 (by omega)]; rfl
  · rw [r 7 (by omega)]
    refine ⟨_, rfl, fun j hj => ?_, _, rfl, rfl, by show ({4, 3, 2} : Finset ℕ) = _; decide⟩
    have : 1 ≤ j ∧ j ≤ 4 := by simpa using hj
    obtain ⟨_, _⟩ := this
    interval_cases j <;> rfl
  · rw [r 16 le_rfl]; rfl
  · rw [r 16 le_rfl]; rfl
  · rw [r 16 le_rfl]; exact Steps.done
  · exact last_block hw hH (hc 16 le_rfl).1 (hc 16 le_rfl).2.1
      ((congrArg Session.since (read 16 le_rfl)).le.trans (since 16 le_rfl))
  · refine refused hw hH (run 0 (by omega)) (by omega) (since 0 (by omega)) ?_
    simp only [List.map_cons, List.map_nil, posted_entry]
    exact Steps.twice hR
  · refine refused hw hH (run 1 (by omega)) (by omega) (since 1 (by omega)) ?_
    simp only [List.map_cons, List.map_nil, entry, sets, sig_nats]
    exact Steps.unposted hR
  · refine refused hw hH (run 6 (by omega)) (by omega) (since 6 (by omega)) ?_
    simp only [List.map_cons, List.map_nil, entry, sets, sig_nats]
    exact Steps.unshown hR
  · refine refused hw hH (run 16 le_rfl) (by omega) (since 16 le_rfl) ?_
    simp only [List.map_cons, List.map_nil, posted_entry]
    exact Steps.late
  · rw [r 7 (by omega)]
    exact ⟨_, rfl, _, rfl, by simp [Stands]⟩

theorem refuses : Refuses := by
  intro hw
  obtain ⟨vk, sk, _, _, -, -, hvk, -⟩ := Mldsa.Witness.keys_exist .MlDsa65
  let X := outside false (standIn sk vk)
  have hH := calls_are false (standIn sk vk)
  have hs := four_set ⟨_, hvk⟩
  obtain ⟨b, e, h⟩ := opens (st := ⟨four vk⟩) hw hH hs
  refine ⟨X, values false, hH, fun _ _ _ _ => rfl, ⟨four vk⟩, b, ⟨hs, rfl, e⟩,
    refused hw hH h (by omega) (by simp [Session.start]) (Steps.refuses fun g => ?_)⟩
  have := g.2 _ rfl
  rw [signed_four] at this
  cases this

theorem restarts : Restarts := by
  have one : Reached (fun h => [h]) (· = 2) 0 ⟨1, some ⟨2, 2, [1], [2]⟩, ⟨2, [1], 2⟩, [2]⟩ :=
    .stops (k := (0, [0])) (Reached.first rfl).final (.inr (.inr rfl)) (.inl rfl) rfl
  refine ⟨fun h _ => by simp, one, one.final, (Reached.outlives (t := 0) one.final (.inl rfl) rfl).final, ?_,
    _, (Reached.first (s := 3) rfl).final, rfl, .inr ⟨rfl, by decide⟩, ⟨_, rfl, rfl⟩, rfl⟩
  rintro _ (rfl | rfl) <;> exact ⟨_, rfl, rfl⟩

end Refine.ChainBoard.Witness

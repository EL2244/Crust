import Refine.MoulinMajorityFull.Proof.ReplayCodePlaces
import Rust.MoulinMajorityFull.Funs.Replay
open Common MoulinMajority
open _root_.Rust moulin_majority_full.coordinator moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {j : Party G}
namespace Rc
open Refine.MoulinMajorityFull.Plan (span_loop)

structure Pieced (c : quorum.Quorum) (t : MoulinMajority.Task G) (fs : List wire.Field) (held : List (alloc.vec.Vec (alloc.vec.Vec U8))) (rs : List link.Reply)
    (rt : ℕ → wire.Route) (piece : ℕ → Party G → Bytes) : Prop where
  (few : fs.length ≤ 4) (places : rs.length = t.partyList.length ∧ t.partyList.length ≤ 128)
  route : ∀ i (hi : i < fs.length), fs[i].route = ok (rt i)
  len : ∀ i (hi : i < fs.length) p j, At t p j → ∃ v n, fs[i].private_in c p = ok v ∧ wire.len v.deref = ok n ∧ n.val = (piece i j).length
  whole : ∀ (p : Usize) j, At t p j → ∀ r ∈ rs[p.val]?, _root_.Rust.bytes r.private.val = (List.range fs.length).flatMap (piece · j) ∧ r.private.val.length ≤ 2 ^ 44
  give : ∀ i (hi : i < fs.length), rt i = .Give → ∃ h ∈ held[i]?, ∃ g ∈ fs[i].packing.val.gives,
    ∀ p j, At t p j → PartGives p (.Given g fs[i].packing.val.reveals h) (piece i j)
variable {fs : Slice wire.Field} {held : Slice (alloc.vec.Vec (alloc.vec.Vec U8))} {rs : Slice link.Reply} {rt : ℕ → wire.Route}
  {piece : ℕ → Party G → Bytes}
def upTo (piece : ℕ → Party G → Bytes) (k : ℕ) (j : Party G) : ℕ := ((List.range k).flatMap (piece · j)).length
theorem upTo_succ (k : ℕ) : upTo piece (k + 1) j = upTo piece k j + (piece k j).length := by simp [upTo, List.range_succ]
theorem upTo_mono {k m : ℕ} (h : k ≤ m) : upTo piece k j ≤ upTo piece m j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [upTo_succ]; omega
theorem piece_at {k m : ℕ} (h : k < m) : (((List.range m).flatMap (piece · j)).drop (upTo piece k j)).take (piece k j).length = piece k j := by
  obtain ⟨d, rfl⟩ : ∃ d, m = k + 1 + d := ⟨m - (k + 1), by omega⟩
  rw [List.range_add, List.range_succ, List.flatMap_append, List.flatMap_append, List.append_assoc, upTo, List.drop_left]
  simp
theorem Pieced.size (e : Pieced c t fs.val held.val rs.val rt piece) {p : Usize} (hp : At t p j) :
    ∃ u : p.val < rs.val.length, rs.val[p.val].private.val.length = upTo piece fs.val.length j ∧ upTo piece fs.val.length j ≤ 2 ^ 44 := by
  have u : p.val < rs.val.length := e.places.1 ▸ at_lt hp
  obtain ⟨a, b⟩ := e.whole p j hp _ (List.getElem?_eq_getElem u)
  have := congrArg List.length a
  rw [bytes_length] at this
  exact ⟨u, this, this.symm.trans_le b⟩
variable [X : MoulinMajority.Rust.Ext] (w : 2 ^ 60 ≤ Usize.max) (e : Pieced c t fs.val held.val rs.val rt piece)
include w e
theorem whole_loop {p : Usize} (hp : At t p j) :
    replay.kept_parts_loop0_loop0 ⟨0#usize, fs.len⟩ fs c p 0#usize ⦃ n => n.val = upTo piece fs.val.length j ⦄ := by
  obtain ⟨-, -, b⟩ := e.size hp
  unfold replay.kept_parts_loop0_loop0
  refine span_loop _ (fun k (n : Usize) => n.val = upTo piece k j) _ _ _ _ (by simp) rfl (fun k it it' n _ hk nx hs => ?_) fun it n nx hs => ?_
  · have hk : k.val < fs.val.length := by simpa using hk
    obtain ⟨v, m, e1, e2, e3⟩ := e.len k hk p j hp
    have := upTo_mono (piece := piece) (j := j) (show k.val + 1 ≤ fs.val.length from hk)
    rw [upTo_succ] at this
    simp only [replay.kept_parts_loop0_loop0.body, nx, bind_tc_ok]
    step as ⟨f, hf⟩
    simp only [hf, e1, e2, bind_tc_ok]
    step as ⟨n', hn⟩
    rw [hn, hs, e3, upTo_succ]
  · simp only [replay.kept_parts_loop0_loop0.body, nx, bind_tc_ok]; exact (spec_ok _).2 (by simpa using hs)
theorem formed_loop (v : alloc.vec.Vec (Option (alloc.vec.Vec U8))) (b : alloc.vec.Vec Bool) (hv : v.val = []) (hb : b.val = []) :
    replay.kept_parts_loop0 ⟨0#usize, rs.len⟩ fs c rs v b ⦃ r => r.1.val = t.partyList.map (fun _ => none) ∧ r.2.val = t.partyList.map fun _ => true ⦄ := by
  have pl := e.places
  unfold replay.kept_parts_loop0
  refine span_loop (σ := alloc.vec.Vec (Option (alloc.vec.Vec U8)) × alloc.vec.Vec Bool) _
    (fun k s => s.1.val = List.replicate k none ∧ s.2.val = List.replicate k true) _ _ _ _ (by simp) ⟨hv, hb⟩
    (fun k it it' ⟨v, b⟩ _ hk nx ⟨h1, h2⟩ => ?_) fun it ⟨v, b⟩ nx ⟨h1, h2⟩ => ?_
  · have hk : k.val < t.partyList.length := by simpa [pl.1] using hk
    obtain ⟨u, a, -⟩ := e.size (at_of_lt hk)
    dsimp only at *
    simp only [replay.kept_parts_loop0.body, nx, bind_tc_ok]
    refine spec_bind (whole_loop w e (at_of_lt hk)) fun n hn => ?_
    step as ⟨r, hr⟩
    have q : n = r.private.len := UScalar.eq_of_val_eq (by simp [hn, hr, a])
    have l1 : v.val.length = k.val := by simp [h1]
    have l2 : b.val.length = k.val := by simp [h2]
    step as ⟨b', hb'⟩
    rw [if_pos q]
    step as ⟨v', hv'⟩
    simp [hv', hb', h1, h2, q, List.replicate_succ']
  · simp only [replay.kept_parts_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨by simpa [pl.1] using h1, by simpa [pl.1] using h2⟩
theorem bytes_loop {formed : alloc.vec.Vec Bool} (hf : formed.val = t.partyList.map fun _ => true) (i : Usize) (hi : i.val < fs.val.length)
    (starts : alloc.vec.Vec Usize) (hs : nats starts.val = t.partyList.map (upTo piece i.val)) (given : Bool) :
    replay.kept_parts_loop1_loop0 ⟨0#usize, rs.len⟩ fs c rs formed starts i given (alloc.vec.Vec.new _) ⦃ r =>
      nats r.1.val = t.partyList.map (upTo piece (i.val + 1)) ∧ r.2.1 = given ∧ (given = false → owned r.2.2.val = t.partyList.map (piece i.val)) ⦄ := by
  have pl := e.places
  unfold replay.kept_parts_loop1_loop0
  refine span_loop (σ := alloc.vec.Vec Usize × Bool × alloc.vec.Vec (alloc.vec.Vec U8)) _
    (fun k s => nats s.1.val = (t.partyList.take k).map (upTo piece (i.val + 1)) ++ (t.partyList.drop k).map (upTo piece i.val) ∧ s.2.1 = given ∧
      s.2.2.val.length = k ∧ (given = false → owned s.2.2.val = (t.partyList.take k).map (piece i.val))) _ _ _ _ (by simp)
    ⟨by simpa using hs, rfl, rfl, fun _ => rfl⟩ (fun k it it' ⟨s, g, b⟩ _ hk nx ⟨h1, h2, h3, h4⟩ => ?_) fun it ⟨s, g, b⟩ nx ⟨h1, h2, h3, h4⟩ => ?_
  · have hk : k.val < t.partyList.length := by simpa [pl.1] using hk
    have hp := at_of_lt hk
    have tk := take_succ hk
    have dk := List.drop_eq_getElem_cons hk
    generalize t.partyList[k.val] = j at hp tk dk
    obtain ⟨u, a, sh⟩ := e.size hp
    obtain ⟨v, m, e1, e2, e3⟩ := e.len i hi k j hp
    have mono := upTo_mono (piece := piece) (j := j) (show i.val + 1 ≤ fs.val.length from hi)
    rw [upTo_succ] at mono
    dsimp only at *
    subst h2
    have ls : s.val.length = t.partyList.length := by have := congrArg List.length h1; simp at this; omega
    have sk : (s.val[k.val]'(by omega)).val = upTo piece i.val j := by
      have := congrArg (·[k.val]?) h1
      rw [dk] at this
      simpa [nats, List.getElem?_append_right, List.getElem?_eq_getElem (show k.val < s.val.length by omega), hk.le] using this
    have lf : formed.val.length = t.partyList.length := by simp [hf]
    have fin (y : Usize) (hy : y.val = (s.val[k.val]'(by omega)).val + m.val) :
        nats (s.set k y).val = (t.partyList.take (k.val + 1)).map (upTo piece (i.val + 1)) ++ (t.partyList.drop (k.val + 1)).map (upTo piece i.val) := by
      rw [alloc.vec.Vec.set_val_eq, nats, List.map_set, show List.map _ s.val = _ from h1, dk, tk, hy, sk, e3, ← upTo_succ]
      simp [List.set_append_right, hk.le]
    simp only [replay.kept_parts_loop1_loop0.body, nx, bind_tc_ok]
    step as ⟨f, hf'⟩
    simp only [hf', e1, e2, bind_tc_ok]
    step as ⟨z, hz⟩
    obtain rfl : z = true := by simp [hz, hf]
    simp only [if_true, bind_assoc_eq]
    cases g
    · simp only [Bool.false_eq_true, if_false, bind_assoc_eq]
      step as ⟨r, hr⟩
      step as ⟨a1, h1'⟩
      step as ⟨a2, h2'⟩
      step as ⟨a3, h3'⟩
      step as ⟨s1, hs1, _⟩
      refine spec_bind (Code.to_vec_spec _) fun v2 hv2 => ?_
      step as ⟨b', hb'⟩
      step as ⟨x, back, hx, hb⟩
      step as ⟨y, hy⟩
      refine ⟨hb ▸ fin y (hx ▸ hy), by simp [hb', h3], ?_⟩
      have wh := (e.whole k j hp _ (List.getElem?_eq_getElem u)).1
      rw [hb', owned, List.map_append, show List.map _ b.val = _ from h4 rfl, tk, List.map_append, List.map_singleton, List.map_singleton, hv2, hs1,
        List.slice, bytes_take, bytes_drop, hr, wh, h3', h1', h2', sk, e3, Nat.add_sub_cancel_left, piece_at hi]
    · simp only [if_true]
      step as ⟨b', hb'⟩
      step as ⟨x, back, hx, hb⟩
      step as ⟨y, hy⟩
      exact ⟨hb ▸ fin y (hx ▸ hy), by simp [hb', h3]⟩
  · simp only [replay.kept_parts_loop1_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨by simpa [pl.1] using h1, h2, fun z => by simpa [pl.1] using h4 z⟩
def bareOf (rt : ℕ → wire.Route) (piece : ℕ → Party G → Bytes) (k : ℕ) (j : Party G) : List Bytes :=
  ((List.range k).filter fun i => !(rt i matches .Echo _)).map (piece · j)
theorem parts_loop {formed : alloc.vec.Vec Bool} (hf : formed.val = t.partyList.map fun _ => true) (starts : alloc.vec.Vec Usize)
    (hs : nats starts.val = t.partyList.map (upTo piece 0)) :
    replay.kept_parts_loop1 ⟨0#usize, fs.len⟩ fs c held rs (alloc.vec.Vec.new _) formed starts ⦃ v => v.val.length ≤ 4 ∧
      ∀ p j, At t p j → List.Forall₂ (PartGives p) v.val (bareOf rt piece fs.val.length j) ⦄ := by
  have few := e.few
  unfold replay.kept_parts_loop1
  refine span_loop (σ := alloc.vec.Vec replay.Part × alloc.vec.Vec Usize) _ (fun k s => s.1.val.length ≤ k ∧ nats s.2.val = t.partyList.map (upTo piece k) ∧
    ∀ p j, At t p j → List.Forall₂ (PartGives p) s.1.val (bareOf rt piece k j)) _ _ _ _ (by simp) ⟨le_rfl, hs, fun _ _ _ => .nil⟩
    (fun k it it' ⟨v, s⟩ _ hk nx ⟨h1, h2, h3⟩ => ?_) fun it ⟨v, s⟩ nx ⟨h1, h2, h3⟩ => ?_
  · have hk : k.val < fs.val.length := by simpa using hk
    have ro := e.route k hk
    have gv := e.give k hk
    have next (j) : bareOf rt piece (k.val + 1) j = bareOf rt piece k.val j ++ if rt k.val matches .Echo _ then [] else [piece k.val j] := by
      rw [bareOf, List.range_succ, List.filter_append, List.map_append, List.filter_singleton]; split_ifs <;> simp_all [bareOf]
    have bytes {b : alloc.vec.Vec (alloc.vec.Vec U8)} (o : owned b.val = t.partyList.map (piece k.val)) (p j) (a : At t p j) : PartGives p (.Bytes b) (piece k.val j) := by
      obtain ⟨u, z⟩ := map_at (g := fun s : alloc.vec.Vec U8 => _root_.Rust.bytes s.val) o a
      simp only [PartGives, List.getElem?_eq_getElem u, Option.map_some, z]
    dsimp only at *
    simp only [replay.kept_parts_loop1.body, nx, bind_tc_ok]
    step as ⟨f, hf1⟩
    step as ⟨f1, hf2⟩
    subst hf1 hf2
    by_cases q : rt k.val = .Give
    · obtain ⟨h, eh, g, eg, pg⟩ := gv q
      obtain ⟨lh, rfl⟩ := List.getElem?_eq_some_iff.1 eh
      have lt : (decide (k < held.len)) = true := decide_eq_true (by scalar_tac)
      simp only [ro, q, bind_tc_ok, if_true, deref_arc, Option.mem_def.1 eg, core.option.Option.is_some, Option.isSome_some, lt]
      refine spec_bind (bytes_loop w e hf k hk s h2 true) ?_
      rintro ⟨s', g', b⟩ ⟨a1, rfl, -⟩
      step as ⟨f2, hf2⟩
      simp only [hf2, ro, q, bind_tc_ok, Bool.false_eq_true, if_false, if_true, clone_arc,
        clone_vec packed.reveal.Reveal.Insts.CoreCloneClone fun x => by
          simp [packed.reveal.Reveal.Insts.CoreCloneClone.clone, packed.reveal.Kind.Insts.CoreCloneClone.clone, clone_vec core.clone.CloneU32 fun _ => rfl]]
      step as ⟨h, hh⟩
      rw [clone_vec _ clone_bytes, bind_tc_ok]
      step as ⟨v', hv'⟩
      refine ⟨by simp [hv']; omega, a1, fun p j a => ?_⟩
      rw [hv', next, q, hh]; exact List.rel_append (h3 p j a) (.cons (pg p j a) .nil)
    · have nb : (match rt k.val with | .Give => ok true | _ => ok false : Result Bool) = ok false := by split <;> simp_all
      generalize hr : rt k.val = r at *
      cases r <;> first | exact (q rfl).elim | skip
      all_goals
        simp only [ro, bind_tc_ok, Bool.false_eq_true, if_false]
        refine spec_bind (bytes_loop w e hf k hk s h2 false) ?_
        rintro ⟨s', g', b⟩ ⟨a1, rfl, a3⟩
        step as ⟨f2, hf2⟩
        simp only [hf2, ro, bind_tc_ok, Bool.false_eq_true, if_false, if_true, deref_arc]
        first
          | (refine (spec_ok _).2 ⟨rfl, Nat.le_succ_of_le h1, a1, fun p j a => ?_⟩; rw [next]; exact (List.append_nil _).symm ▸ h3 p j a)
          | (split <;> (step as ⟨v', hv'⟩; refine ⟨by simp [hv']; omega, a1, fun p j a => ?_⟩; rw [hv', next]
                        exact List.rel_append (h3 p j a) (.cons (bytes (a3 rfl) p j a) .nil)))
  · simp only [replay.kept_parts_loop1.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨by simp at h1; omega, by simpa using h3⟩
theorem kept_parts_spec : replay.kept_parts fs c held rs ⦃ x =>
    KeptIs t x fun j => if j ∈ t.parties then some (bareOf rt piece fs.val.length j).flatten else none ⦄ := by
  have pl := e.places
  unfold replay.kept_parts
  refine spec_bind (formed_loop w e _ _ rfl rfl) ?_
  rintro ⟨v, b⟩ ⟨h1, h2⟩
  dsimp only
  step as ⟨s, hs, _⟩
  refine spec_bind (parts_loop w e h2 s (by rw [show upTo piece 0 = fun _ => 0 from rfl]; simp [nats, hs, pl.1])) fun ps ⟨a, u⟩ => (spec_ok _).2 (.inr
    ⟨by simp [pl.1], h1, a, fun j m => if_neg m, fun p j hp => ⟨_, u p j hp, if_pos (mem_olds.1 (at_mem hp)), ?_⟩⟩)
  obtain ⟨-, -, z⟩ := e.size hp
  refine le_trans ?_ z
  rw [bareOf, ← List.flatMap_def, upTo]
  exact (List.filter_sublist.flatMap _).length_le
end Rc
structure Replied (c : quorum.Quorum) (t : MoulinMajority.Task G) (F : coordinator.Round) (M : Round G) (y : Inbound) (rs : List link.Reply) : Prop where
  common : _root_.Rust.bytes y.common.val.val = M.b.common t M.m ∧ (M.b.common t M.m).length ≤ 2 ^ 44
  told : ∀ k ∈ M.b.told, ∃ h ∈ y.held.val[k]?, owned h.val = (M.b.cargo t M.m).held.getD k []
  kept : t.slots ≠ 0 → 2 ≤ M.b.n → ∃ rt piece, Rc.Pieced c t F.fields.val y.held.val rs rt piece ∧
    ∀ j ∈ t.parties, (Rc.bareOf rt piece F.fields.val.length j).flatten = M.b.own t M.m j fun f => !(f matches .echo ..)
end Refine.MoulinMajorityFull.Coordinator

import Refine.MoulinCore.Proof.Fips.Key
import Refine.MoulinMajority.Proof.Task.Tasks
open Common MoulinMajority
/-! # Tasks and their bytes -/
noncomputable section
namespace Refine.Moulin
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} (X : Tables)
open Result Refine.Moulin.Code
attribute [-simp] List.ofFn_succ

theorem shared_clone (s : committee.Shared) : committee.Shared.Insts.CoreCloneClone.clone s = .ok s := by
  simp [committee.Shared.Insts.CoreCloneClone.clone, array_clone, committee_clone, Fips.key_clone]
theorem parts_clone (v : alloc.vec.Vec (alloc.vec.Vec U8)) :
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec core.clone.CloneU8) v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := (core.clone.CloneallocvecVec core.clone.CloneU8).clone) (s := v.slice)
    fun x _ => vec_clone x)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem task_clone (c : committee.Task) : committee.Task.Insts.CoreCloneClone.clone c = .ok c := by
  obtain ⟨a, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneUsize c.extra fun _ _ => rfl)
  simp [committee.Task.Insts.CoreCloneClone.clone, group_clone, e, parts_clone, Std.lift, params.Params.Insts.CoreCloneClone.clone]
theorem room_le : ∀ {p : List Bytes}, (∀ s ∈ p, s.length ≤ 512) → roomOf p ≤ 521 * p.length
  | [], _ => by simp [roomOf]
  | s :: p, h => by
    have := room_le (p := p) fun x hx => h x (List.mem_cons_of_mem _ hx)
    have := h s List.mem_cons_self
    rw [roomOf_cons, List.length_cons]; omega
theorem task_write {c : committee.Task} {t : MoulinMajority.Task G} {parts : List Bytes} (h : TaskIs c t parts) :
    committee.Task.write c ⦃ r => bytes r.val = encode parts ⦄ := by
  have := room_le h.short; have := h.count
  unfold committee.Task.write
  refine spec_bind (encode_owned_spec _ (by rw [deref_val, h.bytes]; omega)) fun s hs => ?_
  simp only [secret_deref, bind_tc_ok, to_vec_eq, spec_ok, vec_mk_val, deref_val]
  rw [hs, deref_val, h.bytes]
/-- What new pair keys are bound to. -/
theorem context_spec {c : committee.Task} {t : MoulinMajority.Task G} {parts : List Bytes} (h : TaskIs c t parts) :
    committee.Task.context (X := X.ext) c ⦃ r => bytes r.val = if t.receivers = ∅ then parts.getD 3 [] else hashed X "task" parts ⦄ := by
  have hl : c.parts.val.length = parts.length := by rw [← h.bytes]; simp [owned]
  have := h.count; have hn := h.group.new
  unfold committee.Task.context
  split
  · step as ⟨v, hv⟩
    rw [vec_clone, spec_ok, if_pos (card_eq_zero.1 (by scalar_tac)), ← h.bytes, hv]
    simp [owned, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 3 < c.parts.val.length by omega)]
  · refine spec_bind (X.hash_owned_spec label_task _) fun a ha => ?_
    simp only [Std.lift, bind_tc_ok, to_vec_eq, spec_ok]
    rw [if_neg fun e => by rw [e, card_empty] at hn; scalar_tac, ha]; simp [h.bytes, hashed]
/-- The session identifier, from nonces of 64 bytes in a row. -/
theorem session_spec {c : committee.Task} {parts : List Bytes} (h : owned c.parts.val = parts) (hp : parts.length ≤ 8)
    (s : Slice U8) {nonces : List Bytes} (hs : bytes s.val = nonces.flatten) (hn : ∀ x ∈ nonces, x.length = 64) :
    committee.Task.session (X := X.ext) c s ⦃ r => bytes r.val = hashed X "rid" (parts ++ nonces) ⦄ := by
  have hmax := s.property; have := usize_big
  have flat : ∀ l : List Bytes, (∀ x ∈ l, x.length = 64) → l.flatten.length = 64 * l.length := fun l hl => by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.flatten_cons, List.length_append, List.length_cons, hl a List.mem_cons_self,
        ih fun x hx => hl x (List.mem_cons_of_mem _ hx)]; omega
  have hl : s.val.length = 64 * nonces.length := by rw [← flat _ hn, ← hs, bytes_length]
  unfold committee.Task.session committee.Task.session_loop committee.KEY
  simp only [parts_clone, bind_tc_ok]
  step as ⟨n, hn'⟩
  have hn' : n.val = nonces.length := by scalar_tac
  refine spec_bind (Pₘ := fun o : alloc.vec.Vec (alloc.vec.Vec U8) => owned o.val = parts ++ nonces)
    (index_loop _ (fun k (o : alloc.vec.Vec (alloc.vec.Vec U8)) => owned o.val = parts ++ nonces.take k) _ _ _ _ (by simp) (by simpa using h) ?_ ?_)
    fun o ho => spec_mono (X.hash_owned_spec label_session _) fun r e => by rw [e, bytes_arr64, deref_val, ho, hashed]
  · intro i it it' o hi e ho
    have hi : i.val < nonces.length := by omega
    have hlo : o.val.length = parts.length + i.val := by simpa [owned, hi.le] using congrArg List.length ho
    simp only [committee.Task.session_loop.body, e, bind_tc_ok, committee.KEY, to_vec_eq]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨z, hz⟩
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho', owned, List.map_append, show o.val.map _ = _ from ho, List.take_succ_eq_append_getElem hi, List.append_assoc]
    simp only [List.map_cons, List.map_nil, vec_mk_val, hz, List.slice, bytes_take, bytes_drop, hs]
    congr 3
    conv_lhs => rw [← List.take_append_drop i.val nonces, List.drop_eq_getElem_cons hi, List.flatten_append, List.flatten_cons]
    rw [List.drop_left' (by rw [flat _ fun x hx => hn x (List.mem_of_mem_take hx)]; simp [hi.le, h1]),
      List.take_left' (by rw [hn _ (List.getElem_mem hi)]; omega)]
  · intro it it' o e ho
    simp only [committee.Task.session_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [ho, hn', List.take_length]⟩

theorem nats_bytes (l : List U8) : (bytes l).map (·.val) = nats l := by simp [bytes, nats]
theorem flat_val {l : List ℕ} (h : ∀ x ∈ l, x < 256) : (l.flatMap (le 1)).map (·.val) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    simp [le, Nat.mod_eq_of_lt (h a List.mem_cons_self)]
theorem Decodes.unique {y : Bytes} {p p' : List Bytes} (h : ShortParts p) (e : encode p = y) (h' : ∀ s ∈ p', s.length ≤ 512) (e' : y = encode p') :
    p = p' := encode_inj h (fun s hs => (h' s hs).trans_lt (by norm_num)) (e.trans e')

theorem wide_read (n : ℕ) : ∀ l : List ℕ, (∀ x ∈ l, x < 256) →
    ((List.range ((le 1 n ++ l.flatMap (le 2)).length / 2)).map fun i => ((le 1 n ++ l.flatMap (le 2)).getD (2 * i + 1) 0).val) = l := by
  intro l
  induction l generalizing n with
  | nil => simp [le]
  | cons a l ih =>
    intro h
    have ha := h a List.mem_cons_self
    have e : le 1 n ++ (a :: l).flatMap (le 2) = .ofNat 256 n :: .ofNat 256 a :: (le 1 0 ++ l.flatMap (le 2)) := by
      simp [le, List.range_succ, Nat.div_eq_of_lt ha]
    rw [e, List.length_cons, List.length_cons, show ∀ m : ℕ, (m + 1 + 1) / 2 = m / 2 + 1 by omega, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    congr 1
    · simp [Nat.mod_eq_of_lt ha]
    · exact ih 0 fun x hx => h x (List.mem_cons_of_mem _ hx)
/-- r holds a task for each a that Takes names, and is none if there is no such a. -/
def ReadsAs {α : Type} (Takes : α → Prop) (Is : α → committee.Task → Prop) (r : Option committee.Task) : Prop :=
  (∀ a, Takes a → ∃ c ∈ r, Is a c) ∧ (r.isSome → ∃ a, Takes a)
variable (hw : System.Platform.numBits = 64) (hG : Laid G)
include hw hG
/-- A plain batch reads no count of holders. -/
theorem batch_spec {on : committee.Shared} {view y : Bytes} {key : KeyInfo} (hs : SharedIs (G := G) X on view key y) (set : Slice U8)
    (attempts k w : Usize) (hk : k.val < 2 ^ 31) : committee.Task.batch (X := X.ext) on set attempts k w ⦃ r =>
      let K : Size := ⟨attempts.val, k.val, if k.val = 0 then 0 else w.val⟩
      (∀ S, (Task.batch S key K : MoulinMajority.Task G).Ok → nats set.val = (Task.batch S key K : MoulinMajority.Task G).partyList.map G.point →
        ∃ c ∈ r, TaskIs c (.batch S key K : MoulinMajority.Task G) (taskParts X y [] view (.batch S key K : MoulinMajority.Task G))) ∧
      (r.isSome → ∃ S, (Task.batch S key K : MoulinMajority.Task G).Ok ∧ nats set.val = (Task.batch S key K : MoulinMajority.Task G).partyList.map G.point) ⦄ := by
  unfold committee.Task.batch
  step as ⟨m, hm⟩
  split
  · exact (spec_ok _).2 ⟨fun S a _ => by have := a.2.2.2.2.2.1; scalar_tac, by simp⟩
  split
  · exact (spec_ok _).2 ⟨fun S a _ => by have := a.2.2.2.2.1; scalar_tac, by simp⟩
  exact sized_spec X hw hG hs set attempts k w (by scalar_tac) (by scalar_tac) hk
theorem read_batch_spec {on : committee.Shared} {view y : Bytes} {key : KeyInfo} (hs : SharedIs (G := G) X on view key y) (b : Slice U8) :
    committee.Task.read_batch (X := X.ext) b on ⦃ r =>
      let Takes (S K) := (Task.batch S key K : MoulinMajority.Task G).Ok ∧ bytes b.val = encode (taskParts X y [] view (.batch S key K : MoulinMajority.Task G))
      (∀ S K, Takes S K → ∃ c ∈ r, TaskIs c (.batch S key K : MoulinMajority.Task G) (taskParts X y [] view (.batch S key K : MoulinMajority.Task G))) ∧
      (r.isSome → ∃ S K, Takes S K) ⦄ := by
  have hv : view.length = 64 := by rw [← hs.1]; simp
  have short {S K} (a : (Task.batch S key K : MoulinMajority.Task G).Ok) := parts_short X y [] view (.batch S key K : MoulinMajority.Task G) hv (Sound.olds_le ⟨hG.ok, a, hw⟩)
  have shape {S K} (a : (Task.batch S key K : MoulinMajority.Task G).Ok) : let p := taskParts X y [] view (.batch S key K : MoulinMajority.Task G)
      p.getD 2 [] = le 1 K.attempts ∧ p.getD 4 [] = counted ((Task.batch S key K : MoulinMajority.Task G).partyList.map G.point) ∧
      (K.slots = 0 ∧ K.signerCount = 0 ∧ p.length = 7 ∨ K.slots ≠ 0 ∧ K.slots < 256 ∧ K.signerCount < 256 ∧ p.length = 8 ∧ p.getD 6 [] = le 1 K.slots ++ le 1 K.signerCount) := by
    have h128 : #S ≤ 128 := (card_le_card a.1).trans (hG.card_le _)
    rcases a.2.2.2.2.2.2 with u | u
    · simp [taskParts, u.1, u.2, Task.attempts]
    · have : K.slots ≠ 0 := by omega
      simp [taskParts, this, Task.attempts]; omega
  refine spec_mono (P₀ := ReadsAs (fun a : Finset (Party G) × Size => (Task.batch a.1 key a.2 : MoulinMajority.Task G).Ok ∧
      bytes b.val = encode (taskParts X y [] view (.batch a.1 key a.2 : MoulinMajority.Task G)))
    fun a c => TaskIs c (.batch a.1 key a.2 : MoulinMajority.Task G) (taskParts X y [] view (.batch a.1 key a.2 : MoulinMajority.Task G))) ?_
    fun r h => ⟨fun S K a => h.1 (S, K) a, fun e => (h.2 e).elim fun a u => ⟨a.1, a.2, u⟩⟩
  unfold committee.Task.read_batch
  step as ⟨o, ho⟩
  cases o with
  | none => exact try_none rfl ((spec_ok _).2 ⟨fun ⟨S, K⟩ a => absurd a.2.symm (ho _ (fun s u => ((short a.1).2 s u).trans_lt (by norm_num))
      (short a.1).1.2), by simp⟩)
  | some l =>
  obtain ⟨p, hp, hsh, h8, he⟩ := ho
  have is {S K} (a : (Task.batch S key K : MoulinMajority.Task G).Ok ∧ bytes b.val = encode (taskParts X y [] view (.batch S key K : MoulinMajority.Task G))) :
      p = taskParts X y [] view (.batch S key K : MoulinMajority.Task G) := Decodes.unique hsh he (short a.1).2 a.2
  have hl := hp.length
  refine try_some ?_
  dsimp only
  split
  · refine (spec_ok _).2 ⟨fun ⟨S, K⟩ a => ?_, by simp⟩
    have := (shape a.1).2.2; rw [← is a] at this; scalar_tac
  have h7 : 7 ≤ p.length := by scalar_tac
  refine vec_part_bind hp _ (by simp; omega) fun s1 e1 => ?_
  split
  · refine (spec_ok _).2 ⟨fun ⟨S, K⟩ a => ?_, by simp⟩
    have := (shape a.1).1; rw [← is a] at this
    have l1 := congrArg List.length (e1.trans this)
    simp [le] at l1; scalar_tac
  refine vec_part_bind hp _ (by simp; omega) fun s3 e3 => ?_
  simp only [core.slice.Slice.is_empty, bind_tc_ok]
  split
  · refine (spec_ok _).2 ⟨fun ⟨S, K⟩ a => ?_, by simp⟩
    have := (shape a.1).2.1; rw [← is a] at this
    have l3 := congrArg List.length (e3.trans this)
    simp [counted, le] at l3; simp_all
  refine spec_bind (Pₘ := fun s : Slice U8 => bytes s.val = if p.length = 8 then p.getD 6 [] else [0, 0]) ?_ fun sh hsh' => ?_
  · split
    · rw [if_pos (by scalar_tac)]
      have h6 : 6 < l.val.length := by scalar_tac
      step as ⟨s4, h4⟩
      exact Code.of_spec _ _ (h4 ▸ hp.get 6 h6)
    · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  have hshape {S K} (a : (Task.batch S key K : MoulinMajority.Task G).Ok ∧ bytes b.val = encode (taskParts X y [] view (.batch S key K : MoulinMajority.Task G))) :
      nats sh.val = [K.slots, K.signerCount] := by
    have := (shape a.1).2.2; rw [← is a] at this
    rw [← nats_bytes, hsh']
    rcases this with ⟨u1, u2, u3⟩ | ⟨-, u1, u2, u3, u4⟩
    · rw [if_neg (by omega), u1, u2]; rfl
    · rw [if_pos u3, u4]; simp [le, Nat.mod_eq_of_lt u1, Nat.mod_eq_of_lt u2]
  split
  · refine (spec_ok _).2 ⟨fun ⟨S, K⟩ a => ?_, by simp⟩
    have := congrArg List.length (hshape a); simp at this; scalar_tac
  refine vec_part_bind hp _ (by simp; omega) fun s5 e5 => ?_
  have l5 : 1 ≤ s5.val.length := by
    have : s5.val = s3.val := bytes_injective (e5.trans e3.symm)
    rw [this]; exact List.length_pos_iff.2 (by simp_all)
  step as ⟨set, hset⟩
  refine vec_part_bind hp _ (by simp; omega) fun s7 e7 => ?_
  have l7 : s7.val.length = 1 := by
    have : s7.val = s1.val := bytes_injective (e7.trans e1.symm)
    rw [this]; scalar_tac
  have lsh : sh.val.length = 2 := by scalar_tac
  step as ⟨i4, h4⟩
  step as ⟨att, hatt⟩
  step as ⟨i5, h5⟩
  step as ⟨k, hk⟩
  step as ⟨i7, h7'⟩
  step as ⟨w, hw'⟩
  have hatt : att.val = i4.val := by rw [hatt]; scalar_tac
  have hk : k.val = i5.val := by rw [hk]; scalar_tac
  have hw' : w.val = i7.val := by rw [hw']; scalar_tac
  have size {S K} (a : (Task.batch S key K : MoulinMajority.Task G).Ok ∧ bytes b.val = encode (taskParts X y [] view (.batch S key K : MoulinMajority.Task G))) :
      K = ⟨att.val, k.val, if k.val = 0 then 0 else w.val⟩ ∧ nats set.val = (Task.batch S key K : MoulinMajority.Task G).partyList.map G.point := by
    obtain ⟨t1, t2, t3⟩ := shape a.1
    rw [← is a] at t1 t2
    have u := hshape a
    obtain ⟨x0, x1, ex⟩ := List.length_eq_two.1 lsh
    simp only [ex, nats, List.map_cons, List.map_nil, List.cons.injEq, and_true, List.getElem_cons_zero, List.getElem_cons_succ] at u h5 h7'
    have u0 : k.val = K.slots := by rw [hk, h5, u.1]
    have u1 : w.val = K.signerCount := by rw [hw', h7', u.2]
    have u2 : att.val = K.attempts := by
      have e := congrArg (fun z : Bytes => (z.getD 0 0).val) (e7.trans t1)
      have := a.1.2.2.2.2.1
      rw [bytes_getD (by omega)] at e
      rw [hatt, h4, e]; simp [le]; omega
    constructor
    · rw [u0, u1, u2]; rcases t3 with v | v
      · rw [if_pos v.1, ← v.2.1]
      · rw [if_neg v.1]
    · rw [← nats_bytes, hset, bytes_drop, e5.trans t2, counted]
      exact flat_val fun x hx => by have := hG.points_le a.1.1 x hx; have := hG.card_le key.committee; exact lt_of_le_of_lt ‹x ≤ _› (by show #(G.members key.committee) < _; omega)
  refine spec_bind (batch_spec X hw hG hs set att k w (by scalar_tac)) fun o1 ⟨h1, h2⟩ => ?_
  cases o1 with
  | none =>
    refine try_none rfl ((spec_ok _).2 ⟨fun ⟨S, K⟩ a => ?_, by simp⟩)
    obtain ⟨rfl, e⟩ := size a
    simpa using h1 S a.1 e
  | some c =>
  obtain ⟨S, a, e⟩ := h2 rfl
  obtain ⟨c', e', hc⟩ := h1 S a e
  obtain rfl : c = c' := by simpa using e'
  refine try_some (spec_bind (task_write hc) fun v hv' => ?_)
  simp only [vec_eq, bind_tc_ok]
  split
  · rename_i hb
    refine (spec_ok _).2 ⟨fun ⟨S', K⟩ a' => ?_, fun _ => ⟨(S, _), a, by rw [← hv']; simpa using Eq.symm (of_decide_eq_true hb)⟩⟩
    obtain ⟨rfl, e⟩ := size a'
    exact h1 S' a'.1 e
  · rename_i hb
    refine (spec_ok _).2 ⟨fun ⟨S', K⟩ a' => ?_, by simp⟩
    obtain ⟨rfl, e⟩ := size a'
    obtain ⟨c', e', hc'⟩ := h1 S' a'.1 e
    obtain rfl : c = c' := by simpa using e'
    exact absurd (decide_eq_true (by rw [hv', ← hc.bytes, hc'.bytes, a'.2])) hb
theorem reshare_spec {on : committee.Shared} {c : committee.Committee} {view old new : Bytes} {key : KeyInfo} {ρ : ℕ}
    (hs : SharedIs (G := G) X on view key old) (hc : CommitteeIs (G := G) c ρ new) (hρ : key.committee ≠ ρ) (set : Slice U8) :
    committee.Task.reshare (X := X.ext) on set c ⦃ r =>
      let Takes (S) := (Task.reshare S key ρ : MoulinMajority.Task G).Ok ∧ X.hashOf "cohort" [old] ≠ X.hashOf "cohort" [new] ∧
        nats set.val = (Task.reshare S key ρ : MoulinMajority.Task G).partyList.map G.point
      (∀ S, Takes S → ∃ c' ∈ r, TaskIs c' (.reshare S key ρ : MoulinMajority.Task G) (taskParts X old new view (.reshare S key ρ : MoulinMajority.Task G))) ∧
      (r.isSome → ∃ S, Takes S) ⦄ := by
  have := usize_big
  have ho := hs.2.1.indexed hG; have hn := hc.indexed hG
  have hlow := ho.low
  show _ ⦃ ReadsAs (fun S => (Task.reshare S key ρ : MoulinMajority.Task G).Ok ∧ X.hashOf "cohort" [old] ≠ X.hashOf "cohort" [new] ∧
    nats set.val = (Task.reshare S key ρ : MoulinMajority.Task G).partyList.map G.point)
    fun S c' => TaskIs c' (.reshare S key ρ : MoulinMajority.Task G) (taskParts X old new view (.reshare S key ρ : MoulinMajority.Task G)) ⦄
  unfold committee.Task.reshare committee.Task.reshare_loop committee.Committee.f
  refine spec_bind (ho.admits_spec set) fun b hb => ?_
  split
  swap
  · refine (spec_ok _).2 ⟨fun S a => absurd (hb.2 ⟨a.2.2 ▸ sorted_points hG.ok a.1.1, ?_, a.2.2 ▸ hG.points_le a.1.1⟩) ‹_›, by simp⟩
    have e : set.val.length = #S := by simpa [Task.partyList, Task.parties] using congrArg List.length a.2.2
    exact e ▸ a.1.2.2.1
  obtain ⟨hrise, hlen, hle⟩ := hb.1 ‹_›
  obtain ⟨S, hS, eS⟩ := hG.exists_set key.committee hrise hle
  have hcard : set.val.length = #S := by simpa using congrArg List.length eS
  have h128 : #S ≤ 128 := (card_le_card hS).trans ho.high
  refine spec_bind (hn.hash_spec X) fun a ha => spec_bind (ho.hash_spec X) fun a1 ha1 => ?_
  have hne : a = a1 ↔ X.hashOf "cohort" [old] = X.hashOf "cohort" [new] := by
    rw [ha, ha1]
    exact ⟨fun e => List.ofFn_injective (by rw [← bytes_arr64, ← e, bytes_arr64]), fun e => by rw [e]⟩
  simp only [Rust.array_eq, bind_tc_ok, Std.lift, to_vec_eq, decide_eq_true_eq]
  split
  · exact (spec_ok _).2 ⟨fun S u => absurd (hne.1 ‹_›) u.2.1, by simp⟩
  have ok' : (Task.reshare S key ρ : MoulinMajority.Task G).Ok := ⟨hS, card_pos.1 (by show 0 < #S; omega), hcard ▸ hlen, hρ.symm,
    hc.2.2.2.2.trans hs.2.1.2.2.2.2.symm, hc.2.2.1⟩
  have sound : Sound (.reshare S key ρ : MoulinMajority.Task G) := ⟨hG.ok, ok', hw⟩
  refine spec_bind (Pₘ := fun o : alloc.vec.Vec U8 => bytes o.val = le 1 set.val.length ++ (nats set.val).flatMap (le 2))
    (index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = le 1 set.val.length ++ (nats (set.val.take k)).flatMap (le 2) ∧ o.val.length = 1 + 2 * k)
      _ _ _ _ (by simp) ⟨by rw [show set.val.length = set.len.val by simp, ← le_cast]; simp [nats], by simp⟩ ?_ ?_) fun wide hwide => ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < set.val.length := by simpa using hi
    simp only [committee.Task.reshare_loop.body, e, bind_tc_ok, Std.lift]
    step as ⟨x, hx⟩
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_, by simp [ho', h2]; omega⟩
    rw [ho', bytes_append, h1, List.take_succ_eq_append_getElem hi, nats_append, List.flatMap_append, List.append_assoc, ← hx]
    have hx : x.val < 256 := by scalar_tac
    simp [nats, le, List.range_succ, byte, Fin.ext_iff, Nat.mod_eq_of_lt hx, Nat.div_eq_of_lt hx]
  · rintro it it' o e ⟨h1, -⟩
    simp only [committee.Task.reshare_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h1⟩
  step as ⟨holders, hh⟩
  refine spec_bind (keygen_spec X hw hG hc) fun kt hkt => spec_bind hn.n_spec fun n hn' => ?_
  refine spec_bind (task_of_spec X _ _ ho _ _) fun r ⟨a1, a2, a3, a4, a5, a6, a7⟩ => spec_bind (hn.hash_spec X) fun a2' ha2 => ?_
  have hlen7 : r.parts.val.length = 6 := by simpa [owned] using congrArg List.length a7
  refine spec_bind (push' _ _ (by omega)) fun v1 h1 => spec_bind (key_hash_spec X hs.2.2) fun a3' ha3 => ?_
  refine spec_bind (push' _ _ (by simp [*])) fun v3 h3 => (spec_ok _).2 ⟨fun S' u => ?_, fun _ => ⟨S, ok', fun e => ‹¬ _› (hne.2 e), eS⟩⟩
  obtain rfl : S' = S := same_set hG.ok u.1.1 hS (u.2.2.symm.trans eS)
  have hv : view.length = 64 := by rw [← hs.1]; simp
  have ps := parts_short X old new view (.reshare S' key ρ : MoulinMajority.Task G) hv sound.olds_le
  refine ⟨_, rfl, a1 ▸ ⟨sound, rfl, eS, hn', ho.form.2.2.1, hn.form.2.2.1, rfl, ?_, hkt.group.old⟩, by rw [a2]; rfl, a3, a4, a5.1,
    hs.2.1.2.2.2.2 ▸ a6, ?_, ps.1, ps.2, a5.2⟩
  · show nats holders.val = placesOf (Task.reshare S' key ρ : MoulinMajority.Task G) (Task.reshare S' key ρ : MoulinMajority.Task G).partyList
    rw [sound.places_olds, hh, List.range_eq_range']; simp [hcard, Task.partyList, Task.parties]
  · show owned v3.val = _
    rw [h3, h1, owned, List.map_append, List.map_append, show r.parts.val.map _ = _ from a7, hwide, eS]
    simp [taskParts, kindByte, Task.attempts, Task.partyList, Task.parties, ha2, ha3, hs.1, hcard]
theorem read_reshare_spec {on : committee.Shared} {c : committee.Committee} {view old new : Bytes} {key : KeyInfo} {ρ : ℕ}
    (hs : SharedIs (G := G) X on view key old) (hc : CommitteeIs (G := G) c ρ new) (hρ : key.committee ≠ ρ) (b : Slice U8) :
    committee.Task.read_reshare (X := X.ext) b on c ⦃ r =>
      let Takes (S) := (Task.reshare S key ρ : MoulinMajority.Task G).Ok ∧ X.hashOf "cohort" [old] ≠ X.hashOf "cohort" [new] ∧
        bytes b.val = encode (taskParts X old new view (.reshare S key ρ : MoulinMajority.Task G))
      (∀ S, Takes S → ∃ c' ∈ r, TaskIs c' (.reshare S key ρ : MoulinMajority.Task G) (taskParts X old new view (.reshare S key ρ : MoulinMajority.Task G))) ∧
      (r.isSome → ∃ S, Takes S) ⦄ := by
  have hv : view.length = 64 := by rw [← hs.1]; simp
  have short {S} (a : (Task.reshare S key ρ : MoulinMajority.Task G).Ok) := parts_short X old new view (.reshare S key ρ : MoulinMajority.Task G) hv (Sound.olds_le ⟨hG.ok, a, hw⟩)
  show _ ⦃ ReadsAs (fun S => (Task.reshare S key ρ : MoulinMajority.Task G).Ok ∧ X.hashOf "cohort" [old] ≠ X.hashOf "cohort" [new] ∧
    bytes b.val = encode (taskParts X old new view (.reshare S key ρ : MoulinMajority.Task G)))
    fun S c' => TaskIs c' (.reshare S key ρ : MoulinMajority.Task G) (taskParts X old new view (.reshare S key ρ : MoulinMajority.Task G)) ⦄
  unfold committee.Task.read_reshare committee.Task.read_reshare_loop
  step as ⟨o, ho⟩
  cases o with
  | none => exact try_none rfl ((spec_ok _).2 ⟨fun S a => absurd a.2.2.symm (ho _ (fun s u => ((short a.1).2 s u).trans_lt (by norm_num))
      (by simp [taskParts])), by simp⟩)
  | some l =>
  obtain ⟨p, hp, hsh, h8, he⟩ := ho
  refine try_some (vec_part_bind hp _ (by simp at h8 ⊢; omega) fun wide ew => ?_)
  have hmax := wide.property
  step as ⟨n, hn⟩
  refine spec_bind (Pₘ := fun o : alloc.vec.Vec U8 => nats o.val = (List.range (wide.val.length / 2)).map fun i => ((bytes wide.val).getD (2 * i + 1) 0).val)
    (index_loop _ (fun k (o : alloc.vec.Vec U8) => nats o.val = (List.range k).map fun i => ((bytes wide.val).getD (2 * i + 1) 0).val)
      _ _ _ _ (by simp) rfl ?_ ?_) fun set hset => ?_
  · rintro i it it' o hi e h1
    have hi : 2 * i.val + 1 < wide.val.length := by scalar_tac
    have hl : o.val.length = i.val := by simpa using congrArg List.length h1
    simp only [committee.Task.read_reshare_loop.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨x, hx⟩
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho', nats_append, h1, List.range_succ, List.map_append]
    simp only [List.map_cons, List.map_nil, bytes_getD hi, nats, hx, e1, e2]
  · rintro it it' o e h1
    simp only [committee.Task.read_reshare_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1]; congr 2⟩
  have pts {S} (a : (Task.reshare S key ρ : MoulinMajority.Task G).Ok) (e : bytes b.val = encode (taskParts X old new view (.reshare S key ρ : MoulinMajority.Task G))) :
      nats set.deref.val = (Task.reshare S key ρ : MoulinMajority.Task G).partyList.map G.point := by
    obtain rfl := Decodes.unique hsh he (short a).2 e
    have hw' : bytes wide.val = le 1 ((Task.reshare S key ρ : MoulinMajority.Task G).partyList.map G.point).length ++ ((Task.reshare S key ρ : MoulinMajority.Task G).partyList.map G.point).flatMap (le 2) :=
      ew.trans (by simp [taskParts])
    rw [deref_val, hset, ← bytes_length, hw']
    exact wide_read _ _ fun x hx => lt_of_le_of_lt (hG.points_le a.1 x hx) (lt_of_le_of_lt (hG.card_le _) (by norm_num))
  refine spec_bind (reshare_spec X hw hG hs hc hρ _) fun o1 ⟨h1, h2⟩ => ?_
  cases o1 with
  | none => exact try_none rfl ((spec_ok _).2 ⟨fun S a => by simpa using h1 S ⟨a.1, a.2.1, pts a.1 a.2.2⟩, by simp⟩)
  | some c0 =>
  obtain ⟨S, a⟩ := h2 rfl
  obtain ⟨c', e', hc0⟩ := h1 S a
  obtain rfl : c0 = c' := by simpa using e'
  refine try_some (spec_bind (task_write hc0) fun v hv' => ?_)
  simp only [vec_eq, bind_tc_ok]
  split
  · rename_i hb
    exact (spec_ok _).2 ⟨fun S' a' => h1 S' ⟨a'.1, a'.2.1, pts a'.1 a'.2.2⟩,
      fun _ => ⟨S, a.1, a.2.1, by rw [← hv']; simpa using Eq.symm (of_decide_eq_true hb)⟩⟩
  · rename_i hb
    refine (spec_ok _).2 ⟨fun S' a' => ?_, by simp⟩
    obtain ⟨c', e', hc'⟩ := h1 S' ⟨a'.1, a'.2.1, pts a'.1 a'.2.2⟩
    obtain rfl : c0 = c' := by simpa using e'
    exact absurd (decide_eq_true (by rw [hv', ← hc0.bytes, hc'.bytes, a'.2.2])) hb
end Refine.Moulin

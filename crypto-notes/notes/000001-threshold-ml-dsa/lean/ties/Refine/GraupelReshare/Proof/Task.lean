import Refine.GraupelReshare.Proof.Decode
import Refine.Graupel.Proof.Keys
import Refine.Graupel.Proof.Task
import Refine.GraupelReshare.Proof.Relay
/-! # Committees and requests -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
open Decode RunProof
variable (C : Setting)
theorem seats_keys {x : graupel_reshare.Committee} {r : C.L.Place} (h : Seats C.ek x r) :
    x.keys.length = C.L.n r ∧ ∀ k ∈ x.keys.val, k.length = 1568 := by
  have e := h.2.2
  refine ⟨by have := congrArg List.length e; rw [List.length_map, List.length_map, List.length_range] at this; exact this, fun k hk => ?_⟩
  have : bytes k.val ∈ (List.range (C.L.n r)).map fun j => List.ofFn (C.ek (r, .ofNat 128 j)) := e ▸ List.mem_map_of_mem hk
  obtain ⟨j, -, hj⟩ := List.mem_map.1 this
  have := congrArg List.length hj
  rw [List.length_ofFn, bytes_length] at this
  exact this.symm
theorem committee_named (x : graupel_reshare.Committee) (hl : x.keys.length ≤ 2 ^ 10) (hk : ∀ k ∈ x.keys.val, k.length ≤ 2 ^ 12) :
    C.X.hash_committee x.threshold x.order x.keys.deref ⦃ d => ∀ r, Seats C.ek x r → dig d = C.named r ⦄ := by
  refine spec_mono (C.hashes.committee x hl hk) fun d hd r h => ?_
  have hN := (C.sizes r).2.2
  rw [hd, h.1, h.2.1, h.2.2, (seats_keys C h).1, Setting.named, roster]
  congr 3
  refine List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_take, List.length_finRange]; omega)
    fun j h1 h2 => ?_
  have : j < C.L.n r := by rwa [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_finRange]
  congr 3; exact Fin.ext (by simp only [Fin.val_ofNat, Fin.val_cast]; omega)
theorem committee_hash_spec (x : graupel_reshare.Committee) (r : C.L.Place) (h : Seats C.ek x r) :
    @graupel_reshare.Committee.hash C.X x ⦃ d => dig d = C.named r ⦄ := by
  obtain ⟨hl, hk⟩ := seats_keys C h
  have hN := (C.sizes r).2.2
  unfold graupel_reshare.Committee.hash
  refine spec_mono (committee_named C x (by rw [hl]; omega) fun k hk' => by rw [hk k hk']; norm_num) fun d hd => hd r h
theorem taken_spec (y : Slice (Str 129#usize)) (a : Str 64#usize) (p : U8) (i : Party) (h : Names p i) :
    graupel_reshare.place_taken y a p ⦃ b => (b ↔ Taken y (dig a) i) ⦄ := by
  refine spec_mono (place_taken_spec y a p) fun b hb => hb.trans (exists_congr fun n => and_congr_right fun _ => ?_)
  rw [Are, ofFn_fixed 64 _ (by simp), bytes_inj]
  refine and_congr_right fun _ => ⟨fun e => ⟨p, e, h⟩, fun ⟨q, e, h'⟩ => ?_⟩
  obtain rfl : q = p := by have : q.val = p.val := h'.trans h.symm; scalar_tac
  exact e
theorem committee_clone (x : graupel_reshare.Committee) : graupel_reshare.Committee.Insts.CoreCloneClone.clone x = .ok x := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := (core.clone.CloneallocvecVec core.clone.CloneU8).clone)
    (s := x.keys.slice) fun v _ => vec_clone v)
  simp [graupel_reshare.Committee.Insts.CoreCloneClone.clone, alloc.vec.CloneVec.clone, e, ← h, lift]
theorem named_id_spec (k : graupel.key.GroupKey) (id : Digest) (hk : Named C.X.toExt k id) :
    @graupel.key.GroupKey.id C.X.toExt k ⦃ d => dig d = id ⦄ := by
  unfold graupel.key.GroupKey.id
  step with Refine.Graupel.Keys.group_encode_spec k as ⟨e, he⟩
  exact hk _ (by simpa [alloc.vec.Vec.deref] using he)
theorem seats_sound {x : graupel_reshare.Committee} {r : C.L.Place} (h : Seats C.ek x r) : Sound C.M x := by
  obtain ⟨hl, hk⟩ := seats_keys C h
  obtain ⟨h1, h2, h3⟩ := C.sizes r
  refine ⟨by rw [h.1]; exact h1, by rw [hl, h.1]; exact h2, by rw [hl]; exact h3, fun k hk' => ?_⟩
  have e := h.2.2
  have : bytes k.val ∈ (List.range (C.L.n r)).map fun j => List.ofFn (C.ek (r, .ofNat 128 j)) := e ▸ List.mem_map_of_mem hk'
  obtain ⟨j, hj, hj'⟩ := List.mem_map.1 this
  exact ⟨_, hj'.symm, C.valid _ (by simp [Fin.ofNat, Nat.mod_eq_of_lt (show j < 128 by have := List.mem_range.1 hj; omega)]; exact List.mem_range.1 hj)⟩
theorem taskOf_parts (q : Request C.L) : (taskOf C.named q).length = 192 + #q.signers ∧
    (taskOf C.named q).take 64 = List.ofFn q.handle ∧ ((taskOf C.named q).drop 64).take 64 = List.ofFn (C.named q.old) ∧
    ((taskOf C.named q).drop 128).take 64 = List.ofFn (C.named q.new) ∧ (taskOf C.named q).drop 192 = numbers q.signers := by
  unfold taskOf
  simp only [List.length_append, List.length_ofFn, numbers_length, List.append_assoc]
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · rw [List.take_append_of_le_length (by simp)]; simp
  · rw [List.drop_append_of_le_length (by simp)]; simp
  · rw [show 128 = 64 + 64 from rfl, ← List.drop_drop, List.drop_left' (by simp), List.drop_left' (by simp)]; simp
  · rw [show 192 = 64 + 128 from rfl, ← List.drop_drop, List.drop_left' (by simp), show 128 = 64 + 64 from rfl, ← List.drop_drop,
      List.drop_left' (by simp), List.drop_left' (by simp)]
theorem bytes_dig (d : Str 64#usize) : bytes d.val = List.ofFn (dig d) := (ofFn_fixed 64 _ (by simp)).symm
/-- The tests of Task::decode, where d₁ and d₂ are the hashes of the committees. -/
def Accepts (k : graupel.key.GroupKey) (id : Digest) (old new : graupel_reshare.Committee) (x : List U8) (d₁ d₂ : Str 64#usize) : Prop :=
  192 + k.threshold.val ≤ x.length ∧ bytes (x.take 64) = List.ofFn id ∧ (x.drop 64).take 64 = d₁.val ∧ (x.drop 128).take 64 = d₂.val ∧
  Sound C.M old ∧ Sound C.M new ∧ old.threshold = k.threshold ∧ old.keys.val.length = k.parties.val ∧
  ((nats (x.drop 192)).Pairwise (· < ·) ∧ ∀ y ∈ nats (x.drop 192), 1 ≤ y ∧ y ≤ k.parties.val) ∧ old.order.val < new.order.val ∧
  (old.keys.val.map (·.val) ++ new.keys.val.map (·.val)).Nodup
theorem slice_ne (a b : Slice U8) : core.cmp.PartialEq.ne.trait_default
    (graupel_reshare.Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b = .ok (!decide (a.val = b.val)) :=
  ne_of_eq (graupel_reshare.Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) (slice_eq a b)
set_option maxHeartbeats 1600000 in
theorem decode_cases (k : graupel.key.GroupKey) (id : Digest) (old new : graupel_reshare.Committee) (x : Slice U8)
    (hk : Named C.X.toExt k id) (ho : old.keys.length ≤ 2 ^ 10 ∧ ∀ y ∈ old.keys.val, y.length ≤ 2 ^ 12)
    (hn : new.keys.length ≤ 2 ^ 10 ∧ ∀ y ∈ new.keys.val, y.length ≤ 2 ^ 12) :
    ∃ d₁ d₂ : Str 64#usize, (∀ r, Seats C.ek old r → dig d₁ = C.named r) ∧ (∀ r, Seats C.ek new r → dig d₂ = C.named r) ∧
      ∀ P : core.result.Result graupel_reshare.Task graupel.Abort → Prop,
      (Accepts C k id old new x.val d₁ d₂ → C.X.hash_reshare_task x ⦃ i =>
        ∀ v : alloc.vec.Vec U8, v.val = x.val.drop 192 → P (.Ok ⟨i, old, new, v⟩) ⦄) →
      (¬ Accepts C k id old new x.val d₁ d₂ → P (.Err .BadTask)) → @graupel_reshare.Task.decode C.X k old new x ⦃ out => P out ⦄ := by
  have := usize_big
  obtain ⟨d₁, e₁, h₁⟩ := spec_imp_exists (committee_named C old ho.1 ho.2)
  obtain ⟨d₂, e₂, h₂⟩ := spec_imp_exists (committee_named C new hn.1 hn.2)
  obtain ⟨d, ed, hd⟩ := spec_imp_exists (named_id_spec C k id hk)
  obtain ⟨b₁, eb₁, hb₁⟩ := spec_imp_exists (valid_spec C old ho.1)
  obtain ⟨b₂, eb₂, hb₂⟩ := spec_imp_exists (valid_spec C new hn.1)
  obtain ⟨b₃, eb₃, hb₃⟩ := spec_imp_exists (keys_apart_spec old new ho.1 hn.1)
  have e₁' : @graupel_reshare.Committee.hash C.X old = .ok d₁ := e₁
  have e₂' : @graupel_reshare.Committee.hash C.X new = .ok d₂ := e₂
  refine ⟨d₁, d₂, h₁, h₂, fun P good bad => ?_⟩
  unfold graupel_reshare.Task.decode
  simp only [lift, bind_tc_ok, ed, e₁', e₂', eb₁, eb₂, eb₃, full_index, committee_clone, slice_ne]
  step as ⟨i2, e2⟩
  split
  · exact spec_ok_of (bad fun h => by have := h.1; scalar_tac)
  have hlen : 192 + k.threshold.val ≤ x.val.length := by scalar_tac
  step as ⟨s, hs⟩
  have hs' : s.val = x.val.take 64 := by rw [hs]; simp [List.slice]
  split
  · rename_i h; refine spec_ok_of (bad fun g => ?_)
    simp only [to_slice_val, hs', Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact h (bytes_inj.1 (by rw [g.2.1, bytes_dig, hd]))
  rename_i p1
  simp only [to_slice_val, hs', Bool.not_eq_true', decide_eq_false_iff_not, not_not] at p1
  step as ⟨s2, hs2⟩
  have hs2' : s2.val = (x.val.drop 64).take 64 := by rw [hs2]; simp [List.slice]
  split
  · rename_i h; refine spec_ok_of (bad fun g => ?_)
    simp only [to_slice_val, hs2', Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact h g.2.2.1
  rename_i p2
  simp only [to_slice_val, hs2', Bool.not_eq_true', decide_eq_false_iff_not, not_not] at p2
  step as ⟨s4, hs4⟩
  have hs4' : s4.val = (x.val.drop 128).take 64 := by rw [hs4]; simp [List.slice]
  split
  · rename_i h; refine spec_ok_of (bad fun g => ?_)
    simp only [to_slice_val, hs4', Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact h g.2.2.2.1
  rename_i p3
  simp only [to_slice_val, hs4', Bool.not_eq_true', decide_eq_false_iff_not, not_not] at p3
  split
  swap
  · rename_i h; exact spec_ok_of (bad fun g => h (hb₁.2 g.2.2.2.2.1))
  rename_i p4
  split
  swap
  · rename_i h; exact spec_ok_of (bad fun g => h (hb₂.2 g.2.2.2.2.2.1))
  rename_i p5
  step as ⟨sg, hsg⟩
  split
  · rename_i h; exact spec_ok_of (bad fun g => by simp [g.2.2.2.2.2.2.1] at h)
  rename_i p6
  split
  · rename_i h; exact spec_ok_of (bad fun g => by have := g.2.2.2.2.2.2.2.1; scalar_tac)
  rename_i p7
  step with Decode.rising_spec as ⟨b5, hb5⟩
  have hp : (UScalar.cast .Usize k.parties).val = k.parties.val := by scalar_tac
  rw [hp, hsg] at hb5
  split
  swap
  · rename_i h; exact spec_ok_of (bad fun g => h (hb5.2 g.2.2.2.2.2.2.2.2.1))
  rename_i p8
  split
  · rename_i h; exact spec_ok_of (bad fun g => by have := g.2.2.2.2.2.2.2.2.2.1; scalar_tac)
  rename_i p9
  split
  swap
  · rename_i h; exact spec_ok_of (bad fun g => h (hb₃.2 g.2.2.2.2.2.2.2.2.2.2))
  rename_i p10
  have g : Accepts C k id old new x.val d₁ d₂ := ⟨hlen, by rw [p1, bytes_dig, hd], p2, p3, hb₁.1 p4, hb₂.1 p5, UScalar.eq_of_val_eq (by simpa using p6),
    by scalar_tac, hb5.1 p8, by scalar_tac, hb₃.1 p10⟩
  unfold graupel_reshare.hash.reshare_task
  step with good g as ⟨i, hi⟩
  step as ⟨v, hv⟩
  exact hi v (by rw [hv, hsg])
theorem seats_small {x : graupel_reshare.Committee} {r : C.L.Place} (h : Seats C.ek x r) :
    x.keys.length ≤ 2 ^ 10 ∧ ∀ y ∈ x.keys.val, y.length ≤ 2 ^ 12 := by
  obtain ⟨hl, hk⟩ := seats_keys C h
  have := (C.sizes r).2.2
  exact ⟨by omega, fun y hy => by rw [hk y hy]; norm_num⟩
theorem seats_apart {old new : graupel_reshare.Committee} {a b : C.L.Place} (ho : Seats C.ek old a) (hn : Seats C.ek new b)
    (hab : a ≠ b) : (old.keys.val.map (·.val) ++ new.keys.val.map (·.val)).Nodup := by
  refine List.Nodup.of_map bytes ?_
  rw [List.map_append, List.map_map, List.map_map]
  have eo := ho.2.2
  have en := hn.2.2
  simp only [Function.comp_def]
  rw [eo, en]
  have small : ∀ r : C.L.Place, ∀ j < C.L.n r, (Fin.ofNat 128 j : Party).val = j := fun r j hj =>
    Nat.mod_eq_of_lt (lt_of_lt_of_le hj (C.sizes r).2.2)
  have key : ∀ r r' : C.L.Place, ∀ j < C.L.n r, ∀ j' < C.L.n r',
      List.ofFn (C.ek (r, .ofNat 128 j)) = List.ofFn (C.ek (r', .ofNat 128 j')) → r = r' ∧ j = j' := fun r r' j hj j' hj' e => by
    have := C.apart (r, .ofNat 128 j) (r', .ofNat 128 j') (by rw [small r j hj]; exact hj) (by rw [small r' j' hj']; exact hj')
      (List.ofFn_injective e)
    obtain ⟨h1, h2⟩ := Prod.mk.inj this
    exact ⟨h1, by rw [← small r j hj, h2, small r' j' hj']⟩
  refine List.nodup_append.2 ⟨?_, ?_, fun u hu v hv e => ?_⟩
  · exact List.nodup_range.map_on fun j hj j' hj' e => (key a a j (List.mem_range.1 hj) j' (List.mem_range.1 hj') e).2
  · exact List.nodup_range.map_on fun j hj j' hj' e => (key b b j (List.mem_range.1 hj) j' (List.mem_range.1 hj') e).2
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hu
    obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hv
    exact hab (key a b j (List.mem_range.1 hj) j' (List.mem_range.1 hj') e).1
theorem task_decode_spec (k : graupel.key.GroupKey) (id : Digest) (old new : graupel_reshare.Committee) (x : Slice U8)
    (a b : C.L.Place) (hk : Named C.X.toExt k id) (ho : Seats C.ek old a) (hn : Seats C.ek new b) :
    @graupel_reshare.Task.decode C.X k old new x ⦃ out => match out with
      | .Ok y => ∃ S, bytes x.val = taskOf C.named ⟨a, id, S, b⟩ ∧ C.Admitted k id ⟨a, id, S, b⟩ ∧ y.old = old ∧ y.new = new ∧
          bytes y.signers.val = numbers S ∧ dig y.id = C.F.hash (.inr (Request.task ⟨a, id, S, b⟩ C.named))
      | .Err e => e = .BadTask ∧ ∀ h S, bytes x.val = taskOf C.named ⟨a, h, S, b⟩ → ¬ C.Admitted k id ⟨a, h, S, b⟩ ⦄ := by
  obtain ⟨d₁, d₂, h₁, h₂, main⟩ := decode_cases C k id old new x hk (seats_small C ho) (seats_small C hn)
  obtain ⟨hol, -⟩ := seats_keys C ho
  have hol' : old.keys.val.length = C.L.n a := hol
  have hNa := (C.sizes a).2.2
  refine main _ (fun g => ?_) fun bad => ⟨rfl, fun h S e ad => bad ?_⟩
  · obtain ⟨g1, g2, g3, g4, -, -, g7, g8, g9, g10, -⟩ := g
    obtain ⟨S, eS, hS⟩ := (Refine.Graupel.Tasks.rises_numbers (by omega)).1 g9
    have e : bytes x.val = taskOf C.named ⟨a, id, S, b⟩ := by
      have s1 : x.val.drop 64 = (x.val.drop 64).take 64 ++ x.val.drop 128 := by
        rw [show 128 = 64 + 64 from rfl, ← List.drop_drop, List.take_append_drop]
      have s2 : x.val.drop 128 = (x.val.drop 128).take 64 ++ x.val.drop 192 := by
        rw [show 192 = 128 + 64 from rfl, ← List.drop_drop, List.take_append_drop]
      rw [← List.take_append_drop 64 x.val, s1, s2, bytes_append, bytes_append, bytes_append, g2, g3, g4, eS, bytes_dig, bytes_dig,
        h₁ a ho, h₂ b hn, taskOf]
      simp only [List.append_assoc]
    have hc : x.val.length = 192 + #S := by rw [← bytes_length, e, (taskOf_parts C _).1]
    have ht : k.threshold.val = C.L.t a := by rw [← g7, ho.1]
    refine spec_mono (C.hashes.task x _ _ _ _ e) fun i hi v hv => ⟨S, e, ⟨⟨fun j hj => ?_, ?_, ?_⟩, rfl, ht, ?_⟩, rfl, rfl, by rw [hv, eS], hi⟩
    · have := hS j hj; show j.val < C.L.n a; omega
    · show C.L.t a ≤ #S; omega
    · show a < b; rw [Fin.lt_def, ← ho.2.1, ← hn.2.1]; exact g10
    · show k.parties.val = C.L.n a; omega
  · obtain ⟨⟨a1, a2, a3⟩, rfl, a5, a6⟩ := ad
    obtain ⟨t1, t2, t3, t4, t5⟩ := taskOf_parts C ⟨a, h, S, b⟩
    rw [← e] at t1 t2 t3 t4 t5
    dsimp only at a1 a2 a3 a5 a6 t1 t2 t3 t4 t5
    refine ⟨by rw [bytes_length] at t1; omega, by rw [bytes_take, t2], bytes_inj.1 ?_, bytes_inj.1 ?_, seats_sound C ho,
      seats_sound C hn, UScalar.eq_of_val_eq (by rw [ho.1, a5]), by omega, ?_, ?_, seats_apart C ho hn a3.ne⟩
    · rw [bytes_take, bytes_drop, t3, bytes_dig, h₁ a ho]
    · rw [bytes_take, bytes_drop, t4, bytes_dig, h₂ b hn]
    · exact (Refine.Graupel.Tasks.rises_numbers (by omega)).2 ⟨S, by rw [bytes_drop, t5], fun j hj => by have := a1 j hj; omega⟩
    · rw [ho.2.1, hn.2.1]; exact a3
theorem keyed_spec (y : graupel_reshare.Task) (n : Usize) (q : Request C.L) (k : Number) (hn : Seats C.ek y.new q.new)
    (hs : bytes y.signers.val = numbers q.signers) (hk : k ∈ members q) (hp : n.val = place (members q) k) :
    graupel_reshare.Task.keyed y n ⦃ v => nats v.val = ({j | q.Keyed k j} : Finset Number).sort.map (place (members q)) ⦄ := by
  have := usize_big
  have hN := (C.sizes q.new).2.2
  have hl : y.signers.val.length = #q.signers := by rw [← bytes_length, hs, numbers_length]
  have hkl : y.new.keys.val.length = C.L.n q.new := (seats_keys C hn).1
  have hc := card_le q.signers
  have hcm := card_members (q := q) hN
  unfold graupel_reshare.Task.keyed graupel_reshare.Task.keyed_loop
  step as ⟨all, hall⟩
  have hall' : all.val = #(members q) := by scalar_tac
  let p (j : ℕ) : Bool := decide (j ≠ n.val ∧ (#q.signers ≤ n.val ∨ #q.signers ≤ j))
  refine index_loop _ (fun m (v : alloc.vec.Vec Usize) => nats v.val = (List.range m).filter p) _ _ _ _ (Nat.zero_le _) rfl ?_ ?_
  · intro m it it' v hm hit hv
    have hvl : v.val.length ≤ m.val := by
      rw [← nats_length, hv]; exact (List.length_filter_le _ _).trans (by simp)
    simp only [graupel_reshare.Task.keyed_loop.body, hit, bind_tc_ok]
    step*
    all_goals refine ⟨_, rfl, ?_⟩
    all_goals rw [List.range_succ, List.filter_append, ← hv]
    · have : p m.val = true := by simp only [p, decide_eq_true_eq]; scalar_tac
      simp [*, nats]
    · have : p m.val = true := by simp only [p, decide_eq_true_eq]; scalar_tac
      simp [*, nats]
    · have : p m.val = false := by simp only [p, decide_eq_false_iff_not]; scalar_tac
      simp [this]
    · have : p m.val = false := by simp only [p, decide_eq_false_iff_not]; scalar_tac
      simp [this]
  · intro it it' v hit hv
    simp only [graupel_reshare.Task.keyed_loop.body, hit, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rw [hv, hall']
    have new_iff : ∀ j ∈ members q, q.New j ↔ #q.signers ≤ place (members q) j := fun j hj => mem_news.symm.trans (news_iff hj)
    have big : ∀ j ∈ members q, 128 ≤ j.val ↔ q.New j := fun j hj =>
      ⟨fun h => (mem_members.1 hj).resolve_left fun o => absurd o.1 (by omega), fun h => h.1⟩
    have e1 : List.range #(members q) = (members q).sort.map (place (members q)) := by
      refine List.ext_getElem? fun i => ?_
      by_cases hi : i < #(members q)
      · obtain ⟨j, hj, rfl⟩ := exists_place hi
        rw [List.getElem?_map, sort_place hj, List.getElem?_range hi]; rfl
      · rw [List.getElem?_eq_none (by simpa using hi), List.getElem?_eq_none (by simpa using hi)]
    rw [e1, List.filter_map]
    congr 1
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (((members q).pairwise_sort _).filter _) (Finset.pairwise_sort _ _) ?_
    refine (List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).filter _) (Finset.sort_nodup _ _)).2 fun j => ?_
    simp only [List.mem_filter, Finset.mem_sort, Function.comp, p, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and, hp]
    constructor
    · rintro ⟨hj, h1, h2⟩
      refine ⟨fun e => h1 (by rw [e]), ?_⟩
      rcases h2 with h2 | h2
      · exact (mem_members.1 hj).symm.imp_right fun o => ⟨o, (big k hk).2 ((new_iff k hk).2 h2)⟩
      · exact .inl ((new_iff j hj).2 h2)
    · rintro ⟨h1, h2⟩
      have hj : j ∈ members q := mem_members.2 (h2.symm.imp_left And.left)
      refine ⟨hj, fun e => h1 (place_inj' hj hk e), ?_⟩
      rcases h2 with h2 | h2
      · exact .inr ((new_iff j hj).1 h2)
      · exact .inl ((new_iff k hk).1 ((big k hk).1 h2.2))
end Refine.GraupelReshare

import Refine.MoulinUnaided.Proof.BatchCode
/-! # Steps that key generation and resharing share -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
variable [X : Ext] {ch : Chan} {L : channel.Landed} {l : Landed} {fs : List Field} (w : Wide) {n : channel.Channel}

omit X in
theorem Ends.split {α β} {R : α → β → Prop} {r x} (h : Ends R r x) :
    (∃ e, r = .Err e ∧ x = .error e) ∨ ∃ a b, r = .Ok a ∧ x = .ok b ∧ R a b := by
  cases r <;> cases x <;> simp only [Ends] at h
  exacts [.inr ⟨_, _, rfl, rfl, h⟩, .inl ⟨_, rfl, h ▸ rfl⟩]
theorem field_count (h : LandedIs L l) : channel.Landed.count L ⦃ n => n.val = l.fields.length ⦄ :=
  (spec_ok _).2 (by rw [← h.fields.eq]; simp)
omit X in
theorem vec_append {T} (v u : alloc.vec.Vec T) (h : v.val.length + u.val.length ≤ Usize.max) :
    alloc.vec.Vec.append Global v u ⦃ r => r.1.val = v.val ++ u.val ⦄ := by
  unfold alloc.vec.Vec.append; rw [dif_pos (by simpa using h)]; exact (spec_ok _).2 (by simp)
omit X in
theorem len_each {α} (e : List Form) (t : List α) : len (t.flatMap fun _ => e) = len e * t.length := by
  induction t with
  | nil => simp [len]
  | cons a t ih => rw [List.flatMap_cons, len_append, ih, List.length_cons]; ring
/-- The last private field of a reply, which hands this party an entry of each other sender. -/
theorem last_private (w : Wide) (hl : Heard ch fs L l) (p : ch.party) {e src dst a} (hf : fs = a ++ [plain .handed e src dst])
    (gets : ch.place ∈ ch.parties.places dst) {β} {f : Slice U8 → Result β} {Q}
    (go : ∀ y, bytes y.val = l.tail 1 → y.val.length = len e * (ch.parties.others src ch.place).length → f y ⦃ Q ⦄) :
    (do let i ← channel.Landed.count L; let j ← i - 1#usize; let y ← channel.Landed.impl.private L j; f y) ⦃ Q ⦄ := by
  have count : l.fields.length = a.length + 1 := by rw [hl.2.2, hf]; simp
  refine spec_bind (field_count hl.1) fun i hi => spec_bind (Usize.sub_spec (by simp; omega)) fun j hj => ?_
  have hj : j.val = a.length := by scalar_tac
  have := hl.1.counts.2
  refine spec_bind (private_spec w hl.1 (by omega)) fun y hy => go y ?_ ?_
  · rw [hy, Landed.tail, count, Nat.add_sub_cancel, hj, List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega),
      List.getD_eq_getElem _ _ (by omega)]; simp
  · have := ((hl.2.1.2 j.val _ (by rw [hj, hl.2.2, hf]; simp; rfl)).2 p).1
    rw [← hy, bytes, List.length_map] at this
    rw [this, ← len_each]; simp [Field.own, plain, gets, Field.entryOf, List.flatMap]
omit X in
theorem started_eq {ε ω} {En : Engine ε ω} {p p' : Prep ε} {i} (e : p.takeProducts En ch l i = .ok p') :
    started (if ch.party then some (p'.fresh, p'.products, decide (ch.place = 0)) else none) = begun ch p := by
  unfold Prep.takeProducts at e; unfold begun started
  split_ifs at e ⊢
  · rcases e1 : due p.engine with _ | x <;> simp only [e1, ok_bind, err_bind, reduceCtorEq] at e
    rcases e2 : En.projected x l i with _ | x <;> simp only [e2, ok_bind, err_bind, reduceCtorEq] at e
    cases e; rfl
  · rfl
omit X in
theorem role_eq (a b : List Fp) : role (if ch.party then some (a, b, decide (ch.place = 0)) else none) = roleOf ch := by
  unfold role roleOf; split_ifs with p <;> simp [p]
omit X in
theorem sized_append {gs d e} (h : List.Forall₂ (Sized ch) fs (withFirst fs d).data) (hd : d.length = fs.length)
    (h' : List.Forall₂ (Sized ch) gs e) : List.Forall₂ (Sized ch) (fs ++ gs) (withFirst (fs ++ gs) (d ++ e)).data := by
  have := h'.length_eq
  simp only [withFirst, hd, Nat.sub_self, List.replicate_zero, List.append_nil, List.length_append, this] at h ⊢
  exact List.rel_append h h'
omit X in
theorem sized_handed {e src dst} {x : Bytes} (h : ch.place ∈ ch.parties.places src →
    x.length = len e * (ch.parties.others dst ch.place).length) : Sized ch (plain .handed e src dst) x := fun _ c => by
  simp only [plain] at c
  rw [h c, ← len_each]; simp only [plain, Field.sent, if_pos c, Field.entryOf, ite_self, List.map_const', List.flatMap]
omit X in
theorem Lengths.length {d} (h : Lengths d fs) : d.length = fs.length := by simpa using congrArg List.length h
theorem OpensAs.rows {ι κ m} [Fintype κ] {o first} {e : ι ≃ Fin m} {h : ι → Held κ} {c y} (ho : OpensAs o first e h c y) :
    o.public.val.length = m := by
  obtain ⟨_, _, _, h, -⟩ := ho
  simpa using h.known.length_eq
omit X in
theorem below_chunk {l : List U64} {v : List Fp} (h : Holding l v) {m} (hm : l.length = m) : Below P l (chunk m v 0) := by
  simpa [← hm] using first_of h (n := m) hm.ge
omit X in
theorem holding_drop {ty m} {l : List (UScalar ty)} {v : List (ZMod m)} (h : Holding l v) (k) : Holding (l.drop k) (v.drop k) := by
  simpa [Holding, nats, List.map_drop] using congrArg (List.drop k) h
omit X in
theorem wide_of {R : Type} (x : Fin 1301 → R) : wideValues (wideOf x) = x := by
  funext i; refine Fin.addCases (m := 5 * 256) (n := 21) (fun i => ?_) (fun i => ?_) i <;> simp [wideValues, wideOf] <;> rfl
omit X in
theorem listed_model {C : Com} (hC : C.Valid) {x : List U32} {v : List Fq} (h : Holding x v) (hx : x.length = 21 * C.N) :
    nats x = listedValues C.model (listsOf v) ∧ C.model.T ≤ C.model.parties.card ∧ C.model.parties.card ≤ 128 := by
  have nd : C.indices.Nodup := List.nodup_range'
  have card : C.model.parties.card = C.N := (List.toFinset_card_of_nodup nd).trans List.length_range'
  have few := hC.2.2.2.1
  refine ⟨?_, card ▸ hC.2.2.1, card ▸ few⟩
  have sorted : C.model.parties.sort (· ≤ ·) = C.indices :=
    (List.toFinset_sort _ nd).2 ((List.pairwise_lt_range' 1).imp le_of_lt)
  have rk i (hi : i ∈ C.indices) : rank C.model.parties i = i := by
    have : 1 ≤ i ∧ i < 1 + C.N := List.mem_range'_1.1 hi
    rw [rank, show C.model.parties.filter (· ≤ i) = Finset.Icc 1 i by
      ext j; simp only [Com.model, Com.indices, Finset.mem_filter, List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]; omega]
    simp
  rw [listedValues, sorted, h, List.flatMap_congr (g := fun i => (List.range 21).map fun j => (v.getD (21 * (i - 1) + j) 0).val) fun i hi => ?_]
  · have lv : v.length = 21 * C.N := h.length ▸ hx
    have : ∀ N (v : List Fq), v.length = 21 * N → v.map ZMod.val =
        (List.range' 1 N).flatMap fun i => (List.range 21).map fun j => (v.getD (21 * (i - 1) + j) 0).val := fun N v lv => by
      rw [List.range'_eq_map_range, List.flatMap_map]
      refine List.ext_getElem? fun k => ?_
      induction N generalizing v k with
      | zero => simp [List.length_eq_zero_iff.1 lv]
      | succ N ih =>
        rw [List.range_succ (n := N), List.flatMap_append, List.flatMap_singleton]
        have e := ih (v.take (21 * N)) (by simp; omega)
        have e' : (List.range N).flatMap (fun a => (List.range 21).map fun j => (v.getD (21 * (1 + a - 1) + j) 0).val) =
            (v.take (21 * N)).map ZMod.val := by
          rw [List.ext_getElem? e]
          refine List.flatMap_congr fun a ha => List.map_congr_left fun j hj => ?_
          have := List.mem_range.1 ha; have := List.mem_range.1 hj
          simp only [List.getD_eq_getElem?_getD, List.getElem?_take]; rw [if_pos (by omega)]
        rw [e']
        conv_lhs => rw [← List.take_append_drop (21 * N) v, List.map_append]
        congr 2
        exact List.ext_getElem (by simp; omega) fun j h1 _ => by
          have : 21 * N + j < v.length := by simp at h1; omega
          simp [List.getD_eq_getElem?_getD, this]
    exact this _ _ lv
  · have : 1 ≤ i ∧ i < 1 + C.N := List.mem_range'_1.1 hi
    refine List.ext_getElem (by simp) fun j h1 _ => ?_
    simp only [List.getElem_ofFn, listsOf, rk i hi, List.getElem_map, List.getElem_range, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
theorem matrix_spec {expand : Rho → Mat} (hx : ∀ rho, Expands rho (expand rho)) {s : Slice U64} {sd : LateSeed} (h : Below P s.val sd) {β}
    {f : moulin_core.fips.Matrix → Result β} {Q} (go : ∀ m, MatrixIs m sd.rho (expand sd.rho) → f m ⦃ Q ⦄) :
    (do let a ← convert.rho s; let m ← moulin_core.fips.Matrix.expand a; f m) ⦃ Q ⦄ := by
  refine spec_bind (converts.2.1 s sd h) fun a ha => ?_
  obtain rfl : a = arr 32#usize sd.rho := (Array.eq_iff _ _).2 ((fixed_inj (by simp) (by simp)).1 (ha.trans (fixed_arr 32#usize _).symm))
  exact spec_bind (MoulinUnaided.expand_spec (hx _)) go
include w
theorem write_padded {z : Slice U64} {v : List Fp} {s i} (hz : Holding z.val (ch.pad calls s i v)) (few : v.length ≤ 2 ^ 20) :
    moulin_core.pack.write_values moulin_core.field.Fp.Insts.Moulin_coreFieldScalar (alloc.vec.Vec.deref ⟨z⟩) ⦃ y =>
      bytes y.val = packMod (ch.pad calls s i v) ⦄ ∧ (alloc.vec.Vec.len ⟨z⟩).val = v.length := by
  unfold Wide at w
  exact ⟨write_values_p (by rw [show (alloc.vec.Vec.deref ⟨z⟩).val = z.val by simp]; exact hz) (by simp [Chan.pad]; omega),
    hz.length.trans (by simp [Chan.pad])⟩
omit w X in
theorem sized_all (old : ¬ ch.parties.IsNew ch.place) (O s i) (v : List Fp) : Sized ch (toAll v.length) (packMod (ch.pad O s i v)) := by
  have := sized_of (ch := ch) (fs := [toAll v.length]) (d := [packMod (ch.pad O s i v)]) old
    (by simp [Lengths, packMod_length, Chan.pad, toAll, plain]) (by simp [toAll, plain])
  exact (List.forall₂_cons.1 this).1
end Refine.MoulinUnaided.Wire

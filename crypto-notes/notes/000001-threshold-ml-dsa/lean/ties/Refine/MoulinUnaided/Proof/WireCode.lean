import Refine.MoulinUnaided.Statement.Reading
import Refine.MoulinUnaided.Proof.CoreBytes
import Refine.MoulinUnaided.Proof.Cut
import Refine.MoulinUnaided.Proof.Append
/-! # src/parties.rs and src/wire.rs -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust moulin_unaided moulin_mpc Classical
deriving instance Inhabited for moulin_core.pack.Vector, parties.Side, wire.Route, wire.Field
variable [X : Ext] {p : parties.Parties} {ps : Parties} {f : wire.Field} {j : Usize}

/-- The code's parties read as ps, within the sizes of the protocol. -/
structure PartiesAre (p : parties.Parties) (ps : Parties) : Prop where (eq : partiesOf p = ps) (fine : ps.Fine)
theorem PartiesAre.signers (h : PartiesAre p ps) : p.signers.val.length = ps.signers.length := by rw [← h.eq]; simp [partiesOf, nats]
theorem PartiesAre.new (h : PartiesAre p ps) : p.new.val = ps.new := by rw [← h.eq]; rfl
omit X in
theorem Parties.Fine.places (h : ps.Fine) (s) : (ps.places s).length ≤ 256 := by
  obtain ⟨a, b, -⟩ := h; cases s <;> simp [Parties.places] <;> omega
omit X in
theorem Parties.nodup (s) : (ps.places s).Nodup := by
  cases s <;> first | exact List.nodup_range | exact List.nodup_range' ..
omit X in
theorem Parties.Fine.others (h : ps.Fine) (s j) : (ps.others s j).length ≤ 256 :=
  (List.erase_sublist.length_le).trans (h.places s)
omit X in
theorem fromBool (ty) (b : Bool) : (UScalar.cast_fromBool ty b).val = if b then 1 else 0 := by
  cases b <;> simp
theorem count_spec (h : PartiesAre p ps) : parties.Parties.count p ⦃ n => n.val = (ps.places .all).length ⦄ := by
  have := h.fine.1; have := h.fine.2.1; have := h.signers; have := h.new; have := usize_big
  unfold parties.Parties.count
  exact spec_mono (Usize.add_spec (by simp; omega)) fun n hn => by simp_all [Parties.places]
theorem places_spec (h : PartiesAre p ps) (s) : parties.Parties.places p s ⦃ r => r.start.val ≤ r.end.val ∧ r.end.val ≤ 256 ∧
    ps.places (sideOf s) = List.range' r.start.val (r.end.val - r.start.val) ⦄ := by
  have := h.fine.1; have := h.fine.2.1; have e := h.signers
  unfold parties.Parties.places
  cases s
  · exact (spec_ok _).2 (by simp [sideOf, Parties.places, e, List.range_eq_range']; omega)
  all_goals
    refine spec_bind (count_spec h) fun n hn => (spec_ok _).2 ?_
    simp [Parties.places] at hn
    simp [sideOf, Parties.places, e, hn, List.range_eq_range']; omega
theorem holds_spec (h : PartiesAre p ps) (s j) : parties.Parties.holds p s j ⦃ b => b = true ↔ j.val ∈ ps.places (sideOf s) ⦄ := by
  unfold parties.Parties.holds
  refine spec_bind (places_spec h s) fun r ⟨h1, _, h3⟩ => ?_
  rw [h3, List.mem_range'_1]
  split <;> refine (spec_ok _).2 ?_ <;> simp_all <;> omega
theorem size_spec (h : PartiesAre p ps) (s) : parties.Parties.size p s ⦃ n => n.val = (ps.places (sideOf s)).length ⦄ := by
  unfold parties.Parties.size
  refine spec_bind (places_spec h s) fun r ⟨h1, _, h3⟩ => spec_mono (Usize.sub_spec h1) fun n hn => by simp [h3, hn.1]
theorem others_spec (h : PartiesAre p ps) (s j) :
    parties.Parties.others p s j ⦃ n => n.val = (ps.others (sideOf s) j.val).length ⦄ := by
  unfold parties.Parties.others
  refine spec_bind (size_spec h s) fun n hn => spec_bind (holds_spec h s j) fun b hb => ?_
  simp only [Std.lift, bind_tc_ok]
  have e : (UScalar.cast_fromBool .Usize b).val = if j.val ∈ ps.places (sideOf s) then 1 else 0 := by
    rw [fromBool]; simp [hb]
  refine spec_mono (Usize.sub_spec ?_) fun r hr => ?_
  · rw [e, hn]; split_ifs with c
    · exact List.length_pos_of_mem c
    · omega
  · rw [hr.1, e, hn, Parties.others, List.length_erase]; split_ifs <;> rfl
theorem is_new_spec (h : PartiesAre p ps) (j) : parties.Parties.is_new p j ⦃ b => b = true ↔ ps.IsNew j.val ⦄ :=
  (spec_ok _).2 (by simp [Parties.IsNew, ← h.signers])
omit X in
theorem le_eq (w x : ℕ) : le w x = Rust.le w x := by
  refine List.ext_getElem (by simp) fun i h1 _ => Fin.ext ?_
  have : i < w := by simpa using h1
  simp only [le, pack, Rust.le, List.getElem_ofFn, List.getElem_map, List.getElem_range, Fin.val_ofNat, Nat.ofDigits_singleton]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt this
  rw [add_assoc, pow_add, Nat.mod_mul_right_div_self, pow_succ, Nat.mod_mul_left_mod]
theorem number_spec (h : PartiesAre p ps) (hj : j.val ∈ ps.places .all) : parties.Parties.number p j ⦃ n =>
    n.val = if ps.IsNew j.val then 128 + (j.val - ps.signers.length + 1) else ps.signers.getD j.val 0 ⦄ := by
  have := h.fine.1; have := h.fine.2.1; have e := h.signers; have := usize_big
  have hj : j.val < ps.signers.length + ps.new := by simpa [Parties.places] using hj
  unfold parties.Parties.number parties.Parties.index
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (is_new_spec h j)
  simp only [eb, bind_tc_ok, Std.lift]
  cases b
  · have c : j.val < ps.signers.length := by simpa [Parties.IsNew] using hb
    simp only [Bool.false_eq_true, if_false, vec_at _ (e ▸ c), bind_tc_ok]
    refine spec_bind (U16.mul_spec (by simp [fromBool])) fun a ha => ?_
    have ha : a.val = 0 := by simpa [fromBool] using ha
    refine spec_mono (U16.add_spec (by scalar_tac)) fun r hr => ?_
    rw [hr, ha, if_neg (by simpa using hb), ← h.eq]; simp [partiesOf, nats, e ▸ c]
  · have c : ps.signers.length ≤ j.val := by simpa [Parties.IsNew] using hb
    simp only [if_true, LawfulMonad.bind_assoc]
    refine spec_bind (Usize.sub_spec (by simpa [e] using c)) fun a ha => spec_bind (Usize.add_spec (by scalar_tac)) fun a' ha' => ?_
    simp only [bind_tc_ok]
    have : (UScalar.cast .U16 (UScalar.cast .U8 a')).val = j.val - ps.signers.length + 1 := by scalar_tac
    refine spec_bind (U16.mul_spec (by simp [fromBool]; scalar_tac)) fun m hm => ?_
    have hm : m.val = 128 := by simpa [fromBool] using hm
    exact spec_mono (U16.add_spec (by scalar_tac)) fun r hr => by rw [hr, this, hm, if_pos (hb.1 rfl), add_comm]
theorem number_bytes_spec (h : PartiesAre p ps) (hj : j.val ∈ ps.places .all) :
    parties.Parties.number_bytes p j ⦃ y => bytes y.val = ps.number j.val ⦄ := by
  unfold parties.Parties.number_bytes
  refine spec_bind (number_spec h hj) fun n hn => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (to_vec_spec _) fun y hy => ?_
  rw [hy, Parties.number, le_eq, ← hn, ← u16_to_le]; simp
theorem parties_clone : parties.Parties.Insts.CoreCloneClone.clone p = ok p := by
  simp [parties.Parties.Insts.CoreCloneClone.clone, task.Kind.Insts.CoreCloneClone.clone, vec_clone, Std.lift]
omit X in
theorem side_eq (a b : parties.Side) : parties.Side.Insts.CoreCmpPartialEqSide.eq a b = ok (decide (sideOf a = sideOf b)) := by
  cases a <;> cases b <;> simp [parties.Side.Insts.CoreCmpPartialEqSide.eq, sideOf, read_discriminant, parties.Side.read_discriminant]
omit X in
theorem side_ne (a b : parties.Side) : core.cmp.PartialEq.ne.trait_default parties.Side.Insts.CoreCmpPartialEqSide a b =
    ok (!decide (sideOf a = sideOf b)) := ne_of_eq _ (side_eq a b)

theorem lists_spec : wire.Field.lists f ⦃ b => b = true ↔ (fieldOf f).Lists ⦄ := by
  unfold wire.Field.lists fieldOf Field.Lists; cases f.route <;> simp
theorem sends_spec (h : PartiesAre p ps) : wire.Field.sends f p j ⦃ b => b = true ↔ j.val ∈ ps.places (fieldOf f).src ⦄ :=
  holds_spec h _ _
theorem gets_spec (h : PartiesAre p ps) : wire.Field.gets f p j ⦃ b => b = true ↔ j.val ∈ ps.places (fieldOf f).dst ⦄ :=
  holds_spec h _ _
theorem read_by_spec (h : PartiesAre p ps) : wire.Field.read_by f p j ⦃ b => b = true ↔ (fieldOf f).ReadBy ps j.val ⦄ := by
  unfold wire.Field.read_by
  refine spec_bind (is_new_spec h j) fun b hb => ?_
  have : sideOf .Signers = .signers := rfl
  cases b <;> simp_all [side_ne, Field.ReadBy, fieldOf]
theorem entry_of_spec (h : PartiesAre p ps) : wire.Field.entry_of f p j ⦃ e => formsOf e.val = (fieldOf f).entryOf ps j.val ⦄ := by
  unfold wire.Field.entry_of
  refine spec_bind (is_new_spec h j) fun b hb => ?_
  cases b <;> simp_all [Field.entryOf, fieldOf]
theorem summed_spec {v n} (hv : (formOf v).Sane) (hn : n.val ≤ 256) :
    wire.summed v n ⦃ w => formOf w = (formOf v).summed n.val ⦄ := by
  have := usize_big
  have hb : v.bits.val ≤ 120 := hv.2.2.1
  have key : ∀ n ≤ 256, (if n ≤ 1 then 1 else 2 ^ ((n - 1).log2 + 1)) ≤ 256 ∧
      (if n ≤ 1 then 1 else 2 ^ ((n - 1).log2 + 1)).log2 = Nat.clog 2 n ∧ Nat.clog 2 n ≤ 8 := by
    intro n hn
    have c : Nat.clog 2 n ≤ 8 := (Nat.clog_le_iff_le_pow (by norm_num)).2 hn
    split_ifs with h
    · exact ⟨by norm_num, by rw [Nat.clog_of_right_le_one h]; rfl, c⟩
    · have e : Nat.clog 2 n = (n - 1).log2 + 1 := by
        have a := Nat.lt_log2_self (n := n - 1)
        have b := Nat.log2_self_le (n := n - 1) (by omega)
        exact le_antisymm ((Nat.clog_le_iff_le_pow (by norm_num)).2 (by omega)) ((Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by omega))
      exact ⟨by rw [← e]; exact Nat.pow_le_pow_right (by norm_num) c, by rw [Nat.log2_two_pow, e], c⟩
  obtain ⟨k1, k2, k3⟩ := key _ hn
  unfold wire.summed
  refine spec_bind (Pₘ := fun m : U32 => m.val = if v.modulus.val = 0 then Nat.clog 2 n.val else 0) ?_ fun m hm => ?_
  · split
    · refine spec_bind (core.num.Usize.next_power_of_two_spec n (by omega)) fun i hi => ?_
      refine spec_mono (core.num.Usize.ilog2_spec i (by rw [hi]; split_ifs <;> positivity)) fun r hr => ?_
      rw [hr, hi, k2, if_pos (by scalar_tac)]
    · exact (spec_ok _).2 (by rw [if_neg (by scalar_tac)]; rfl)
  · refine spec_bind (U32.add_spec (by split_ifs at hm <;> scalar_tac)) fun i hi => (spec_ok _).2 ?_
    simp only [formOf, Form.summed, hi, hm]; congr
theorem vclone (x) : moulin_core.pack.Vector.Insts.CoreCloneClone.clone x = ok x := rfl
theorem extend_forms {v : alloc.vec.Vec moulin_core.pack.Vector} {s : Slice _} (h : (formsOf v.val).length + (formsOf s.val).length ≤ 2 ^ 28) :
    alloc.vec.Vec.extend_from_slice moulin_core.pack.Vector.Insts.CoreCloneClone v s ⦃ r => formsOf r.val = formsOf v.val ++ formsOf s.val ⦄ :=
  spec_mono (extend_spec' _ vclone v s (by have := usize_big; simp [formsOf] at h; omega)) fun r hr => by simp [formsOf, hr]
theorem push_form {v : alloc.vec.Vec moulin_core.pack.Vector} (x) (h : (formsOf v.val).length ≤ 2 ^ 28) :
    alloc.vec.Vec.push v x ⦃ r => formsOf r.val = formsOf v.val ++ [formOf x] ⦄ :=
  spec_mono (alloc.vec.Vec.push_spec v x (by have := usize_big; simp [formsOf] at h; omega)) fun r hr => by simp [formsOf, hr]
theorem repeated_spec {s : Slice _} {n : Usize} (hs : (formsOf s.val).length ≤ 256) (hn : n.val ≤ 256) :
    wire.repeated s n ⦃ r => formsOf r.val = (List.replicate n.val (formsOf s.val)).flatten ⦄ := by
  have := usize_big
  have hs' : s.val.length ≤ 256 := by simpa [formsOf] using hs
  unfold wire.repeated wire.repeated_loop
  refine spec_bind (Usize.mul_spec (by have := Nat.mul_le_mul hs' hn; simp; omega)) fun _ _ => ?_
  refine spec_mono (append_loop (formsOf ·.val) (fun _ => formsOf s.val) 256 (fun _ => True) _ (by simp) trivial (fun _ _ _ => hs)
    (fun i it it' t _ _ e _ _ b => ?_) fun it it' t e => by simp only [wire.repeated_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]) fun r hr => ?_
  · simp only [wire.repeated_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (extend_forms (by simp [formsOf] at b hs ⊢; omega)) fun r hr => (spec_ok _).2 ⟨_, rfl, trivial, hr⟩
  · rw [hr.2]; simp [formsOf, List.flatMap_def]
omit X in
theorem Field.Fine.entryOf {f : Field} (hf : f.Fine ps) (j) : (f.entryOf ps j).length ≤ 256 ∧ ∀ v ∈ f.entryOf ps j, v.Sane := by
  unfold Field.entryOf; split_ifs
  exacts [⟨hf.2.1, fun v h => hf.2.2.1 v (by simp [h])⟩, ⟨hf.1, fun v h => hf.2.2.1 v (by simp [h])⟩]
theorem tag_val : wire.TAG.val = 32 := by unfold wire.TAG; rfl
theorem tags_form {n : Usize} (hn : n.val ≤ 256) {β} {k : moulin_core.pack.Vector → Result β} {Q}
    (h : ∀ v, formOf v = .bytes (32 * n.val) → k v ⦃ Q ⦄) :
    (do let i ← wire.TAG * n; let v ← moulin_core.pack.Vector.bytes i; k v) ⦃ Q ⦄ := by
  have := usize_big
  refine spec_bind (Usize.mul_spec (by rw [tag_val]; omega)) fun i hi => spec_bind (vector_bytes i) fun v hv => h v ?_
  rw [hv, hi, tag_val]
variable (h : PartiesAre p ps) (hf : (fieldOf f).Fine ps)
include h hf
theorem sent_in_spec : wire.Field.sent_in f p j ⦃ e => formsOf e.val = (fieldOf f).sent ps j.val ⦄ := by
  unfold wire.Field.sent_in Field.sent
  refine spec_bind (sends_spec h) fun b hb => ?_
  cases b
  · simp_all [formsOf]
  rw [if_pos rfl, if_pos (hb.1 rfl)]
  refine spec_bind (entry_of_spec h) fun e he => spec_bind (others_spec h _ _) fun n hn => ?_
  have h1 := (hf.entryOf j.val).1; have h2 := h.fine.others (sideOf f.to) j.val
  have tv := spec_mono (to_vec_spec' moulin_core.pack.Vector.Insts.CoreCloneClone vclone e) fun r (hr : r.val = e.val) => show formsOf r.val = _ from hr ▸ he
  have d : (fieldOf f).dst = sideOf f.to := rfl
  rw [d, ← hn]; rw [← hn] at h2
  cases hr : f.route <;> simp only [fieldOf, hr] at tv he h1 ⊢
  · exact tv
  · exact tv
  · refine spec_bind tv fun v hv => tags_form h2 fun x hx => spec_mono (push_form x (by rw [hv]; omega)) fun r hr => ?_
    rw [hr, hv, hx]
  · exact he ▸ repeated_spec (he ▸ h1) h2
  · exact tv
theorem common_in_spec : wire.Field.common_in f p ⦃ e => formsOf e.val = (fieldOf f).common ps ⦄ := by
  unfold wire.Field.common_in Field.common
  refine spec_bind (places_spec h _) fun ⟨a, b⟩ ⟨h1, h2, h3⟩ => ?_
  dsimp only at h1 h2 h3
  have d : (fieldOf f).src = sideOf f.from := rfl
  have en j := hf.entryOf j
  rw [d]
  cases hr : f.route <;> simp only [fieldOf, hr] at en ⊢
  · unfold wire.Field.common_in_loop0
    refine spec_mono (append_loop (formsOf ·.val) _ 256 (fun _ => True) _ h1 trivial (fun i _ _ => (en i).1)
      (fun i it it' t _ _ e _ _ c => ?_) fun it it' t e => by simp only [wire.Field.common_in_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair])
      fun r hr => by rw [hr.2, h3]; rfl
    simp only [wire.Field.common_in_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (entry_of_spec h) fun s hs => spec_bind (extend_forms ?_) fun r hr => (spec_ok _).2 ⟨_, rfl, trivial, hs ▸ hr⟩
    have := (en i.val).1; simp only [fieldOf] at hs; rw [← hs] at this; simp [formsOf] at c this ⊢; omega
  · unfold wire.Field.common_in_loop1
    have hl : f.entry.val.length ≤ 256 := by simpa [fieldOf, formsOf] using hf.1
    refine spec_mono (append_loop (formsOf ·.val) (fun i => [(formOf f.entry.val[i]!).summed (ps.places (sideOf f.from)).length])
      1 (fun _ => True) _ (by simp) trivial (fun _ _ _ => le_rfl)
      (fun i it it' t _ hi e _ _ c => ?_) fun it it' t e => by simp only [wire.Field.common_in_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair])
      fun r hr => ?_
    · have hi : i.val < f.entry.val.length := by simpa using hi
      simp only [wire.Field.common_in_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, vec_at _ hi]
      refine spec_bind (size_spec h _) fun n hn => spec_bind (summed_spec (hf.2.2.1 _ ?_) (hn ▸ h.fine.places _)) fun x hx => ?_
      · simp only [fieldOf, formsOf, List.mem_append, List.mem_map]; exact .inl ⟨_, by simp [hi], rfl⟩
      refine spec_bind (push_form x (by simp [formsOf] at c ⊢; omega)) fun r hr => (spec_ok _).2 ⟨_, rfl, trivial, ?_⟩
      rw [hr, hx, hn]
    · rw [hr.2]
      simpa [formsOf, List.flatMap_singleton', ← List.map_eq_flatMap, Function.comp_def] using
        flatMap_range f.entry.val fun v => [(formOf v).summed (ps.places (sideOf f.from)).length]
  · unfold wire.Field.common_in_loop2
    refine spec_mono (append_loop (formsOf ·.val) _ 256 (fun _ => True) _ h1 trivial (fun i _ _ => (en i).1)
      (fun i it it' t _ _ e _ _ c => ?_) fun it it' t e => by simp only [wire.Field.common_in_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair])
      fun r hr => by rw [hr.2, h3]; rfl
    simp only [wire.Field.common_in_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (entry_of_spec h) fun s hs => spec_bind (extend_forms ?_) fun r hr => (spec_ok _).2 ⟨_, rfl, trivial, hs ▸ hr⟩
    have := (en i.val).1; simp only [fieldOf] at hs; rw [← hs] at this; simp [formsOf] at c this ⊢; omega
  · exact (spec_ok _).2 rfl
  · exact spec_bind (vector_values _) fun v hv => spec_mono (push_form v (by simp [formsOf])) fun r hr => by rw [hr, hv]; rfl
theorem private_in_spec : wire.Field.private_in f p j ⦃ e => formsOf e.val = (fieldOf f).own ps j.val ⦄ := by
  unfold wire.Field.private_in Field.own
  refine spec_bind (gets_spec h) fun b hb => ?_
  cases b
  · simp_all [formsOf]
  have hj := hb.1 rfl
  rw [if_pos rfl, if_pos hj]
  refine spec_bind (others_spec h _ _) fun n hn => ?_
  have h2 := h.fine.others (sideOf f.from) j.val
  have d : (fieldOf f).src = sideOf f.from := rfl
  have h1 := hf.1; have h3 := hf.2.2.2.2
  rw [d, ← hn]; rw [← hn] at h2
  cases hr : f.route <;> simp only [fieldOf, hr] at h1 h3 hj ⊢
  · exact (spec_ok _).2 rfl
  · exact (spec_ok _).2 rfl
  · exact tags_form h2 fun x hx => by simp [Std.lift, formsOf, hx, alloc.slice.Slice.into_vec]
  · exact spec_mono (repeated_spec (by simpa using h1) h2) fun _ h => by simpa using h
  · obtain ⟨e1, e2, -⟩ := h3 _ _ rfl
    have hi : j.val < f.held.val.length := by simpa [e1, Parties.places, ← e2, nats] using hj
    rw [vec_at _ hi, bind_tc_ok]
    exact spec_bind (vector_values _) fun v hv => by simp [Std.lift, formsOf, hv, alloc.slice.Slice.into_vec, nats, hi]
omit hf h X in
theorem Field.Fine.counts {f : Field} (hp : ps.Fine) (hf : f.Fine ps) (j : ℕ) :
    (f.sent ps j).length ≤ 2 ^ 17 ∧ (f.common ps).length ≤ 2 ^ 17 ∧ (f.own ps j).length ≤ 2 ^ 17 := by
  have e k := (hf.entryOf k).1
  have h1 := hf.1
  have rep n (l : List Form) (hn : n ≤ 256) (hl : l.length ≤ 256) : (List.replicate n l).flatten.length ≤ 2 ^ 17 := by
    have := Nat.mul_le_mul hn hl; simp; omega
  refine ⟨?_, ?_, ?_⟩
  · unfold Field.sent; have := e j; split_ifs; split
    · simp; omega
    · exact rep _ _ (hp.others ..) this
    · omega
    · simp
  · unfold Field.common
    have := (length_flatMap_le (l := ps.places f.src) fun k _ => e k).trans (Nat.mul_le_mul_right _ (hp.places _))
    split <;> (try simp only [List.length_map, List.length_nil, List.length_singleton]) <;> omega
  · unfold Field.own; split_ifs; split <;> first | exact rep _ _ (hp.others ..) h1 | simp
    simp
omit hf
variable {fs : Slice wire.Field} {l : List Field} (hl : FieldsAre fs.val ps l)
include hl
omit h X in
theorem FieldsAre.at {i : ℕ} (hi : i < fs.val.length) : (fieldOf fs.val[i]!).Fine ps :=
  hl.fine _ (hl.eq ▸ List.mem_map_of_mem (by simp [hi]))
omit h X in
theorem FieldsAre.flatMap {β} (g : Field → List β) :
    (List.range' 0 fs.val.length).flatMap (fun i => g (fieldOf fs.val[i]!)) = l.flatMap g := by
  rw [flatMap_range fs.val fun f => g (fieldOf f), ← hl.eq, List.flatMap_map]
omit h X in
theorem FieldsAre.length : fs.val.length = l.length := by rw [← hl.eq, List.length_map]
theorem sent_by_spec : wire.sent_by fs p j ⦃ e => formsOf e.val = l.flatMap (·.sent ps j.val) ⦄ := by
  have := hl.few; have := hl.length
  unfold wire.sent_by wire.sent_by_loop
  refine spec_mono (append_loop (formsOf ·.val) (fun i => (fieldOf fs.val[i]!).sent ps j.val) (2 ^ 17) (fun _ => True) _ (by simp) trivial
    (fun i _ hi => ((hl.at (by simpa using hi)).counts h.fine _).1) (fun i it it' t _ hi e _ _ c => ?_)
    fun it it' t e => by simp only [wire.sent_by_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]) fun r hr => by rw [hr.2, ← hl.flatMap]; rfl
  have hi : i.val < fs.val.length := by simpa using hi
  simp only [wire.sent_by_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, slice_at _ hi]
  refine spec_bind (sent_in_spec h (hl.at hi)) fun v hv => spec_bind (extend_forms ?_) fun r hr => (spec_ok _).2 ⟨_, rfl, trivial, by rw [← hv]; simpa using hr⟩
  have := ((hl.at hi).counts h.fine j.val).1
  rw [← hv] at this; simp [formsOf] at c this ⊢; omega
theorem private_to_spec : wire.private_to fs p j ⦃ e => formsOf e.val = l.flatMap (·.own ps j.val) ⦄ := by
  have := hl.few; have := hl.length
  unfold wire.private_to wire.private_to_loop
  refine spec_mono (append_loop (formsOf ·.val) (fun i => (fieldOf fs.val[i]!).own ps j.val) (2 ^ 17) (fun _ => True) _ (by simp) trivial
    (fun i _ hi => ((hl.at (by simpa using hi)).counts h.fine _).2.2) (fun i it it' t _ hi e _ _ c => ?_)
    fun it it' t e => by simp only [wire.private_to_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]) fun r hr => by rw [hr.2, ← hl.flatMap]; rfl
  have hi : i.val < fs.val.length := by simpa using hi
  simp only [wire.private_to_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, slice_at _ hi]
  refine spec_bind (private_in_spec h (hl.at hi)) fun v hv => spec_bind (extend_forms ?_) fun r hr => (spec_ok _).2 ⟨_, rfl, trivial, by rw [← hv]; simpa using hr⟩
  have := ((hl.at hi).counts h.fine j.val).2.2
  rw [← hv] at this; simp [formsOf] at c this ⊢; omega
theorem common_to_spec : wire.common_to fs p j ⦃ e => formsOf e.val =
    l.flatMap (fun f => if f.ReadBy ps j.val then f.common ps else []) ++ if ps.IsNew j.val then [.bytes 64] else [] ⦄ := by
  have := hl.few; have := hl.length
  have cnt f (hf : Field.Fine f ps) : (if f.ReadBy ps j.val then f.common ps else []).length ≤ 2 ^ 17 := by
    split_ifs; exacts [(hf.counts h.fine 0).2.1, by simp]
  unfold wire.common_to wire.common_to_loop
  refine spec_bind (append_loop (formsOf ·.val) (fun i => (fun f => if f.ReadBy ps j.val then f.common ps else []) (fieldOf fs.val[i]!))
    (2 ^ 17) (fun _ => True) _ (by simp) trivial (fun i _ hi => cnt _ (hl.at (by simpa using hi))) (fun i it it' t _ hi e _ _ c => ?_)
    fun it it' t e => by simp only [wire.common_to_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]) fun r hr => ?_
  · have hi : i.val < fs.val.length := by simpa using hi
    simp only [wire.common_to_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, slice_at _ hi]
    refine spec_bind (read_by_spec h) fun b hb => ?_
    cases b
    · exact (spec_ok _).2 ⟨_, rfl, trivial, by rw [if_neg (by simpa using hb), List.append_nil]⟩
    rw [if_pos rfl, if_pos (hb.1 rfl)]
    refine spec_bind (common_in_spec h (hl.at hi)) fun v hv => spec_bind (extend_forms ?_) fun r hr => (spec_ok _).2 ⟨_, rfl, trivial, by rw [← hv]; simpa using hr⟩
    have := ((hl.at hi).counts h.fine j.val).2.1
    rw [← hv] at this; simp [formsOf] at c this ⊢; omega
  · have e : formsOf r.val = l.flatMap fun f => if f.ReadBy ps j.val then f.common ps else [] := by rw [hr.2, ← hl.flatMap]; rfl
    refine spec_bind (is_new_spec h j) fun b hb => ?_
    cases b
    · exact (spec_ok _).2 (by rw [if_neg (by simpa using hb), List.append_nil, e])
    rw [if_pos rfl, if_pos (hb.1 rfl)]
    refine spec_bind (vector_bytes _) fun v hv => spec_mono (push_form v ?_) fun x hx => by rw [hx, hv, e]; rfl
    have := length_flatMap_le (l := l) fun f hf => cnt f (hl.fine f hf)
    rw [e]; omega
omit h
theorem senders_spec : wire.senders fs ⦃ s => sideOf s = senders l ⦄ := by
  obtain rfl := hl.eq
  unfold wire.senders wire.senders_loop
  rcases hfs : fs.val with _ | ⟨f, r⟩
  · simp [core.slice.Slice.is_empty, hfs, senders, sideOf]
  have h0 : (0#usize).val < fs.val.length := by simp [hfs]
  have ne : core.slice.Slice.is_empty fs = ok false := by simp [core.slice.Slice.is_empty, hfs]
  simp only [ne, bind_tc_ok, Bool.false_eq_true, if_false, slice_at _ h0]
  refine index_loop _ (fun i (s : parties.Side) => 1 ≤ i ∧
    sideOf s = if ∀ k < i - 1, sideOf r[k]!.from = sideOf f.from then sideOf f.from else .all) _ _ _ _ (by simp [hfs])
    ⟨by simp, by simp [hfs]⟩ ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    have hi : i.val < fs.val.length := by simpa using hi
    have ei : fs.val[i.val]! = r[i.val - 1]! := by
      rw [hfs]; obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩; simp [hk]
    simp only [wire.senders_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, slice_at _ hi, side_ne, ei]
    have st : (∀ k < i.val + 1 - 1, sideOf r[k]!.from = sideOf f.from) ↔
        (∀ k < i.val - 1, sideOf r[k]!.from = sideOf f.from) ∧ sideOf r[i.val - 1]!.from = sideOf f.from := by
      rw [show i.val + 1 - 1 = i.val - 1 + 1 by omega, Nat.forall_lt_succ_right]
    split <;> refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩ <;> rw [if_congr st rfl rfl] <;> split_ifs at h2 ⊢ <;> simp_all [sideOf]
  · rintro it it' s e ⟨-, h2⟩
    simp only [wire.senders_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h2.trans (if_congr ?_ rfl rfl)⟩
    simp only [Slice.len_val, Slice.length, hfs, List.length_cons, Nat.add_sub_cancel, List.forall_mem_map, fieldOf]
    exact ⟨fun h x hx => by obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx; simpa [hk] using h k hk,
      fun h k hk => h _ (by simp [hk])⟩
theorem readers_spec : wire.readers fs ⦃ s => sideOf s = readers l ⦄ := by
  obtain rfl := hl.eq
  unfold wire.readers wire.readers_loop
  have ne : core.slice.Slice.is_empty fs = ok (decide (fs.val = [])) := by simp [core.slice.Slice.is_empty]
  simp only [ne, bind_tc_ok]
  refine spec_bind (all_loop _ (fun i => sideOf fs.val[i]!.to = .new) _ _ _ (by simp) (fun i it it' x _ hi e => ?_)
    fun it it' x e => by simp [wire.readers_loop.body, e]) fun b hb => ?_
  · simp only [wire.readers_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, slice_at _ (show i.val < fs.val.length by simpa using hi), side_eq]
    exact (spec_ok _).2 ⟨_, rfl, by simp [sideOf]⟩
  · have : b = true ↔ fs.val.map fieldOf ≠ [] ∧ ∀ f ∈ fs.val.map fieldOf, f.dst = .new := by
      rw [hb]; simp only [List.forall_mem_map, fieldOf]
      refine and_congr (by simp) ⟨fun h x hx => ?_, fun h k _ hk => h _ (by simp at hk; simp [hk])⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx; simpa [hk] using h k (by simp) (by simpa using hk)
    unfold readers
    cases b
    · rw [if_neg (by simp), if_neg (fun c => by simpa using this.2 c)]; exact (spec_ok _).2 rfl
    · rw [if_pos (this.1 rfl)]; exact (spec_ok _).2 rfl
omit hl
theorem new_spec (r) (e : Slice _) : wire.Field.new r e ⦃ f => f.route = r ∧ f.entry.val = e.val ∧ f.new_entry.val = e.val ∧
    f.from = .Signers ∧ f.to = .Signers ⦄ := by
  unfold wire.Field.new
  exact spec_bind (to_vec_spec' moulin_core.pack.Vector.Insts.CoreCloneClone vclone e) fun a ha => spec_bind (to_vec_spec' moulin_core.pack.Vector.Insts.CoreCloneClone vclone e) fun b hb => (spec_ok _).2 ⟨rfl, ha, hb, rfl, rfl⟩
theorem values_spec (n : Usize) : wire.Field.values n ⦃ f => fieldOf f = .values n.val ∧ f.route = .Summed ⦄ := by
  unfold wire.Field.values
  refine spec_bind (vector_values n) fun v hv => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (new_spec _ _) fun f ⟨a, b, c, d, e⟩ => ⟨?_, a⟩
  simp [fieldOf, a, b, c, d, e, formsOf, hv, Field.values, sideOf]

/-! ## Sizes -/
omit X in
theorem Form.Sane.len {v : Form} (h : v.Sane) {n} (hn : n ≤ 256) : v.len ≤ 2 ^ 33 ∧ (v.summed n).len ≤ 2 ^ 33 ∧
    (Wide → v.Fine ∧ (v.summed n).Fine) := by
  obtain ⟨h1, -, h2, h3⟩ := h
  have c : Nat.clog 2 n ≤ 8 := (Nat.clog_le_iff_le_pow (by norm_num)).2 hn
  have a := Nat.mul_le_mul h1 h2
  have b : (v.summed n).bits ≤ 128 := by simp only [Form.summed]; split_ifs <;> omega
  have d := Nat.mul_le_mul h1 b
  refine ⟨by unfold Form.len; omega, by unfold Form.len; show (v.count * _ + 7) / 8 ≤ _; omega, fun w => ?_⟩
  unfold Wide at w
  refine ⟨⟨by omega, by omega, h3⟩, by show v.count * _ + 64 ≤ _; omega, b, fun e => ?_⟩
  have e : v.modulus ≠ 0 := e
  simpa [Form.summed, e] using h3 e
omit X in
theorem len_le {l : List Form} {c} (h : ∀ v ∈ l, v.len ≤ c) : len l ≤ l.length * c :=
  (List.sum_le_card_nsmul _ c (by simpa using h)).trans_eq (by simp)
omit X in
theorem sane_small {n} (hn : n ≤ 2 ^ 28) : (Form.bytes n).Sane ∧ (Form.mod P n).Sane :=
  ⟨⟨hn, by simp [Form.bytes], by simp [Form.bytes], by simp [Form.bytes]⟩,
    hn, by simp [Form.mod, bitsOf_P], by simp [Form.mod, bitsOf_P], fun _ => by simp only [Form.mod, bitsOf_P]; norm_num⟩
omit X in
/-- Each form of a field, as sent, summed or handed, is fine, and a field has under 2^50 bytes in each part. -/
theorem Field.Fine.forms (w : Wide) {f : Field} (hp : ps.Fine) (hf : f.Fine ps) (j : ℕ) :
    (∀ v ∈ f.sent ps j ++ f.common ps ++ f.own ps j, v.Fine) ∧
      len (f.sent ps j) < 2 ^ 50 ∧ len (f.common ps) < 2 ^ 50 ∧ len (f.own ps j) < 2 ^ 50 ∧
      (f.sent ps j).length ≤ 2 ^ 17 ∧ (f.common ps).length ≤ 2 ^ 17 ∧ (f.own ps j).length ≤ 2 ^ 17 := by
  have ok1 {v : Form} (h : v.Sane) : v.len ≤ 2 ^ 33 ∧ v.Fine := ⟨(h.len (n := 0) (by simp)).1, ((h.len (n := 0) (by simp)).2.2 w).1⟩
  have tags s k : (Form.bytes (32 * (ps.others s k).length)).Sane := (sane_small (by have := hp.others s k; omega)).1
  have en v (h : v ∈ f.entry) := hf.2.2.1 v (by simp [h])
  have all : ∀ v ∈ f.sent ps j ++ f.common ps ++ f.own ps j, v.len ≤ 2 ^ 33 ∧ v.Fine := by
    simp only [List.mem_append]
    rintro v ((h | h) | h)
    · unfold Field.sent at h; split_ifs at h; split at h
      · rcases List.mem_append.1 h with h | h
        exacts [ok1 ((hf.entryOf j).2 v h), List.mem_singleton.1 h ▸ ok1 (tags ..)]
      · obtain ⟨l, hl, h⟩ := List.mem_flatten.1 h; exact ok1 ((hf.entryOf j).2 v (List.eq_of_mem_replicate hl ▸ h))
      · exact ok1 ((hf.entryOf j).2 v h)
      · simp at h
    · unfold Field.common at h; split at h
      iterate 2 obtain ⟨k, -, h⟩ := List.mem_flatMap.1 h; exact ok1 ((hf.entryOf k).2 v h)
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
        exact ⟨((en u hu).len (hp.places _)).2.1, (((en u hu).len (hp.places _)).2.2 w).2⟩
      · simp at h
      · rename_i e; exact List.mem_singleton.1 h ▸ ok1 (sane_small ((hf.2.2.2.2 _ _ e).2.2.1 _ (by simp))).2
    · unfold Field.own at h; split_ifs at h with c; split at h
      iterate 2 simp at h
      · exact List.mem_singleton.1 h ▸ ok1 (tags ..)
      · obtain ⟨l, hl, h⟩ := List.mem_flatten.1 h; exact ok1 (en v (List.eq_of_mem_replicate hl ▸ h))
      · rename_i o held e
        refine List.mem_singleton.1 h ▸ ok1 (sane_small ?_).2
        rw [List.getD_eq_getElem?_getD]
        cases g : held[j]? with
        | none => simp
        | some x => exact (hf.2.2.2.2 _ _ e).2.2.1 x (List.mem_cons_of_mem _ (List.mem_of_getElem? g))
      · simp at h
  have e k := (hf.entryOf k).1
  have h1 := hf.1
  have tight : (f.sent ps j).length ≤ 2 ^ 16 + 1 ∧ (f.common ps).length ≤ 2 ^ 16 + 1 ∧ (f.own ps j).length ≤ 2 ^ 16 + 1 := by
    have rep n (l : List Form) (hn : n ≤ 256) (hl : l.length ≤ 256) : (List.replicate n l).flatten.length ≤ 2 ^ 16 + 1 := by
      have := Nat.mul_le_mul hn hl; simp; omega
    refine ⟨?_, ?_, ?_⟩
    · unfold Field.sent; have := e j; split_ifs; split
      · simp; omega
      · exact rep _ _ (hp.others ..) this
      · omega
      · simp
    · unfold Field.common
      have := (length_flatMap_le (l := ps.places f.src) fun k _ => e k).trans (Nat.mul_le_mul_right _ (hp.places _))
      split <;> (try simp only [List.length_map, List.length_nil, List.length_singleton]) <;> omega
    · unfold Field.own; split_ifs; split <;> first | exact rep _ _ (hp.others ..) h1 | simp
      simp
  have a := len_le fun v (h : v ∈ f.sent ps j) => (all v (by simp [h])).1
  have b := len_le fun v (h : v ∈ f.common ps) => (all v (by simp [h])).1
  have c := len_le fun v (h : v ∈ f.own ps j) => (all v (by simp [h])).1
  exact ⟨fun v h => (all v h).2, by omega, by omega, by omega, by omega, by omega, by omega⟩
end Refine.MoulinUnaided.Wire

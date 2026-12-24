import Refine.SeedEngine.Statement.Sealed
import Refine.SeedEngine.Proof.Tags
/-! # Sealed keys: the stored form is written -/
noncomputable section
namespace Refine.SeedEngine.Proof.Sealed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Seal Store
open Common (Bytes)
variable {k : keys.Keys} {s : sealed.Hedge} {on : Option family.Family}

/-- The keys with no seal. -/
abbrev bare (k : keys.Keys) : keys.Keys := { k with «seal» := none }
theorem who_eq (k : keys.Keys) : bytes [UScalar.cast .U8 k.me] ++ bytes k.«name».val = who k := by
  rw [who, ← Setup.byte_cast]; rfl
theorem turned_length (b : Bytes) : (turned b).length = b.length := List.length_map _
theorem turned_turned (b : Bytes) : turned (turned b) = b := by simp [turned, Function.comp_def]
theorem marks_length (h : s.marks.val.length = k.terms.n.val) (hm : k.me.val < k.terms.n.val) : (marks k s).length = 64 * (k.terms.n.val - 1) := by
  rw [marks, ← List.flatMap_id, Setup.flatMap_const_length id 64 _ fun a ha => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_eraseIdx ha); simp, List.length_eraseIdx_of_lt (by simpa [h]), List.length_map, h]
theorem delta_length (k : keys.Keys) : (delta k).length = 64 := by
  unfold delta
  cases k.«seal» <;> simp [sealOf_length]
theorem marked (h : FitBy on (bare k)) (m : Marked k) (e : k.«seal» = some s) : s.marks.val.length = k.terms.n.val := (m s e).trans h.pairs

theorem put_marks_spec (W : Words64) (k : keys.Keys) (s : sealed.Hedge) (out : alloc.vec.Vec U8) (hn : k.terms.n.val ≤ 31)
    (h : s.marks.val.length = k.terms.n.val) (ho : out.val.length < 2 ^ 60) :
    sealed.put_marks k s out ⦃ r => bytes r.val = bytes out.val ++ marks k s ⦄ := by
  have big := usize_max W
  unfold sealed.put_marks sealed.put_marks_loop
  refine index_loop _ (fun i (r : alloc.vec.Vec U8) => r.val.length ≤ out.val.length + 64 * i ∧
    bytes r.val = bytes out.val ++ (((s.marks.val.map (bytes ·.val)).take i).eraseIdx k.me.val).flatten) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro l it it' x hl e ⟨h1, h2⟩
    simp only [sealed.put_marks_loop.body, e, bind_tc_ok, lift, uncurry_apply_pair]
    have next := erase_next (s.marks.val.map (bytes ·.val)) l.val k.me.val (by simp; omega)
    split
    · have ne : l.val ≠ k.me.val := by scalar_tac
      step as ⟨a, ha⟩
      step with extend_spec x a.to_slice (by simp; omega) as ⟨y, hy⟩
      exact ⟨_, rfl, by simp [hy]; omega, by rw [next, if_neg ne, hy, bytes_append, h2, ha]; simp⟩
    · have : l.val = k.me.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [next, if_pos this, List.append_nil, h2]⟩
  · rintro it it' x e ⟨-, h2⟩
    simp only [sealed.put_marks_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [h])] at h2⟩
theorem end_spec (W : Words64) (k : keys.Keys) (s : sealed.Hedge) (plain : Slice U8) (hn : k.terms.n.val ≤ 31)
    (h : s.marks.val.length = k.terms.n.val) : sealed.digest k s plain ⦃ r => bytes r.val.val =
      digest "seed-engine/sealed-form" (bytes plain.val ++ short (bytes s.key.val) "seed-engine/print-mark" (who k) ++ marks k s) ⦄ := by
  have big := usize_max W
  unfold sealed.digest
  step as ⟨i, _⟩
  step as ⟨j, _⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    lift, bind_tc_ok, uncurry_apply_pair]
  step with short_spec s.key "seed-engine/print-mark" _ (by unfold Label; decide) as ⟨a, ha⟩
  step with extend_spec (alloc.vec.Vec.with_capacity U8 j) a.to_slice (by simp; omega) as ⟨v, hv⟩
  step with put_marks_spec W k s v hn h (by simp [hv]) as ⟨u, hu⟩
  step with digest_spec "seed-engine/sealed-form" _ (by unfold Label; decide) as ⟨d, hd⟩
  rw [hd, Deal.joined_two, deref_val, hu, hv, ← who_eq, List.append_assoc]
  simp [ha, Deal.joined_two]
theorem turn_spec (b : Slice U8) (h : 64 ≤ b.val.length) : sealed.turn b ⦃ r =>
    bytes r.val = (bytes b.val).take (b.val.length - 64) ++ turned ((bytes b.val).drop (b.val.length - 64)) ⦄ := by
  unfold sealed.turn
  step as ⟨a, ha⟩
  have ha : a.val = b.val.length - 64 := ha
  have lb : b.len.val = b.val.length := rfl
  unfold sealed.turn_loop
  refine index_loop _ (fun i (r : Slice U8) => a.val ≤ i ∧ r.val.length = b.val.length ∧ ∀ j < b.val.length, (bytes r.val)[j]! =
    if a.val ≤ j ∧ j < i then (bytes b.val)[j]!.rev else (bytes b.val)[j]!) _ _ _ _ (by omega) ⟨le_rfl, rfl, fun j _ => (if_neg (by omega)).symm⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h0, h1, h2⟩
    simp only [sealed.turn_loop.body, e, bind_tc_ok, lift]
    step as ⟨u, hu⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, by omega, by simp [hy, h1], fun j hj => ?_⟩
    have flip : byte (~~~u) = (byte u).rev := Fin.ext (by
      rw [Fin.val_rev, byte_val, byte_val, show (~~~u).val = 2 ^ 8 - 1 - u.val from BitVec.toNat_not]; omega)
    rw [hy, Slice.set_val_eq, Tags.set_at _ _ _ _ (by omega), flip, hu, ← Tags.bytes_at, h2 _ (by omega), h2 j hj,
      if_neg (c := a.val ≤ i.val ∧ i.val < i.val) (by omega)]
    by_cases c : j = i.val
    · rw [if_pos c, if_pos (by omega), c]
    · rw [if_neg c]
      exact if_congr (by omega) rfl rfl
  · rintro it it' x e ⟨-, h1, h2⟩
    simp only [sealed.turn_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, Tags.ext_at (by simp [turned_length, h1]) fun j hj => ?_⟩
    have hj : j < b.val.length := by simpa [h1] using hj
    rw [h2 j hj, ← ha]
    by_cases c : a.val ≤ j
    · rw [if_pos ⟨c, hj⟩]
      simp [turned, c, hj, show a.val ≤ b.val.length by omega]
    · rw [if_neg (by omega)]
      simp [List.getElem?_append_left, hj, show j < a.val by omega]

theorem form_length (h : FitBy on (bare k)) (m : Marked k) (e : k.«seal» = some s) :
    (form k).length = (stored (bare k)).length + 32 + 64 * k.terms.n.val := by
  have := h.me
  have := marks_length (marked h m e) h.me
  simp only [form, e, Option.elim_some, stored, List.length_append, turned_length, delta_length, bytes_length, s.key.property] at *
  show (storedBody (bare k)).length + (sealOf (bare k)).length + 32 + _ + _ = _
  omega
theorem size_spec (W : Words64) (h : FitBy on (bare k)) (m : Marked k) : keys.Keys.stored_bytes k ⦃ r => r.val = (form k).length ⦄ := by
  cases e : k.«seal» with
  | none =>
    rw [form, e]
    exact stored_bytes_spec' W k { h with plain := e }
  | some s =>
    have := usize_max W
    have : k.terms.n.val ≤ 31 ∧ k.seeds.val.length ≤ 2 ^ 31 ∧ k.covers.val.length ≤ 2 ^ 31 := sizes' (k := bare k) h
    have : k.me.val < k.terms.n.val := h.me
    have tail : keys.TAIL.val = 193 := by unfold keys.TAIL; rfl
    unfold keys.Keys.stored_bytes
    simp only [sealed_eq, e, bind_tc_ok, Option.isSome_some, if_true]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨f, hf⟩
    step as ⟨g, hg⟩
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨l, hl⟩
    rw [form_length h m e, stored_length' h]
    dsimp only
    scalar_tac
theorem written_bare (W : Words64) (h : FitBy on (bare k)) (m : Marked k) (id : Id) : keys.Keys.written k id = keys.Keys.written (bare k) id := by
  obtain ⟨a, ea, -⟩ := spec_imp_exists (size_spec W h m)
  obtain ⟨b, eb, -⟩ := spec_imp_exists (stored_bytes_spec' W _ h)
  unfold keys.Keys.written
  rw [ea, eb, bind_tc_ok, bind_tc_ok]
  rfl
theorem body_eq (W : Words64) (h : FitBy on (bare k)) (m : Marked k) : keys.Keys.body k ⦃ r => bytes r.val.val = storedBody k ⦄ := by
  have : keys.Keys.body k = keys.Keys.body (bare k) := by
    unfold keys.Keys.body
    rw [written_bare W h m]
  rw [this]
  exact body_spec W _ h
theorem delta_spec (W : Words64) (h : FitBy on (bare k)) (m : Marked k) : keys.Keys.digest k ⦃ r => bytes r.val.val = delta k ⦄ := by
  cases e : k.«seal» with
  | none =>
    rw [delta, e]
    exact digest_spec' W k { h with plain := e }
  | some s =>
    unfold keys.Keys.digest
    simp only [e]
    step with body_eq W h m as ⟨a, ha⟩
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    step with sealed_spec as ⟨z, hz⟩
    simp only [whole, bind_tc_ok]
    refine spec_mono (end_spec W k s _ (sizes' h).1 (marked h m e)) fun r hr => ?_
    rw [hr, to_slice_val, hz, deref_val, deref_val, ha, delta, e]; rfl
theorem form_spec (W : Words64) (h : FitBy on (bare k)) (m : Marked k) : keys.Keys.encode k ⦃ r => bytes r.val.val = form k ⦄ := by
  cases e : k.«seal» with
  | none =>
    rw [form, e]
    exact encode_spec' W k { h with plain := e }
  | some s =>
    have := usize_max W
    have few : k.terms.n.val ≤ 31 ∧ k.seeds.val.length ≤ 2 ^ 31 ∧ k.covers.val.length ≤ 2 ^ 31 := sizes' (k := bare k) h
    have lm := marks_length (marked h m e) h.me
    unfold keys.Keys.encode
    step with body_eq W h m as ⟨a, ha⟩
    have la : (storedBody k).length = 132 + 32 * (k.terms.n.val - 1 + k.seeds.val.length + k.covers.val.length) + 129 :=
      body_length (k := bare k) h
    rw [← ha, bytes_length] at la
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok,
      uncurry_apply_pair]
    step with sealed_spec as ⟨z, hz⟩
    rw [deref_val, deref_val, ha, ← sealOf] at hz
    simp only [whole, bind_tc_ok]
    step with extend_spec a.val z.val.to_slice (by simp; omega) as ⟨b, hb⟩
    have lb : b.val.length = a.val.val.length + 64 := by simp [hb]
    simp only [sealed.append, e, bind_assoc, lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, whole]
    step as ⟨i, hi⟩
    have hi : i.val = a.val.val.length := by scalar_tac
    step as ⟨p, hp, _⟩
    step with end_spec W k s p few.1 (marked h m e) as ⟨d, hd⟩
    step with turn_spec b.slice (by show 64 ≤ b.val.length; omega) as ⟨t, ht⟩
    have ht : bytes t.val = storedBody k ++ turned (sealOf k) := by
      rw [ht, show b.slice.val = b.val from rfl, lb, hb, Nat.add_sub_cancel, bytes_append, ← bytes_length, List.take_left, List.drop_left, ha,
        to_slice_val, hz]
    have lt : t.val.length = a.val.val.length + 64 := by
      rw [← bytes_length, ht, ← ha, List.length_append, turned_length, sealOf_length, bytes_length]
    step with extend_spec ⟨t⟩ s.key.to_slice (by simp; omega) as ⟨u, hu⟩
    step with put_marks_spec W k s u few.1 (marked h m e) (by simp [hu]; omega) as ⟨v, hv⟩
    have lv : v.val.length = u.val.length + (marks k s).length := by rw [← bytes_length, hv]; simp
    step with extend_spec v d.val.to_slice (by simp [lv, hu]; omega) as ⟨w, hw⟩
    rw [hw, bytes_append, hv, hu, bytes_append, vec_mk_val, ht, to_slice_val, to_slice_val, hd, hp, hi, hb, List.drop_left, to_slice_val, hz,
      form, delta, e]
    rfl
theorem sent_spec (W : Words64) (h : FitBy on (bare k)) :
    keys.Keys.sent k ⦃ r => r.map (bytes ·.val.val) = if k.origin = .Run ∨ k.«seal».isSome then none else some (sentForm k) ⦄ := by
  cases e : k.«seal» with
  | none => simpa using (hands W).1 on k { h with plain := e }
  | some s =>
    unfold keys.Keys.sent
    rw [origin_eq, bind_tc_ok]
    by_cases c : k.origin = .Run <;> simp [c, sealed_eq, e]
theorem _root_.Refine.SeedEngine.Proof.receipts_holds : Receipts := by
  intro W k h
  have S : keys.Keys.sent k ⦃ r => r.map (bytes ·.val.val) = sentOn k ⦄ := by
    rcases h with ⟨on, h⟩ | h
    · exact sent_spec W (on := on) { h with plain := rfl }
    · exact sent_spec W h.fit.by
  obtain ⟨o, e, ho⟩ := spec_imp_exists S
  unfold keys.Keys.receipt keys.Keys.repeats
  rw [← ho]
  cases o with
  | none => simp [e]
  | some z =>
    simp only [e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, zeroize.Zeroizing.new, Option.map_some, Option.some.injEq]
    refine ⟨?_, fun b => spec_mono (same_spec _ b) fun r hr => ?_⟩
    · step with digest_spec "seed-engine/dealt-report" _ (by unfold Label; decide) as ⟨d, hd⟩
      rw [Option.map_some, hd, Deal.joined_one, deref_val]
    · rw [hr, deref_val]
      exact ⟨congrArg bytes, fun x => bytes_injective x⟩

/-- The parts of a sealed form. -/
theorem form_parts {k' s'} (e : k.«seal» = some s) (e' : k'.«seal» = some s') (l : (marks k s).length = (marks k' s').length)
    (c : form k = form k') : stored k = stored k' ∧ s.key = s'.key ∧ marks k s = marks k' s' ∧ delta k = delta k' := by
  simp only [form, e, e', Option.elim_some] at c
  obtain ⟨c, c4⟩ := List.append_inj' c (by rw [delta_length, delta_length])
  obtain ⟨c, c3⟩ := List.append_inj' c l
  obtain ⟨c, c2⟩ := List.append_inj' c (by simp)
  obtain ⟨c0, c1⟩ := List.append_inj' c (by rw [turned_length, turned_length, sealOf_length, sealOf_length])
  have c1 := congrArg turned c1
  rw [turned_turned, turned_turned] at c1
  exact ⟨by rw [stored, stored, c0, c1], Std.Array.ext _ _ (bytes_injective c2), c3, c4⟩
/-- A start of the body of stored keys on all sets fixes terms and holder. -/
theorem body_head {k' : keys.Keys} {r r' : Bytes} (h : Fit (bare k)) (h' : Fit (bare k')) (c : storedBody k ++ r = storedBody k' ++ r') :
    k.terms = k'.terms ∧ k.me.val = k'.me.val := by
  have m : k.me.val < k.terms.n.val := h.me
  have m' : k'.me.val < k'.terms.n.val := h'.me
  have n : k.terms.n.val ≤ 31 := h.valid.2.2.1
  have n' : k'.terms.n.val ≤ 31 := h'.valid.2.2.1
  simp only [storedBody, laid_eq, List.append_assoc, mark, show k.tag.digest.val = [] from h.tag.1,
    show k'.tag.digest.val = [] from h'.tag.1, if_true, Nat.add_zero] at c
  obtain ⟨a, b, -⟩ := head_inj (narrow h.valid) (narrow h'.valid) (by omega) (by omega) c
  exact ⟨a, b⟩
theorem flatten_inj {n : ℕ} (hn : 0 < n) : ∀ {a b : List Bytes}, (∀ x ∈ a, x.length = n) → (∀ x ∈ b, x.length = n) → a.flatten = b.flatten → a = b
  | [], [], _, _, _ => rfl
  | [], y :: _, _, hb, e => by have := congrArg List.length e; simp [hb y] at this; omega
  | x :: _, [], ha, _, e => by have := congrArg List.length e; simp [ha x] at this; omega
  | x :: a, y :: b, ha, hb, e => by
    obtain ⟨c, d⟩ := List.append_inj e ((ha x (by simp)).trans (hb y (by simp)).symm)
    rw [c, flatten_inj hn (fun z hz => ha z (by simp [hz])) (fun z hz => hb z (by simp [hz])) d]
theorem form_bare {k' : keys.Keys} {s'} (h : Sealed k) (h' : Sealed k') (e : k.«seal» = some s) (e' : k'.«seal» = some s') (c : form k = form k') :
    bare k = bare k' ∧ s.key = s'.key ∧ marks k s = marks k' s' ∧ delta k = delta k' := by
  have F := h.1.fit
  have F' := h'.1.fit
  obtain ⟨t, -⟩ := body_head F F' (by simpa only [form, e, e', Option.elim_some, List.append_assoc] using c)
  obtain ⟨c1, c2⟩ := form_parts e e' (by
    rw [marks_length (marked F.by h.1.marks.1 e) F.me, marks_length (marked F'.by h'.1.marks.1 e') F'.me, t]) c
  exact ⟨stored_inj F F' c1, c2⟩
theorem form_inj {k' : keys.Keys} {build count} (h : Sealed k) (h' : Sealed k') (c : form k = form k') (p : Printed k build count)
    (p' : Printed k' build count) : k = k' := by
  obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 h.2
  obtain ⟨s', e'⟩ := Option.isSome_iff_exists.1 h'.2
  have F := h.1.fit
  have F' := h'.1.fit
  have lm := marked F.by h.1.marks.1 e
  have lm' := marked F'.by h'.1.marks.1 e'
  obtain ⟨b, c2, c3, c4⟩ := form_bare h h' e e' c
  have j : k.me.val = k'.me.val := congrArg (·.me.val) b
  have len : ∀ (s : sealed.Hedge) j, ∀ x ∈ (s.marks.val.map (bytes ·.val)).eraseIdx j, x.length = 64 := fun s j x hx => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_eraseIdx hx); simp
  have c3 := flatten_inj (by norm_num) (len _ _) (len _ _) c3
  have lp : k.me.val < (s.marks.val.map (bytes ·.val)).length := by simpa [lm] using F.me
  have lp' : k.me.val < (s'.marks.val.map (bytes ·.val)).length := by simpa [lm', j] using F'.me
  have own := (h.1.marks.2 h.2).trans (h'.1.marks.2 h'.2).symm
  rw [markOf, markOf, e, e', ← j, Option.elim_some, Option.elim_some, getElem!_pos (s.marks.val.map (bytes ·.val)) _ lp,
    getElem!_pos (s'.marks.val.map (bytes ·.val)) _ lp'] at own
  have all : s.marks.val.map (bytes ·.val) = s'.marks.val.map (bytes ·.val) := by
    rw [← List.insertIdx_eraseIdx_getElem lp, ← List.insertIdx_eraseIdx_getElem lp', c3, own, ← j]
  have : s = s' := by
    obtain ⟨a1, a2⟩ := p s e
    obtain ⟨b1, b2⟩ := p' s' e'
    obtain ⟨_, _, _, _⟩ := s
    obtain ⟨_, _, _, _⟩ := s'
    dsimp only at *
    rw [c2, alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 (fun x y e => Std.Array.ext _ _ (bytes_injective e)) all),
      Std.Array.ext _ _ (bytes_injective (a1.trans (c4 ▸ b1.symm))), UScalar.eq_of_val_eq (a2.trans b2.symm)]
  rw [show k = { bare k with «seal» := some s } by rw [← e], b, this, ← e']
theorem turned_ne {x : Bytes} (len : x.length = 64) : x ≠ turned x := by
  intro c
  rcases x with _ | ⟨a, x⟩
  · simp at len
  · have := congrArg Fin.val (List.cons.inj c).1
    rw [Fin.val_rev] at this
    omega
theorem no_start {k' : keys.Keys} (h : Sealed k) (h' : Fit k') : ¬ stored k' <+: form k := by
  rintro ⟨r, c⟩
  obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 h.2
  have F := h.1.fit
  simp only [form, e, Option.elim_some, List.append_assoc, stored] at c
  obtain ⟨t, j⟩ := body_head h'.either.fit F c
  have l : (storedBody k').length = (storedBody k).length := by
    rw [body_length h'.by, (counts h').1, (counts h').2, t, j]
    exact (by rw [body_length F.by, (counts F).1, (counts F).2] : (storedBody (bare k)).length = _).symm
  obtain ⟨c1, c⟩ := List.append_inj c l
  obtain ⟨c2, -⟩ := List.append_inj c (by rw [turned_length, sealOf_length, sealOf_length])
  have same : sealOf k' = sealOf k := by rw [sealOf, sealOf, c1, h'.tag.1, show k.tag.digest.val = [] from F.tag.1]
  exact turned_ne (sealOf_length k) (same ▸ c2)
theorem forms_holds : Forms := fun W => ⟨fun _ h => ⟨form_spec W h.fit.by h.marks.1, size_spec W h.fit.by h.marks.1,
  delta_spec W h.fit.by h.marks.1, sent_spec W h.fit.by⟩, fun _ _ _ _ => form_inj, fun _ _ => no_start⟩

end Refine.SeedEngine.Proof.Sealed

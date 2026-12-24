import Refine.MoulinMajority.Proof.Coordinator.Parts
open MoulinMajority MoulinMajority.ByteBlame
/-! # Cut::message -/
noncomputable section
namespace Refine.Moulin.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Moulin hiding Parts Gives
variable {G : Setup} {l : Link G} {j : Party G} {f : MoulinMajority.Field G} {vs : List pack.Vector}

theorem forms_of_shapes {F : Form} (h : ShapesAre vs (F.map .inl)) : List.Forall₂ FormIs vs F :=
  (List.forall₂_map_right_iff (f := Sum.inl) (R := ShapeIs)).1 h
theorem shaped_replicate {s : List Shape} {L : List (Form × ℕ)} (hs : ∀ vs, ShapesAre vs s → Shaped vs L) :
    ∀ (k : ℕ) (vs), ShapesAre vs (List.replicate k s).flatten → Shaped vs (List.replicate k L).flatten
  | 0, vs, h => by cases h; exact shaped_nil
  | k + 1, vs, h => by
    rw [List.replicate_succ, List.flatten_cons] at h ⊢
    have a := List.forall₂_take s.length h
    have b := List.forall₂_drop s.length h
    rw [List.take_left' rfl] at a; rw [List.drop_left' rfl] at b
    rw [← List.take_append_drop s.length vs]
    exact (hs _ a).append (shaped_replicate hs k _ b)
theorem shaped_one {n : ℕ} (vs) (h : ShapesAre vs [.inr n]) : Shaped vs [([], n)] := by
  cases h with | cons a r => cases r; exact shaped_octets a
theorem shaped_many {k n : ℕ} (h : ShapesAre vs [.inr (n * k)]) : Shaped vs (List.replicate k ([], n)) := by
  cases h with | cons a r =>
    cases r
    have := shaped_octets_split (ns := List.replicate k n) (by rwa [List.sum_replicate, smul_eq_mul, Nat.mul_comm])
    rwa [List.map_replicate] at this
theorem shaped_each : ∀ {F : Form} {vs}, List.Forall₂ FormIs vs F → Shaped vs (F.map fun x => ([x], 0))
  | _, _, .nil => shaped_nil
  | _, _, .cons a r => (shaped_form (.cons a .nil)).append (shaped_each r)
theorem flatten_replicate_one {α : Type} (k : ℕ) (x : α) : (List.replicate k [x]).flatten = List.replicate k x := by simp
/-- The forms of an entry in the code take the bytes of the model's pieces. -/
theorem shaped_sent (h : ShapesAre vs (if j ∈ f.senders l.task then
    (List.replicate (if routeOf f = .Hand then (f.targets l.task j).length else 1) (entryShape l.task l.n j f)).flatten else [])) :
    Shaped vs (entryPart f (formK l j f)) := by
  by_cases hj : j ∈ f.senders l.task
  swap
  · rw [if_neg hj] at h; cases h; rw [formK_none hj]; unfold entryPart; split <;> exact shaped_nil
  rw [if_pos hj] at h
  by_cases hv : isValued f
  · rw [entryPart_valued hv hj]
    rw [if_neg (by cases f <;> simp [isValued, routeOf] at hv ⊢), shape_valued hv] at h
    exact shaped_form (forms_of_shapes (by simpa using h))
  cases f <;> first | (simp [isValued] at hv; done) | (simp [Field.senders] at hj; done) | skip
  case nonces => simpa [entryPart, isTagged, formK, sentForm, hj] using shaped_one vs (by simpa [routeOf, entryShape] using h)
  case ciphertexts =>
    have := shaped_replicate shaped_one _ _ h
    simpa [entryPart, isTagged, formK, hj, routeOf, List.map_const'] using this
  case deal b =>
    have := shaped_replicate (fun vs (h : ShapesAre vs ((dealForm l.task b).map .inl)) => shaped_form (forms_of_shapes h)) _ _ h
    simpa [entryPart, isTagged, formK, sentForm, hj, routeOf, List.map_const', Field.piece] using this
  case octets s =>
    simp only [routeOf, reduceCtorEq, if_false, List.replicate_one, List.flatten_cons, List.flatten_nil, List.append_nil, entryShape] at h
    simp only [entryPart, isTagged, formK, sentForm, hj, not_true, if_false, Bool.false_eq_true, List.map_const']
    split_ifs at h ⊢ <;> exact shaped_many h
  case packed e =>
    have := shaped_each (F := (packing l.task j e {}).map (·.1)) (forms_of_shapes (vs := vs) (by simpa [routeOf, entryShape, Function.comp_def] using h))
    simpa [entryPart, isTagged, formK, sentForm, hj, Function.comp_def] using this
theorem tagPart_eq : tagPart f (formK l j f) = List.replicate (if isTagged f ∧ j ∈ f.senders l.task then (f.targets l.task j).length else 0) ([], 32) := by
  by_cases hj : j ∈ f.senders l.task
  · cases f <;> simp [tagPart, isTagged, formK, sentForm, hj, List.map_const']
  · simp [formK_none hj, hj, tagPart]
theorem shapes_size {s : List Shape} (h : ShapesAre vs s) : Bits.lenAll vs = shapeSize s := by
  induction h with
  | nil => rfl
  | @cons v x _ _ a _ ih =>
    simp only [Bits.lenAll, shapeSize, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; cases x
    exacts [congrArg (· + _) (Bits.lenOf_form a), congrArg (· + _) (octets_lenOf a)]
theorem shapeSize_replicate (k : ℕ) (s : List Shape) : shapeSize (List.replicate k s).flatten = k * shapeSize s := by
  induction k with
  | zero => simp [shapeSize]
  | succ k ih => simp only [shapeSize, List.replicate_succ, List.flatten_cons, List.map_append, List.sum_append] at ih ⊢; rw [ih]; ring
theorem targets_le (ok : RoundOk l) (hf : f ∈ l.fields) (i : Party G) : (f.targets l.task i).length ≤ 256 :=
  ((ok.targets f hf i).1.subperm (ok.targets f hf i).2.1).length_le.trans ok.sound.size_le
theorem senders_le (ok : RoundOk l) (hf : f ∈ l.fields) : (f.senders l.task).length ≤ 256 :=
  ((ok.senders f hf).1.subperm (ok.senders f hf).2).length_le.trans ok.sound.size_le
theorem sizeOf'_replicate (k n : ℕ) : sizeOf' (List.replicate k (([], n) : Form × ℕ)) = n * k := by
  simp [sizeOf', Form.size, Nat.mul_comm]
theorem sizeOf'_append (a b : List (Form × ℕ)) : sizeOf' (a ++ b) = sizeOf' a + sizeOf' b := by simp [sizeOf']
/-- The forms of the entry and of the tags of each field, in a row. -/
def halfForms (l : Link G) (j : Party G) (fs : List (MoulinMajority.Field G)) : List (List (Form × ℕ)) :=
  fs.flatMap fun f => [entryPart f (formK l j f), tagPart f (formK l j f)]
theorem halfForms_flatten (fs : List (MoulinMajority.Field G)) : (halfForms l j fs).flatten = fs.flatMap (formK l j) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [halfForms, List.flatMap_cons, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] at ih ⊢
                    rw [ih, part_append]
/-- Cut::message cuts a message as the model does. -/
theorem message_spec (ok : RoundOk l) {fields : Slice wire.Field} (hf : FieldsAre l fields.val) (hj : j ∈ partyList l.task) {i : Usize}
    (e : i.val = placeOf l.task j) (y : Slice U8) : wire.Cut.message fields i y ⦃ r => match partsK l j (bytes y.val) with
      | some p => ∃ c, r = some c ∧ MsgIs l j c p | none => r = none ⦄ := by
  have hw := ok.sound.max
  have few := ok.few
  have len := hf.length_eq
  unfold wire.Cut.message wire.Cut.message_loop
  refine spec_bind (index_loop _ (fun n (v : alloc.vec.Vec (alloc.vec.Vec pack.Vector)) =>
    List.Forall₂ (fun (v : alloc.vec.Vec pack.Vector) m => Shaped v.val m ∧ v.val.length ≤ 2 ^ 20) v.val (halfForms l j (l.fields.take n)) ∧
      sizeOf' (halfForms l j (l.fields.take n)).flatten ≤ n * 2 ^ 41)
    (fun v => List.Forall₂ (fun (v : alloc.vec.Vec pack.Vector) m => Shaped v.val m ∧ v.val.length ≤ 2 ^ 20) v.val (halfForms l j l.fields) ∧
      sizeOf' (halfForms l j l.fields).flatten ≤ 8 * 2 ^ 41) 0#usize fields.len _ (by simp) ⟨.nil, by simp [halfForms, sizeOf']⟩ ?_ ?_) fun forms h => ?_
  · intro n it it' v hn en ⟨h1, h2⟩
    have hn' : n.val < l.fields.length := by simpa [← len] using hn
    obtain ⟨hn2, hc⟩ := forall₂_at hf (List.getElem?_eq_getElem hn')
    have hm := List.getElem_mem hn'
    have lv : v.val.length ≤ 16 := by
      rw [h1.length_eq, halfForms, List.length_flatMap]; simp; omega
    simp only [wire.Cut.message_loop.body, en, bind_tc_ok]
    step as ⟨c, ec⟩
    refine spec_bind (FieldIs.sent_spec ok hm (ec ▸ hc) hj e) fun s hs => ?_
    step as ⟨v1, e1⟩
    step as ⟨c', ec'⟩
    refine spec_bind (FieldIs.tags_spec ok hm (ec' ▸ hc) hj e) fun k hk => ?_
    step as ⟨o, ho⟩
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (to_vec' _ (fun _ => rfl) _) fun v2 e2 => ?_
    refine spec_bind (alloc.vec.Vec.push_spec v1 v2 (by rw [e1, List.length_append, hw]; simp; omega)) fun v3 e3 => ?_
    have tl := targets_le ok hm j
    have sm := ok.small _ hm j
    have s1 := shaped_sent hs
    have s2 : Shaped v2.val (tagPart l.fields[n.val] (formK l j l.fields[n.val])) := by
      rw [show v2.val = [o] by simpa using e2, tagPart_eq]
      refine shaped_many (.cons ?_ .nil)
      show OctetsIs o _
      rw [show 32 * _ = k.val by rw [hk]; split <;> rfl]; exact ho
    have l1 : s.val.length ≤ 2 ^ 20 ∧ Bits.lenAll s.val ≤ 2 ^ 40 := by
      rw [shapes_size hs, hs.length_eq]
      split
      · rw [shapeSize_replicate, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
        split <;> constructor <;> nlinarith [sm.1, sm.2.1]
      · simp [shapeSize]
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩ <;> rw [List.take_succ_eq_append_getElem hn', halfForms, List.flatMap_append]
    · rw [e3, e1, List.append_assoc]
      exact List.rel_append h1 (.cons ⟨s1, l1.1⟩ (.cons ⟨s2, by rw [show v2.val = [o] by simpa using e2]; simp⟩ .nil))
    · rw [List.flatten_append, sizeOf'_append]
      have : sizeOf' (tagPart l.fields[n.val] (formK l j l.fields[n.val])) ≤ 2 ^ 13 := by
        rw [tagPart_eq, sizeOf'_replicate]; split <;> omega
      have := s1.lenAll
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatten_cons, List.flatten_nil, sizeOf'_append, halfForms] at h2 ⊢
      omega
  · intro it it' v en ⟨h1, h2⟩
    simp only [wire.Cut.message_loop.body, en, bind_tc_ok]
    rw [show fields.len.val = l.fields.length by simpa using len, List.take_length] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, h1, h2.trans (Nat.mul_le_mul_right _ few)⟩
  · refine spec_mono (of_spec hw forms.deref (by rw [deref_val]; exact h.1) (by rw [halfForms, List.length_flatMap]; simp; omega) (h.2.trans (by norm_num)) y) fun r hr => ?_
    rw [halfForms_flatten, ← partsK_isSome] at hr
    cases hp : partsK l j (bytes y.val) with
    | none => simpa [hp] using hr
    | some p =>
      obtain ⟨c, rfl, hc⟩ : ∃ c, r = some c ∧ _ := by simpa only [hp, Option.isSome_some, if_true] using hr
      obtain ⟨a, b⟩ := partsK_iff.1 hp
      refine ⟨c, rfl, a, ?_⟩
      rwa [← b, show messageSizes l j = (halfForms l j l.fields).map sizeOf' by simp [messageSizes, halfForms, List.map_flatMap]]
end Refine.Moulin.Coordinator

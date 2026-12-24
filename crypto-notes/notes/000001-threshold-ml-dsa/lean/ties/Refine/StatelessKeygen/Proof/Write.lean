import Rust.NunatakStatelessKeygen.Funs.KeygenPublished
import Refine.StatelessKeygen.Proof.WriteWire
/-! # The writers of requests, replies, deliveries and published keys -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow
open Refine.Stateless (str8)

/-- A single step whose values lie below q. -/
def LowStep : keygen.wire.Request → Prop
  | .Commit _ o _ | .Prove o _ => Low o.val
  | .Ends l => ∀ x ∈ l.val, Low x.2.1.nu.val ∧ ∀ y ∈ x.2.1.rounds.val, Low y.val
  | .Cubes _ e => ∀ x ∈ e.val, Low x.2.1.val
  | .Key v _ | .Final v _ => Low v.2.val
  | .Repair _ _ _ r _ _ => ∀ v ∈ r.val, Low v.val
  | .At .. | .Whole _ => False
  | _ => True
def LowRequest : keygen.wire.Request → Prop
  | .At _ s => LowStep s
  | .Whole l => ∀ s ∈ l.val, LowStep s
  | s => LowStep s
theorem GoodStep.low {a} (h : GoodStep a) : LowStep a := by
  cases a with
  | Commit => exact h.2.1.1
  | Prove => exact h.1.1
  | Ends => exact fun x hx => ⟨(h.2 x hx).2.1.1, (h.2 x hx).2.1.2.2⟩
  | Cubes => exact fun x hx => (h.2.2 x hx).2.1
  | Key | Final => exact h.2.1
  | Repair => exact fun v hv => (h.2.2.2.1.2 v hv).1
  | At | Whole => exact h
  | _ => trivial
theorem GoodRequest.low {a} (h : GoodRequest a) : LowRequest a := by
  cases a with
  | Whole => exact fun s hs => (h.2 s hs).low
  | _ => simp only [GoodRequest] at h; simp only [LowRequest]; exact h.low
theorem windows_le {w : List engine.Window} (h : GoodWindows w) : (windowBytes (w.map toWindow)).length ≤ 772 := by
  have := h.1; rw [windowBytes_length]; omega
theorem list_request_le {L : alloc.vec.Vec keygen.seeds.Header} {d f w} (hL : (toList L).Fits) (hd : GoodDeals d)
    (hf : GoodForwards f) (hw : GoodWindows w) :
    (listBytes (toList L) (toDeals d) (f.map toForward) (w.map toWindow)).length ≤ 70801 := by
  have := list_le hL; have := windows_le hw
  have := counted_le (l := toDeals d) (f := fun x => x.1.bytes ++ x.2.bytes) (n := 5653) (m := 6) (by simpa [toDeals] using hd.1)
    fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      have := header_le (hd.2 a ha).1; have := item_le (hd.2 a ha).2
      simp only [List.length_append]; omega
  have := counted_le (l := f.map toForward) (f := Forward.bytes) (n := 5267) (m := 4) (by simpa using hf.1) fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact forward_le (hf.2 a ha)
  simp only [listBytes, List.length_append]; omega
theorem step_le {a} (h : GoodStep a) : (toStep a).bytes.length ≤ 2 ^ 19 := by
  cases a <;> simp only [toStep, Step.bytes, List.length_append, le_length, tags_length]
  case Hellos l =>
    have := counted_le (l := l.val.map toHello) (f := Hello.bytes) (n := 9583) (m := 4) (by simpa using h.1) fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact (h.2 a ha).length_le
    omega
  case List => have := list_request_le h.1 h.2.1 h.2.2.1 h.2.2.2; omega
  case Forward => have := list_le h.1; have := h.2.length_le; omega
  case Commit c o w =>
    have := flagged_le (x := c.map toCertificate) (f := Certificate.bytes) (n := 18502) fun x hx => by
      obtain ⟨a, ha, rfl⟩ := Option.mem_map.1 hx
      exact (h.1 a ha).length_le
    have := vector_le h.2.1; have := windows_le h.2.2; omega
  case Prove => have := vector_le h.1; have := windows_le h.2; omega
  case Ends l =>
    have := counted_le (l := l.val.map toShown) (f := fun x => n1 x.1 ++ x.2.1.bytes ++ x.2.2.1 ++ flagged id x.2.2.2)
      (n := 5792) (m := 4) (by simpa using h.1) fun x hx => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        have := proof_le (h.2 a ha).2.1
        have := flagged_le (x := a.2.2.2.map (bytes ·.val)) (f := id) (n := 3309) fun y hy => by
          obtain ⟨b, hb, rfl⟩ := Option.mem_map.1 hy
          simp [(h.2 a ha).2.2 b hb]
        simp only [toShown, List.length_append, le_length, bytes_length, List.Vector.length_val] at *
        have : a.2.2.1.val.length = 32 := by simp
        omega
    omega
  case Cubes c e =>
    have := counted_le (l := e.val.map toEnds) (f := fun x => n1 x.1 ++ valueBytes x.2.1 ++ x.2.2)
      (n := 49189) (m := 4) (by simpa using h.2.1) fun x hx => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        have := vector_le (h.2.2 a ha).2
        have : a.2.2.val.length = 32 := by simp
        simp only [toEnds, List.length_append, le_length, bytes_length] at *
        omega
    have := h.1.length_le; omega
  case Key => have := vector_le h.2; omega
  case Final => have := vector_le h.2; omega
  case Repair =>
    have := list_request_le (w := []) h.1 h.2.1 h.2.2.1 ⟨by simp, by simp⟩
    have := vectors_le h.2.2.2.1.1.le h.2.2.2.1.2
    have := h.2.2.2.2.1.length_le; have := h.2.2.2.2.2.length_le
    simp only [List.map_nil] at *; omega
  case PairWith => have := header_le h.1; have := item_le h.2; omega
  all_goals omega
theorem request_le {a} (h : GoodRequest a) : (toRequest a).bytes.length ≤ 2 ^ 22 := by
  cases a with
  | At v s => have := step_le (a := s) h; simp [toRequest, Request.bytes]; omega
  | Whole l =>
    have := counted_le (l := l.val.map toStep) (f := (str4 ·.bytes)) (n := 4 + 2 ^ 19) (m := 7) (by simpa using h.1) fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      have := step_le (h.2 a ha); simp [str4]; omega
    simp only [toRequest, Request.bytes, List.length_append, le_length]; omega
  | _ => simp only [GoodRequest] at h; simp only [toRequest, Request.bytes]; exact (step_le h).trans (by norm_num)

theorem step_encode (a) (h : LowStep a) (hl : (toStep a).bytes.length ≤ Usize.max) :
    keygen.wire.Request.encode a ⦃ r => bytes r.val = (toStep a).bytes ⦄ := by
  unfold keygen.wire.Request.encode
  cases a <;> simp only [lift, bind_tc_ok]
  case Start => exact (Puts.push 0#u8).fresh hl
  case Hellos l =>
    unfold keygen.wire.Request.encode_loop0
    refine (((Puts.push 1#u8).bind ((Puts.cast _).bind (Puts.each l.val (fun x => (toHello x).bytes) _ _ (by simp) ?_ ?_))).of_eq
      (by simp [toStep, Step.bytes, counted, List.flatMap_map])).fresh hl
    · intro i it it' hi e
      simp only [keygen.wire.Request.encode_loop0.body, e, bind_tc_ok, uncurry_apply_pair, vec_at _ i hi]
      exact (hello_puts _).last
    · intro it it' o e; simp [keygen.wire.Request.encode_loop0.body, e]
  case List => exact ((list_request_puts _ _ _ _ _).of_eq (by simp [toStep, Step.bytes])).fresh hl
  case Forward L x => exact (((Puts.push 3#u8).bind ((list_puts L).bind (hello_puts x))).of_eq (by simp [toStep, Step.bytes])).fresh hl
  case Commit c o w =>
    exact (((Puts.push 4#u8).bind ((maybe_certificate_puts c).bind ((vector_puts o h).bind (windows_puts _)))).of_eq
      (by simp [toStep, Step.bytes])).fresh hl
  case Prove o w =>
    exact (((Puts.push 5#u8).bind ((vector_puts o h).bind (windows_puts _))).of_eq (by simp [toStep, Step.bytes])).fresh hl
  case Ends l => exact ((ends_puts l.deref (by rwa [deref_val])).of_eq (by simp [toStep])).fresh hl
  case SignProof => exact (Puts.push 7#u8).fresh hl
  case Cubes c e => exact ((cubes_puts c e.deref (by rwa [deref_val])).of_eq (by simp [toStep])).fresh hl
  case Key v t => exact (opening_puts 9#u8 v t h).fresh hl
  case Final v t => exact (opening_puts 10#u8 v t h).fresh hl
  case Tags P W => exact (((Puts.push 11#u8).bind ((Puts.cast P).bind (Puts.cast W))).of_eq (by simp [toStep, Step.bytes])).fresh hl
  case Repair L d f r s c =>
    unfold keygen.wire.Request.encode_loop1
    refine (((list_request_puts _ _ _ _ _).bind ((Puts.cast _).bind
      ((Puts.each r.val (fun x => valueBytes (vals x.val)) _ _ (by simp) ?_ ?_).bind ((sigs_puts s).bind (sigs_puts c))))).of_eq
      (by simp [toStep, Step.bytes, counted, vectors, List.flatMap_map, Std.Array.empty])).fresh hl
    · intro i it it' hi e
      simp only [keygen.wire.Request.encode_loop1.body, e, bind_tc_ok, uncurry_apply_pair, vec_at _ i hi]
      exact (vector_puts _ (h _ (List.getElem_mem hi))).last
    · intro it it' o e; simp [keygen.wire.Request.encode_loop1.body, e]
  case PairWith g x =>
    exact (((Puts.push 13#u8).bind ((header_puts g).bind (item_puts x))).of_eq (by simp [toStep, Step.bytes])).fresh hl
  case Marks => exact (Puts.push 14#u8).fresh hl
  all_goals exact h.elim
theorem steps_puts (l : Slice keygen.wire.Request) (h : ∀ s ∈ l.val, LowStep s) (n : ℕ) (k : Usize) (hk : k.val + n = l.val.length) :
    Puts (keygen.wire.put_steps l k) ((l.val.drop k.val).flatMap fun s => str4 (toStep s).bytes) := by
  induction n generalizing k with
  | zero =>
    intro o _
    unfold keygen.wire.put_steps
    rw [if_neg (by scalar_tac), List.drop_of_length_le (by omega)]; simp
  | succ n ih =>
    intro o ho
    have hi : k.val < l.val.length := by omega
    rw [List.drop_eq_getElem_cons hi, List.flatMap_cons] at ho ⊢
    obtain ⟨v, ev, e⟩ := spec_imp_exists (step_encode _ (h _ (List.getElem_mem hi)) (by simp [str4] at ho; omega))
    obtain ⟨j, ej, hj⟩ := spec_imp_exists (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    unfold keygen.wire.put_steps
    simp only [show k < l.len by scalar_tac, if_true, slice_at _ k hi, bind_tc_ok, ev, ej]
    exact ((Puts.string v).bind (ih j (by simp at hj; omega))).of_eq (by simp at hj; rw [e, hj]) o ho
theorem request_encode (a) (h : LowRequest a) (hl : (toRequest a).bytes.length ≤ Usize.max) :
    keygen.wire.Request.encode a ⦃ r => bytes r.val = (toRequest a).bytes ⦄ := by
  cases a with
  | At v s =>
    obtain ⟨w, ew, e⟩ := spec_imp_exists (step_encode s h (by simp [toRequest, Request.bytes] at hl; omega))
    unfold keygen.wire.Request.encode
    simp only [lift, bind_tc_ok, ew]
    exact (((Puts.push 15#u8).bind ((Puts.array v).bind (Puts.vec w))).of_eq (by simp [toRequest, Request.bytes, e])).fresh hl
  | Whole l =>
    unfold keygen.wire.Request.encode
    simp only [lift, bind_tc_ok]
    exact (((Puts.push 16#u8).bind ((Puts.cast _).bind (steps_puts l.deref (by rwa [deref_val]) l.val.length 0#usize (by simp)))).of_eq
      (by simp [toRequest, Request.bytes, counted, List.flatMap_map])).fresh hl
  | _ => exact step_encode _ h hl
theorem request_encode_spec (a) (h : GoodRequest a) : keygen.wire.Request.encode a ⦃ r => bytes r.val = (toRequest a).bytes ⦄ :=
  request_encode a h.low ((request_le h).trans (le_trans (by norm_num) usize_big))
theorem delivery_encode (a : keygen.wire.Delivery) (hl : (toDelivery a).bytes.length ≤ Usize.max) :
    keygen.wire.Delivery.encode a ⦃ r => bytes r.val = (toDelivery a).bytes ⦄ := by
  unfold keygen.wire.Delivery.encode
  simp only [lift, bind_tc_ok]
  exact (((sigs_puts _).bind ((givens_puts _).bind (Puts.bool _))).of_eq (by simp [toDelivery, Delivery.bytes])).fresh hl
theorem delivery_encode_spec (a : keygen.wire.Delivery) (hs : (toSigs a.finals).Fits) (hg : GoodGiven a.given.val) :
    keygen.wire.Delivery.encode a ⦃ r => bytes r.val = (toDelivery a).bytes ⦄ :=
  delivery_encode a (by
    have := hs.length_le; have := givens_le hg; have := usize_big
    simp only [toDelivery, Delivery.bytes, bit, List.length_append, le_length]; omega)
theorem published_encode_spec (a : keygen.published.Published) (ht : GoodVector a.t) (hs : (toSigs a.finals).Fits) :
    keygen.published.Published.encode a ⦃ r => bytes r.val = (toPublished a).bytes ⦄ := by
  have := hs.length_le; have := vector_le ht; have := usize_big
  unfold keygen.published.Published.encode
  simp only [lift, bind_tc_ok, to_vec_eq]
  refine spec_mono (((Puts.array a.rho).bind ((vector_puts _ ht.1).bind (sigs_puts _))) ⟨a.kd.to_slice⟩ ?_) fun r e => ?_
  · have : (⟨a.kd.to_slice⟩ : alloc.vec.Vec U8).val.length = 64 := by simp [alloc.vec.Vec.val]
    simp only [List.length_append, bytes_length]; simp; omega
  · rw [e]; simp [toPublished, Published.bytes, alloc.vec.Vec.val]
theorem answers_spec [Outside] {C : Calls} (law : Laws C) (w : Stateless.Words64) (π) (j : Usize) (hj : j.val < 4) (x : Slice U8)
    (h : x.val.length < 2 ^ 48) :
    keygen.wire.answers π j x ⦃ r => bytes r.val = C.G "keygen-answers" (bytes π.val ++ n4 j.val ++ str8 (bytes x.val)) ⦄ := by
  have := big64 w
  unfold keygen.wire.answers
  simp only [lift, bind_tc_ok]
  step as ⟨c, ec⟩
  step with code_fixed_spec c π.to_slice (by simp [ec]; omega) as ⟨c1, e1, l1⟩
  step with code_number_spec c1 _ (by simp [ec] at l1; omega) as ⟨c2, e2, l2⟩
  step with code_string_spec c2 x (by simp [ec] at l1; omega) as ⟨c3, e3, l3⟩
  refine spec_mono (view_spec law _ _ (by simp) (by simp [ec] at l1 ⊢; omega)) fun r e => ?_
  rw [e "keygen-answers" rfl, deref_val, e3, e2, e1, ec, show (UScalar.cast .U32 j).val = j.val by scalar_tac]; simp

end Refine.StatelessKeygen

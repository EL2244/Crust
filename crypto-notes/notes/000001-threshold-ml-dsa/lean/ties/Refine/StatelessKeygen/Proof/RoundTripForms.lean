import Refine.StatelessKeygen.Proof.RoundTripBase
/-! # The readers of messages take back what was written -/
noncomputable section
namespace Refine.StatelessKeygen.Trip
open Common Rust

theorem hello_back : Back Hello.read Hello.bytes Hello.Whole := fun h ⟨⟨a, b, c⟩, d, e⟩ x => by
  simp only [Hello.read, Hello.bytes, Hello.body, List.append_assoc]
  rw [bind_ok (party_ok a _), bind_ok (byte_ok d _), bind_ok (places_ok a e
    (List.length_eq_zero_iff.1 (by simpa using b _ a)) (fun k hk c => by simpa [c] using b k hk) _),
    signature, bind_ok (take_ok c _)]; rfl
theorem item_back : Back Item.read Item.bytes Item.Whole := fun h ⟨⟨a, b, c⟩, d⟩ x => by
  simp only [Item.read, Item.bytes, List.append_assoc]
  rw [bind_ok (party_ok a _), bind_ok (take_ok d _), bind_ok (take_ok b _), bind_ok (string_ok c (by norm_num) _)]; rfl
theorem header_back : Back Header.read Header.bytes Header.Whole := fun h ⟨⟨a, b, c⟩, d, e, f, g, i⟩ x => by
  simp only [Header.read, Header.bytes, List.append_assoc]
  rw [bind_ok (party_ok a _), bind_ok (byte_ok d _), bind_ok (places_ok a e g
    (fun k hk _ => f _ (by rw [getElem!_pos h.table k (by omega)]; exact List.getElem_mem _)) _),
    bind_ok (upTo_back (take_back 64) (by norm_num) _ ⟨b, i⟩ _), signature, bind_ok (take_ok c _)]; rfl
theorem list_back : Back Listed.read Listed.bytes Listed.Whole := upTo_back header_back (by norm_num)
theorem forward_back : Back Forward.read Forward.bytes Forward.Whole := fun h ⟨⟨a, _, c⟩, d, e⟩ x => by
  simp only [Forward.read, Forward.bytes, List.append_assoc]
  rw [bind_ok (party_ok a _), bind_ok (take_ok d _), bind_ok (item_back _ e _), signature, bind_ok (take_ok c _)]; rfl
theorem shown_ok (s : Header ⊕ Bytes) (h : s.elim Header.Whole (·.length = 3309)) (x : Bytes) :
    (do if ← flag then .inr <$> signature else .inl <$> Header.read : Reads (Header ⊕ Bytes))
      (s.elim (n1 0 ++ ·.bytes) (n1 1 ++ ·) ++ x) = some (s, x) := by
  rcases s with s | s <;> simp only [Sum.elim_inl, Sum.elim_inr, List.append_assoc]
  · exact (bind_ok (flag_ok false _)).trans (map_ok (header_back _ h _))
  · exact (bind_ok (flag_ok true _)).trans (map_ok (p := signature) (take_ok h _))
theorem complaint_back : Back Complaint.read Complaint.bytes Complaint.Whole := fun y ⟨a, b, c, d, e⟩ x => by
  simp only [Complaint.read, Complaint.bytes, List.append_assoc]
  rw [bind_ok (party_ok a _), bind_ok (party_ok b _), bind_ok (shown_ok _ c _), bind_ok (item_back _ d _),
    bind_ok (take_ok e _)]; rfl
theorem certificate_back : Back Certificate.read Certificate.bytes Certificate.Fits := fun h ⟨a, b, c⟩ x => by
  simp only [Certificate.read, Certificate.bytes, List.append_assoc]
  rw [bind_ok (sigs_back _ a _), bind_ok (take_ok b _), signature, bind_ok (take_ok c _)]; rfl
theorem window_back : Back Window.read Window.bytes Window.Whole := fun h ⟨⟨⟨a, b, c⟩, d, e⟩, f⟩ x => by
  have := times_ok party_back h.parties c x
  rw [f] at this
  simp only [Window.read, Window.bytes, List.append_assoc]
  rw [bind_ok (byte_ok d _), bind_ok (num_ok (a.trans e) _), bind_ok (num_ok e _), bind_ok this, bind_ok (must_ok ⟨a, b⟩ _)]; rfl
theorem windows_back : Back windows windowBytes (UpTo 64 Window.Whole) := fun l h x => by
  rw [windows, windowBytes, List.append_assoc, bind_ok (num_ok (h.1.trans_lt (by norm_num)) _), bind_ok (must_ok h.1 _),
    times_ok window_back l h.2]
theorem proof_back : Back Proof.read Proof.bytes Proof.Whole := fun p h x => by
  simp only [Proof.read, Proof.bytes, List.append_assoc]
  rw [bind_ok (element_back _ trivial _), bind_ok (upTo_back element_back (by norm_num) _ ⟨h, fun _ _ => trivial⟩ _)]; rfl
theorem given_back : Back Given.read Given.bytes Given.Fits := fun g ⟨a, b, c, d⟩ x => by
  simp only [Given.read, Given.bytes, List.append_assoc]
  rw [bind_ok (party_ok a _), bind_ok (party_ok b _), bind_ok (party_ok c _), bind_ok (flag_ok _ _),
    bind_ok (string_ok d (by norm_num) _)]; rfl
theorem listFields_ok {L d f w} (a : Listed.Whole L) (b : Deals d) (c : UpTo 4 Forward.Whole f) (e : UpTo 64 Window.Whole w)
    (x : Bytes) : listFields (listBytes L d f w ++ x) = some ((L, d, f, w), x) := by
  have := both_back list_back (both_back (upTo_back (both_back header_back item_back) (cap := 6) (by norm_num))
    (both_back (upTo_back forward_back (cap := 4) (by norm_num)) windows_back)) (L, d, f, w) ⟨a, b, c, e⟩ x
  simpa only [listFields, listBytes, List.append_assoc] using this

theorem step_back : Back Step.read Step.bytes Step.Whole := by
  intro s h x
  cases s <;> simp only [Step.bytes, List.append_assoc] <;> rw [Step.read, bind_ok (byte_ok (by norm_num) _)]
  case start | signProof | marks => rfl
  case hellos l => exact map_ok (upTo_back hello_back (by norm_num) l h x)
  case list L d f w => exact bind_ok (listFields_ok h.1 h.2.1 h.2.2.1 h.2.2.2 x)
  case forward L y => exact (bind_ok (list_back _ h.1 _)).trans (bind_ok (hello_back _ h.2 _))
  case commit c o w =>
    exact (bind_ok (maybe_back certificate_back _ h.1 _)).trans ((bind_ok (vector_back _ h.2.1 _)).trans
      (bind_ok (windows_back _ h.2.2 _)))
  case prove o w => exact (bind_ok (vector_back _ h.1 _)).trans (bind_ok (windows_back _ h.2 _))
  case ends l =>
    have := upTo_back (both_back party_back (both_back proof_back (both_back (take_back 32) (maybe_back signature_back))))
      (cap := 4) (by norm_num) l h x
    exact map_ok (by simpa only [List.append_assoc, id] using this)
  case cubes c e =>
    have := upTo_back (both_back party_back (both_back vector_back (take_back 32))) (cap := 4) (by norm_num) e h.2 x
    exact (bind_ok (sigs_back _ h.1 _)).trans (bind_ok (by simpa only [List.append_assoc, id] using this))
  case key v t | final v t =>
    have := both_back party_back vector_back v ⟨h.1, h.2.1⟩ (t.flatten ++ x)
    exact (bind_ok (by simpa only [List.append_assoc] using this)).trans (bind_ok (macs_back _ h.2.2 _))
  case tags P W => exact (bind_ok (party_ok h.1 _)).trans (bind_ok (party_ok h.2 _))
  case repair L d f r s c =>
    exact (bind_ok (listFields_ok h.1 h.2.1 h.2.2.1 ⟨by simp, by simp⟩ _)).trans ((bind_ok (must_ok rfl _)).trans
      ((bind_ok (replies_back _ h.2.2.2.1 _)).trans ((bind_ok (sigs_back _ h.2.2.2.2.1 _)).trans
        (bind_ok (sigs_back _ h.2.2.2.2.2 _)))))
  case pairWith y z => exact (bind_ok (header_back _ h.1 _)).trans (bind_ok (item_back _ h.2 _))

theorem n1_eq (n : ℕ) : n1 n = [Fin.ofNat 256 n] := by simp [le]
theorem step_head (s : Step) : s.bytes.head? ≠ some 15 ∧ s.bytes.head? ≠ some 16 := by
  cases s <;> simp only [Step.bytes, n1_eq, List.append_assoc, List.cons_append, List.head?_cons] <;> decide
theorem unstamped_stamped (s x : Bytes) (h : s.length = 32) : unstamped (stamped s x) = x := by
  rw [unstamped, stamped, n1_eq, if_pos ⟨by simp [h], rfl⟩]
  exact List.drop_left' (by simp [h])
theorem unstamped_of {x : Bytes} (h : x.head? ≠ some 17) : unstamped x = x := if_neg fun c => h c.2
theorem request_unstamped (r : Request) : unstamped r.bytes = r.bytes := unstamped_of (by
  rcases r with s | _ | _
  · cases s <;> simp only [Request.bytes, Step.bytes, n1_eq, List.append_assoc, List.cons_append, List.head?_cons] <;> decide
  all_goals simp only [Request.bytes, n1_eq, List.append_assoc, List.cons_append, List.head?_cons]; decide)
theorem delivery_unstamped (d : Delivery) (h : d.Whole) : unstamped d.bytes = d.bytes := unstamped_of (by
  have := h.1.1
  simp only [Delivery.bytes, Sigs.bytes, counted, n1_eq, List.append_assoc, List.cons_append, List.head?_cons]
  generalize List.length d.finals = n at this
  interval_cases n <;> decide)
theorem request_back (r : Request) (h : r.Whole) : Request.read r.bytes = some r := by
  rw [Request.read, request_unstamped]
  cases r with
  | one s => rw [Request.bare, Request.bytes, if_neg (step_head s).1, if_neg (step_head s).2, all_ok step_back h]; rfl
  | on v s =>
    have := all_ok (both_back (take_back 64) step_back) (a := (v, s)) h
    rw [Request.bare, Request.bytes, n1_eq, List.append_assoc, List.cons_append, if_pos (by rfl), List.tail_cons, List.nil_append]
    exact (congrArg (Option.map _) this).trans rfl
  | whole l =>
    obtain ⟨a, b, c⟩ := h
    have f : l.flatMap (str4 ·.bytes) = (List.range l.length).flatMap fun k => str4 (l.getD k .start).bytes := by
      conv_lhs => rw [← show (List.range l.length).map (l.getD · .start) = l from
        List.ext_getElem (by simp) fun i _ h => by simp [h], List.flatMap_map]
    have m : (List.range l.length).map (l.getD · .start) = l := List.ext_getElem (by simp) fun i _ h => by simp [h]
    have e := mapM_ok (p := stepAt l.length) (w := fun k => str4 (l.getD k .start).bytes) (v := (l.getD · .start))
      (List.range l.length) (fun k hk x => by
        have hk : k < l.length := by simpa using hk
        obtain ⟨c1, c2, c3⟩ := c (l[k], k) (List.mem_zipIdx_iff_getElem?.2 (by simp [hk]))
        rw [List.getD_eq_getElem _ _ hk, stepAt, bind_ok (string_ok c2 (by norm_num) _), bind_ok (must_ok c3 _)]
        show Option.map _ _ = _
        rw [all_ok step_back c1]; rfl) []
    rw [m, ← f, List.append_nil] at e
    rw [Request.bare, Request.bytes, n1_eq, List.cons_append, if_neg (by simp), if_pos (by rfl), List.tail_cons,
      List.nil_append, Reads.all, counted, bind_ok (byte_ok (by omega) _), bind_ok (must_ok ⟨a, b⟩ _), e]
    rfl

theorem reply_back : Back Reply.read Reply.bytes Reply.Whole := by
  intro s h x
  cases s <;> simp only [Reply.bytes, List.append_assoc] <;> rw [Reply.read, bind_ok (byte_ok (by norm_num) _)]
  case hello y => exact map_ok (hello_back _ h x)
  case deal y l => exact (bind_ok (header_back _ h.1 _)).trans (bind_ok (upTo_back item_back (by norm_num) _ h.2 _))
  case accept s p => exact (bind_ok (take_ok h.1 _)).trans (bind_ok (upTo_back vector_back (by norm_num) _ h.2 _))
  case complaint c => exact map_ok (complaint_back _ h x)
  case missing l => exact map_ok (upTo_back (both_back party_back party_back) (by norm_num) _ h x)
  case forward w => exact map_ok (forward_back _ h x)
  case commit s p =>
    exact (bind_ok (maybe_back signature_back _ h.1 _)).trans (bind_ok (upTo_back vector_back (by norm_num) _ h.2 _))
  case proof p t => exact (bind_ok (proof_back _ h.1 _)).trans (bind_ok (macs_back _ h.2 _))
  case complain l => exact map_ok (upTo_back party_back (by norm_num) _ h x)
  case proofSig s => exact map_ok (take_ok h x)
  case ends v t | vector v t => exact (bind_ok (vector_back _ h.1 _)).trans (bind_ok (macs_back _ h.2 _))
  case final s g => exact (bind_ok (take_ok h.1 _)).trans (bind_ok (upTo_back given_back (by norm_num) _ h.2 _))
  case given g => exact map_ok (given_back _ h x)
  case marks m c l =>
    have := maybe_back (both_back list_back (both_back replies_back sigs_back)) l h.2.2 x
    exact (bind_ok (maybe_back (both_back list_back certificate_back) _ h.1 _)).trans
      ((bind_ok (maybe_back (both_back list_back sigs_back) _ h.2.1 _)).trans
        (bind_ok (by simpa only [List.append_assoc] using this)))
theorem delivery_back : Back Delivery.read Delivery.bytes Delivery.Whole := fun d ⟨a, b⟩ x => by
  simp only [Delivery.read, Delivery.bytes, List.append_assoc]
  rw [bind_ok (sigs_back _ a _), bind_ok (upTo_back given_back (by norm_num) _ b _), bind_ok (flag_ok _ _)]; rfl
theorem published_back : Back Published.read Published.bytes Published.Whole := fun d ⟨a, b, c, e⟩ x => by
  simp only [Published.read, Published.bytes, List.append_assoc]
  rw [bind_ok (take_ok a _), bind_ok (take_ok b _), bind_ok (values_back (by norm_num) _ c _), bind_ok (sigs_back _ e _)]; rfl

end Refine.StatelessKeygen.Trip

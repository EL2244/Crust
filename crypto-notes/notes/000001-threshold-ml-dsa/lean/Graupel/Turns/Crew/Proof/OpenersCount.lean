import Graupel.Turns.Crew.Proof.OpenersBox
/-! # Graupel by turns: the caller's asks and tests -/
noncomputable section
namespace Graupel.Turns.Crew.Hidden
open Classical Finset Function Common Common.Threshold Common.Hop
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {α β σ Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {n : ℕ}

theorem calls_serve {o : Q → Bool} {o' : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {k k' : ℕ}
    (hh : ∀ x s, Law.Calls o' (h x s) (if o x then k else k')) {p : Prog Q R α} {m m' : ℕ} (hp : Law.Calls o p m)
    (hp' : Law.Calls (!o ·) p m') (s : σ) : Law.Calls o' (p.serve h s) (k * m + k' * m') := by
  induction p generalizing m m' s with
  | ret a => trivial
  | draw q f ih => exact fun b u => ih b (hp b u) (hp' b u) s
  | ask x f ih =>
    refine calls_le (p := h x s) (hh x s) (fun r => ih r.1 (hp.2 r.1) (hp'.2 r.1) r.2) ?_
    have a := hp.1; have b := hp'.1
    cases e : o x <;> simp only [e] at a b ⊢
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le b; simp [Nat.mul_add]; omega
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le a; simp [Nat.mul_add]; omega
theorem calls_only {o : Q → Bool} {p : Prog Q R α} (h : Only (fun x => o x = false) p) : Law.Calls o p 0 := by
  induction p with
  | ret a => trivial
  | draw q f ih => exact fun b _ => ih b (h b)
  | ask x f ih => exact ⟨by simp [h.1], fun r => by simpa using ih r (h.2 r)⟩
/-- Marks the commitments to w. -/
def cellMark : Cells → Bool | .inl (.inl (.wCommit ..)) => true | _ => false
def callMark : Call E → Bool | .oracle (.wCommit ..) => true | _ => false
abbrev Few (p : Up F Z C α) (n : ℕ) := Law.Calls Sealed.Call.counts p n
theorem few_route (c : Cells) : Few (route (F := F) (Z := Z) (C := C) false c) (1 * (cellMark c).toNat) := by
  rcases c with (z | c) | z | n
  · cases z <;> exact calls_call _ le_rfl
  · exact calls_call _ le_rfl
  · exact calls_call _ le_rfl
  · trivial
theorem few_commit (c : Cells) : Few (route (F := F) (Z := Z) (C := C) true c) (0 * (false).toNat) := by
  rcases c with (z | c) | z | n
  · cases z <;> exact calls_call _ le_rfl
  · exact calls_call _ le_rfl
  · exact calls_call _ le_rfl
  · trivial
theorem few_up {p : Here α} (h : Law.Calls cellMark p n) : Few (up (F := F) (Z := Z) (C := C) p) n :=
  Law.calls_mono (calls_via h few_route) (by omega)
theorem calls_none (p : Prog Q R α) : Law.Calls (fun _ => false) p 0 := calls_only ((only_true p).mono fun _ _ => rfl)
theorem marks_answers (p : Secrets) (x : Call E ⊕ Extra) :
    Law.Calls cellMark (answers F C true p x) (1 * (Sum.elim callMark (fun _ => false) x).toNat) := by
  rcases x with (z | x | ⟨j, x⟩) | q | ⟨j, x⟩
  · cases z <;> exact calls_call _ le_rfl
  · trivial
  · refine calls_ite trivial ?_
    rcases x with _ | _ | ⟨_, _, u, _⟩
    iterate 2 exact calls_call _ le_rfl
    cases u <;> exact calls_call _ le_rfl
  · exact calls_call _ le_rfl
  · exact calls_ite trivial (calls_call _ le_rfl)
theorem marks_via {c : Code E α} (h : Law.Calls (Sum.elim callMark fun _ => false) c n) (p) :
    Law.Calls cellMark (c.via (answers F C true p)) n := Law.calls_mono (calls_via h (marks_answers p)) (by omega)
theorem marks_among (D : Finset Party) {f : Party → Code E Key} (h : ∀ j, Law.Calls (Sum.elim callMark fun _ => false) (f j) 0) :
    Law.Calls (Sum.elim callMark fun _ => false) (among D f) 0 := calls_each (n := 0) fun j => calls_ite (Law.calls_map.2 (h j)) trivial
theorem marks_digest (pk msg) : Law.Calls cellMark (digest (fun y => oraCell (.H y)) pk msg) 0 :=
  calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun _ => calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun _ => trivial
theorem marks_step (s : State E) (r) {x} (no : NoSign x) : Law.Calls callMark (Graupel.step s r x) 7168 := by
  have zero {α : Type} {p : Graupel.Code E α} (h : Only (fun x => callMark x = false) p) : Law.Calls callMark p 0 := calls_only h
  have skip {α β : Type} {p : Graupel.Code E α} {f : α → Graupel.Code E β} {n} (h : Only (fun x => callMark x = false) p)
    (h' : ∀ a, Law.Calls callMark (f a) n) : Law.Calls callMark (p >>= f) n := calls_le (zero h) h' (by omega)
  have one {x : Call E} (h : callMark x = false := by rfl) : Only (fun x => callMark x = false) (call x : Graupel.Code E _) := only_call h
  have pad (p S m x) : Only (fun x => callMark x = false) (pad (E := E) p S m x) := only_pad fun _ _ => rfl
  have each' {β γ : Type} {L : Attempt → Option β} {f : Attempt → β → Graupel.Code E γ} {n} (h : ∀ a v, Law.Calls callMark (f a v) n) :
      Law.Calls callMark (forEach L f) (56 * n) := calls_each fun a => by cases L a; exacts [trivial, Law.calls_map.2 (h a _)]
  unfold Graupel.step
  dsimp only
  split
  · exact calls_ite (skip (fun _ => trivial) fun _ => skip one fun _ => skip one fun _ => skip one fun _ => trivial) trivial
  · exact calls_ite trivial trivial
  · refine calls_ite trivial (skip (only_openAll (fun _ _ => one) ..) ?_)
    rintro (_ | _)
    · trivial
    refine skip one fun _ => skip (only_each fun _ => Only.bind one fun _ => one) fun _ => skip one fun _ =>
      skip (only_mapM (fun b => one (x := .hash (.block b))) _) fun _ => skip one fun _ => calls_ite (calls_le (m := 0) (each' (n := 1) fun _ _ => ?_)
        (fun _ => trivial) (by omega)) trivial
    exact skip one fun _ => skip one fun _ => skip (pad ..) fun _ => skip one fun _ => calls_add (m := 0) (calls_one _) fun _ => trivial
  · split
    exacts [calls_ite (Law.calls_map.2 (calls_call _ (Nat.zero_le _))) trivial, trivial]
  · exact no.elim
  · refine calls_ite trivial (calls_ite trivial (calls_add (m := 0) (each' (n := 128) fun _ _ => calls_add (m := 0) ?_ ?_) fun _ =>
      calls_ite trivial (zero (Only.bind one fun _ => Only.map (only_forEach fun _ _ _ => ?_)))))
    · exact Law.calls_map.2 (calls_each (n := 1) fun _ => calls_ite (Law.calls_map.2 (calls_one _)) trivial)
    · rintro (_ | _)
      exacts [trivial, zero (only_pick (fun _ => rfl) ..).map]
    · exact Only.bind one fun _ => Only.bind one fun _ => (pad ..).map
  · refine calls_ite trivial (calls_ite trivial (Law.calls_mono (zero (Only.bind one fun _ => Only.map (only_forEach fun _ _ _ => ?_))) (by omega)))
    unfold shareResponse
    repeat first
      | exact trivial
      | refine Only.bind (by first | exact only_call rfl | exact pad .. | exact only_each fun _ => only_call rfl) fun _ => ?_
  · trivial
theorem few_usual (commit : Bool) (r) {x} (no : NoSign x) (s : State E) : Few (usual F Z C commit r x s) 7168 := by
  cases commit
  · refine few_up (marks_via (Law.calls_map.2 (Law.calls_mono (calls_via (k := 1) (marks_step s r no) fun x => calls_call _ ?_) (by omega))) _)
    exact (one_mul _).ge
  · exact Law.calls_mono (calls_via (calls_none _) few_commit) (by omega)
theorem few_reveal (L : List Name) : Few (reveal (F := F) (Z := Z) (C := C) L) 0 := by
  induction L with
  | nil => trivial
  | cons m L ih => exact calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun _ => Law.calls_map.2 ih
theorem few_answer (z s u) : Few (answer F Z C z s u) 1 := by
  have own (z) : Few (up (F := F) (Z := Z) (C := C) (ownCell z)) 0 := few_up (calls_call _ le_rfl)
  rcases z with z | q
  · exact Law.calls_map.2 (few_up (calls_one _))
  refine Law.calls_mono (n := 0) (calls_ite (calls_add (m := 0) (few_up (marks_via ?_ _)) fun _ => calls_ite
    (calls_add (m := 0) (own _) fun _ => calls_ite (calls_add (m := 0) (calls_call _ le_rfl) fun _ => trivial) trivial)
    (Law.calls_map.2 (own _))) (Law.calls_map.2 (own _))) (by omega)
  exact calls_add (m := 0) (marks_among _ fun _ => calls_call _ le_rfl) fun _ => Law.calls_map.2 (marks_among _ fun _ => calls_call _ le_rfl)
theorem few_act (r) {x} (no : ∀ y, x = .other y → NoSign y) (s u) : Few (act F Z C r x s u) (2 ^ 13) := by
  rcases x with ⟨S, rid, I, msg⟩ | ⟨S, rid, D, msg⟩ | x
  · refine Law.calls_mono (n := 0) ?_ (by omega)
    unfold act opens
    dsimp only
    split
    swap; · trivial
    refine calls_ite (calls_add (m := 0) (few_up (marks_digest ..)) fun _ => calls_add (m := 0) (few_up (marks_via
      (marks_among _ fun _ => calls_call _ le_rfl) _)) fun _ => calls_add (m := 0) (few_reveal _) fun _ => calls_add (m := 0)
      (few_up (calls_each (n := 0) fun a => ?_)) fun _ => trivial) trivial
    generalize (if a ∈ I then _ else none : Option (Kept E)) = k
    cases k
    exacts [trivial, Law.calls_map.2 (calls_call _ le_rfl)]
  · refine Law.calls_map.2 (few_up (Law.calls_mono (n := 0) (calls_ite (calls_add (m := 0) (marks_digest ..) fun _ =>
      calls_add (m := 0) (marks_via (marks_among _ fun _ => calls_call _ le_rfl) _) fun _ => trivial) trivial) (by omega)))
  · unfold act
    dsimp only
    refine Law.calls_map.2 ?_
    split
    · refine calls_le (n := 56) (m := 7168) (calls_ite (Law.calls_map.2 (Law.calls_mono (few_reveal _) (by omega)))
        (Law.calls_map.2 (calls_each (n := 1) fun _ => calls_ite (calls_one _) trivial)))
        (fun _ => calls_ite (few_usual _ _ (by trivial) _) (few_usual _ _ (by trivial) _)) (by omega)
    · exact Law.calls_mono (few_usual _ _ (by trivial) _) (by omega)
    · exact Law.calls_mono (few_usual _ _ (no _ rfl) _) (by omega)
theorem few_caller (aim : Aim F Z α) {A : Adversary F Z α} {qH M} (h : Bounded F Z A qH M) (ω) :
    Few (caller F Z C aim A ω) (qH + 2 ^ 13 * M) := by
  refine calls_le (m := 0) (calls_serve (k := 1) (k' := 2 ^ 13) (fun x c => ?_) (h _).1 (h _).2 _) (fun _ => few_up
    (Law.calls_map.2 (calls_via (k := 0) (calls_none _) fun _ => calls_call _ le_rfl))) (by omega)
  obtain ⟨g, u⟩ := c
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact Law.calls_map.2 (few_answer ..)
  · rw [hosting_step]
    refine calls_ite (Law.calls_map.2 ?_) trivial
    cases e : input Z (g.state i : State E).secrets x
    exacts [trivial, few_act _ (fun y w => input_noSign Z (w ▸ e)) ..]
  · trivial
  · exact x.elim
end Graupel.Turns.Crew.Hidden

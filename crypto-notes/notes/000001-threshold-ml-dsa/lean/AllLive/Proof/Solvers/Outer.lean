import AllLive.Proof.Sessions.Cheap
/-! # The outer layer writes few cells and sends few messages -/
noncomputable section
namespace AllLive.Proof.Sol
open Classical Common Common.Hop Function Rel
open Finset hiding image
variable {G : Setting} {α β : Type}

theorem countP_set (p : α → Bool) {l : List α} {n : ℕ} {a : α} (h : l[n]? = some a) (b : α) :
    (l.set n b).countP p + (p a).toNat = l.countP p + (p b).toNat := by
  induction l generalizing n with
  | nil => cases h
  | cons z l ih =>
    cases n with
    | zero => cases h; simp only [List.set_cons_zero, List.countP_cons]; cases p a <;> cases p b <;> simp
    | succ n => have := ih (n := n) h; simp only [List.set_cons_succ, List.countP_cons]; omega
theorem encard_update {_ : DecidableEq α} (f : α → Option β) (a : α) (v : Option β) : {x | update f a v x ≠ none}.encard ≤ {x | f x ≠ none}.encard + 1 :=
  (Set.encard_le_encard fun x hx => by
    by_cases e : x = a
    · exact .inl e
    · rw [Set.mem_setOf_eq, update_of_ne e] at hx; exact .inr hx).trans (Set.encard_insert_le _ a)
theorem leaves_ite {Q : Type} {R : Q → Type} {P : α → Prop} {p p' : Prog Q R α} {b : Prop} {_ : Decidable b} (h : b → Leaves P p)
    (h' : Leaves P p') : Leaves P (if b then p else p') := by split_ifs with c; exacts [h c, h']
theorem leaves_skip {Q : Type} {R : Q → Type} {P : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) :
    Leaves P (p >>= f) := leaves_bind (leaves_true p) fun a _ => h a
theorem leaves_elim {Q : Type} {R : Q → Type} {P : β → Prop} {o : Option α} {p : Prog Q R β} {f : α → Prog Q R β} (h : Leaves P p)
    (h' : ∀ a, Leaves P (f a)) : Leaves P (o.elim p f) := by cases o; exacts [h, h' _]
def waits (x : G.Party × Dig × Outer.Stage G.r) : Bool := match x.2.2 with | .committed .. => true | _ => false
/-- Each written cell comes from a state that was revealed. -/
def Cells (s : Outer.State G) : Prop := ∃ n : ℕ, {p | s.written p ≠ none}.encard ≤ n ∧
  n + s.states.countP waits ≤ s.states.length ∧ s.states.length ≤ G.qc
theorem Cells.set {s t : Outer.State G} (h : Cells s) {n a b} (e : s.states[n]? = some a) (hb : waits b = false)
    (w : t.written = s.written) (l : t.states = s.states.set n b) : Cells t := by
  obtain ⟨k, h1, h2, h3⟩ := h
  have := countP_set waits e b
  exact ⟨k, w ▸ h1, by rw [l, List.length_set]; simp [hb] at this; omega, by rwa [l, List.length_set]⟩
theorem Cells.write {s t : Outer.State G} (h : Cells s) {n a b p v} (e : s.states[n]? = some a) (ha : waits a = true)
    (hb : waits b = false) (w : t.written = update s.written p v) (l : t.states = s.states.set n b) : Cells t := by
  obtain ⟨k, h1, h2, h3⟩ := h
  have := countP_set waits e b
  rw [ha, hb] at this
  refine ⟨k + 1, w ▸ (encard_update ..).trans (by push_cast; exact add_le_add_left h1 _), ?_, by rwa [l, List.length_set]⟩
  rw [l, List.length_set]; simp only [Bool.toNat_true, Bool.toNat_false] at this; omega
theorem cells_answer (x : Req G) (s : Outer.State G) (h : Cells s) : Leaves (fun y => Cells y.2) (Outer.answer x s) := by
  cases x with
  | deal ek => rw [Outer.answer]; exact leaves_ite (fun _ => h) (leaves_ite (fun _ => leaves_map _ fun _ => h) h)
  | load i p =>
    rw [Outer.answer]; split
    · exact leaves_ite (fun _ => leaves_map _ fun _ => h) h
    · exact h
  | commit i =>
    rw [Outer.answer]; split
    · obtain ⟨k, h1, h2, h3⟩ := h
      refine leaves_ite (fun c => leaves_skip fun _ => leaves_ite (fun _ => leaves_skip fun _ => leaves_skip fun _ => ⟨k, h1, ?_⟩) ⟨k, h1, ?_⟩)
        ⟨k, h1, h2, h3⟩ <;> simp [waits] <;> omega
    · exact h
  | reveal n ctx msg cms sum =>
    rw [Outer.answer]; split
    · next i gid cm sw e =>
      refine leaves_ite (fun _ => leaves_ite (fun _ => leaves_skip fun mu => leaves_skip fun ssid => ?_) (h.set e rfl rfl rfl)) h
      dsimp only
      split_ifs
      · rw [pure_bind]
        exact leaves_skip fun _ => leaves_skip fun _ => leaves_elim (h.set e rfl rfl rfl) fun _ => leaves_skip fun _ => h.write e rfl rfl rfl rfl
      · refine leaves_skip fun _ => ?_
        rw [pure_bind]
        exact leaves_skip fun _ => leaves_skip fun _ => leaves_elim (h.set e rfl rfl rfl) fun _ => leaves_skip fun _ => h.write e rfl rfl rfl rfl
    · exact h
  | flag n sds =>
    rw [Outer.answer]; split
    · next i gid a e =>
      refine leaves_skip fun _ => leaves_ite (fun _ => leaves_skip fun _ => leaves_skip fun _ => leaves_skip fun _ => leaves_skip fun _ =>
        leaves_ite (fun _ => leaves_skip fun _ => leaves_map _ fun b => h.set e ?_ rfl rfl) (h.set e rfl rfl rfl)) (h.set e rfl rfl rfl)
      cases b <;> rfl
    · exact h
  | respond n want =>
    rw [Outer.answer]; split
    · next e =>
      exact leaves_ite (fun _ => leaves_skip fun _ => leaves_elim (h.set e rfl rfl rfl) fun _ => leaves_skip fun _ => h.set e rfl rfl rfl)
        (h.set e rfl rfl rfl)
    · exact h

/-- The messages to the simulator. -/
abbrev msgC : Inner.Call G.r ⊕ Outer.Side G → Bool := onBelow (!Inner.Call.isOra ·)
theorem none_side (z : Outer.Side G) : Law.Calls msgC (Outer.side z) 0 := calls_call _ le_rfl
theorem none_fips (y : Bytes) : Law.Calls msgC (Outer.fips (G := G) y) 0 := calls_call _ le_rfl
theorem zero_bind {Q : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} (h : Law.Calls c p 0)
    (h' : ∀ a, Law.Calls c (f a) n) : Law.Calls c (p >>= f) n := calls_le h h' (by omega)
theorem none_look (a w) (x : Point G.r G.κ) : Law.Calls msgC (Outer.look a w x) 0 := by
  cases x with
  | expandA rho => exact calls_ite (calls_pure _) (none_side _)
  | commit gid j sd => exact calls_elim (none_side _) fun _ => calls_pure _
  | commitPad gid j sd k => exact calls_elim (zero_bind (none_side _) fun _ => calls_map _ (none_side _)) fun _ => calls_pure _
  | _ => exact none_side _
theorem messages (x : Req G) (s : Outer.State G) : Law.Calls msgC (Outer.answer x s) 2 := by
  cases x with
  | deal ek =>
    rw [Outer.answer]
    refine calls_ite (calls_pure _) (calls_ite (calls_map _ (zero_bind (calls_each (n := 0) fun _ => zero_bind (calls_sample _) fun _ =>
      calls_ite (zero_bind (none_side _) fun _ => zero_bind (none_side _) fun _ => calls_pure _) (calls_map _ (calls_sample _))) fun _ =>
        zero_bind (calls_each (n := 0) fun _ => none_side _) fun _ => calls_pure _)) (calls_pure _))
  | load i p =>
    rw [Outer.answer]; split
    · exact calls_ite (calls_map _ (Law.calls_mono (none_side _) (by omega))) (calls_pure _)
    · exact calls_pure _
  | commit i =>
    rw [Outer.answer]; split
    · exact calls_ite (zero_bind (calls_sample _) fun _ => calls_ite (zero_bind (none_side _) fun _ => zero_bind (calls_sample _) fun _ =>
        calls_pure _) (calls_pure _)) (calls_pure _)
    · exact calls_pure _
  | reveal n ctx msg cms sum =>
    rw [Outer.answer]; split
    · refine calls_ite (calls_ite (zero_bind (zero_bind (none_fips _) fun _ => zero_bind (none_fips _) fun _ => calls_pure _) fun mu =>
        zero_bind (none_side _) fun ssid => ?_) (calls_pure _)) (calls_pure _)
      dsimp only
      split_ifs
      · exact zero_bind (calls_pure _) fun _ => zero_bind (calls_each (n := 0) fun _ => calls_ite (calls_pure _) (calls_ite (none_side _) (calls_pure _))) fun _ =>
          calls_le (m := 0) (calls_one _) (fun _ => calls_elim (calls_pure _) fun _ => zero_bind (calls_sample _) fun _ => calls_pure _) one_le_two
      · exact calls_le (m := 1) (calls_one _) (fun _ => zero_bind (calls_pure _) fun _ => zero_bind
          (calls_each (n := 0) fun _ => calls_ite (calls_pure _) (calls_ite (none_side _) (calls_pure _))) fun _ =>
          calls_le (m := 0) (calls_one _) (fun _ => calls_elim (calls_pure _) fun _ => zero_bind (calls_sample _) fun _ => calls_pure _) le_rfl) le_rfl
    · exact calls_pure _
  | flag n sds =>
    rw [Outer.answer]; split
    · refine zero_bind (calls_each (n := 0) fun _ => none_look ..) fun _ => calls_ite (zero_bind
        (calls_each (n := 0) fun _ => calls_each (n := 0) fun _ => none_look ..) fun _ => zero_bind (calls_each (n := 0) fun _ => ?_) fun _ =>
          zero_bind (none_side _) fun _ => zero_bind (calls_sample _) fun _ => calls_ite (zero_bind (calls_each (n := 0) fun _ =>
            calls_elim (calls_pure _) fun _ => calls_map _ (none_fips _)) fun _ => calls_map _ (Law.calls_mono (calls_one _) one_le_two))
            (calls_pure _)) (calls_pure _)
      exact zero_bind (calls_each (n := 0) fun _ => calls_map _ (none_fips _)) fun _ =>
        zero_bind (calls_each (n := 0) fun _ => calls_map _ (none_fips _)) fun _ => calls_pure _
    · exact calls_pure _
  | respond n want =>
    rw [Outer.answer]; split
    · refine calls_ite (calls_le (m := 0) (calls_one _) (fun _ => calls_elim (calls_pure _) fun _ => zero_bind (calls_each (n := 0) fun _ =>
        calls_ite (zero_bind ?_ fun _ => calls_map _ (calls_elim (calls_sample _) fun _ => calls_pure _)) (calls_pure _)) fun _ =>
          calls_pure _) one_le_two) (calls_pure _)
      exact zero_bind (calls_each (n := 0) fun _ => calls_ite (calls_map _ (none_side _)) (calls_pure _)) fun _ => calls_pure _
    · exact calls_pure _
theorem outer_keeps (c : Inner.Call G.r ⊕ Outer.Side G → Bool) (w : ℕ) (hw : ∀ x s, Law.Calls c (Outer.answer x s) w) :
    (outer G).Steps isOra c Cells w where
  first _ := fun _ _ _ _ => ⟨0, by simp, by simp, by simp⟩
  host x s o i := by
    rcases x with (y | x) | x
    · exact absurd rfl o
    · exact absurd rfl o
    · exact spends_of (hw x s) (cells_answer x s i)
  last _ _ _ := calls_pure _
end AllLive.Proof.Sol

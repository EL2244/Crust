import RobustTables.Proof.Luck.Base

/-! # The weights of disputes that a move calls -/
noncomputable section
namespace RobustTables.Luck.Row
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open scoped ENNReal
variable {p : Profile} {X : Firm p}

section General
variable {Q Z α β : Type} {A : Q → Type} {V : Z → Type}
theorem lift_calls {o : Q ⊕ Z → Bool} {x : Prog Q A α} {k : ℕ} (h : x.Calls (fun z => o (.inl z)) k) : (lift (V := V) x).Calls o k := by
  have := Prog.Calls.via (o' := o) (k := 1) (g := fun z => call (R := Two A V) (.inl z)) (fun z => by simpa using Prog.Calls.call (o := o) (R := Two A V) (Sum.inl z)) h
  simpa [lift] using this
theorem lift_zero {o : Q ⊕ Z → Bool} (h : ∀ z, o (.inl z) = false) (x : Prog Q A α) (k : ℕ) : (lift (V := V) x).Calls o k :=
  lift_calls (by rw [show (fun z => o (.inl z)) = fun _ => false from funext h]; exact Prog.Calls.none _ _)
variable {o : Q → Bool}
theorem bind_left {x : Prog Q A α} {f : α → Prog Q A β} {k : ℕ} (h : x.Calls o k) (h' : ∀ a, (f a).Calls o 0) : (x >>= f).Calls o k :=
  h.bind_le h' le_rfl
theorem bind_right {x : Prog Q A α} {f : α → Prog Q A β} {k : ℕ} (h : x.Calls o 0) (h' : ∀ a, (f a).Calls o k) : (x >>= f).Calls o k :=
  h.bind_le h' (by omega)
theorem each_zero' {n : ℕ} {f : Fin n → Prog Q A α} (h : ∀ i, (f i).Calls o 0) : (each n f).Calls o 0 := by simpa using Prog.Calls.each h
theorem mapM_zero {f : β → Prog Q A α} (h : ∀ b, (f b).Calls o 0) (l : List β) : (l.mapM f).Calls o 0 := by
  induction l with
  | nil => exact Prog.Calls.pure _ _
  | cons b l ih => rw [List.mapM_cons]; exact bind_right (h b) fun _ => bind_right ih fun _ => Prog.Calls.pure _ _
end General

variable (C C' : Finset p.Party) (Q : ℕ) (key : Key)
section Rear
variable {o : (Bytes ⊕ Table X.R) ⊕ X.After → Bool} (ho : ∀ z, o z → ∃ d, z = .inr (.inl (.weights d)))
include ho
theorem low_zero {α : Type} (x : With X.R Bytes (fun _ => Out) α) (k : ℕ) : (lift (V := After.Val) x).Calls o k :=
  lift_zero (fun z => Bool.eq_false_iff.2 fun h => by obtain ⟨_, e⟩ := ho _ h; cases e) x k
theorem asked_zero {z : X.Late} (hz : ∀ d, z ≠ .weights d) (k : ℕ) : (asked z).Calls o k :=
  Prog.Calls.call_zero (Bool.eq_false_iff.2 fun h => by obtain ⟨d, e⟩ := ho _ h; cases e; exact hz d rfl) k
theorem masks_zero (d : X.Dispute) (k : ℕ) : (masksOf d).Calls o k :=
  Prog.Calls.call_zero (Bool.eq_false_iff.2 fun h => by obtain ⟨d, e⟩ := ho _ h; cases e) k
theorem pads_zero (l : Label p) : (padsAt (X := X) C l).Calls o 0 :=
  bind_right (low_zero ho _ _) fun _ => bind_right (asked_zero ho (by simp) _) fun _ => Prog.Calls.pure _ _
theorem tags_zero (σ : Setting X.R) (s : Secrets X.R) (j : p.Party) (l : Label p) :
    (tags C' (fun v i k => asked (.tag v i j k)) σ s j l).Calls o 0 := by
  have t (v i k) : (asked (X := X) (.tag v i j k)).Calls o 0 := asked_zero ho (by simp) _
  cases l with
  | step v =>
    simp only [tags]
    split <;> refine bind_right (by first | exact t .. | exact Prog.Calls.pure _ _) fun _ => bind_right (each_zero' fun i => ?_) fun _ => Prog.Calls.pure _ _
    all_goals exact Prog.Calls.ite (bind_right (t ..) fun _ => bind_right (t ..) fun _ => Prog.Calls.pure _ _) (Prog.Calls.pure _ _)
  | _ => exact Prog.Calls.pure _ _
theorem send_zero (σ : Setting X.R) (v : Values X.R) (j : p.Party) (l : Label p) : (Firm.send C C' σ v j l).Calls o 0 :=
  bind_right (low_zero ho _ _) fun _ => bind_right (pads_zero C ho l) fun _ => bind_right (low_zero ho _ _) fun _ =>
    bind_right (low_zero ho _ _) fun _ => bind_right (tags_zero C' ho ..) fun _ => Prog.Calls.pure _ _
theorem showing_zero {β : Type} (j n i k W V) {f : Open p → X.Held → X.Rear (β × X.Held)} (hf : ∀ a W, (f a W).Calls o 0) :
    (onShowing C C' Q key j n i k W V f).Calls o 0 := by
  unfold onShowing
  cases W.seen j n with
  | none => exact Prog.Calls.pure _ _
  | some a =>
    refine Prog.Calls.ite (bind_right (low_zero ho _ _) fun _ => Prog.Calls.ite (bind_right (low_zero ho _ _) fun _ => ?_) (Prog.Calls.pure _ _))
      (Prog.Calls.pure _ _)
    exact (hf _ _).map
omit ho in
/-- The disputes whose weights a move may call. -/
def May (W : X.Held) : X.Step → X.Dispute → Prop
  | .ask (.weights d), d' | .judge _ (.row d ..), d' => d' = d
  | .dispute j n .., d' => ∃ a, W.seen j n = some a ∧ d'.view = a.view
  | _, _ => False
theorem step_calls (x : X.Step) (W : X.Held) (V : Vault p) {k : ℕ} (hk : ∀ d, May W x d → (o (.inr (.inl (.weights d)))).toNat ≤ k) :
    (step C C' Q key x (W, V)).Calls o k := by
  have z {α : Type} {c : X.Rear α} (h : c.Calls o 0) : c.Calls o k := h.mono (Nat.zero_le _)
  have w (d) (h : May W x d) : (asked (X := X) (.weights d)).Calls o k := (Prog.Calls.call _).mono (hk d h)
  cases x with
  | hash y => exact (low_zero ho _ _).map
  | ask y =>
    by_cases e : ∃ d, y = .weights d
    · obtain ⟨d, rfl⟩ := e; exact (w d rfl).map
    · exact (asked_zero ho (fun d h => e ⟨d, h⟩) _).map
  | masks d => exact (masks_zero ho _ _).map
  | pads l e => exact Prog.Calls.ite (z (pads_zero C ho l)).map (Prog.Calls.pure _ _)
  | probe v i j y => exact (low_zero ho _ _).map
  | call y named =>
    refine Prog.Calls.ite (bind_right (low_zero ho _ _) fun r => ?_) (Prog.Calls.pure _ _)
    obtain ⟨⟨r, B⟩, V'⟩ := r
    dsimp only
    split
    · exact bind_right (send_zero C C' ho ..) fun _ => Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | «show» j n i y => exact (low_zero ho _ _).map
  | dispute j n h dl ch =>
    simp only [step]
    cases e : W.seen j n with
    | none => exact Prog.Calls.pure _ _
    | some a =>
      refine Prog.Calls.ite (bind_right (low_zero ho _ _) fun _ => Prog.Calls.ite ?_ (Prog.Calls.pure _ _)) (Prog.Calls.pure _ _)
      exact bind_left (w _ ⟨a, e, rfl⟩) fun _ => bind_right (masks_zero ho _ _) fun _ =>
        bind_right (mapM_zero (fun l => (pads_zero C ho l).map) _).map fun _ => Prog.Calls.pure _ _
  | sign j n l => exact Prog.Calls.pure _ _
  | pair j l d ψ ψ' => exact Prog.Calls.ite (masks_zero ho _ _).map (Prog.Calls.pure _ _)
  | lanes j n i y s =>
    simp only [step]
    exact z (showing_zero C C' Q key ho j n i y W V fun _ _ => bind_right (asked_zero ho (by simp) _) fun _ => Prog.Calls.pure _ _)
  | places j n i y => simp only [step]; exact z (showing_zero C C' Q key ho j n i y W V fun _ _ => Prog.Calls.pure _ _)
  | dismiss j n => exact Prog.Calls.pure _ _
  | judge j c =>
    cases c with
    | lanes v i c s y => exact (asked_zero ho (by simp) _).map.map
    | row d mine ψ =>
      exact (bind_right (low_zero ho _ _) fun _ => bind_left (w d rfl) fun _ => bind_right (masks_zero ho _ _) fun _ => Prog.Calls.pure _ _).map
end Rear

variable {o : Cell X → Bool} (ho : ∀ z, o z → ∃ d, z = aft (.weights d))
include ho
theorem ahead_zero (z : X.Ahead) (k : ℕ) : (own (A := Two (Two (fun _ => Out) Table.Val) After.Val) (V := Ahead.Val) z).Calls o k :=
  Prog.Calls.call_zero (Bool.eq_false_iff.2 fun h => by obtain ⟨d, e⟩ := ho _ h; cases e) k
theorem rear_mark (z) (h : o (.inl z)) : ∃ d, z = .inr (.inl (.weights d)) := by
  obtain ⟨d, e⟩ := ho _ h; exact ⟨d, Sum.inl.inj e⟩
theorem sums_zero (F V a K s j) : (trueSums (X := X) C' F V a K s j).Calls o 0 :=
  bind_right (ahead_zero ho _ _) fun _ => bind_right (ahead_zero ho _ _) fun _ => Prog.Calls.pure _ _
theorem host_calls (x : Bytes ⊕ X.Move) (s : X.State) {k : ℕ} (hk : ∀ y d, x = .inr (.late y) → May s.2.1 y d → (o (aft (.weights d))).toNat ≤ k) :
    (host C C' Q key x s).Calls o k := by
  obtain ⟨F, W, V⟩ := s
  have z {α : Type} {c : X.Whole α} (h : c.Calls o 0) : c.Calls o k := h.mono (Nat.zero_le _)
  have low {α : Type} (c : With X.R Bytes (fun _ => Out) α) : (lift (V := Ahead.Val) (lift (V := After.Val) c)).Calls o 0 :=
    lift_calls (low_zero (rear_mark ho) c 0)
  rcases x with x | x
  · exact z (low _).map
  cases x with
  | ask y => exact (ahead_zero ho _ _).map
  | keys a => exact (ahead_zero ho _ _).map
  | lock j b =>
    refine z (Prog.Calls.ite (bind_right (mapM_zero (fun a => ?_) _) fun _ => bind_right (ahead_zero ho _ _) fun _ => Prog.Calls.pure _ _)
      (Prog.Calls.pure _ _))
    refine bind_right (ahead_zero ho _ _).map fun _ => bind_right ?_ fun _ => Prog.Calls.sample_bind fun _ =>
      bind_right (ahead_zero ho _ _) fun _ => Prog.Calls.pure _ _
    exact bind_right (ahead_zero ho _ _) fun _ =>
      bind_right (each_zero' fun _ => Prog.Calls.ite (ahead_zero ho _ _) (Prog.Calls.pure _ _)) fun _ => Prog.Calls.pure _ _
  | hold j y =>
    exact z (Prog.Calls.ite (lift_calls (step_calls C C' Q key (rear_mark ho) (.call (.hold j y) F.at') W V fun _ h => False.elim h)).map (Prog.Calls.pure _ _))
  | commit j a => exact z (Prog.Calls.ite (bind_right (low _) fun _ => Prog.Calls.pure _ _) (Prog.Calls.pure _ _))
  | audit j a => exact Prog.Calls.ite (ahead_zero ho _ _).map.map (Prog.Calls.pure _ _)
  | sums j a t => exact z (Prog.Calls.ite (sums_zero C' ho ..).map (Prog.Calls.pure _ _))
  | single j a => exact Prog.Calls.ite (ahead_zero ho _ _).map (Prog.Calls.pure _ _)
  | judge j c =>
    cases c with
    | sums a K t y => exact z (sums_zero C' ho ..).map.map
    | keys a y => exact (ahead_zero ho _ _).map.map
  | late y =>
    have e := (lift_calls (V := Ahead.Val) (step_calls C C' Q key (rear_mark ho) y W V fun d h => hk y d rfl h)).map
      (f := fun r => (r.1, F.note ∅ (.late y), r.2))
    cases y with
    | call y named => cases y <;> first | exact e | exact Prog.Calls.pure _ _
    | _ => exact e
  | _ => exact Prog.Calls.pure _ _

end RobustTables.Luck.Row

import RobustTables.Proof.Luck.TagCost

/-! # Second preimages of tags: the calls that each move makes -/
noncomputable section
namespace RobustTables.Luck.Tags
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open scoped ENNReal
variable {p : Profile} {X : Firm p} {α β : Type}

section Rules
variable {Q Z : Type} {A : Q → Type} {V : Z → Type} {o : Q ⊕ Z → Bool}
theorem calls_lift {c : Prog Q A α} {n : ℕ} (h : c.Calls (fun z => o (.inl z)) n) : (lift (V := V) c).Calls o n := by
  induction c generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem zero_lift (ho : ∀ z, o (.inl z) = false) (c : Prog Q A α) (n : ℕ) : (lift (V := V) c).Calls o n :=
  calls_lift (by rw [show (fun z => o (.inl z)) = fun _ => false from funext ho]; exact Prog.Calls.none c n)
theorem zero_own {z : Z} (ho : o (.inr z) = false) (n : ℕ) : (own (A := A) (V := V) z).Calls o n := Prog.Calls.call_zero ho n
end Rules
section
variable {Q : Type} {R : Q → Type} {o : Q → Bool}
theorem zero_bind {c : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} (h : c.Calls o 0) (h' : ∀ a, (f a).Calls o n) : (c >>= f).Calls o n :=
  h.bind_le h' (by omega)
theorem bind_zero {c : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} (h : c.Calls o n) (h' : ∀ a, (f a).Calls o 0) : (c >>= f).Calls o n :=
  h.bind_le h' (by omega)
theorem zero_each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, (f i).Calls o 0) : (each n f).Calls o 0 := by simpa using Prog.Calls.each h
theorem zero_mapM {f : β → Prog Q R α} (h : ∀ b, (f b).Calls o 0) (l : List β) : (l.mapM f).Calls o 0 := by
  induction l with
  | nil => trivial
  | cons b l ih => rw [List.mapM_cons]; exact zero_bind (h b) fun _ => zero_bind ih fun _ => trivial
theorem calls_elim {x : Option β} {c : Prog Q R α} {f : β → Prog Q R α} {n : ℕ} (h : c.Calls o n) (h' : ∀ b, (f b).Calls o n) : (x.elim c f).Calls o n := by
  cases x; exacts [h, h' _]
end

variable (K : View p → Prop)
/-- The mark of tags, among all cells and among those after the message. -/
abbrev mark : Cell X → Bool := fun z => decide (tagAt K z)
abbrev rear : (Bytes ⊕ Table X.R) ⊕ X.After → Bool := fun z => mark K (.inl z)
variable {K}
theorem low (c : With X.R Bytes (fun _ => Out) α) (n : ℕ) : (lift c : X.Rear α).Calls (rear K) n := zero_lift (fun _ => by simp [tagAt]) c n
theorem masks_zero (d : X.Dispute) : (masksOf d).Calls (rear K) 0 := zero_own (by simp [tagAt]) 0
theorem secrets_zero (v : View p) : (secrets (X := X) v).Calls (rear K) 0 := low _ 0
theorem lanes_zero (v i s) : (asked (X := X) (.lanes v i s)).Calls (rear K) 0 := zero_own (by simp [tagAt]) 0
theorem weights_zero (d : X.Dispute) : (asked (.weights d)).Calls (rear K) 0 := zero_own (by simp [tagAt]) 0
theorem known_zero (l) : (asked (X := X) (.known l)).Calls (rear K) 0 := zero_own (by simp [tagAt]) 0
variable (C C' : Finset p.Party) (Q : ℕ) (key : Key)
theorem pads_zero (l : Label p) : (padsAt (X := X) C l).Calls (rear K) 0 := zero_bind (low _ 0) fun _ => zero_bind (known_zero l) fun _ => trivial
theorem pairPads_zero (j v) : (pairPads (X := X) C j v).Calls (rear K) 0 := (zero_mapM (fun l => (pads_zero C l).map) _).map
theorem holds_zero (W V j) (c : X.Aft) : (c.holds C' key W V j).Calls (rear K) 0 := by
  cases c with
  | lanes v i c s y => exact (lanes_zero v i s).map
  | row d mine ψ => exact zero_bind (secrets_zero _) fun _ => zero_bind (weights_zero d) fun _ => zero_bind (masks_zero d) fun _ => trivial
theorem showing_zero {j n i k W V} {f : Open p → X.Held → X.Rear (β × X.Held)} (hf : ∀ o W, (f o W).Calls (rear K) 0) :
    (onShowing C C' Q key j n i k W V f).Calls (rear K) 0 :=
  calls_elim trivial fun o => .ite (zero_bind (low _ 0) fun _ => .ite (zero_bind (low _ 0) fun _ => (hf o _).map) trivial) trivial
/-- The tags of a message: 33 at most, all on its own view. -/
theorem tags_calls (σ s j) (l : Label p) {a : ℕ} (h : ∀ v, l = .step v → ∀ i k, (asked (X := X) (.tag v i j k)).Calls (rear K) a) :
    (tags C' (fun v i k => asked (X := X) (.tag v i j k)) σ s j l).Calls (rear K) (33 * a) := by
  cases l with
  | step v =>
    have h := h v rfl
    simp only [tags]
    split
    all_goals
      refine Prog.Calls.bind_le (a := a) (b := 16 * (a + a)) (by first | exact h _ _ | trivial) (fun _ => ?_) (by omega)
      refine bind_zero (Prog.Calls.each (a := a + a) fun i => ?_) fun _ => trivial
      split
      · exact (h _ _).bind fun _ => bind_zero (h _ _) fun _ => trivial
      · trivial
  | _ => trivial
theorem send_calls (σ o j) (l : Label p) {a : ℕ} (h : ∀ v, l = .step v → ∀ i k, (asked (X := X) (.tag v i j k)).Calls (rear K) a) :
    (Firm.send (X := X) C C' σ o j l).Calls (rear K) (33 * a) :=
  zero_bind (low _ 0) fun _ => zero_bind (pads_zero C l) fun _ => zero_bind (low _ 0) fun _ => zero_bind (low _ 0) fun _ =>
    bind_zero (tags_calls C' σ _ j l h) fun _ => trivial
/-- The moves after the message that may call for tags. -/
def Loud : X.Step → Prop | .ask (.tag ..) | .call .. => True | _ => False
theorem step_zero (x : X.Step) (hx : ¬ Loud x) (s) : (step C C' Q key x s).Calls (rear K) 0 := by
  obtain ⟨W, V⟩ := s
  cases x with
  | hash z => exact (low _ 0).map
  | ask z => cases z <;> first | exact (hx trivial).elim | exact Prog.Calls.map (zero_own (by simp [tagAt]) 0)
  | masks d => exact (masks_zero d).map
  | pads l e => exact .ite (pads_zero C l).map trivial
  | probe v i j k => exact (secrets_zero v).map
  | call x named => exact (hx trivial).elim
  | «show» j n i k => exact (low _ 0).map
  | dispute j n h dl ch =>
    exact calls_elim trivial fun o => .ite (zero_bind (secrets_zero _) fun _ => .ite (zero_bind (weights_zero _) fun _ =>
      zero_bind (masks_zero _) fun _ => zero_bind (pairPads_zero C j _) fun _ => trivial) trivial) trivial
  | sign j n l => trivial
  | pair j l d ψ ψ' => exact .ite (masks_zero d).map trivial
  | lanes j n i k s => simp only [step]; refine showing_zero C C' Q key fun _ _ => ?_; exact zero_bind (lanes_zero _ _ _) fun _ => trivial
  | places j n i k => simp only [step]; refine showing_zero C C' Q key fun _ _ => ?_; trivial
  | dismiss j n => trivial
  | judge j c => exact (holds_zero C' key _ _ j c).map
theorem call_calls (x : Call p) (named) (s) : (step (X := X) C C' Q key (.call x named) s).Calls (rear K) 33 := by
  obtain ⟨W, V⟩ := s
  refine .ite (zero_bind (low _ 0) fun r => ?_) trivial
  dsimp only
  split
  · exact bind_zero (send_calls C C' _ _ _ _ (a := 1) fun _ _ _ _ => Prog.Calls.call_one _) fun _ => trivial
  · trivial
theorem hold_zero (j y named) (s) : (step (X := X) C C' Q key (.call (.hold j y) named) s).Calls (rear K) 0 := by
  obtain ⟨W, V⟩ := s
  exact .ite (zero_bind (low _ 0) fun r => trivial) trivial

theorem early_zero (z : X.Early) : (early z).Calls (mark K) 0 := zero_own (by simp [tagAt]) 0
theorem keys_zero (a : Name) : (keysOf (X := X) a).Calls (mark K) 0 := zero_own (by simp [tagAt]) 0
theorem truth_zero (F V a j) : (truth (X := X) C' F V a j).Calls (mark K) 0 := (keys_zero a).map
theorem remake_zero (A a j) (c : X.Claimed) : (remake early A a j c).Calls (mark K) 0 :=
  zero_bind (early_zero _) fun _ => zero_bind (zero_each fun _ => .ite (early_zero _) trivial) fun _ => trivial
theorem sums_zero (F V a K' s j) : (trueSums (X := X) C' F V a K' s j).Calls (mark K) 0 :=
  zero_bind (keys_zero a) fun _ => zero_bind (early_zero _) fun _ => trivial
/-- A move makes the calls for tags of its part after the message. -/
theorem move_calls (x : X.Move) (s : X.State) {n : ℕ} (h : ∀ y, x = .late y → (step C C' Q key y s.2).Calls (rear K) n) :
    (move C C' Q key x s).Calls (mark K) n := by
  obtain ⟨F, W, V⟩ := s
  have z {γ : Type} {c : X.Whole γ} (hc : c.Calls (mark K) 0) : c.Calls (mark K) n := hc.mono (Nat.zero_le n)
  cases x with
  | ask y => exact z (early_zero y).map
  | keys a => exact z (keys_zero a).map
  | lock j b =>
    simp only [Firm.move]
    refine z (.ite (zero_bind (zero_mapM (fun a => ?_) _) fun _ => zero_bind (early_zero _) fun _ => trivial) trivial)
    exact zero_bind (truth_zero C' _ _ _ _) fun _ => zero_bind (remake_zero _ _ _ _) fun _ =>
      Prog.Calls.sample_bind fun _ => zero_bind (early_zero _) fun _ => trivial
  | hold j y => exact z (.ite (calls_lift (hold_zero C C' Q key j y _ _)).map trivial)
  | commit j a => exact z (.ite (zero_bind (calls_lift (low _ 0)) fun _ => trivial) trivial)
  | audit j a => exact z (.ite (truth_zero C' _ _ _ _).map trivial)
  | sums j a s => exact z (.ite (sums_zero C' _ _ _ _ _ _).map trivial)
  | single j a => exact z (.ite (keys_zero a).map trivial)
  | judge j c => cases c; exacts [z (sums_zero C' _ _ _ _ _ _).map.map, z (keys_zero _).map.map]
  | late y =>
    have h := h y rfl
    cases y with
    | call c named => cases c <;> first | trivial | exact (calls_lift h).map
    | _ => exact (calls_lift h).map
  | _ => trivial
theorem host_calls (x : Bytes ⊕ X.Move) (s : X.State) :
    (host C C' Q key x s).Calls (mark K) ((tries x).toNat + 33 * (others x).toNat) := by
  rcases x with z | x
  · exact (calls_lift (low _ _)).map
  · refine move_calls C C' Q key x s fun y e => ?_
    subst e
    by_cases hy : Loud y
    · cases y with
      | ask z => exact (Prog.Calls.call_one _).map
      | call c named => exact call_calls C C' Q key c named _
      | _ => exact hy.elim
    · exact (step_zero C C' Q key y hy _).mono (Nat.zero_le _)

theorem move_late {y : X.Step} (hy : ∀ j i n, y ≠ .call (.hold j i) n) (F W V) : Firm.move C C' Q key (.late y) (F, W, V) =
    (fun r => (r.1, F.note ∅ (.late y), r.2)) <$> lift (step C C' Q key y (W, V)) := by
  cases y with
  | call c n => cases c <;> first | exact (hy _ _ _ rfl).elim | rfl
  | _ => rfl
theorem note_late (F : X.Front) (y : X.Step) : (F.note ∅ (.late y)).names = F.names := by
  cases y with
  | call c n => cases c <;> rfl
  | _ => rfl
/-- Moves other than naming leave the names, and naming calls nothing. -/
theorem names_or {τ : Type} {h : (z : Cell X) → τ → PMF (z.Val × τ)} {x : Bytes ⊕ X.Move} {s : X.State} {T : τ} {r}
    (hr : r ∈ (lawWith h (host C C' Q key x s) T).support) : r.1.2.1.names = s.1.names ∨ r.2 = T := by
  obtain ⟨F, W, V⟩ := s
  have map {γ : Type} {c : X.Whole γ} {f : γ → Two (fun _ => Out) Firm.Move.Reply x × X.State} (hf : ∀ a, (f a).2.1.names = F.names)
      (hr : r ∈ (lawWith h (f <$> c) T).support) : r.1.2.1.names = F.names := by
    obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; exact hf _
  have pur {a} (hr : r ∈ (lawWith h (pure a) T).support) : r.2 = T := by rw [mem_lawWith_pure.1 hr]
  rcases x with z | x
  · exact .inl (map (fun _ => rfl) hr)
  cases x with
  | ask y => exact .inl (map (fun _ => rfl) hr)
  | keys a => exact .inl (map (fun _ => rfl) hr)
  | lock j b =>
    simp only [Firm.host, Firm.move] at hr
    split at hr
    · obtain ⟨y, -, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨y, -, hr⟩ := mem_lawWith_seq.1 hr
      rw [mem_lawWith_pure.1 hr]; exact .inl rfl
    · exact .inr (pur hr)
  | commit j a =>
    simp only [Firm.host, Firm.move] at hr
    split at hr
    · obtain ⟨y, -, hr⟩ := mem_lawWith_seq.1 hr
      rw [mem_lawWith_pure.1 hr]; left; dsimp only; split <;> rfl
    · exact .inr (pur hr)
  | hold j y => simp only [Firm.host, Firm.move] at hr; split at hr; exacts [.inl (map (fun _ => rfl) hr), .inr (pur hr)]
  | audit j y => simp only [Firm.host, Firm.move] at hr; split at hr; exacts [.inl (map (fun _ => rfl) hr), .inr (pur hr)]
  | sums j y s => simp only [Firm.host, Firm.move] at hr; split at hr; exacts [.inl (map (fun _ => rfl) hr), .inr (pur hr)]
  | single j y => simp only [Firm.host, Firm.move] at hr; split at hr; exacts [.inl (map (fun _ => rfl) hr), .inr (pur hr)]
  | judge j c => exact .inl (map (fun _ => rfl) hr)
  | late y =>
    by_cases hy : ∀ j i n, y ≠ .call (.hold j i) n
    · simp only [Firm.host, move_late C C' Q key hy] at hr
      exact .inl (map (fun _ => note_late F y) hr)
    · push Not at hy
      obtain ⟨j, i, n, rfl⟩ := hy
      exact .inr (pur hr)
  | name y m n => exact .inr (pur hr)
  | spoil b => exact .inr (pur hr)
  | shown y => exact .inr (pur hr)
  | ready j b => exact .inr (pur hr)
  | pass j b K => exact .inr (pur hr)
  | dismiss j b => exact .inr (pur hr)

variable {H : Bytes → Out} {ν : Shares → PMF Pair} {g : X.Fixed}
theorem same_of_zero {c : X.Whole α} (hc : c.Calls (mark K) 0) {T r} (hr : r ∈ (lawWith (tagged H ν g) c T).support) {y : Place X} (hy : K y.1) :
    seen r.2 y = seen T y := new_mixed (K := tagAt K) hc.law hr (cell y) hy
/-- A new tag was called by the player, or lies on the view of a list that an honest party keeps. -/
theorem new_cell {x : Bytes ⊕ X.Move} {s : X.State} {T r} (hr : r ∈ (lawWith (tagged H ν g) (host C C' Q key x s) T).support) (y : Place X) :
    seen r.2 y = seen T y ∨ (∃ i j k, x = .inr (.late (.ask (.tag y.1 i j k)))) ∨ ∃ j n o, r.1.2.2.1.desk.book.lists j n = some o ∧ o.view = y.1 := by
  rcases x with z | x
  · exact .inl (same_of_zero (K := fun _ => True) (calls_lift (low _ _)).map hr trivial)
  by_cases hx : ∀ w, x = .late w → ¬ Loud w
  · exact .inl (same_of_zero (K := fun _ => True) (move_calls C C' Q key x s fun w e => step_zero C C' Q key w (hx w e) _) hr trivial)
  push Not at hx
  obtain ⟨w, rfl, hw⟩ := hx
  cases w with
  | ask z =>
    cases z with
    | tag v i j k =>
      by_cases e : v = y.1
      · exact .inr (.inl ⟨i, j, k, e ▸ rfl⟩)
      · refine .inl (same_of_zero (K := (· = y.1)) (move_calls C C' Q key (.late (.ask (.tag v i j k))) s fun w e' => ?_) hr rfl)
        cases e'; exact Prog.Calls.map (zero_own (by simp [tagAt, e]) 0)
    | _ => exact hw.elim
  | call c named =>
    obtain ⟨F, W, V⟩ := s
    have quiet (hc : ∀ s, (step (X := X) C C' Q key (.call c named) s).Calls (rear (· = y.1)) 0) : seen r.2 y = seen T y :=
      same_of_zero (K := (· = y.1)) (move_calls C C' Q key (.late (.call c named)) _ fun w e' => by cases e'; exact hc _) hr rfl
    cases c with
    | step j n toss D more =>
      simp only [Firm.host, move_late C C' Q key (y := .call (.step j n toss D more) named) (fun _ _ _ e => by cases e)] at hr
      obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hr
      simp only [step] at hu
      split at hu
      swap
      · rw [mem_lawWith_pure.1 hu]; exact .inl rfl
      simp only [lift, via_bind] at hu
      obtain ⟨b, hb, hu⟩ := mem_lawWith_seq.1 hu
      have e₁ : seen b.2 y = seen T y := same_of_zero (K := fun _ => True) (calls_lift (low _ 0)) hb trivial
      obtain ⟨⟨⟨a, B⟩, V'⟩, T'⟩ := b
      cases a with
      | none => rw [mem_lawWith_pure.1 hu]; exact .inl e₁
      | some a =>
        cases hB : B.lists j n with
        | none => simp only [Core.note, Desk.note, hB, Option.map_none] at hu; rw [mem_lawWith_pure.1 hu]; exact .inl e₁
        | some o =>
          simp only [Core.note, Desk.note, hB, Option.map_some, via_bind] at hu
          obtain ⟨m, hm, hu⟩ := mem_lawWith_seq.1 hu
          rw [mem_lawWith_pure.1 hu]
          by_cases e : o.view = y.1
          · exact .inr (.inr ⟨j, n, o, hB, e⟩)
          · refine .inl ((same_of_zero (K := (· = y.1)) (calls_lift (send_calls C C' _ _ j _ (a := 0) fun v e' i k => ?_)) hm rfl).trans e₁)
            cases e'; exact zero_own (by simp [tagAt, e]) 0
    | list j l =>
      refine .inl (quiet fun ⟨W, V⟩ => .ite (zero_bind (low _ 0) fun ⟨⟨a, B⟩, V'⟩ => ?_) trivial)
      cases a with
      | none => trivial
      | some a => exact bind_zero (send_calls C C' _ _ j _ (a := 0) fun v e' => by cases e') fun _ => trivial
    | _ => exact .inl (quiet fun ⟨W, V⟩ => .ite (zero_bind (low _ 0) fun _ => trivial) trivial)
  | _ => exact hw.elim

end RobustTables.Luck.Tags

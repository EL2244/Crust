import RobustTables.Proof.Luck.Flat

/-! # (Z1): each move calls at most one cell of weights -/
noncomputable section
namespace RobustTables.Luck.Lane
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open scoped ENNReal
variable {p : Profile} {X : Firm p} {α β : Type}

/-- The cells of the weights of (Z1). -/
def LaneCell (z : Cell X) : Prop := ∃ v i s, z = aft (.lanes v i s)
def inRear : (Bytes ⊕ Table X.R) ⊕ X.After → Bool | .inr (.inl (.lanes ..)) => true | _ => false
section
variable {Q : Type} {R : Q → Type} {o : Q → Bool}
theorem bind0 {c : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} (h : c.Calls o 0) (h' : ∀ a, (f a).Calls o n) : (c >>= f).Calls o n :=
  h.bind_le h' (by omega)
theorem bind1 {c : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} (h : c.Calls o n) (h' : ∀ a, (f a).Calls o 0) : (c >>= f).Calls o n :=
  h.bind_le h' (by omega)
theorem each0 {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, (f i).Calls o 0) : (each n f).Calls o 0 := by simpa using Prog.Calls.each h
theorem mapM0 {f : β → Prog Q R α} (h : ∀ b, (f b).Calls o 0) (l : List β) : (l.mapM f).Calls o 0 := by
  induction l with
  | nil => trivial
  | cons b l ih => rw [List.mapM_cons]; exact bind0 (h b) fun _ => bind0 ih fun _ => trivial
theorem lift_calls {Z : Type} {V : Z → Type} {o' : Q ⊕ Z → Bool} (e : ∀ x, o' (.inl x) = o x) {c : Prog Q R α} {n : ℕ} (h : c.Calls o n) :
    (lift (V := V) c).Calls o' n := by
  simpa [lift] using Prog.Calls.via (o' := o') (k := 1) (g := fun z => call (R := Two R V) (.inl z)) (fun x => by simpa [e] using Prog.Calls.call (o := o') (.inl x)) h
end
theorem low0 (c : With X.R Bytes (fun _ => Out) α) : (lift (V := After.Val (X := X)) c).Calls inRear 0 :=
  lift_calls (o := fun _ => false) (fun _ => rfl) (Prog.Calls.none c 0)
theorem masks0 (d : X.Dispute) : (masksOf d).Calls inRear 0 := Prog.Calls.call_zero rfl 0
theorem asked1 (z : X.Late) : (asked z).Calls inRear 1 := Prog.Calls.call_one _
variable (C C' : Finset p.Party) (Q : ℕ) (key : Key)
theorem pads0 (l : Label p) : (padsAt (X := X) C l).Calls inRear 0 :=
  bind0 (low0 _) fun _ => bind0 (Prog.Calls.call_zero rfl 0) fun _ => trivial
theorem send0 (σ o j l) : (send (X := X) C C' σ o j l).Calls inRear 0 := by
  refine bind0 (low0 _) fun s => bind0 (pads0 C l) fun _ => bind0 (low0 _) fun _ => bind0 (low0 _) fun _ => bind0 ?_ fun _ => trivial
  cases l with
  | step v =>
    have t (v i k) : (asked (X := X) (.tag v i j k)).Calls inRear 0 := Prog.Calls.call_zero rfl 0
    simp only [tags]
    repeat' first | exact t .. | exact Prog.Calls.pure _ _ | split | refine each0 fun _ => ?_ | refine bind0 ?_ fun _ => ?_
  | _ => trivial
theorem showing1 {j n i k W V} {f : Open p → X.Held → X.Rear (β × X.Held)} (h : ∀ o W, (f o W).Calls inRear 1) :
    (onShowing C C' Q key j n i k W V f).Calls inRear 1 := by
  unfold onShowing
  cases W.seen j n with
  | none => trivial
  | some o => exact .ite (bind0 (low0 _) fun _ => .ite (bind0 (low0 _) fun _ => (h _ _).map) trivial) trivial
theorem step1 (x : X.Step) (s) : (step C C' Q key x s).Calls inRear 1 := by
  obtain ⟨W, V⟩ := s
  cases x with
  | hash z => exact ((low0 _).mono zero_le_one).map
  | ask z => exact (asked1 z).map
  | masks d => exact ((masks0 d).mono zero_le_one).map
  | pads l e => exact .ite ((pads0 C l).mono zero_le_one).map trivial
  | probe v i j k => exact ((low0 _).mono zero_le_one).map
  | call x named =>
    refine .ite (bind0 (low0 _) fun r => ?_) trivial
    dsimp only
    split
    · exact bind0 (send0 C C' _ _ _ _) fun _ => trivial
    · trivial
  | «show» j n i k => exact ((low0 _).mono zero_le_one).map
  | dispute j n h dl ch =>
    simp only [step]
    cases W.seen j n with
    | none => trivial
    | some o =>
      refine .ite (bind0 (low0 _) fun _ => .ite (bind0 (Prog.Calls.call_zero rfl 0) fun _ => bind0 (masks0 _) fun _ => bind0 ?_ fun _ => trivial) trivial) trivial
      exact (mapM0 (fun l => (pads0 C l).map) _).map
  | sign j n l => trivial
  | pair j l d ψ ψ' => exact .ite ((masks0 d).mono zero_le_one).map trivial
  | lanes j n i k s => simp only [step]; refine showing1 C C' Q key fun _ _ => ?_; exact bind1 (asked1 _) fun _ => trivial
  | places j n i k => simp only [step]; refine showing1 C C' Q key fun _ _ => ?_; trivial
  | dismiss j n => trivial
  | judge j c =>
    cases c with
    | lanes v i c s y => exact (asked1 _).map.map
    | row d mine ψ =>
      refine Prog.Calls.map ?_
      exact bind0 (low0 _) fun _ => bind0 (Prog.Calls.call_zero rfl 0) fun _ => bind0 (masks0 _) fun _ => trivial

abbrev mark : Cell X → Bool := fun z => decide (LaneCell z)
theorem mark_rear (x) : mark (X := X) (.inl x) = inRear x := by
  rcases x with x | x | x
  · simp [mark, LaneCell, inRear]
  · cases x <;> simp [mark, LaneCell, inRear]
  · simp [mark, LaneCell, inRear]
theorem ahead0 (z : X.Ahead) : (own (A := Two (Two (fun _ => Out) Table.Val) After.Val) (V := Ahead.Val) z).Calls mark 0 :=
  Prog.Calls.call_zero (by simp [mark, LaneCell]) 0
theorem rear1 {c : X.Rear α} {n : ℕ} (h : c.Calls inRear n) : (lift (V := Ahead.Val (X := X)) c).Calls mark n := lift_calls mark_rear h
theorem truth0 (F V a j) : (truth (X := X) C' F V a j).Calls mark 0 := (ahead0 _).map
theorem sums0 (F V a K s j) : (trueSums (X := X) C' F V a K s j).Calls mark 0 := bind0 (ahead0 _) fun _ => bind0 (ahead0 _) fun _ => trivial
theorem move1 (x : X.Move) (s) : (move C C' Q key x s).Calls mark 1 := by
  obtain ⟨F, W, V⟩ := s
  cases x with
  | ask z => exact ((ahead0 _).mono zero_le_one).map
  | keys a => exact ((ahead0 _).mono zero_le_one).map
  | lock j b =>
    refine .ite (bind0 (mapM0 (fun a => ?_) _) fun _ => bind0 (ahead0 _) fun _ => trivial) trivial
    refine bind0 (truth0 C' _ _ _ _) fun c => bind0 ?_ fun _ => bind0 (Prog.Calls.sample _ _) fun _ => bind0 (ahead0 _) fun _ => trivial
    exact bind0 (ahead0 _) fun _ => bind0 (each0 fun l => .ite (ahead0 _) trivial) fun _ => trivial
  | hold j y => exact .ite (rear1 (step1 C C' Q key _ _)).map trivial
  | commit j a => exact .ite (bind0 (rear1 (low0 _)) fun _ => trivial) trivial
  | audit j a => exact .ite ((truth0 C' _ _ _ _).mono zero_le_one).map trivial
  | sums j a s => exact .ite ((sums0 C' _ _ _ _ _ _).mono zero_le_one).map trivial
  | single j a => exact .ite ((ahead0 _).mono zero_le_one).map trivial
  | judge j c =>
    cases c with
    | sums a K s y => exact ((sums0 C' _ _ _ _ _ _).mono zero_le_one).map.map
    | keys a y => exact ((ahead0 _).mono zero_le_one).map.map
  | late x =>
    have e := (rear1 (step1 C C' Q key x (W, V))).map (f := fun r => (r.1, F.note ∅ (.late x), r.2))
    cases x with
    | call x named => cases x <;> first | exact e | trivial
    | _ => exact e
  | _ => trivial
/-- The counts of calls bound the cells. -/
theorem filled_le {ν : (z : Cell X) → PMF z.Val} {P : Cell X → Prop} {g : X.Fixed} {A : X.Player α} {h h' m : ℕ} (c : A.Calls h h' m) (s : X.State) :
    ∀ r ∈ (lawWith (onMove C C' Q key (mixed ν P g)) A (s, fun _ => none)).support, filled LaneCell r.2.2 ≤ (h' + m : ℕ) := by
  intro r hr
  have := grows_two (h := onMove C C' Q key (mixed ν P g)) (μ := fun u => filled LaneCell u.2) (k := 1) (k' := 1) (fun x u y hy => ?_)
    (calls_tries c) (calls_others c) _ r hr
  · simpa [filled] using this
  · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    have k : (host C C' Q key x u.1).Calls mark (1 * (tries x).toNat + 1 * (others x).toNat) := by
      cases x with
      | inl x => exact (rear1 (low0 _)).map
      | inr x => exact (move1 C C' Q key x u.1).mono (by cases e : x.Tries <;> simp [tries, others, e])
    exact filled_mixed k.law hz

end RobustTables.Luck.Lane

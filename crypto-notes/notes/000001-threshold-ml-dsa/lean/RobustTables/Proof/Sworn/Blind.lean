import RobustTables.Proof.Sworn.BlindSigned

/-! # Moves that stay read pads in one way -/
noncomputable section
namespace RobustTables.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Blinding

section Even
variable {Z α β σ : Type} {V : Z → Type}
/-- The code has one law under both functions. -/
structure Even (a a' : (z : Z) → V z) (c : Prog Z V α) : Prop where eq : fixed a c = fixed a' c
variable {a a' : (z : Z) → V z}
namespace Even
theorem pure (v : α) : Even a a' (Pure.pure v) := ⟨rfl⟩
theorem bind {c : Prog Z V α} {f : α → Prog Z V β} (h : Even a a' c) (h' : ∀ v, Even a a' (f v)) : Even a a' (c >>= f) :=
  ⟨by rw [fixed_bind, fixed_bind, h.eq]; exact congrArg _ (funext fun v => (h' v).eq)⟩
theorem map {c : Prog Z V α} (h : Even a a' c) (f : α → β) : Even a a' (f <$> c) := h.bind fun _ => pure _
theorem ite {P : Prop} [Decidable P] {c c' : Prog Z V α} (h : Even a a' c) (h' : Even a a' c') : Even a a' (if P then c else c') := by
  split_ifs; exacts [h, h']
theorem elim {o : Option β} {c : Prog Z V α} {f : β → Prog Z V α} (h : Even a a' c) (h' : ∀ v, Even a a' (f v)) : Even a a' (o.elim c f) := by
  cases o; exacts [h, h' _]
theorem sample (l : PMF α) : Even a a' (Common.sample l) := ⟨rfl⟩
theorem call {z : Z} (h : a z = a' z) : Even a a' (Common.call z) := ⟨congrArg PMF.pure h⟩
theorem each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Even a a' (f i)) : Even a a' (Common.each n f) := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => pure _
theorem mapM {f : β → Prog Z V α} (h : ∀ b, Even a a' (f b)) (l : List β) : Even a a' (l.mapM f) := by
  induction l with
  | nil => exact pure _
  | cons b l ih => rw [List.mapM_cons]; exact (h b).bind fun _ => ih.bind fun _ => pure _
theorem serve {Q : Type} {R : Q → Type} {k : (x : Q) → σ → Prog Z V (R x × σ)} (h : ∀ x s, Even a a' (k x s)) (c : Prog Q R α) (s : σ) :
    Even a a' (c.serve k s) := ⟨by rw [Pairs.fixed_serve, Pairs.fixed_serve]; simp only [(h _ _).eq]⟩
theorem lift {Z' : Type} {V' : Z' → Type} {a a' : (z : Z ⊕ Z') → Two V V' z} {c : Prog Z V α}
    (h : Even (fun z => a (.inl z)) (fun z => a' (.inl z)) c) : Even a a' (RobustTables.lift c) :=
  ⟨by rw [Pairs.fixed_lift, Pairs.fixed_lift, h.eq]⟩
end Even
end Even

variable {C' : Finset p.Party} {Q : ℕ} {key : Key}
section Wire
variable {a a' : (z : Bytes ⊕ Table X.R) → Two (fun _ => Out) Table.Val z} (h : ∀ z, (∀ l, z ≠ .inr (.pads l)) → a z = a' z)
include h
theorem even_hash (z : Wire.Hash X.R) : Even a a' (look (.hash z)) := .call (h _ nofun)
theorem even_kit (κ : Name) : Even a a' (look (.kitKeys κ)) := .call (h _ nofun)
theorem even_coin (n : Name) : Even a a' (look (.coinKeys n)) := .call (h _ nofun)
theorem even_secrets (l : Label p) : Even a a' (secretsOf l) := by
  cases l with
  | step v =>
    refine (even_coin h _).bind fun _ => ?_
    refine Even.bind (.each fun _ => even_kit h _) fun _ => ?_
    exact .pure _
  | _ => exact .pure _
theorem even_locked (σ o s j) (l : Label p) : Even a a' (locked C' σ o s j l) := by
  cases l with
  | step v => exact .each fun _ => .ite ((even_hash h _).map _) (.pure _)
  | _ => exact .pure _
theorem even_streams (σ s j) (l : Label p) : Even a a' (streams C' σ s j l) := by
  cases l with
  | step v =>
    refine Even.map (.each fun i => ?_) _
    exact .ite (even_hash h (.body ..)) (.pure _)
  | _ => exact .pure _
theorem even_booked (F : Finset p.Party) (x : Call p) (s) : Even a a' (booked C Q key F x s) := by
  refine .serve (fun z V => ?_) _ _
  rcases z with z | z
  exacts [(Even.call (h (.inl z) fun _ e => by cases e)).map _, .ite (.sample _) (.pure _)]
theorem even_show (j n i k s) : Even a a' (Wire.move C C' Q key (.show j n i k) s) :=
  .elim (.pure _) fun _ => (even_kit h _).bind fun _ => .ite ((even_booked h _ _ _).map _) (.pure _)
end Wire

section Rear
variable {a a' : (z : (Bytes ⊕ Table X.R) ⊕ X.After) → Two (Two (fun _ => Out) Table.Val) After.Val z}
  (h : ∀ z, (∀ l, z ≠ .inr (.pads l)) → a (.inl z) = a' (.inl z)) (k : ∀ z, (∀ l, z ≠ .inl (.known l)) → a (.inr z) = a' (.inr z))
  (pads : ∀ l, Even a a' (padsAt C l))
include k in
theorem even_asked (z : X.Late) (hz : ∀ l, z ≠ .known l) : Even a a' (asked z) := .call (k _ fun l e => hz l (Sum.inl.inj e))
include k in
theorem even_tag (v i j y) : Even a a' (asked (.tag v i j y)) := even_asked k _ fun _ e => by cases e
include k in
theorem even_masks (d : X.Dispute) : Even a a' (masksOf d) := .call (k _ nofun)
include k in
theorem even_tags (σ s j) (l : Label p) : Even a a' (tags C' (fun v i y => asked (.tag v i j y)) σ s j l) := by
  cases l with
  | step v =>
    have tail {β : Type} (f : _ → β) : Even a a' ((each 16 fun i : Fin 16 => if Released v i then do
        let t₀ ← asked (.tag v i j (.seed false ((σ.kit v i).seeds C' (s.2 i) j).1)); let t₁ ← asked (.tag v i j (.seed true ((σ.kit v i).accept C' (s.2 i) j)))
        pure fun b => if b then t₁ else t₀
      else pure (0 : Bool → Tag)) >>= fun y => pure (f y)) :=
      (Even.each fun i => .ite ((even_tag k ..).bind fun _ => (even_tag k ..).bind fun _ => .pure _) (.pure _)).bind fun _ => .pure _
    exact .ite ((even_tag k ..).bind fun _ => tail _) (tail _)
  | _ => exact .pure _
include h k pads
theorem even_send (σ o j) (l : Label p) : Even a a' (Firm.send C C' σ o j l) :=
  (even_secrets h l).lift.bind fun _ => (pads l).bind fun _ => (even_locked h _ _ _ _ l).lift.bind fun _ => (even_streams h _ _ _ l).lift.bind fun _ =>
    (even_tags k _ _ _ l).bind fun _ => .pure _
omit k pads in
theorem even_showing {β : Type} (j n i y) (W : X.Held) (V) {f : Open p → X.Held → X.Rear (β × X.Held)} (hf : ∀ o W, Even a a' (f o W)) :
    Even a a' (onShowing C C' Q key j n i y W V f) :=
  .elim (.pure _) fun _ => .ite ((even_kit h _).lift.bind fun _ => .ite ((even_show h _ _ _ _ _).lift.bind fun _ => (hf _ _).map _) (.pure _)) (.pure _)
theorem even_step (x : X.Step) (hx : ¬ Gone (.late x)) (s) : Even a a' (step C C' Q key x s) := by
  obtain ⟨W, V⟩ := s
  cases x with
  | hash z => exact (even_hash h z).lift.map _
  | ask z => exact (even_asked k z (by rintro l rfl; exact hx trivial)).map _
  | masks d => exact (even_masks k d).map _
  | probe v => exact (even_secrets h _).lift.map _
  | pads | sign | pair | judge => exact (hx trivial).elim
  | dismiss => exact .pure _
  | «show» => exact (even_show h _ _ _ _ _).lift.map _
  | call x named =>
    refine .ite ((even_booked h _ _ _).lift.bind fun u => ?_) (.pure _)
    dsimp only
    split
    exacts [(even_send h k pads _ _ _ _).bind fun _ => .pure _, .pure _]
  | dispute j n t dl ch =>
    exact .elim (.pure _) fun o => .ite ((even_secrets h _).lift.bind fun _ => .ite ((even_asked k (.weights _) fun _ e => by cases e).bind fun _ => (even_masks k _).bind fun _ =>
      ((Even.mapM (fun l => (pads l).map _) _).map _).bind fun _ => .pure _) (.pure _)) (.pure _)
  | lanes j n i y s =>
    rw [step]
    exact even_showing h _ _ _ _ _ _ fun _ _ => (even_asked k (.lanes ..) fun _ e => by cases e).bind fun _ => .pure _
  | places j n i y =>
    rw [step]
    exact even_showing h _ _ _ _ _ _ fun _ _ => .pure _
end Rear

section Whole
variable {a a' : All X} (base : ∀ z, ¬ IsPad z → a z = a' z)
  (pad : ∀ l, After.pad C (wiresOf a) (latesOf a) l = After.pad C (wiresOf a') (latesOf a') l)
include base
theorem even_early (z : X.Early) : Even a a' (early z) := .call (base _ (by rintro ⟨l, e | e⟩ <;> cases e))
theorem even_keys (n : Name) : Even a a' (keysOf n) := .call (base _ (by rintro ⟨l, e | e⟩ <;> cases e))
theorem agree_wire (z) (hz : ∀ l, z ≠ .inr (.pads l)) : a (.inl (.inl z)) = a' (.inl (.inl z)) :=
  base _ (by rintro ⟨l, e | e⟩ <;> cases e; exact hz l rfl)
include pad
theorem even_late (x : X.Step) (hx : ¬ Gone (.late x)) (s) : Even a a' (lift (step C C' Q key x s)) :=
  (even_step (C := C) (a := fun z => a (.inl z)) (a' := fun z => a' (.inl z)) (agree_wire base) (fun z hz => base _ (by rintro ⟨l, e | e⟩ <;> cases e; exact hz l rfl)) (fun l => ⟨congrArg PMF.pure (pad l)⟩) x hx s).lift
theorem even_move (x : X.Move) (hx : ¬ Gone x) (s) : Even a a' (Firm.move C C' Q key x s) := by
  obtain ⟨F, W, V⟩ := s
  cases x with
  | ask z => exact (even_early base z).map _
  | keys n => exact (even_keys base n).map _
  | shown | name | spoil | ready | pass | dismiss => exact .pure _
  | judge => exact (hx trivial).elim
  | lock j b =>
    refine .ite ((Even.mapM (fun n => ?_) _).bind fun _ => (even_early base _).bind fun _ => .pure _) (.pure _)
    refine ((even_keys base n).map _).bind fun c => Even.bind ?_ fun _ => (Even.sample _).bind fun _ => (even_early base _).bind fun _ => .pure _
    refine (even_early base (.noise ..)).bind fun _ => Even.bind (.each fun l => ?_) fun _ => .pure _
    exact .ite (even_early base (.pad ..)) (.pure _)
  | hold j y => exact .ite ((even_late base pad (.call (.hold j y) F.at') id _).map _) (.pure _)
  | commit j n => exact .ite ((even_booked (agree_wire base) _ _ _).lift.lift.bind fun _ => .pure _) (.pure _)
  | audit j n => exact .ite (((even_keys base n).map _).map _) (.pure _)
  | sums j n s => exact .ite (((even_keys base n).bind fun _ => (even_early base _).bind fun _ => .pure _).map _) (.pure _)
  | single j n => exact .ite ((even_keys base n).map _) (.pure _)
  | late y =>
    cases y with
    | call y named => cases y <;> first | exact (even_late base pad _ hx _).map _ | exact .pure _
    | _ => exact (even_late base pad _ hx _).map _
end Whole

/-- The functions that the routed code reads. -/
def routes (g : Fns Y C) : All X
  | .inl (.inl (.inr (.pads l))) => fun e => more g (.pad l e (keysIn g e))
  | .inl (.inr (.inl (.known l))) => fun e => more g (.pad l e (keysIn g e))
  | z => low g z
theorem fixed_fold {ι β : Type} [DecidableEq ι] {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {f : ι → Prog Z V β} {v : ι → β} (h : ∀ i, fixed g (f i) = .pure (v i))
    (l : List ι) (u : ι → β) : fixed g (l.foldlM (fun w e => update w e <$> f e) u) = .pure fun i => if i ∈ l then v i else u i := by
  induction l generalizing u with
  | nil => exact congrArg PMF.pure (funext fun i => by simp)
  | cons e l ih =>
    rw [List.foldlM_cons, fixed_bind, fixed_map, h, PMF.pure_map, PMF.pure_bind, ih]
    refine congrArg PMF.pure (funext fun i => ?_)
    by_cases c : i = e <;> simp [c]
theorem fixed_keyed (g : Fns Y C) (l : Label p) : fixed g (keyed l) = .pure fun e => more g (.pad l e (keysIn g e)) := by
  rw [keyed, Pairs.fixed_seq (a := keysIn g) rfl]
  refine (fixed_fold g (f := fun e => extra (.inl (.pad l e (keysIn g e)))) (fun _ => rfl) _ _).trans (congrArg PMF.pure (funext fun e => ?_))
  exact if_pos (by simp)
theorem fixed_routed {β : Type} (g : Fns Y C) (c : X.Whole β) : fixed g (routed c) = fixed (routes g) c := by
  refine fixed_via g _ _ (fun z => ?_) c
  rcases z with ((z | z | l | z | z) | (z | z | z | l) | z) | z
  case inl.inl.inr.pads => exact fixed_keyed g l
  case inl.inr.inl.known => exact fixed_keyed g l
  all_goals rfl
theorem routes_base (g : Fns Y C) (z) (hz : ¬ IsPad z) : routes g z = low g z := by
  rcases z with ((z | z | l | z | z) | (z | z | z | l) | z) | z
  case inl.inl.inr.pads => exact (hz ⟨l, .inl rfl⟩).elim
  case inl.inr.inl.known => exact (hz ⟨l, .inr rfl⟩).elim
  all_goals rfl
theorem routes_pad {g g' : Fns Y C} (h : Linked g g') (l : Label p) :
    After.pad C (wiresOf (routes g)) (latesOf (routes g)) l = After.pad C (wiresOf (low g')) (latesOf (low g')) l := funext fun e => by
  refine (ite_self (more g (.pad l e (keysIn g e)))).trans ?_
  rw [h.pad, if_pos (congrFun h.keys e)]
end Blinding
open Blinding

theorem blind : Blind := fun p X Y C C' Q key g g' x s h hx => by
  rw [fixed_routed, (even_move (fun z hz => (routes_base g z hz).trans (h.base z hz)) (routes_pad h) x hx _).eq, move_unsign C' Q key x hx, fixed_map]

end RobustTables.Sworn

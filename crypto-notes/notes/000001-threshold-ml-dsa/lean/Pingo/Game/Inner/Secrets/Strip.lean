import Pingo.Game.Inner.Base

/-! # Pingo: calls that read no gate and no toss

Apart from the calls on gates and tosses, the true game reads no cell under these labels. -/
noncomputable section
namespace Pingo.Game.Secrets
open Classical Finset Function
open Common Coin Relation
variable {Γ : Family}

theorem map_elim {m : Type → Type _} [Functor m] {α β γ : Type} (f : α → β) (o : Option γ) (a : m α) (b : γ → m α) :
    f <$> o.elim a b = o.elim (f <$> a) fun x => f <$> b x := by cases o <;> rfl
theorem app_elim {α β γ : Type _} (f : α → β) (o : Option γ) (a : α) (b : γ → α) :
    f (o.elim a b) = o.elim (f a) fun x => f (b x) := by cases o <;> rfl
theorem foldlM_comm {m : Type → Type _} [Monad m] [LawfulMonad m] {α ι : Type} (f : α → α) {g g' : α → ι → m α}
    (e : ∀ a i, g' (f a) i = f <$> g a i) (l : List ι) (a : α) : l.foldlM g' (f a) = f <$> l.foldlM g a := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih => simp only [List.foldlM_cons, e, bind_map_left, map_bind, ih]

/-- The tapes with fixed values in all cells of gates and tosses. -/
def strip (T : Tapes Γ) : Tapes Γ := fun G c => match c with
  | .gate .. => default
  | .elem (.toss _) => default
  | c => T G c
/-- The state of an answer with other tapes. -/
def retape {β : Type} (T : Tapes Γ) (r : β × Truth Γ) : β × Truth Γ := (r.1, { r.2 with tapes := T })
/-- The calls that read no gate and no toss. -/
def Plain : Inner Γ → Prop
  | .read .. | .gate .. | .tryGate .. | .point .. | .tryTurn .. => False
  | _ => True
section
variable (C : Finset (Party Γ)) (key : KeyOnly.Public) (part : Parts Γ) (l : Ledger Γ)
theorem covering_retape (ct : Dig) (j i : Place Γ) (s : Truth Γ) (T : Tapes Γ) :
    covering ct j i { s with tapes := T } = retape T <$> covering ct j i s := by
  simp only [covering, map_elim, map_pure, Functor.map_map]; rfl
theorem truth_strip (x : Inner Γ) (hx : Plain x) (s : Truth Γ) :
    truth C key part l x s = retape s.tapes <$> truth C key part l x { s with tapes := strip s.tapes } := by
  cases x
  case read => exact hx.elim
  case gate => exact hx.elim
  case tryGate => exact hx.elim
  case point => exact hx.elim
  case tryTurn => exact hx.elim
  case reply ct j known =>
    simp only [truth, map_elim, map_pure]
    congr 1; funext ⟨pid, b, L⟩
    refine foldlM_comm (retape s.tapes) (fun a i => ?_) _ (s.sd pid b j + known, { s with tapes := strip s.tapes })
    split_ifs
    · simp only [Functor.map_map, retape, covering_retape]
    · rfl
  case weights => simp only [truth, map_pure, app_elim (retape _)]; rfl
  case coin => simp only [truth, map_pure, app_elim (retape _)]; rfl
  case tryKey => simp only [truth, map_pure, app_elim (retape _), apply_dite (retape _), apply_ite (retape _)]; rfl
  case prove => simp only [truth, map_elim, map_pure, map_bind, app_elim (retape _), apply_ite (retape _)]; rfl
  case respond => simp only [truth, map_elim, map_pure, map_bind, apply_ite (Functor.map (retape _))]; rfl
  all_goals (simp only [truth, map_elim, map_pure, map_bind, Functor.map_map]; try rfl)
theorem truth_agree {x : Inner Γ} (hx : Plain x) (s : Truth Γ) {T : Tapes Γ} (e : strip T = strip s.tapes) :
    truth C key part l x { s with tapes := T } = retape T <$> truth C key part l x s := by
  rw [truth_strip C key part l x hx s, truth_strip C key part l x hx { s with tapes := T }, Functor.map_map]
  simp only [e]; rfl

/-- The cells that are neither gates nor tosses. -/
def plain : Cell Γ → Prop
  | .gate .. | .elem (.toss _) => False
  | _ => True
theorem merge_cell {H H' : Hid Γ} {c : Cell Γ} (e : H' c = H c) (L : Layout Γ) (T : Tapes Γ) (G : Finset (Party Γ)) :
    merge C L T H' G c = merge C L T H G c := by simp only [merge, e]
theorem strip_merge {H H' : Hid Γ} (e : ∀ c, plain c → H' c = H c) (L : Layout Γ) (T : Tapes Γ) :
    strip (merge C L T H') = strip (merge C L T H) := by
  funext G c
  cases c
  case gate => rfl
  case elem x =>
    cases x
    case toss => rfl
    all_goals exact merge_cell C (e _ (by trivial)) L T G
  all_goals exact merge_cell C (e _ (by trivial)) L T G
/-- The state of an answer with other hidden values. -/
def rehid {β : Type} (H : Hid Γ) (r : β × St Γ) : β × St Γ := (r.1, { r.2 with hid := H })
theorem map_rehid {β : Type} {p : Common.P (β × St Γ)} {H : Hid Γ} (h : p = rehid H <$> p) (φ : Hid Γ → Hid Γ) :
    rehid (φ H) <$> p = (fun r => (r.1, { r.2 with hid := φ r.2.hid })) <$> p := by
  conv_rhs => rw [h]
  rw [Functor.map_map]; rfl
/-- A wrong guess changes nothing. -/
theorem base_wrong {x : Inner Γ} {a : x.Ans} {s : St Γ} {P : Prop}
    (h : truth C key part l x { s.toTruth with tapes := (layoutFor l x).elim s.tapes (s.at C) } =
      pure (a, Truth.flag { s.toTruth with tapes := (layoutFor l x).elim s.tapes (s.at C) } P)) (n : ¬ P) :
    base C key part l x s = pure (a, s) := by
  simp only [base, h, Truth.flag, eq_false n, or_false, map_pure]
theorem base_of_retape {x : Inner Γ} (s : St Γ) (H : Hid Γ) (e : ∀ L ∈ layoutFor l x,
    truth C key part l x { s.toTruth with tapes := merge C L s.tapes H } =
      retape (merge C L s.tapes H) <$> truth C key part l x { s.toTruth with tapes := merge C L s.tapes s.hid }) :
    base C key part l x { s with hid := H } = rehid H <$> base C key part l x s := by
  unfold base
  rcases h : layoutFor l x with _ | L
  · rw [Functor.map_map]; rfl
  · rw [Functor.map_map]
    exact (congrArg _ (e L h)).trans (Functor.map_map _ _ _)
theorem base_plain {x : Inner Γ} (hx : Plain x) (s : St Γ) {H : Hid Γ} (e : ∀ c, plain c → H c = s.hid c) :
    base C key part l x { s with hid := H } = rehid H <$> base C key part l x s :=
  base_of_retape C key part l s H fun L _ =>
    truth_agree C key part l hx { s.toTruth with tapes := merge C L s.tapes s.hid } (strip_merge C e L _)
theorem base_read (G : Finset (Party Γ)) (c : Cell Γ) (s : St Γ) (H : Hid Γ) :
    base C key part l (.read G c) { s with hid := H } = rehid H <$> base C key part l (.read G c) s :=
  base_of_retape C key part l s H fun _ h => by cases h
end
end Pingo.Game.Secrets

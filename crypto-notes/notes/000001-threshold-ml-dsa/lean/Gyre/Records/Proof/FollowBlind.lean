import Gyre.Records.Proof.FollowBase
import Gyre.Records.Proof.Walk
/-! # The simulator's reads see a process only through its keys and header -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Act Bounded luck rowsOf dealt program slice pointsOf node tape)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {α β : Type}

theorem leaves_congr {Q : Type} {R : Q → Type} {P : α → Prop} {c : Prog Q R α} (h : Leaves P c) {F G : α → Prog Q R β}
    (e : ∀ a, P a → F a = G a) : c >>= F = c >>= G := by
  induction c with
  | ret a => exact e a h
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (h b))
theorem leaves_bind {Q : Type} {R : Q → Type} {P : α → Prop} {P' : β → Prop} {c : Prog Q R α} (h : Leaves P c)
    {F : α → Prog Q R β} (e : ∀ a, P a → Leaves P' (F a)) : Leaves P' (c >>= F) := by
  induction c with
  | ret a => exact e a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_true {Q : Type} {R : Q → Type} (c : Prog Q R α) : Leaves (fun _ => True) c := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
def Shadow.on (s : Shadow p π) (t : State p π) : Shadow p π := { s with state := t }
/-- The two states show the same dealers. -/
def Same (t t' : State p π) : Prop := ∀ (s : Shadow p π) sid i, (s.on t').dealer sid i = (s.on t).dealer sid i
def Blind (c : Sim p π α) : Prop := ∀ s t, Same s.state t →
  c (s.on t) = (fun y => (y.1, y.2.on t)) <$> c s ∧ Leaves (fun y => y.2.state = s.state ∧ y.2.book = s.book) (c s)
namespace Blind
theorem pure (a : α) : Blind (pure a : Sim p π α) := fun _ _ _ => ⟨rfl, rfl, rfl⟩
theorem bind {c : Sim p π α} {f : α → Sim p π β} (h : Blind c) (hf : ∀ a, Blind (f a)) : Blind (c >>= f) := fun s t e => by
  obtain ⟨h1, h2⟩ := h s t e
  refine ⟨?_, leaves_bind h2 fun y hy => hy.1 ▸ hy.2 ▸ (hf y.1 y.2 t (hy.1 ▸ e)).2⟩
  show (c (s.on t) >>= fun y => f y.1 y.2) = _ <$> (c s >>= fun y => f y.1 y.2)
  rw [h1, bind_map_left, map_bind]
  exact leaves_congr h2 fun y hy => (hf y.1 y.2 t (hy.1 ▸ e)).1
theorem map {c : Sim p π α} (f : α → β) (h : Blind c) : Blind (f <$> c) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ => pure _
theorem get {f : Shadow p π → Sim p π β} (h : ∀ s t, Same s.state t → f (s.on t) = f s) (hf : ∀ s, Blind (f s)) :
    Blind (get >>= f) := fun s t e => by
  show f (s.on t) (s.on t) = _ <$> f s s ∧ Leaves _ (f s s)
  rw [h s t e]; exact hf s s t e
theorem lift (c : Outer p π α) : Blind (StateT.lift c : Sim p π α) := fun s t _ =>
  ⟨by show (c >>= fun a => Pure.pure (a, s.on t)) = _ <$> (c >>= fun a => Pure.pure (a, s)); simp,
    leaves_bind (leaves_true c) fun _ _ => ⟨rfl, rfl⟩⟩
theorem modify {f : Shadow p π → Shadow p π} (h : ∀ s t, f (s.on t) = (f s).on t) (h' : ∀ s, (f s).state = s.state ∧ (f s).book = s.book) :
    Blind (modify f : Sim p π Unit) := fun s t _ => ⟨congrArg (fun u => Prog.ret ((), u)) (h s t), h' s⟩
theorem ite {c c' : Sim p π α} (P : Prop) [Decidable P] (h : Blind c) (h' : Blind c') : Blind (if P then c else c') := by
  split <;> assumption
theorem each {n : ℕ} {f : Fin n → Sim p π α} (h : ∀ i, Blind (f i)) : Blind (each n f) := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => pure _
theorem obind {c : OptionT (Sim p π) α} {f : α → OptionT (Sim p π) β} (h : Blind c.run) (hf : ∀ a, Blind (f a).run) :
    Blind (c >>= f).run := by
  refine bind (c := c.run) (f := fun o => match o with | some a => (f a).run | none => Pure.pure none) h fun a => ?_
  cases a with | none => exact pure _ | some a => exact hf a
theorem olift {c : Sim p π α} (h : Blind c) : Blind (OptionT.lift c : OptionT (Sim p π) α).run := h.bind fun _ => pure _
theorem omap {c : OptionT (Sim p π) α} (f : α → β) (h : Blind c.run) : Blind (f <$> c).run := obind h fun _ => pure _
theorem oeach {n : ℕ} {f : Fin n → OptionT (Sim p π) α} (h : ∀ i, Blind (f i).run) : Blind (Common.each n f).run := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact obind (h 0) fun _ => obind (ih fun i => h i.succ) fun _ => pure _
theorem oget {f : Shadow p π → OptionT (Sim p π) β} (h : ∀ s t, Same s.state t → f (s.on t) = f s) (hf : ∀ s, Blind (f s).run) :
    Blind (OptionT.lift (MonadState.get : Sim p π _) >>= f).run := get (f := fun s => (f s).run) (fun s t e => by rw [h s t e]) hf
theorem ideal (mv : Reshare.Move p) : Blind (ideal (π := π) mv) := lift _
theorem hidden (x : In p π) : Blind (hidden x) := lift _
theorem table (x : In p π) : Blind (table x) := (lift _).bind fun y => by
  cases x <;> first | exact pure _ | exact bind (modify (by intros; rfl) (by intros; exact ⟨rfl, rfl⟩)) fun _ => pure _
theorem idealG (x : HashIn p) : Blind (idealG (π := π) x) := (ideal _).map _
theorem entry (sid : Batch p π) (i : Party p) (w : Wires p π) : Blind (entry sid i w) := get (fun _ _ _ => rfl) fun s => by
  dsimp only; split
  · exact pure _
  · refine (each fun l => ?_).bind fun _ => bind (modify (by intros; rfl) (by intros; exact ⟨rfl, rfl⟩)) fun _ => pure _
    split
    · exact (table _).map _
    · exact pure _
theorem dealer_on {s : Shadow p π} {t} (e : Same s.state t) : (s.on t).dealer = s.dealer := funext₂ fun sid i => e s sid i
theorem view (sid : Batch p π) (V : Script p π) : Blind (view sid V).run := by
  refine obind (oeach fun i => ?_) fun _ => pure _
  cases V.heads i with
  | none => exact pure _
  | some k =>
    dsimp only [Option.elim]; split
    · exact omap _ (olift (entry _ _ _))
    · refine oget (fun s t e => by rw [dealer_on e]) fun s => ?_
      split <;> exact pure _
theorem name (a : Label p π) : Blind (name a).run := by
  induction a with
  | born => exact omap _ (view _ _)
  | moved old R r M V ih =>
    unfold Records.name; split
    · exact pure _
    · exact obind ih fun _ => omap _ (view _ _)
theorem task (a : Job p π) : Blind (task a).run := omap _ (by cases a; exacts [pure _, omap _ (name _), omap _ (name _)])
theorem batch (a : Batch p π) : Blind (batch a).run := omap _ (task _)
/-- The batch and the transcript together. -/
theorem pair (sid : Batch p π) (V : Script p π) : Blind (do Pure.pure (← Records.batch sid, ← Records.view sid V) : OptionT (Sim p π) _).run :=
  obind (batch _) fun _ => obind (view _ _) fun _ => pure _
theorem keyed (h : Prop) (x : In p π) k sid i l st : Blind (keyed h x k sid i l st) := by
  refine get (fun s t e => by rw [dealer_on e]; rfl) fun s => ?_
  split
  · exact (hidden _).map _
  · exact table _
theorem halfOf (sid : Batch p π) V i l : Blind (halfOf sid V i l).run := by
  refine oget (fun s t e => by rw [dealer_on e]; rfl) fun s => ?_
  split
  · split
    · refine obind (olift (entry _ _ _)) fun _ => ?_
      split; exact olift (table _); exact pure _
    · split
      · split; exact olift (hidden _); exact pure _
      · exact pure _
  · exact pure _
theorem block (wd a b) (sid : Batch p π) (V G v i l w) : Blind (block wd a b sid V G v i l w) :=
  each fun _ => ite _ ((ideal _).map _) (pure _)
theorem pairPad (wd k) (sid : Batch p π) (V G v i l) : Blind (pairPad wd k sid V G v i l) := by
  refine bind (obind (batch _) fun _ => obind (view _ _) fun _ => pure _) fun o => ?_
  split; exact (hidden _).bind fun _ => block _ _ _ _ _ _ _ _ _ _; exact hidden _
theorem read (z : Seeds p.N π) (wd) (h : Prop) (x : In p π) : Blind (read z wd h x) := by
  cases x with
  | mask => exact ite _ (hidden _) (table _)
  | give => exact ite _ (hidden _) (table _)
  | pad k sid V G v i l =>
    refine ite _ (table _) (ite _ ?_ (get (fun s t e => by rw [dealer_on e]; rfl) fun s => ?_))
    swap
    · dsimp only; split
      · exact (hidden _).bind fun _ => (hidden _).bind fun _ => ite _ (pairPad _ _ _ _ _ _ _ _) (table _)
      · exact table _
    refine bind (obind (batch _) fun _ => obind (view _ _) fun _ => obind (halfOf _ _ _ _) fun _ => obind (halfOf _ _ _ _) fun _ => ?_) fun o => ?_
    · split <;> exact pure _
    · split; exact (table _).bind fun _ => block _ _ _ _ _ _ _ _ _ _; exact table _
  | tag k sid i l y =>
    refine get (fun s t e => by rw [dealer_on e]; rfl) fun s => ?_
    split; exact (hidden _).bind fun _ => ite _ (hidden _) (table _); exact table _
  | deal sid i w =>
    refine (batch _).bind fun o => ?_
    split
    · refine ite _ ((entry _ _ _).bind fun _ => idealG _) (get (fun s t e => by rw [dealer_on e]) fun s => ite _ (idealG _) (table _))
    · exact table _
  | coin sid V =>
    refine bind (obind (batch _) fun _ => obind (view _ _) fun _ => pure _) fun o => ?_
    split; exact idealG _; exact table _
  | _ => unfold Records.read; exact keyed _ _ _ _ _ _ _
end Blind
end Gyre.Records

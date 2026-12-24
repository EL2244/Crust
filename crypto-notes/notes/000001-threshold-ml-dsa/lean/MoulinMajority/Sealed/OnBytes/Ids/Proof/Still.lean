import MoulinMajority.Sealed.OnBytes.Ids.Proof.Early
import MoulinMajority.Sealed.OnBytes.Proof.CoreBase
import MoulinMajority.Sealed.OnBytes.Proof.CountsFront
/-! # The steps of the books that start no run -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Ids
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Spend
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β γ : Type} {D : Form G V}

def starts : Call G → Prop | .inl (.start .., _) => True | _ => False
/-- The program starts no run, and its results meet P. -/
inductive Calm (P : α → Prop) : Calls G α → Prop
  | ret {a} : P a → Calm P (.ret a)
  | draw {δ : Type} {p : PMF δ} {k} : (∀ x, Calm P (k x)) → Calm P (.draw p k)
  | ask {x k} : ¬ starts x → (∀ r, Calm P (k r)) → Calm P (.ask x k)
theorem Calm.bind {P : α → Prop} {P' : β → Prop} {p : Calls G α} {f : α → Calls G β} (h : Calm P p) (hf : ∀ a, P a → Calm P' (f a)) : Calm P' (p >>= f) := by
  induction h with
  | ret h => exact hf _ h
  | draw _ ih => exact .draw ih
  | ask u _ ih => exact .ask u ih
theorem Calm.map {P : α → Prop} {P' : β → Prop} {p : Calls G α} {f : α → β} (h : Calm P p) (hf : ∀ a, P a → P' (f a)) : Calm P' (f <$> p) := by
  rw [map_eq_pure_bind]; exact h.bind fun a u => .ret (hf a u)
structure Free (p : Calls G α) : Prop where out : Calm (fun _ => True) p
theorem Free.pure (a : α) : Free (pure a : Calls G α) := ⟨.ret trivial⟩
theorem Free.bind {p : Calls G α} {f : α → Calls G β} (h : Free p) (hf : ∀ a, Free (f a)) : Free (p >>= f) := ⟨h.1.bind fun a _ => (hf a).1⟩
theorem Free.map {p : Calls G α} (f : α → β) (h : Free p) : Free (f <$> p) := ⟨h.1.map fun _ _ => trivial⟩
theorem Free.elim (o : Option γ) {p : Calls G α} {f : γ → Calls G α} (h : Free p) (hf : ∀ a, Free (f a)) : Free (o.elim p f) := by
  cases o; exacts [h, hf _]
theorem Free.each : ∀ {n} {f : Fin n → Calls G α}, (∀ j, Free (f j)) → Free (each n f)
  | 0, _, _ => .pure _
  | _ + 1, _, h => (h 0).bind fun _ => (Free.each fun j => h j.succ).bind fun _ => .pure _
theorem Free.mapM {f : γ → Calls G α} (h : ∀ j, Free (f j)) : ∀ l : List γ, Free (l.mapM f)
  | [] => .pure _
  | a :: l => by rw [List.mapM_cons]; exact (h a).bind fun _ => (Free.mapM h l).bind fun _ => .pure _
theorem free_aid (x : Aid G) : Free (aid x) := ⟨.ask id fun _ => .ret trivial⟩
theorem free_cell (c : Cell G) : Free (cell c) := free_aid _
theorem free_online (x : OnlineMove G) (o) : Free (move (.online x) o) := ⟨.ask id fun _ => .ret trivial⟩
theorem free_reply (c r p o) : Free (move (G := G) (.reply c r p) o) := ⟨.ask id fun _ => .ret trivial⟩
theorem free_abort (c o) : Free (move (G := G) (.abort c) o) := ⟨.ask id fun _ => .ret trivial⟩
theorem free_late : Free (lateRuns (G := G)) := .map _ (free_online ..)
theorem Calm.via {Q : Type} {R : Q → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) {r : (x : Q) → Calls G (R x)} (hr : ∀ x, Free (r x)) :
    Calm P (p.via r) := by
  induction p with
  | ret a => exact .ret h
  | draw q k ih => exact .draw fun x => ih x (h x)
  | ask x k ih => exact (hr x).1.bind fun y _ => ih y (h y)
variable (b : Books D)
theorem free_mark (l i j v) : Free (b.mark l i j v) := by unfold Books.mark; split <;> exact free_cell _
theorem free_echo (i j v e) : Free (b.echo i j v e) := by unfold Books.echo; split <;> exact free_cell _
theorem free_runKey (i j v) : Free (b.runKey i j v) := by
  unfold Books.runKey; split_ifs
  exacts [free_cell _, free_aid _, .pure _]
theorem free_sum (l v s i) : Free (b.sum l v s i) := .map _ (.mapM (fun _ => free_mark ..) _)
theorem free_pad (l v s i) : Free (b.pad l v s i) := (free_sum ..).bind fun _ => .elim _ (free_cell _) .pure
/-- One step of the search for a proof that a program of calls starts no run. -/
macro "inward" : tactic => `(tactic| first
  | with_reducible exact Free.pure _ | with_reducible exact free_aid _ | with_reducible exact free_cell _ | with_reducible exact free_online _ _
  | with_reducible exact free_reply _ _ _ _ | with_reducible exact free_abort _ _ | with_reducible exact free_late
  | with_reducible exact free_mark _ _ _ _ _ | with_reducible exact free_echo _ _ _ _ _ | with_reducible exact free_runKey _ _ _ _
  | with_reducible exact free_sum _ _ _ _ _ | with_reducible exact free_pad _ _ _ _ _
  | with_reducible refine Free.bind ?_ fun _ => ?_ | with_reducible refine Free.map _ ?_ | with_reducible refine Free.elim _ ?_ fun _ => ?_
  | with_reducible refine Free.each fun _ => ?_ | with_reducible refine Free.mapM (fun _ => ?_) _)
theorem free_mock (i x) : Free (b.mock i x) := by
  unfold Books.mock
  repeat' first | inward | split

abbrev Roots (G : Setup) := List (Dig × Task G × (Party G → ℕ ⊕ ℕ))
abbrev Spine (G : Setup) (V : Type) := Roots G × List ((Dig × Party G) × Message G) × (Party G → Desk G V)
abbrev spine (b : Books D) : Spine G V := (b.roots, b.dealt, b.desk)
/-- The step starts no run and keeps the identifiers, the first replies and the shadows. -/
structure Still (ρ : Spine G V) (p : Act D α) : Prop where out : ∀ b : Books D, spine b = ρ → Calm (spine ·.2 = ρ) (p.run b)
variable {ρ : Spine G V}
theorem Still.pure (a : α) : Still (D := D) ρ (pure a) := ⟨fun _ h => .ret h⟩
theorem Still.bind {p : Act D α} {f : α → Act D β} (h : Still ρ p) (hf : ∀ a, Still ρ (f a)) : Still ρ (p >>= f) :=
  ⟨fun b u => Calm.bind (h.1 b u) fun r v => (hf r.1).1 r.2 v⟩
theorem Still.map {p : Act D α} (f : α → β) (h : Still ρ p) : Still ρ (f <$> p) := ⟨fun b u => Calm.bind (h.1 b u) fun _ v => .ret v⟩
theorem Still.lift {p : Calls G α} (h : Free p) : Still (D := D) ρ (liftM p) := ⟨fun _ u => Calm.bind h.1 fun _ _ => .ret u⟩
theorem Still.get {f : Books D → Act D β} (h : ∀ b, spine b = ρ → Still ρ (f b)) : Still ρ (get >>= f) := ⟨fun b u => (h b u).1 b u⟩
theorem Still.set {b : Books D} (h : spine b = ρ) : Still ρ (set b : Act D PUnit) := ⟨fun _ _ => .ret h⟩
theorem Still.modify {f : Books D → Books D} (h : ∀ b, spine (f b) = spine b) : Still ρ (modify f : Act D PUnit) := ⟨fun b u => .ret ((h b).trans u)⟩
theorem Still.elim (o : Option γ) {p : Act D α} {f : γ → Act D α} (h : Still ρ p) (hf : ∀ a, Still ρ (f a)) : Still ρ (o.elim p f) := by
  cases o; exacts [h, hf _]
theorem Still.mapM {f : γ → Act D α} (h : ∀ j, Still ρ (f j)) : ∀ l : List γ, Still ρ (l.mapM f)
  | [] => .pure _
  | a :: l => by rw [List.mapM_cons]; exact (h a).bind fun _ => (Still.mapM h l).bind fun _ => .pure _
theorem Still.loop {f : γ → β → Act D (ForInStep β)} (h : ∀ j s, Still ρ (f j s)) : ∀ (l : List γ) s, Still ρ (forIn l s f)
  | [], _ => .pure _
  | a :: l, s => by
    rw [List.forIn_cons]
    refine (h a s).bind fun y => ?_
    cases y
    exacts [.pure _, Still.loop h l _]
theorem still_setBase (rid j p) : Still (D := D) ρ (setBase rid j p) := .modify fun _ => rfl
/-- The same for steps on the books. -/
macro "mute_walk" : tactic => `(tactic| first
  | with_reducible exact Still.pure _ | with_reducible exact still_setBase _ _ _
  | with_reducible refine Still.get fun _ _ => ?_ | (with_reducible refine Still.set ?_; assumption) | (with_reducible refine Still.modify fun _ => ?_; rfl)
  | with_reducible refine Still.lift ?_ | with_reducible refine Still.bind ?_ fun _ => ?_ | with_reducible refine Still.map _ ?_
  | with_reducible refine Still.elim _ ?_ fun _ => ?_ | with_reducible refine Still.mapM (fun _ => ?_) _ | with_reducible refine Still.loop (fun _ _ => ?_) _ _
  | inward | split | dsimp only)
theorem still_tagged (i v f y) : Still (D := D) ρ (tagged i v f y) := by
  unfold tagged; repeat' mute_walk
theorem still_marking (i l v s last x) : Still (D := D) ρ (marking i l v s last x) := by
  unfold marking; repeat' mute_walk
theorem still_opening (l v s j m) : Still (D := D) ρ (opening l v s j m) := by
  unfold opening; repeat' mute_walk
theorem still_message (j x) : Still (D := D) ρ (message j x) := by
  unfold message; repeat' mute_walk
theorem still_plain (j x) : Still (D := D) ρ (plain j x) := by
  unfold plain; repeat' first | with_reducible exact still_message .. | with_reducible exact still_tagged .. | mute_walk
theorem still_sealing (i x) : Still (D := D) ρ (sealing i x) := by
  unfold sealing; repeat' first | with_reducible exact still_marking .. | with_reducible exact still_opening .. | with_reducible exact still_plain .. | mute_walk
theorem still_shownBy (j a) : Still (D := D) ρ (shownBy j a) := by
  unfold shownBy; repeat' mute_walk
theorem still_ending (rid j) : Still (D := D) ρ (ending rid j) := by
  unfold ending; repeat' mute_walk
theorem still_stopping (i a) : Still (D := D) ρ (stopping i a) := by
  unfold stopping
  repeat' first
    | with_reducible exact still_marking .. | with_reducible exact still_opening .. | with_reducible exact still_shownBy .. | with_reducible exact still_ending ..
    | mute_walk
theorem still_beginning (a v r) : Still (D := D) ρ (beginning a v r) := by
  unfold beginning; repeat' mute_walk
theorem still_speaking (i a k x) : Still (D := D) ρ (speaking i a k x) := by
  unfold speaking; repeat' first | with_reducible exact still_beginning .. | with_reducible exact still_tagged .. | mute_walk
end MoulinMajority.Sealed.OnBytes.Ids

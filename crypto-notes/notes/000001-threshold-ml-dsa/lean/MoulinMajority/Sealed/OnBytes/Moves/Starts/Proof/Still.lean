import MoulinMajority.Sealed.OnBytes.Ids.Proof.Roots
import MoulinMajority.Sealed.OnBytes.Moves.Proof.CoreJoinStart
import MoulinMajority.Sealed.OnBytes.Moves.Proof.CountsFront
/-! # The steps of the books that start no run -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Starts
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Spend
open Shared.Games Moulin.Proof
open MoulinMajority.Sealed.OnBytes.Ids (Roots)
variable {G : Setup} {α β γ : Type} {W : Wire G}

def starts : Deed G → Prop | .inl (.start ..) => True | _ => False
/-- The program starts no run, and its results meet P. -/
inductive Calm (P : α → Prop) : Deeds G α → Prop
  | ret {a} : P a → Calm P (.ret a)
  | draw {δ : Type} {p : PMF δ} {k} : (∀ x, Calm P (k x)) → Calm P (.draw p k)
  | ask {x k} : ¬ starts x → (∀ r, Calm P (k r)) → Calm P (.ask x k)
theorem Calm.bind {P : α → Prop} {P' : β → Prop} {p : Deeds G α} {f : α → Deeds G β} (h : Calm P p) (hf : ∀ a, P a → Calm P' (f a)) : Calm P' (p >>= f) := by
  induction h with
  | ret h => exact hf _ h
  | draw _ ih => exact .draw ih
  | ask u _ ih => exact .ask u ih
theorem Calm.map {P : α → Prop} {P' : β → Prop} {p : Deeds G α} {f : α → β} (h : Calm P p) (hf : ∀ a, P a → P' (f a)) : Calm P' (f <$> p) := by
  rw [map_eq_pure_bind]; exact h.bind fun a u => .ret (hf a u)
structure Free (p : Deeds G α) : Prop where out : Calm (fun _ => True) p
theorem Free.pure (a : α) : Free (pure a : Deeds G α) := ⟨.ret trivial⟩
theorem Free.bind {p : Deeds G α} {f : α → Deeds G β} (h : Free p) (hf : ∀ a, Free (f a)) : Free (p >>= f) := ⟨h.1.bind fun a _ => (hf a).1⟩
theorem Free.map {p : Deeds G α} (f : α → β) (h : Free p) : Free (f <$> p) := ⟨h.1.map fun _ _ => trivial⟩
theorem Free.elim (o : Option γ) {p : Deeds G α} {f : γ → Deeds G α} (h : Free p) (hf : ∀ a, Free (f a)) : Free (o.elim p f) := by
  cases o; exacts [h, hf _]
theorem Free.each : ∀ {n} {f : Fin n → Deeds G α}, (∀ j, Free (f j)) → Free (each n f)
  | 0, _, _ => .pure _
  | _ + 1, _, h => (h 0).bind fun _ => (Free.each fun j => h j.succ).bind fun _ => .pure _
theorem Free.mapM {f : γ → Deeds G α} (h : ∀ j, Free (f j)) : ∀ l : List γ, Free (l.mapM f)
  | [] => .pure _
  | a :: l => by rw [List.mapM_cons]; exact (h a).bind fun _ => (Free.mapM h l).bind fun _ => .pure _
theorem free_aid (x : Aid G) : Free (aid x) := ⟨.ask id fun _ => .ret trivial⟩
theorem free_cell (c : Cell G) : Free (cell c) := free_aid _
theorem free_extra (c : Extra G) : Free (extra c) := ⟨.ask id fun _ => .ret trivial⟩
theorem free_reply (c r p o) : Free (deed (G := G) (.reply c r p o)) := ⟨.ask id fun _ => .ret trivial⟩
theorem free_next (c r h) : Free (deed (G := G) (.next c r h)) := ⟨.ask id fun _ => .ret trivial⟩
theorem free_sign (c ts m) : Free (deed (G := G) (.sign c ts m)) := ⟨.ask id fun _ => .ret trivial⟩
theorem free_abort (c) : Free (deed (G := G) (.abort c)) := ⟨.ask id fun _ => .ret trivial⟩
theorem free_ora (z) : Free (deed (G := G) (.ora z)) := ⟨.ask id fun _ => .ret trivial⟩
theorem Calm.via {Q : Type} {R : Q → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) {r : (x : Q) → Deeds G (R x)} (hr : ∀ x, Free (r x)) :
    Calm P (p.via r) := by
  induction p with
  | ret a => exact .ret h
  | draw q k ih => exact .draw fun x => ih x (h x)
  | ask x k ih => exact (hr x).1.bind fun y _ => ih y (h y)
theorem Calm.mono {P P' : α → Prop} {p : Deeds G α} (h : Calm P p) (u : ∀ a, P a → P' a) : Calm P' p := by
  induction h with
  | ret h => exact .ret (u _ h)
  | draw _ ih => exact .draw ih
  | ask n _ ih => exact .ask n ih
section
variable (b : Books W)
theorem free_key (i j h) : Free (b.key i j h) := by
  cases h; exacts [.pure _, (free_extra _).bind fun _ => (free_extra _).bind fun _ => .pure _]
theorem free_mark (i κ l j o v) : Free (b.mark i κ l j o v) := by
  unfold Books.mark; dsimp only; split_ifs <;> first | exact (free_key ..).bind fun _ => free_cell _ | exact free_extra _
theorem free_echo (i κ j o v e) : Free (b.echo i κ j o v e) := by
  unfold Books.echo; dsimp only; split_ifs <;> first | exact (free_key ..).bind fun _ => free_cell _ | exact free_extra _
theorem free_runKey (i κ j v) : Free (b.runKey i κ j v) := by
  unfold Books.runKey; split_ifs
  exacts [(free_key ..).bind fun _ => free_cell _, free_aid _, .pure _]
theorem free_sum (i κ l v s) : Free (b.sum i κ l v s) := .map _ (.mapM (fun _ => free_mark ..) _)
theorem free_pad (l v s i κ) : Free (b.pad l v s i κ) := (free_sum ..).bind fun _ => .elim _ (free_cell _) .pure
theorem free_truth (i j t n h) : Free (b.truth i j t n h) := by
  unfold Books.truth; split
  · exact .pure _
  · split; exacts [.map _ (free_extra _), .pure _]
end
abbrev Spine (G : Setup) := Roots G × (Party G → Desk G) × List ((Label × Dig × Party G) × Formed G) × List ((Dig × Party G) × Message G)
abbrev spine (b : Books W) : Spine G := (b.roots, b.desk, b.formed, b.dealt)
/-- The step starts no run and keeps I. -/
structure Still (I : Spine G → Prop) (p : Act W α) : Prop where out : ∀ b : Books W, I (spine b) → Calm (fun r => I (spine r.2)) (p.run b)
variable {I : Spine G → Prop}
theorem Still.pure (a : α) : Still (W := W) I (pure a) := ⟨fun _ h => .ret h⟩
theorem Still.bind {p : Act W α} {f : α → Act W β} (h : Still I p) (hf : ∀ a, Still I (f a)) : Still I (p >>= f) :=
  ⟨fun b u => Calm.bind (h.1 b u) fun r v => (hf r.1).1 r.2 v⟩
theorem Still.map {p : Act W α} (f : α → β) (h : Still I p) : Still I (f <$> p) := ⟨fun b u => Calm.bind (h.1 b u) fun _ v => .ret v⟩
theorem Still.lift {p : Deeds G α} (h : Free p) : Still (W := W) I (liftM p) := ⟨fun _ u => Calm.bind h.1 fun _ _ => .ret u⟩
theorem Still.get {f : Books W → Act W β} (h : ∀ b, I (spine b) → Still I (f b)) : Still I (get >>= f) := ⟨fun b u => (h b u).1 b u⟩
theorem Still.set {b : Books W} (h : I (spine b)) : Still I (set b : Act W PUnit) := ⟨fun _ _ => .ret h⟩
theorem Still.modify {f : Books W → Books W} (h : ∀ b, spine (f b) = spine b) : Still I (modify f : Act W PUnit) := ⟨fun b u => .ret (h b ▸ u)⟩
theorem Still.elim (o : Option γ) {p : Act W α} {f : γ → Act W α} (h : Still I p) (hf : ∀ a, Still I (f a)) : Still I (o.elim p f) := by
  cases o; exacts [h, hf _]
theorem Still.mapM {f : γ → Act W α} (h : ∀ j, Still I (f j)) : ∀ l : List γ, Still I (l.mapM f)
  | [] => .pure _
  | a :: l => by rw [List.mapM_cons]; exact (h a).bind fun _ => (Still.mapM h l).bind fun _ => .pure _
theorem Still.loop {f : γ → β → Act W (ForInStep β)} (h : ∀ j s, Still I (f j s)) : ∀ (l : List γ) s, Still I (forIn l s f)
  | [], _ => .pure _
  | a :: l, s => by
    rw [List.forIn_cons]
    refine (h a s).bind fun y => ?_
    cases y
    exacts [.pure _, Still.loop h l _]
theorem Still.ite {c : Prop} [Decidable c] {p q : Act W α} (h : c → Still I p) (h' : ¬ c → Still I q) : Still I (if c then p else q) := by
  split_ifs with u; exacts [h u, h' u]
theorem still_setBase (rid j p) : Still (W := W) I (setBase rid j p) := .modify fun _ => rfl
/-- One step of the search for a proof that a step of the books starts no run. -/
macro "spare_walk" : tactic => `(tactic| first
  | with_reducible exact Still.pure _ | with_reducible exact still_setBase _ _ _
  | with_reducible refine Still.get fun _ _ => ?_ | (with_reducible refine Still.set ?_; assumption) | (with_reducible refine Still.modify fun _ => ?_; rfl)
  | with_reducible refine Still.lift ?_ | with_reducible refine Still.bind ?_ fun _ => ?_ | with_reducible refine Still.map _ ?_
  | with_reducible refine Still.elim _ ?_ fun _ => ?_ | with_reducible refine Still.mapM (fun _ => ?_) _ | with_reducible refine Still.loop (fun _ _ => ?_) _ _
  | with_reducible exact Free.pure _
  | with_reducible exact free_aid _
  | with_reducible exact free_cell _
  | with_reducible exact free_extra _
  | with_reducible exact free_reply _ _ _ _
  | with_reducible exact free_next _ _ _
  | with_reducible exact free_sign _ _ _
  | with_reducible exact free_abort _
  | with_reducible exact free_ora _
  | with_reducible exact free_key _ _ _ _
  | with_reducible exact free_mark _ _ _ _ _ _ _
  | with_reducible exact free_echo _ _ _ _ _ _ _
  | with_reducible exact free_runKey _ _ _ _ _
  | with_reducible exact free_sum _ _ _ _ _ _
  | with_reducible exact free_pad _ _ _ _ _ _
  | with_reducible exact free_truth _ _ _ _ _ _
  | with_reducible refine Free.bind ?_ fun _ => ?_ | with_reducible refine Free.map _ ?_ | with_reducible refine Free.elim _ ?_ fun _ => ?_
  | with_reducible refine Free.each fun _ => ?_ | with_reducible refine Free.mapM (fun _ => ?_) _
  | split | dsimp only)
theorem free_mock (b : Books W) (i t n x) : Free (b.mock i t n x) := by
  unfold Books.mock; repeat' spare_walk
theorem still_tagged (i κ v f y) : Still (W := W) I (tagged i κ v f y) := by
  unfold tagged; repeat' spare_walk
theorem still_opening (l v s j κ m) : Still (W := W) I (opening l v s j κ m) := by
  unfold opening; repeat' spare_walk
/-- I bears a first reply of party j under rid. -/
def Bears (I : Spine G → Prop) (rid : Dig) (j : Party G) : Prop := ∀ s y, I s → I (s.1, s.2.1, s.2.2.1, ((rid, j), y) :: s.2.2.2)
theorem still_firstReply {i} {a : Proc G} (h : Bears I a.rid i) (n) : Still (W := W) I (firstReply i a n) := by
  unfold firstReply
  refine Still.get fun b u => ?_
  repeat' first | exact Still.set (h _ _ u) | spare_walk
theorem still_message {j} {x : Formed G} (h : isBatch x.seat.proc.t = false → Bears I x.seat.proc.rid j) : Still (W := W) I (message j x) := by
  unfold message
  refine Still.get fun b u => ?_
  refine Still.ite (fun c => .map _ ?_) fun _ => ?_
  · have h := h (by revert c; cases x.seat.proc.t <;> simp [isBatch])
    unfold keyMessage; repeat' first | with_reducible exact still_firstReply h _ | spare_walk
  · repeat' spare_walk
theorem still_plain {j} {x : Formed G} (h : isBatch x.seat.proc.t = false → Bears I x.seat.proc.rid j) : Still (W := W) I (plain j x) := by
  unfold plain; repeat' first | with_reducible exact still_message h | with_reducible exact still_tagged .. | spare_walk
theorem still_storing (a key) : Still (W := W) I (storing a key) := by
  unfold storing; repeat' spare_walk
theorem still_shownBy (j a) : Still (W := W) I (shownBy j a) := by
  unfold shownBy; repeat' spare_walk
theorem still_ending (rid j) : Still (W := W) I (ending rid j) := by
  unfold ending; repeat' spare_walk
theorem still_beginning (a v r) : Still (W := W) I (beginning a v r) := by
  unfold beginning; repeat' spare_walk
theorem still_speaking (i a k x) : Still (W := W) I (speaking i a k x) := by
  unfold speaking; repeat' first | with_reducible exact still_beginning .. | with_reducible exact still_tagged .. | spare_walk
/-- The identifiers, the shadows and the first replies are these. -/
def Same (b : Books W) (s : Spine G) : Prop := s.1 = b.roots ∧ s.2.1 = b.desk ∧ s.2.2.2 = b.dealt
theorem still_marking {b : Books W} (i l v s last x) : Still (W := W) (Same b) (marking i l v s last x) := by
  unfold marking; repeat' first | (refine Still.set ?_; assumption) | spare_walk
theorem still_stopping {b : Books W} (i a) : Still (W := W) (Same b) (stopping i a) := by
  unfold stopping
  repeat' first
    | with_reducible exact still_marking .. | with_reducible exact still_opening .. | with_reducible exact still_shownBy .. | with_reducible exact still_ending ..
    | spare_walk
/-- A process of party c.2 sealed in a key run under the identifier c.1. -/
def KeyRun (φ : List ((Label × Dig × Party G) × Formed G)) (c : Dig × Party G) : Prop :=
  ∃ v x, φ.lookup (.view, v, c.2) = some x ∧ isBatch x.seat.proc.t = false ∧ x.seat.proc.rid = c.1
/-- The identifiers and the shadows stay, and each new first reply is one of a key run. -/
def Grown (b : Books W) (s : Spine G) : Prop := s.1 = b.roots ∧ s.2.1 = b.desk ∧ ∀ c, (s.2.2.2.lookup c).isSome → (b.dealt.lookup c).isSome ∨ KeyRun s.2.2.1 c
theorem Same.grown {b : Books W} {s} (h : Same b s) : Grown b s := ⟨h.1, h.2.1, fun _ u => .inl (h.2.2 ▸ u)⟩
theorem bears {b : Books W} {φ v j} {x : Formed G} (e : List.lookup (.view, v, j) φ = some x) (n : isBatch x.seat.proc.t = false) :
    Bears (fun s => Grown b s ∧ s.2.2.1 = φ) x.seat.proc.rid j := fun s y u => by
  refine ⟨⟨u.1.1, u.1.2.1, fun c m => ?_⟩, u.2⟩
  by_cases q : c = (x.seat.proc.rid, j)
  · exact .inr ⟨v, x, by rw [q]; exact u.2 ▸ e, n, by rw [q]⟩
  · exact u.1.2.2 c (by simpa only [List.lookup_cons, beq_eq_false_iff_ne.2 q] using m)
section
variable {Q : β × Books W → Prop} {b : Books W}
theorem calm_get {f : Books W → Act W β} (h : Calm Q ((f b).run b)) : Calm Q ((get >>= f).run b) := h
theorem calm_set {b'} {f : PUnit → Act W β} (h : Calm Q ((f ⟨⟩).run b')) : Calm Q ((set b' >>= f).run b) := h
theorem calm_then {P : α × Books W → Prop} {p : Act W α} {f : α → Act W β} (h : Calm P (p.run b)) (hf : ∀ x b', P (x, b') → Calm Q ((f x).run b')) : Calm Q ((p >>= f).run b) :=
  Calm.bind h fun r u => hf r.1 r.2 u
end
theorem calm_marking (b : Books W) (i l v s last x) : Calm (fun r => Same b (spine r.2) ∧ (¬ b.Gave l v i → r.2.formed.lookup (l, v, i) = some x)) ((marking i l v s last x).run b) := by
  unfold marking
  refine calm_get (calm_then (Still.out (I := Same b) (by repeat' spare_walk) b ⟨rfl, rfl, rfl⟩) fun give b' u => ?_)
  dsimp only; split
  · refine calm_set (Calm.mono (Still.out (I := fun s => Same b s ∧ s.2.2.1.lookup (l, v, i) = some x) ?_ _ ?_) fun r u => ⟨u.1, fun _ => u.2⟩)
    swap; · exact ⟨⟨rfl, rfl, rfl⟩, List.lookup_cons_self⟩
    repeat' spare_walk
  · next c =>
    refine (Still.out (I := Same b) ?_ _ u).mono fun r u => ⟨u, fun n => (c n).elim⟩
    repeat' spare_walk
theorem calm_sealing {b₀ : Books W} (i x) (b : Books W) (h : Same b₀ (spine b)) : Calm (fun r => Grown b₀ (spine r.2)) ((sealing i x).run b) := by
  unfold sealing
  refine calm_get (calm_then (calm_marking ..) fun y b' u => ?_)
  have g : Grown b₀ (spine b') := Same.grown ⟨u.1.1.trans h.1, u.1.2.1.trans h.2.1, u.1.2.2.trans h.2.2⟩
  dsimp only; split
  swap
  · refine Still.out (I := Grown b₀) ?_ _ g
    repeat' spare_walk
  next c =>
  have e := u.2 c
  refine (Still.out (I := fun s => Grown b₀ s ∧ s.2.2.1 = b'.formed) ?_ _ ⟨g, rfl⟩).mono fun r u => u.1
  dsimp only at e
  generalize b'.formed = φ at e
  refine Still.ite (fun _ => ?_) fun _ => ?_
  all_goals
    try refine Still.bind (.modify fun _ => rfl) fun _ => ?_
    refine Still.get fun b u => ?_
    obtain rfl : b.formed = φ := u.2
    repeat' first | with_reducible exact still_opening .. | exact still_plain (bears (by assumption)) | spare_walk
end MoulinMajority.Sealed.OnBytes.Moves.Starts

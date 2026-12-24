import RobustTables.Proof.Rate.Plan
import RobustTables.Proof.Luck.FramesWalk
import RobustTables.Proof.Sound.Paths
import MoulinTables.Proof.Use.Steps

/-! # Paths on any answers, and what one step of the book adds -/
noncomputable section
namespace RobustTables.Rate.Ledgers
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTables.Luck.Frame (Walks)

section General
variable {Q Q' α β σ ε : Type} {R : Q → Type} {R' : Q' → Type}
/-- The program can end with this value, on some answers. -/
def Any (c : Prog Q R α) (a : α) : Prop := Path (fun _ (_ : Unit) _ _ => True) c () a ()
theorem any_of_path {step : (x : Q) → σ → R x → σ → Prop} {c : Prog Q R α} {s a t} (h : Path step c s a t) : Any c a := by
  induction c generalizing s with
  | ret _ => exact ⟨h.1, rfl⟩
  | draw l k ih => obtain ⟨b, hb, h⟩ := h; exact ⟨b, hb, ih b h⟩
  | ask x k ih => obtain ⟨r, u, -, h⟩ := h; exact ⟨r, (), trivial, ih r h⟩
theorem any_fixed {g : (x : Q) → R x} {c : Prog Q R α} {a} (h : a ∈ (fixed g c).support) : Any c a := by
  induction c with
  | ret _ => exact ⟨(PMF.mem_support_pure_iff ..).1 h, rfl⟩
  | draw l k ih => obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact ⟨b, hb, ih b h⟩
  | ask x k ih => exact ⟨g x, (), trivial, ih _ h⟩
theorem any_bind {c : Prog Q R α} {f : α → Prog Q R β} {b} (h : Any (c >>= f) b) : ∃ a, Any c a ∧ Any (f a) b :=
  let ⟨a, _, h₁, h₂⟩ := path_bind.1 h; ⟨a, h₁, h₂⟩
theorem any_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {c : Prog Q R α} {s r} (e : Any (c.serve h s) r) :
    Path (fun x s y t => Any (h x s) (y, t)) c s r.1 r.2 := by
  induction c generalizing s with
  | ret a => obtain ⟨rfl, -⟩ := e; exact ⟨rfl, rfl⟩
  | draw l k ih => obtain ⟨b, hb, e⟩ := e; exact ⟨b, hb, ih b e⟩
  | ask x k ih => obtain ⟨y, h₁, h₂⟩ := any_bind (c := h x s) e; exact ⟨y.1, y.2, h₁, ih _ h₂⟩
theorem any_aside {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {c : Prog (Q ⊕ Z) (Two R V) α} {a} (e : Any (aside ν c) a) : Any c a := by
  obtain ⟨r, h, rfl⟩ := path_map.1 e
  exact any_of_path (any_serve h)
variable {ok : Q → Prop} {post : α → Prop} {post' : β → Prop}
/-- What each allowed call keeps, the whole path keeps. -/
theorem walks_path {step : (x : Q) → σ → R x → σ → Prop} {L : σ → σ → Prop} (refl : ∀ s, L s s) (trans : ∀ s t u, L s t → L t u → L s u)
    (one : ∀ x s r t, ok x → step x s r t → L s t) {c : Prog Q R α} (w : Walks ok post c) {s a t} (h : Path step c s a t) : post a ∧ L s t := by
  induction c generalizing s with
  | ret _ => obtain ⟨rfl, rfl⟩ := h; exact ⟨w, refl _⟩
  | draw l k ih => obtain ⟨b, -, h⟩ := h; exact ih b (w b) h
  | ask x k ih => obtain ⟨r, u, h₁, h⟩ := h; exact (ih r (w.2 r) h).imp_right (trans _ _ _ (one _ _ _ _ w.1 h₁))
theorem walks_any {c : Prog Q R α} (w : Walks ok post c) {a} (h : Any c a) : post a :=
  (walks_path (L := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) w h).1
theorem walks_map {c : Prog Q R α} {f : α → β} (h : Walks ok (fun a => post' (f a)) c) : Walks ok post' (f <$> c) :=
  h.bind (f := fun a => pure (f a)) fun _ e => e
theorem walks_serve {ok' : Q' → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (w : ∀ x s, Walks ok' (fun _ => True) (h x s)) {c : Prog Q R α}
    (e : Walks ok post c) (s : σ) : Walks ok' (fun r => post r.1) (c.serve h s) := by
  induction c generalizing s with
  | ret a => exact e
  | draw l k ih => exact fun b => ih b (e b) s
  | ask x k ih => exact (w x s).seq fun r => ih r.1 (e.2 _) r.2
theorem walks_lift {Z : Type} {V : Z → Type} {c : Prog Q R α} (e : Walks ok post c) : Walks (fun _ => True) post (lift (V := V) c) := by
  induction c with
  | ret a => exact e
  | draw l k ih => exact fun b => ih b (e b)
  | ask x k ih => exact ⟨trivial, fun r => ih r (e.2 r)⟩
theorem walks_foldlM {f : β → α → Prog Q R β} (w : ∀ b a, Walks ok (fun _ => True) (f b a)) (l : List α) (b : β) :
    Walks ok (fun _ => True) (l.foldlM f b) := by
  induction l generalizing b with
  | nil => trivial
  | cons a l ih => rw [List.foldlM_cons]; exact (w b a).seq ih
theorem walks_elim {o : Option β} {a : Prog Q R α} {f : β → Prog Q R α} (h : Walks ok post a) (h' : ∀ b, o = some b → Walks ok post (f b)) :
    Walks ok post (o.elim a f) := by
  cases o
  exacts [h, h' _ rfl]
variable {step : (x : Q) → σ → R x → σ → Prop} {L : σ → σ → Prop}
/-- A loop over all parties, with facts on each value that stay. -/
theorem each_stays (refl : ∀ s, L s s) (trans : ∀ s t u, L s t → L t u → L s u) {n : ℕ} {f : Fin n → Prog Q R α} {P : Fin n → α → σ → Prop}
    (stay : ∀ i a s t, P i a s → L s t → P i a t) (h : ∀ i s a t, Path step (f i) s a t → L s t ∧ P i a t) {s v t} (e : Path step (each n f) s v t) :
    L s t ∧ ∀ i, P i (v i) t := by
  induction n generalizing s with
  | zero => obtain ⟨-, rfl⟩ := e; exact ⟨refl _, fun i => i.elim0⟩
  | succ n ih =>
    simp only [each_succ, path_bind, path_pure] at e
    obtain ⟨a, u, h1, w, u', h2, rfl, rfl⟩ := e
    have e := h 0 s a u h1
    have e' := ih (P := fun i => P i.succ) (fun i => stay i.succ) (fun i => h i.succ) h2
    exact ⟨trans _ _ _ e.1 e'.1, Fin.cases (stay _ _ _ _ e.2 e'.1) e'.2⟩
theorem mapM_stays (refl : ∀ s, L s s) (trans : ∀ s t u, L s t → L t u → L s u) {f : β → Prog Q R α} {P : β → α → σ → Prop}
    (stay : ∀ i a s t, P i a s → L s t → P i a t) {l : List β} (h : ∀ i ∈ l, ∀ s a t, Path step (f i) s a t → L s t ∧ P i a t) {s v t}
    (e : Path step (l.mapM f) s v t) : L s t ∧ ∀ i ∈ l, ∃ a ∈ v, P i a t := by
  induction l generalizing s v with
  | nil => obtain ⟨-, rfl⟩ := e; exact ⟨refl _, nofun⟩
  | cons b l ih =>
    simp only [List.mapM_cons, path_bind, path_pure] at e
    obtain ⟨a, u, h1, w, u', h2, rfl, rfl⟩ := e
    have e := h b (by simp) s a u h1
    have e' := ih (fun i hi => h i (by simp [hi])) h2
    refine ⟨trans _ _ _ e.1 e'.1, fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · exact ⟨a, by simp, stay _ _ _ _ e.2 e'.1⟩
    · obtain ⟨y, hy, z⟩ := e'.2 i hi; exact ⟨y, by simp [hy], z⟩
end General

/-! ## The book -/
variable {p : Profile}
/-- Committed attempts and views stay. New attempts lie in `c`, new lists in `t`, and the count stays under the cap. -/
structure Grows (Q : ℕ) (c : Name → Prop) (t : Listing p → Prop) (K K' : Book p) : Prop where
  called : ∀ j, K.called j ⊆ K'.called j
  committed : K.committed ⊆ K'.committed
  attempts : ∀ a ∈ K'.committed, a ∈ K.committed ∨ c a
  lists : ∀ j (l : Listing p), l.base ∈ K'.called j → l.base ∈ K.called j ∨ t l
  cap : K.committed.encard ≤ K.tries ∧ K.tries ≤ Q → K'.committed.encard ≤ K'.tries ∧ K'.tries ≤ Q
variable {Q : ℕ} {c c' : Name → Prop} {t t' : Listing p → Prop} {K K' K'' : Book p}
theorem Grows.same (a : K'.called = K.called) (b : K'.committed = K.committed) (d : K'.tries = K.tries) : Grows Q c t K K' :=
  ⟨fun _ => by rw [a], by rw [b], fun _ e => .inl (b ▸ e), fun _ _ e => .inl (a ▸ e), by rw [b, d]; exact id⟩
theorem Grows.refl (K : Book p) : Grows Q c t K K := .same rfl rfl rfl
theorem Grows.trans (h : Grows Q c t K K') (h' : Grows Q c t K' K'') : Grows Q c t K K'' :=
  ⟨fun j => (h.called j).trans (h'.called j), h.committed.trans h'.committed, fun a e => (h'.attempts a e).elim (h.attempts a) .inr,
    fun j l e => (h'.lists j l e).elim (h.lists j l) .inr, fun e => h'.cap (h.cap e)⟩
theorem Grows.mono (h : Grows Q c t K K') (a : ∀ x, c x → c' x) (b : ∀ l, t l → t' l) : Grows Q c' t' K K' :=
  ⟨h.called, h.committed, fun x e => (h.attempts x e).imp_right (a x), fun j l e => (h.lists j l e).imp_right (b l), h.cap⟩
theorem Grows.send {j n} {o : Open p} (f) (h : ∀ l : Listing p, l.base = o.view → t l) : Grows Q c t K ((K.setMarks j f).send j n o) :=
  ⟨fun _ _ e => (Book.send_called ..).2 (.inr e), fun _ e => e, fun _ e => .inl e,
    fun _ l e => ((Book.send_called ..).1 e).elim (fun e => .inr (h l e.2)) .inl, id⟩
/-- A party that sends List holds a valid list. -/
def Gives : (x : Call p) → x.Reply → Book p → Prop
  | .list j l, r, K => r ≠ none → l.Valid ∧ l.base ∈ K.called j
  | _, _, _ => True
theorem book_step (C F : Finset p.Party) (x : Call p) (B : Book p) : Walks (fun _ => True)
    (fun r => Grows Q (fun a => ∃ s, x = .commit a s) (fun l => ∃ j, x = .list j l) B r.2 ∧ Gives x r.1 r.2) (Book.step C F Q x B) := by
  have same {c t} : Grows Q c t B B := .refl B
  unfold Book.step
  split
  swap
  · split
    · exact .ite (fun _ => ⟨same, trivial⟩) fun _ => (Walks.any _).map fun _ => ⟨.same rfl rfl rfl, trivial⟩
    · refine ⟨same, ?_⟩
      cases x <;> first | trivial | exact fun e => (e rfl).elim
  next k _ =>
  cases x with
  | key => exact ⟨same, trivial⟩
  | nonce | kit | coin => exact .ite (fun _ => ⟨same, trivial⟩) fun _ => (Walks.any _).map fun _ => ⟨.same rfl rfl rfl, trivial⟩
  | commit a s =>
    refine .ite (fun e => (Walks.any _).map fun _ => ⟨⟨fun _ _ e => e, Set.subset_insert _ _, fun b hb => hb.symm.imp_right fun e => ⟨s, by rw [e]⟩,
      fun _ _ e => .inl e, fun h => ⟨?_, e.2.2.1⟩⟩, trivial⟩) fun _ => ⟨same, trivial⟩
    exact (Set.encard_insert_le _ _).trans (by push_cast; exact add_le_add h.1 le_rfl)
  | plus => exact (Walks.any _).map fun _ => ⟨same, trivial⟩
  | hold | take => refine ⟨?_, trivial⟩; dsimp only; split <;> exact .same rfl rfl rfl
  | list j l =>
    refine .ite (fun e => ?_) fun _ => ⟨same, fun e => (e rfl).elim⟩
    have g {f} : Grows Q (fun a => ∃ s, Call.list j l = .commit a s) (fun l' => ∃ i, Call.list j l = .list i l') B
        ((B.setMarks j f).send j l.coin { view := { list := l } }) := .send f fun l' e => ⟨j, by rw [show l' = l from congrArg View.list e]⟩
    have v : l.Valid := ⟨e.1, e.2.1, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2.1⟩
    exact .ite (fun _ => (Walks.any _).map fun _ => ⟨g.trans (.same rfl rfl rfl), fun _ => ⟨v, (Book.send_called j l.coin ..).2 (.inl ⟨rfl, rfl⟩)⟩⟩)
      fun _ => ⟨g, fun _ => ⟨v, (Book.send_called ..).2 (.inl ⟨rfl, rfl⟩)⟩⟩
  | step j n toss reply more =>
    refine walks_elim ⟨same, trivial⟩ fun o _ => .ite (fun _ => (Walks.any _).seq fun picks => .ite (fun _ => ⟨.same rfl rfl rfl, trivial⟩) fun _ => ?_)
      fun _ => ⟨same, trivial⟩
    have g {c t f toss chals d} : Grows Q c t B ((B.setMarks j f).send j n ⟨⟨o.view.list, toss, o.view.steps ++ [(reply, more)]⟩, chals, d⟩) :=
      .send f fun l' e => by simpa using congrArg View.steps e
    exact walks_elim ⟨g, trivial⟩ fun r _ => .ite (fun _ => (Walks.any _).seq fun _ => ⟨g.trans (.same rfl rfl rfl), trivial⟩) fun _ => ⟨g, trivial⟩
  | ask n =>
    refine walks_elim ⟨same, trivial⟩ fun r _ => ?_
    split
    · exact .ite (fun _ => (Walks.any _).map fun _ => ⟨.same rfl rfl rfl, trivial⟩) fun _ => ⟨same, trivial⟩
    · exact ⟨same, trivial⟩
  | reclaim =>
    refine ⟨?_, trivial⟩
    dsimp only; split
    · split <;> exact .same rfl rfl rfl
    · exact same
  | spend => refine ⟨?_, trivial⟩; dsimp only; split <;> exact .same rfl rfl rfl
  | close | restart => exact ⟨.same rfl rfl rfl, trivial⟩

end RobustTables.Rate.Ledgers

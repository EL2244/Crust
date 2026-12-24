import HelpedWhiteout.Proof.PlanGame
import HelpedWhiteout.Proof.Base
import HelpedWhiteout.Proof.BookInvStep
/-! # Under strict tags, each step keeps the link between tags, events and the machine -/
noncomputable section
namespace HelpedWhiteout
open Common Common.Hop Classical Finset Function

/-! ## What any move does to the log and the processes -/
namespace Book
variable {n : ℕ} {D ι X Y : Type} {B : Board n} {s : State n D ι X Y}
/-- The state after a move: the log grows by at most one event, which is a Hello only in that move, and each process is new, or an old one's party. -/
structure Grown (B : Board n) (s s' : State n D ι X Y) (x : Move n D ι X Y) : Prop where
  log : s'.log = s.log ∨ ∃ e, s'.log = e :: s.log ∧ ∀ i y, e = .hello i y → ∃ p, x = .hello p y ∧ ∃ a ∈ s.procs p, a.i = i
  procs : ∀ p a, s'.procs p = some a → (∃ q, x = .start q a.i) ∨ ∃ q, ∃ a' ∈ s.procs q, a'.i = a.i
theorem Grown.same {x} : Grown B s s x := ⟨.inl rfl, fun p a h => .inr ⟨p, a, h, rfl⟩⟩
theorem Grown.put {x p} {a a' : Proc n D ι X} (ha : s.procs p = some a) (i : a'.i = a.i) {e : List (Event n D ι X Y)} {d}
    (l : e = [] ∨ ∃ v, e = [v] ∧ ∀ i y, v = .hello i y → x = .hello p y ∧ a.i = i) :
    Grown B s ⟨update s.procs p (some a'), d, e ++ s.log⟩ x := by
  refine ⟨l.imp (fun h => by simp [h]) fun ⟨v, h, k⟩ => ⟨v, by simp [h], fun i y c => ⟨p, (k i y c).1, a, ha, (k i y c).2⟩⟩, fun q b h => .inr ?_⟩
  by_cases c : q = p
  · subst c; simp only [update_self, Option.some.injEq] at h; exact ⟨q, a, ha, h ▸ i.symm⟩
  · simp only [update_of_ne c] at h; exact ⟨q, b, h, rfl⟩
theorem Grown.write {x p} {a a' : Proc n D ι X} (ha : s.procs p = some a) (i : a'.i = a.i) (l) {e : Saved n D ι → Event n D ι X Y}
    (k : ∀ sv i y, e sv ≠ .hello i y) : Grown B s (s.write all p a' l e) x := by
  unfold State.write; split_ifs
  · exact .put ha (by exact i) (by exact .inr ⟨_, rfl, fun i y c => (k _ i y c).elim⟩)
  · refine ⟨.inl rfl, fun q b h => .inr ?_⟩
    by_cases c : q = p
    · subst c; simp at h
    · simp only [update_of_ne c] at h; exact ⟨q, b, h, rfl⟩
theorem Grown.onHeld {x p rid f} (h : ∀ a h, s.procs p = some a → Grown B s (f a h) x) : Grown B s (s.onHeld p rid f) x := by
  unfold State.onHeld
  rcases ha : s.procs p with _ | a
  · exact .same
  rcases hh : a.held rid with _ | b
  · simp only [Option.elim, hh]; exact .same
  · simp only [Option.elim, hh]; exact h a b ha
theorem grown (x : Move n D ι X Y) : Grown B s (next B all s x) x := by
  have proc {p f} (h : ∀ a, s.procs p = some a → Grown B s (f a) x) : Grown B s ((s.procs p).elim s f) x := by
    rcases ha : s.procs p with _ | a
    exacts [.same, h a ha]
  cases x with
  | start p i =>
    refine ⟨.inl rfl, fun q b h => ?_⟩
    by_cases c : q = p
    · subst c; simp only [next_start, update_self, Option.some.injEq] at h; exact .inl ⟨q, h ▸ rfl⟩
    · simp only [next_start, update_of_ne c] at h; exact .inr ⟨q, b, h, rfl⟩
  | restore i sv =>
    refine ⟨.inr ⟨_, rfl, fun _ _ c => nomatch c⟩, fun q b h => .inr ?_⟩
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨q, a, ha, rfl⟩
  | hello p y => exact proc fun a ha => .put ha (by rfl) (by simp)
  | deal p b keep cm =>
    refine proc fun a ha => ?_
    dsimp only; split_ifs
    all_goals first | exact .write ha (by rfl) _ (by simp) | exact .put ha (by rfl) (by simp)
  | admit p rid every =>
    exact .onHeld fun a h ha => .put ha (by rfl) (by cases every <;> simp)
  | reveal p msg rq => exact .onHeld fun a h ha => .put ha (by rfl) (by simp)
  | answer p rid k e =>
    refine .onHeld fun a h ha => ?_
    rcases (h.token k).bind (·.bound) with _ | rq
    · exact .same
    exact .put ha (by rfl) (by cases e <;> simp)
  | close p rid => exact .onHeld fun a h ha => .put ha (by split_ifs <;> rfl) (by simp)
  | settle p t R => exact proc fun a ha => .write ha rfl _ (by simp)
theorem next_suffix (x : Move n D ι X Y) : s.log <:+ (next B all s x).log :=
  (grown (B := B) x).log.elim (fun h => h ▸ List.suffix_refl _) fun ⟨_, h, _⟩ => h ▸ List.suffix_cons _ _
theorem next_honest {x : Move n D ι X Y} (ok : Ok B all s x) (h : ∀ p a, s.procs p = some a → a.i ∉ B.C) (p a)
    (ha : (next B all s x).procs p = some a) : a.i ∉ B.C := by
  rcases (grown x).procs p a ha with ⟨q, rfl⟩ | ⟨q, b, hb, e⟩
  exacts [ok, e ▸ h q b hb]
end Book

namespace Plan
variable {G : Setting} {α β : Type} {s s' : Mem G} {given : List (Word G)}
theorem Apart.before (l : s.log <:+ s'.log) (h : Apart s') : Apart s :=
  fun j b sv o j' b' sv' o' m m' => h j b sv o j' b' sv' o' (l.subset m) (l.subset m')
theorem Fresh.before (l : s.log <:+ s'.log) (h : Fresh s') : Fresh s := fun l₁ l₂ i x e =>
  let ⟨t, c⟩ := l; h (t ++ l₁) l₂ i x (by rw [← c, e, List.append_assoc])
theorem Inv.start : Inv (Book.State.start : Mem G) [] :=
  ⟨by simp, by simp, by simp [Book.State.start], fun _ _ => .start⟩
/-- The event that a tag stands for is in the log. -/
def Stands (s : Mem G) : Word G → Prop
  | .dealt rid i _ => ∃ b sv o, .dealt i b sv o ∈ s.log ∧ b.rid = rid
  | .report rid i _ rep => .closed i rid rep ∈ s.log
theorem Inv.stands (h : Inv s given) {u} (m : u ∈ given) : Stands s u := by
  cases u
  exacts [h.dealt _ _ _ m, h.report _ _ _ _ m]
/-- A move that passes its tests, and is ideal if nonces are new and digests distinct, keeps `Inv`. -/
theorem Inv.next (h : Inv s given) {x : Step G} (ok : Ok s x)
    (ideal : Apart (next s x) → Fresh (next s x) → Book.Ideal G.board Book.all s x) {l : List (Word G)}
    (sent : ∀ u ∈ l, u ∈ given ∨ Stands (next s x) u) : Inv (next s x) l ∧ s.log <:+ (next s x).log := by
  have c : s.log <:+ (HelpedWhiteout.next s x).log := Book.next_suffix x
  refine ⟨⟨fun rid i j m => (sent _ m).elim (fun m => ?_) id, fun rid i j rep m => (sent _ m).elim (fun m => c.subset (h.report _ _ _ _ m)) id,
    Book.next_honest ok h.honest, fun a f => .step x (h.reach (a.before c) (f.before c)) ok (ideal a f)⟩, c⟩
  obtain ⟨b, sv, o, e, e'⟩ := h.dealt _ _ _ m
  exact ⟨b, sv, o, c.subset e, e'⟩

/-! ## Code under strict tags -/
/-- From a list of sent tags with `I`, the code ends with such a list and a value with `P`. -/
def Runs (I : List (Word G) → Prop) (P : α → Prop) (p : Code G α) : Prop :=
  ∀ l, I l → Leaves (fun r => I r.2 ∧ P r.1) (p.serve strictly l)
variable {I : List (Word G) → Prop}
theorem Runs.bind {P : α → Prop} {p : Code G α} (h : Runs I P p) {l} (i : I l) {f : α → Code G β} {P' : β × List (Word G) → Prop}
    (hf : ∀ a l, I l → P a → Leaves P' ((f a).serve strictly l)) : Leaves P' ((p >>= f).serve strictly l) := by
  rw [serve_seq]; exact leaves_bind (h l i) fun r c => hf r.1 r.2 c.1 c.2
theorem Runs.pure {P : α → Prop} {a : α} (h : P a) : Runs I P (pure a) := fun _ i => ⟨i, h⟩
theorem Runs.map {P : α → Prop} {P' : β → Prop} {p : Code G α} (h : Runs I P p) {f : α → β} (hf : ∀ a, P a → P' (f a)) :
    Runs I P' (f <$> p) := fun _ i => h.bind (f := fun a => Pure.pure (f a)) i fun a _ i c => ⟨i, hf a c⟩
theorem Runs.each {n : ℕ} {P : Fin n → α → Prop} {f : Fin n → Code G α} (h : ∀ j, Runs I (P j) (f j)) :
    Runs I (fun v => ∀ j, P j (v j)) (each n f) := by
  induction n with
  | zero => exact .pure fun j => j.elim0
  | succ n ih =>
    exact fun l i => (h 0).bind i fun a l i c => (ih (P := fun j => P j.succ) fun j => h j.succ).bind i
      fun v l i c' => ⟨i, fun j => Fin.cases c c' j⟩
/-- A call that is neither a tag nor a test. -/
theorem Runs.call (x : Hook G) (e : ∀ l, strictly x l = (·, l) <$> call x := by exact fun _ => rfl) :
    Runs I (fun _ => True) (call x) := fun l i => by
  rw [serve_call, e]; exact leaves_map _ fun _ => ⟨i, trivial⟩
theorem Runs.mono {P P' : α → Prop} {p : Code G α} (h : Runs I P p) (i : ∀ a, P a → P' a) : Runs I P' p :=
  id_map p ▸ h.map (f := id) i
theorem runs_tags {n : ℕ} (J : Finset (Fin n)) {u : Fin n → Word G} {P : Word G → Prop} (h : ∀ j, P (u j)) :
    Runs (fun l => ∀ v ∈ l, v ∈ given ∨ P v) (fun _ => True) (row J fun j => call (Hook.tag (u j))) := by
  refine (Runs.each (P := fun _ _ => True) fun j => ?_).mono fun _ _ => trivial
  split_ifs
  · exact fun l i _ => ⟨fun v m => (List.mem_cons.1 m).elim (fun e => .inr (e ▸ h j)) (i v), trivial⟩
  · exact .pure trivial
theorem runs_allTrue (J) (u : Party G → Word G) (tag) :
    Runs (· = given) (fun r : Prop => r → ∀ j ∈ J, ¬ Known (Cell.word (u j)).ends → u j ∈ given) (allTrue J u tag) := by
  refine (Runs.each (P := fun j (r : Prop) => r → j ∈ J → ¬ Known (Cell.word (u j)).ends → u j ∈ given) fun j => ?_).map
    fun v c r j => c j (r j)
  split_ifs with m
  · rintro _ rfl _; exact ⟨rfl, fun c _ => c.2⟩
  · exact .pure fun _ c => (m c).elim
theorem unknown {u : Word G} (a : u.from ∉ G.C) (b : u.to ∉ G.C) : ¬ Known (Cell.word u).ends := by
  rintro (c | c)
  · rcases min_choice u.from u.to with e | e <;> simp_all [Cell.ends]
  · rcases max_choice u.from u.to with e | e <;> simp_all [Cell.ends]

/-! ## Each step -/
theorem lasting : Lasting := fun G tr s given x h => by
  have stay {γ : Type} (o : γ) : Leaves (fun r : (γ × Mem G) × _ => Inv r.1.2 r.2 ∧ s.log <:+ r.1.2.log)
      ((pure (o, s) : Code G _).serve strictly given) := ⟨h, List.suffix_refl _⟩
  have inside {p y f} (k : Ok s y → ∀ a, s.procs p = some a →
      Leaves (fun r => Inv r.1.2 r.2 ∧ s.log <:+ r.1.2.log) ((f a).serve strictly given)) :
      Leaves (fun r => Inv r.1.2 r.2 ∧ s.log <:+ r.1.2.log) ((within s p y f).serve strictly given) := by
    unfold within; split_ifs with ok
    · rcases ha : s.procs p with _ | a
      exacts [stay _, k ok a ha]
    · exact stay _
  have opt {γ : Type} {o : Option γ} {f : γ → Code G (Option (Reply G) × Mem G)} (k : ∀ a, o = some a →
      Leaves (fun r => Inv r.1.2 r.2 ∧ s.log <:+ r.1.2.log) ((f a).serve strictly given)) :
      Leaves (fun r => Inv r.1.2 r.2 ∧ s.log <:+ r.1.2.log) ((o.elim (pure (none, s)) f).serve strictly given) := by
    cases o
    exacts [stay _, k _ rfl]
  have plain {y : Step G} (ok : Ok s y) (i : Book.Ideal G.board Book.all s y) := h.next ok (fun _ _ => i) fun _ => .inl
  cases x with
  | ask y => exact (Runs.call (I := (· = given)) (.ask y)).bind rfl fun _ _ e _ => e ▸ stay _
  | peek => exact stay _
  | start p i =>
    show Inv (ite ..) _ ∧ _ <:+ Book.State.log (ite ..)
    split_ifs with ok
    exacts [plain ok trivial, stay ()]
  | restore i sv =>
    show Inv (ite ..) _ ∧ _ <:+ Book.State.log (ite ..)
    split_ifs with ok
    exacts [plain ok trivial, stay ()]
  | hello p =>
    refine fun y => inside fun ok a ha => h.next ok (fun _ f b hb => ?_) fun _ => .inl
    obtain rfl : a = b := Option.some.inj (ha.symm.trans hb)
    obtain ⟨f1, f2⟩ := f [] s.log a.i y (by rw [next, Book.next_hello ha]; rfl)
    exact ⟨fun _ => f1, fun _ => f2⟩
  | deal p r keep =>
    refine (Runs.call (I := (· = given)) (.ask (.order r))).bind rfl fun d _ e _ => e ▸ inside fun ok a ha => ?_
    split_ifs with deals
    swap; · exact h.next ok (fun _ _ _ c => (deals c).elim) fun _ => .inl
    have log (cm) : Book.Event.dealt a.i ⟨r, d⟩ (Book.Batch.opened ⟨r, d⟩ :: a.last) a.old ∈ (next s (.deal p ⟨r, d⟩ keep cm)).log := by
      rw [next, Book.next_deal ha (deals.1 rfl) (deals.2 a ha rfl)]; exact .head _
    refine (Runs.each (I := (· = given)) (P := fun _ _ => True) fun k => ?_).bind rfl fun out _ e _ => e ▸ ?_
    · unfold made; split_ifs
      exacts [(Runs.call _).map fun _ _ => trivial, (Runs.call _).map fun _ _ => trivial]
    refine (runs_tags (given := given) (P := fun u => ∃ j, u = .dealt d a.i j) _ fun j => ⟨j, rfl⟩).bind (fun _ => .inl) fun tag l i _ => ?_
    refine h.next (x := .deal p ⟨r, d⟩ keep _) (by exact ok) (fun c _ _ _ j b sv o m => c _ _ _ _ j b sv o (log _) ((Book.next_suffix _).subset m))
      fun u m => (i u m).imp_right ?_
    rintro ⟨j, rfl⟩; exact ⟨_, _, _, log _, rfl⟩
  | admit p rid every tag =>
    refine inside fun ok a ha => opt fun b hb => (runs_allTrue (given := given) _ _ _).bind rfl fun r _ e c => e ▸ ?_
    split_ifs with t
    swap; · exact stay _
    refine plain ok fun _ a' ha' b' hb' j m => ?_
    obtain rfl : a = a' := Option.some.inj (ha.symm.trans ha')
    obtain rfl : b = b' := Option.some.inj (hb.symm.trans hb')
    exact h.stands (c t j (mem_sdiff.1 m).1 (unknown (mem_sdiff.1 m).2 (h.honest p a ha)))
  | reveal p msg rid k L sum =>
    refine (Runs.call (I := (· = given)) (.ask (.h _))).bind rfl fun d _ e _ => e ▸ inside fun ok a ha => opt fun b _ => ?_
    exact (Runs.call (I := (· = given)) _).bind rfl fun _ _ e _ => e ▸ plain ok trivial
  | answer p rid k sd =>
    refine inside fun ok a ha => opt fun b _ => opt fun rq _ => ?_
    exact (Runs.call (I := (· = given)) _).bind rfl fun _ _ e _ => e ▸ plain (y := .answer p rid k _) ok trivial
  | close p rid =>
    refine inside fun ok a ha => opt fun b hb => ?_
    refine (runs_tags (given := given) (P := Stands (next s (.close p rid))) _ fun j => ?_).bind (fun _ => .inl) fun tag l i _ =>
      h.next ok (fun _ _ => trivial) i
    show _ ∈ _
    rw [next, Book.next_close ha hb]; exact .head _
  | settle p t R tag =>
    refine inside fun ok a ha => ?_
    rcases R with _ | y
    · exact (Runs.pure (I := (· = given)) (P := fun r => r) trivial).bind rfl fun r _ e c => by
        rw [e, if_pos c]; exact plain ok fun _ _ m => nomatch m
    refine (runs_allTrue (given := given) _ _ _).bind rfl fun r _ e c => e ▸ ?_
    split_ifs with t
    swap; · exact stay _
    refine plain ok fun _ z hz j m => ?_
    obtain rfl : y = z := Option.some.inj hz
    exact h.stands (c t j (mem_sdiff.1 m).1 (unknown (mem_sdiff.1 m).2 (h.honest p a ha)))
end Plan
end HelpedWhiteout

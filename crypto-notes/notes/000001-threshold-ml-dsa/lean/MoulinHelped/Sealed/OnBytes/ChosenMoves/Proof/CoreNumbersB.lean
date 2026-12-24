import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreNumbersA
import MoulinHelped.Proof.FlowMove
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core.Numbers
open Classical Finset Function Common Common.Hop MoulinMajority
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type}
open List (Forall₂)

/-! ## Programs in lockstep -/
section Lock
variable {Q γ δ : Type} {R : Q → Type}
inductive Lock (P : α → β → Prop) : Prog Q R α → Prog Q R β → Prop
  | ret {a b} : P a b → Lock P (.ret a) (.ret b)
  | draw {γ : Type} (p : PMF γ) {k k'} : (∀ x, Lock P (k x) (k' x)) → Lock P (.draw p k) (.draw p k')
  | ask (x : Q) {k k'} : (∀ y, Lock P (k y) (k' y)) → Lock P (.ask x k) (.ask x k')
variable {P : α → β → Prop} {P' : γ → δ → Prop} {p : Prog Q R α} {q : Prog Q R β}
theorem Lock.bind {f : α → Prog Q R γ} {g : β → Prog Q R δ} (h : Lock P p q) (u : ∀ a b, P a b → Lock P' (f a) (g b)) : Lock P' (p >>= f) (q >>= g) := by
  induction h with
  | ret h => exact u _ _ h
  | draw p _ ih => exact .draw p ih
  | ask x _ ih => exact .ask x ih
theorem Lock.refl (p : Prog Q R α) : Lock Eq p p := by
  induction p with
  | ret a => exact .ret rfl
  | draw p k ih => exact .draw p ih
  | ask x k ih => exact .ask x ih
theorem Lock.same (p : Prog Q R α) {f : α → Prog Q R γ} {g : α → Prog Q R δ} (u : ∀ a, Lock P' (f a) (g a)) : Lock P' (p >>= f) (p >>= g) :=
  (Lock.refl p).bind fun a _ e => e ▸ u a
theorem Lock.map {f : α → γ} {g : β → δ} (h : Lock P p q) (u : ∀ a b, P a b → P' (f a) (g b)) : Lock P' (f <$> p) (g <$> q) :=
  h.bind fun a b e => .ret (u a b e)
theorem Lock.imp {P₁ : α → β → Prop} (h : Lock P p q) (u : ∀ a b, P a b → P₁ a b) : Lock P₁ p q := by
  induction h with
  | ret h => exact .ret (u _ _ h)
  | draw p _ ih => exact .draw p ih
  | ask x _ ih => exact .ask x ih
theorem Lock.ite {c c' : Prop} {_ : Decidable c} {_ : Decidable c'} {p' : Prog Q R α} {q' : Prog Q R β} (e : c ↔ c') (h : c → Lock P p q) (h' : ¬ c → Lock P p' q') :
    Lock P (if c then p else p') (if c' then q else q') := by
  by_cases u : c
  · rw [if_pos u, if_pos (e.1 u)]; exact h u
  · rw [if_neg u, if_neg (mt e.2 u)]; exact h' u
theorem Lock.eq {p q : Prog Q R α} (h : Lock Eq p q) : p = q := by
  induction h with
  | ret h => rw [h]
  | draw p _ ih => exact congrArg _ (funext ih)
  | ask x _ ih => exact congrArg _ (funext ih)
theorem Lock.via {Q' : Type} {R' : Q' → Type} (h : Lock P p q) (f : (x : Q) → Prog Q' R' (R x)) : Lock P (p.via f) (q.via f) := by
  induction h with
  | ret h => exact .ret h
  | draw p _ ih => exact .draw p ih
  | ask x _ ih => exact .same (f x) ih
end Lock

/-! ## Lists under a relation -/
section Lists
variable {A B : Type} {R : A → B → Prop} {l : List A} {l' : List B}
theorem rel_get (h : Forall₂ R l l') (n : ℕ) : Option.Rel R l[n]? l'[n]? := by
  induction h generalizing n with
  | nil => exact .none
  | cons h _ ih => cases n; exacts [.some h, ih _]
theorem rel_set (h : Forall₂ R l l') {a b} (u : R a b) (n : ℕ) : Forall₂ R (l.set n a) (l'.set n b) := by
  induction h generalizing n with
  | nil => exact .nil
  | cons h t ih => cases n; exacts [.cons u t, .cons h (ih _)]
theorem rel_modify (h : Forall₂ R l l') {f g} (u : ∀ a b, R a b → R (f a) (g b)) (n : ℕ) : Forall₂ R (l.modify n f) (l'.modify n g) := by
  induction h generalizing n with
  | nil => simp
  | cons h t ih => cases n; exacts [.cons (u _ _ h) t, .cons h (ih _)]
theorem rel_snoc (h : Forall₂ R l l') {a b} (u : R a b) : Forall₂ R (l ++ [a]) (l' ++ [b]) := List.rel_append h (.cons u .nil)
theorem rel_exists (h : Forall₂ R l l') {p : A → Prop} {q : B → Prop} (u : ∀ a b, R a b → (p a ↔ q b)) : (∃ a ∈ l, p a) ↔ ∃ b ∈ l', q b := by
  induction h with
  | nil => simp
  | cons h _ ih => simp only [List.mem_cons, exists_eq_or_imp, ih, u _ _ h]
theorem rel_forall (h : Forall₂ R l l') {p : A → Prop} {q : B → Prop} (u : ∀ a b, R a b → (p a ↔ q b)) : (∀ a ∈ l, p a) ↔ ∀ b ∈ l', q b := by
  induction h with
  | nil => simp
  | cons h _ ih => simp only [List.forall_mem_cons, ih, u _ _ h]
theorem rel_find (h : Forall₂ R l l') {p : A → Bool} {q : B → Bool} (u : ∀ a b, R a b → p a = q b) : Option.Rel R (l.find? p) (l'.find? q) := by
  induction h with
  | nil => exact .none
  | cons h _ ih => rw [List.find?_cons, List.find?_cons, u _ _ h]; split; exacts [.some h, ih]
theorem rel_findIdx (h : Forall₂ R l l') {p : A → Bool} {q : B → Bool} (u : ∀ a b, R a b → p a = q b) : l.findIdx p = l'.findIdx q := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.findIdx_cons, List.findIdx_cons, u _ _ h, ih]
theorem rel_count (h : Forall₂ R l l') {p : A → Bool} {q : B → Bool} (u : ∀ a b, R a b → p a = q b) : l.countP p = l'.countP q := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.countP_cons, List.countP_cons, u _ _ h, ih]
theorem rel_lookup {C : Type} [BEq A] [LawfulBEq A] [BEq B] [LawfulBEq B] {l : List (A × C)} {l' : List (B × C)}
    (h : Forall₂ (fun x y => R x.1 y.1 ∧ x.2 = y.2) l l') {a b} (u : ∀ a' b', R a' b' → (a = a' ↔ b = b')) : l.lookup a = l'.lookup b := by
  induction h with
  | nil => rfl
  | @cons x y _ _ h _ ih =>
    obtain ⟨x, c⟩ := x; obtain ⟨y, c'⟩ := y; obtain ⟨h, rfl⟩ := h
    have e : (a == x) = (b == y) := by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact u _ _ h
    rw [List.lookup_cons, List.lookup_cons, e, ih]
theorem rel_lookup' {C D : Type} [BEq A] [LawfulBEq A] {S : C → D → Prop} {l : List (A × C)} {l' : List (A × D)}
    (h : Forall₂ (fun x y => x.1 = y.1 ∧ S x.2 y.2) l l') (a) : Option.Rel S (l.lookup a) (l'.lookup a) := by
  induction h with
  | nil => exact .none
  | @cons x y _ _ h _ ih =>
    obtain ⟨x, c⟩ := x; obtain ⟨y, c'⟩ := y; obtain ⟨rfl, h⟩ : x = y ∧ S c c' := h
    rw [List.lookup_cons, List.lookup_cons]; split; exacts [.some h, ih]
theorem rel_filter (h : Forall₂ R l l') {p : A → Bool} {q : B → Bool} (u : ∀ a b, R a b → p a = q b) : Forall₂ R (l.filter p) (l'.filter q) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => rw [List.filter_cons, List.filter_cons, u _ _ h]; split; exacts [.cons h ih, ih]
theorem rel_mem (h : Forall₂ R l l') {b} (m : b ∈ l') : ∃ a ∈ l, R a b := by
  induction h with
  | nil => cases m
  | cons h _ ih => rcases List.mem_cons.1 m with rfl | m; exacts [⟨_, .head _, h⟩, let ⟨a, u, v⟩ := ih m; ⟨a, .tail _ u, v⟩]
theorem Option.Rel.imp' {R' : A → B → Prop} {a b} (h : Option.Rel R a b) (u : ∀ a b, R a b → R' a b) : Option.Rel R' a b := by
  cases h with | none => exact .none | some h => exact .some (u _ _ h)
end Lists

/-! ## Keys, tasks and transcripts under a relation on keys -/
abbrev KeyRel := KeyInfo → KeyInfo → Prop
/-- The relation changes numbers alone, and is one to one on keys and on their second numbers. -/
structure Fair (K : KeyRel) : Prop where
  same : ∀ k k', K k k' → k.committee = k'.committee ∧ k.rho = k'.rho ∧ k.t = k'.t
  iff : ∀ k k' l l', K k k' → K l l' → (k = l ↔ k' = l') ∧ (k.keyNo = l.keyNo ↔ k'.keyNo = l'.keyNo)
inductive Tr (K : KeyRel) : Task G → Task G → Prop
  | keygen ρ : Tr K (.keygen ρ) (.keygen ρ)
  | batch S {k k'} n : K k k' → Tr K (.batch S k n) (.batch S k' n)
  | reshare S {k k'} ρ : K k k' → Tr K (.reshare S k ρ) (.reshare S k' ρ)
def Dr (K : KeyRel) (d d' : Transcript G) : Prop := Tr K d.task d'.task ∧ d.past = d'.past
def Ir (K : KeyRel) (I I' : SessionId G) : Prop := Tr K I.1 I'.1 ∧ I.2 = I'.2
def Gr (K : KeyRel) (τ τ' : Tag G) : Prop := τ.1 = τ'.1 ∧ Dr K τ.2.1 τ'.2.1 ∧ τ.2.2 = τ'.2.2
variable {K K' : KeyRel} {t t' u u' : Task G} {d d' e e' : Transcript G}
theorem Tr.mono (h : Tr K t t') (le : K ≤ K') : Tr K' t t' := by
  cases h with | keygen ρ => exact .keygen ρ | batch S n h => exact .batch S n (le _ _ h) | reshare S ρ h => exact .reshare S ρ (le _ _ h)
theorem Dr.mono (h : Dr K d d') (le : K ≤ K') : Dr K' d d' := ⟨h.1.mono le, h.2⟩
theorem Ir.mono {I I' : SessionId G} (h : Ir K I I') (le : K ≤ K') : Ir K' I I' := ⟨h.1.mono le, h.2⟩
theorem Gr.mono {τ τ' : Tag G} (h : Gr K τ τ') (le : K ≤ K') : Gr K' τ τ' := ⟨h.1, h.2.1.mono le, h.2.2⟩
theorem Dr.cons (h : Dr K d d') (r) : Dr K ⟨d.task, r :: d.past⟩ ⟨d'.task, r :: d'.past⟩ := ⟨h.1, congrArg (r :: ·) h.2⟩
section Take
variable {H O Q : Type} {R : Q → Type}
/-- A step of the tag test without the number of its key. -/
def unnumbered : MoulinHelped.Step → MoulinHelped.Step | .tag k _ x s => .tag k 0 x s | s => s
def blank (m : Outgoing G O) : Outgoing G O := { m with step := unnumbered m.step }
def blanked (l : List (Outgoing G O × Message G)) : List (Outgoing G O × Message G) := l.map fun y => (blank y.1, y.2)
theorem blank_parts {m m' : Outgoing G O} (e : blank m = blank m') : m.body = m'.body ∧ m.echo = m'.echo ∧ m.holds = m'.holds ∧ m.shown = m'.shown ∧
    (m.step matches .commit) = (m'.step matches .commit) := by
  refine ⟨congrArg (·.body) e, congrArg (·.echo) e, congrArg (·.holds) e, congrArg (·.shown) e, ?_⟩
  have := congrArg (·.step) e; revert this; dsimp only [blank]
  cases m.step <;> cases m'.step <;> simp [unnumbered]
/-- What the tests on a reply give: a word, or the entries that the next steps read. -/
def verdict (a : Run G H O Q R β) (tags : List (Tag G)) (apart : Party G → Prop) (r : Broadcast G) (p : Private G) : Option (Response G ⊕ (Party G → Vals)) :=
  a.log.head?.map fun y => let l := if y.1.spread then p.received false else r.list
    if y.1.lists ∧ l a.party ≠ y.2.entry a.party then .inl .quiet else Option.elim ((y.1.echo.erase a.party).filter fun j =>
      j ∈ p.spoiled ∨ j ∉ G.corrupt ∧ (apart j ∨ ∀ τ ∈ tags, ¬ (τ.1 = j ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = l j))).min (.inr l) (.inl <| .complaint ·)
theorem take_verdict (a : Run G H O Q R β) (tags ap r p) : a.take tags ap r p = a.wait.bind fun k => (verdict a tags ap r p).map (Sum.map id (k r)) := by
  have e {A B : Type} (f : A → B) (c : Prop) [Decidable c] (o : Option (Party G)) (x : A) : Sum.map id f (if c then Sum.inl (Response.quiet (G := G)) else
      o.elim (.inr x) (.inl <| .complaint ·)) = if c then .inl .quiet else o.elim (.inr (f x)) (.inl <| .complaint ·) := by
    split_ifs; rfl; cases o <;> rfl
  unfold Run.take verdict
  rcases a.log.head? with _ | ⟨s, b⟩
  · cases a.wait <;> rfl
  · refine congrArg _ (funext fun k => congrArg some (e (k r) _ _ _).symm)
end Take
variable (F : Fair K)
include F
theorem Tr.twins (h : Tr K t t') : Twins t t' := by
  cases h with
  | keygen ρ => exact .keygen ρ
  | @batch S k k' n h => obtain ⟨a, b, c⟩ := F.same _ _ h; cases k; cases k'; cases a; cases b; cases c; exact .batch ..
  | @reshare S k k' ρ h => obtain ⟨a, b, c⟩ := F.same _ _ h; cases k; cases k'; cases a; cases b; cases c; exact .reshare ..
theorem Tr.iff (h : Tr K t t') (h' : Tr K u u') : t = u ↔ t' = u' := by
  cases h <;> cases h' <;> simp only [reduceCtorEq, Task.batch.injEq, Task.reshare.injEq]
  all_goals rename_i h _ _ _ _ h'; rw [(F.iff _ _ _ _ h h').1]
theorem Dr.iff (h : Dr K d d') (h' : Dr K e e') : d = e ↔ d' = e' := by
  cases d; cases d'; cases e; cases e'; obtain ⟨a, b⟩ := h; obtain ⟨a', b'⟩ := h'
  simp only [Transcript.mk.injEq] at *; rw [a.iff F a', b, b']
theorem Ir.iff {I I' J J' : SessionId G} (h : Ir K I I') (h' : Ir K J J') : I = J ↔ I' = J' := by
  rw [Prod.ext_iff, Prod.ext_iff (x := I'), h.1.iff F h'.1, h.2, h'.2]
theorem Dr.sid (h : Dr K d d') : Option.Rel (Ir K) d.sid d'.sid := by
  have := h.1.twins F
  rw [Transcript.sid, Transcript.sid, h.2, this.atParties, this.atReceivers]
  cases d'.past.getLast? with | none => exact .none | some r => exact .some ⟨h.1, rfl⟩
theorem Dr.after (h : Dr K d d') : Dr K d.afterCommit d'.afterCommit := by
  have tw := h.1.twins F
  unfold Transcript.afterCommit Transcript.reply; rw [tw.atSlots, h.2]
  split_ifs
  · exact h
  refine ⟨?_, rfl⟩
  show Tr K d.task.afterCommit d'.task.afterCommit
  have := h.1; generalize d.task = t at *; generalize d'.task = t' at *
  cases this with
  | batch S n h => rcases n with ⟨a, _ | s, w, T⟩; exacts [.batch S _ h, .batch _ _ h]
  | keygen ρ => exact .keygen ρ
  | reshare S ρ h => exact .reshare S ρ h
/-- The tests on a reply give one verdict on both sides. -/
theorem take_rel {H H' O Q β β' : Type} {R : Q → Type} {a : Run G H O Q R β} {a' : Run G H' O Q R β'} {tags tags'} {ap ap' : Party G → Prop}
    (p₁ : a.party = a'.party) (p₂ : Dr K a.transcript a'.transcript) (p₃ : blanked a.log = blanked a'.log) (tg : Forall₂ (Gr K) tags tags') (p₄ : ∀ j, ap j ↔ ap' j) (r p) :
    ∃ v : Option (Response G ⊕ (Party G → Vals)), (a.log = [] → v = none) ∧ a.take tags ap r p = (a.wait.bind fun k => v.map (Sum.map id (k r))) ∧
      a'.take tags' ap' r p = a'.wait.bind fun k => v.map (Sum.map id (k r)) := by
  have e (j l) : (∀ τ ∈ tags, ¬ (τ.1 = j ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = l)) ↔ ∀ τ ∈ tags', ¬ (τ.1 = j ∧ τ.2.1 = a'.transcript ∧ τ.2.2 a'.party = l) :=
    rel_forall tg fun τ τ' u => by rw [u.1, u.2.1.iff F p₂, u.2.2, p₁]
  refine ⟨verdict a tags ap r p, fun u => by rw [verdict, u]; rfl, take_verdict .., ?_⟩
  rw [take_verdict]; congr; funext k; congr 1
  simp only [verdict, e, p₄]; simp only [p₁]
  revert p₃; rcases a.log with _ | ⟨⟨m, b⟩, _⟩ <;> rcases a'.log with _ | ⟨⟨m', b'⟩, _⟩ <;> intro p₃
  · rfl
  · cases p₃
  · cases p₃
  obtain ⟨q, rfl⟩ : blank m = blank m' ∧ b = b' := Prod.mk.inj (List.cons.inj p₃).1
  have a₁ : m.echo = m'.echo := congrArg (·.echo) q
  have a₂ : m.lists = m'.lists := congrArg (·.lists) q
  have a₃ : m.spread = m'.spread := congrArg (·.spread) q
  simp only [List.head?_cons, Option.map_some, a₁, a₂, a₃]
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core.Numbers

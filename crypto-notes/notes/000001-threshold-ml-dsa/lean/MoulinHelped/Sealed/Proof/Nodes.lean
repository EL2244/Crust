import MoulinHelped.Sealed.Proof.Plan
/-! # Hashes name their nodes

With no collision among honest calls, a hash fixes its kind, the task, the nonces, the common parts, the lists of hashes and the
private parts behind them. -/
noncomputable section
namespace MoulinHelped.Sealed
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup}

abbrev Heard (G : Setup) := List ((Hashed G ⊕ Party G × Source) × Dig)
def Heard.Apart (l : Heard G) : Prop := ∀ a ∈ l, ∀ b ∈ l, a.2 = b.2 → a.1 = b.1
theorem Mid.apart_iff (s : Mid G) : s.Apart ↔ Heard.Apart s.seen := Iff.rfl
variable {l l' : Heard G}
theorem Heard.Apart.mono (h : l'.Apart) (u : l ⊆ l') : l.Apart := fun a ma b mb => h a (u ma) b (u mb)
theorem Heard.Apart.eq (h : l.Apart) {x y : Hashed G} {v} (a : (Sum.inl x, v) ∈ l) (b : (Sum.inl y, v) ∈ l) : x = y :=
  Sum.inl.inj (h _ a _ b rfl)
theorem Heard.Apart.source (h : l.Apart) {i j : Party G} {s s' : Source} {v} (a : (Sum.inr (i, s), v) ∈ l) (b : (Sum.inr (j, s'), v) ∈ l) :
    i = j ∧ s = s' := Prod.mk.inj (Sum.inr.inj (h _ a _ b rfl))

/-- A common part with its list of hashes. -/
abbrev Common' (G : Setup) := Broadcast G × (Party G → Dig)
/-- v is the hash of a batch after the replies p from round 2 on, newest first. -/
inductive Chain (l : Heard G) (t : Task G) (nonces : Party G → Dig) (rid first : Dig) : List (Common' G) → Dig → Prop
  | first {list} : (.inl (.rid t nonces), rid) ∈ l → (.inl (.view rid {} list), first) ∈ l → Chain l t nonces rid first [] first
  | next {p th r list v} : Chain l t nonces rid first p th → (.inl (.view th r list), v) ∈ l → Chain l t nonces rid first ((r, list) :: p) v
variable {t t' : Task G} {nonces nonces' : Party G → Dig} {rid rid' first first' v v' : Dig} {p p' : List (Common' G)}
theorem Chain.mono (h : Chain l t nonces rid first p v) (u : l ⊆ l') : Chain l' t nonces rid first p v := by
  induction h with
  | first a b => exact .first (u a) (u b)
  | next _ b ih => exact .next ih (u b)
theorem Chain.named (h : Chain l t nonces rid first p v) : (.inl (.rid t nonces), rid) ∈ l := by
  induction h with
  | first a _ => exact a
  | next _ _ ih => exact ih
theorem Chain.view (h : Chain l t nonces rid first p v) : ∃ th r list, (.inl (.view th r list), v) ∈ l := by
  cases h with
  | first _ b => exact ⟨_, _, _, b⟩
  | next _ b => exact ⟨_, _, _, b⟩
theorem Chain.root (h : Chain l t nonces rid first p v) : Chain l t nonces rid first [] first := by
  induction h with
  | first a b => exact .first a b
  | next _ _ ih => exact ih
theorem Chain.tail {x} (h : Chain l t nonces rid first (x :: p) v) : ∃ th, Chain l t nonces rid first p th ∧ (.inl (.view th x.1 x.2), v) ∈ l := by
  cases h with | next a b => exact ⟨_, a, b⟩
/-- An identifier fixes the task and the nonces. -/
theorem rid_eq (A : l.Apart) (a : (.inl (.rid t nonces), rid) ∈ l) (b : (.inl (.rid t' nonces'), rid) ∈ l) : t = t' ∧ nonces = nonces' :=
  Hashed.rid.inj (A.eq a b)
theorem Chain.ne_rid (A : l.Apart) (h : Chain l t nonces rid first p v) (b : (.inl (.rid t' nonces'), v) ∈ l) : False := by
  obtain ⟨_, _, _, a⟩ := h.view; cases A.eq a b
/-- A hash of a batch fixes all that lies before it. -/
theorem Chain.unique (A : l.Apart) (h : Chain l t nonces rid first p v) (h' : Chain l t' nonces' rid' first' p' v) :
    t = t' ∧ nonces = nonces' ∧ rid = rid' ∧ first = first' ∧ p = p' := by
  induction h generalizing p' with
  | first a b =>
    cases h' with
    | first a' b' => cases A.eq b b'; obtain ⟨rfl, rfl⟩ := rid_eq A a a'; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | next c b' => cases A.eq b b'; exact (c.ne_rid A a).elim
  | next c b ih =>
    cases h' with
    | first a' b' => cases A.eq b b'; exact (c.ne_rid A a').elim
    | next c' b' => cases A.eq b b'; obtain ⟨e₁, e₂, e₃, e₄, rfl⟩ := ih c'; exact ⟨e₁, e₂, e₃, e₄, rfl⟩

/-- A node of a batch: all that its hash covers. -/
structure Node (G : Setup) where (t : Task G) (nonces : Party G → Dig) (rid first : Dig) (list₁ : Party G → Dig) (steps : List (Common' G))
def At (l : Heard G) (v : Dig) (N : Node G) : Prop :=
  Chain l N.t N.nonces N.rid N.first N.steps v ∧ (.inl (.view N.rid {} N.list₁), N.first) ∈ l
theorem At.start {list} (a : (.inl (.rid t nonces), rid) ∈ l) (b : (.inl (.view rid {} list), first) ∈ l) : At l first ⟨t, nonces, rid, first, list, []⟩ :=
  ⟨.first a b, b⟩
variable {N N' : Node G}
theorem At.step {r list} (h : At l v N) (b : (.inl (.view v r list), v') ∈ l) : At l v' { N with steps := (r, list) :: N.steps } := ⟨.next h.1 b, h.2⟩
theorem At.mono (h : At l v N) (u : l ⊆ l') : At l' v N := ⟨h.1.mono u, u h.2⟩
theorem At.tail {x p} (h : At l v N) (e : N.steps = x :: p) : ∃ th, At l th { N with steps := p } ∧ (.inl (.view th x.1 x.2), v) ∈ l :=
  let ⟨th, a, b⟩ := (e ▸ h.1).tail; ⟨th, ⟨a, h.2⟩, b⟩
theorem At.unique (A : l.Apart) (h : At l v N) (h' : At l v N') : N = N' := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := h.1.unique A h'.1
  have := h.2; rw [e₄] at this
  have e₆ := (Hashed.view.inj (A.eq this h'.2)).2.2
  cases N; cases N'; simp_all

/-- A private part: what was handed, the tags, and the sum. -/
abbrev Part (G : Setup) := (Bool → Party G → Vals) × (Party G → Mac) × Option Mark
/-- The private parts q of party i have the hashes that the lists hold for it. -/
def Parts (l : Heard G) (i : Party G) (p : List (Common' G)) (q : List (Part G)) : Prop :=
  List.Forall₂ (fun x y => (Sum.inl (.part y.1 y.2.1 y.2.2), x.2 i) ∈ l) p q
variable {i : Party G} {q q' : List (Part G)}
theorem Parts.mono (h : Parts l i p q) (u : l ⊆ l') : Parts l' i p q := List.Forall₂.imp (fun _ _ a => u a) h
theorem Parts.unique (A : l.Apart) (h : Parts l i p q) (h' : Parts l i p q') : q = q' := by
  induction h generalizing q' with
  | nil => cases h'; rfl
  | @cons _ y _ _ a _ ih =>
    cases h' with
    | @cons _ y' _ _ a' b' =>
      obtain ⟨e₁, e₂, e₃⟩ := Hashed.part.inj (A.eq a a')
      rw [ih b', show y = y' from Prod.ext e₁ (Prod.ext e₂ e₃)]

/-- v is the hash of the six-round phase that opened on the hash th of its batch, with the first hash start, after the replies rs. -/
inductive Track (l : Heard G) (th : Dig) (ts : List ℕ) (msg : Bytes) (start : Dig) : List (Broadcast G) → Dig → Prop
  | first : (.inl (.opening th false ts msg), start) ∈ l → Track l th ts msg start [] start
  | next {rs u r v} : Track l th ts msg start rs u → (.inl (.next u r), v) ∈ l → Track l th ts msg start (r :: rs) v
variable {th th' start start' : Dig} {ts ts' : List ℕ} {msg msg' : Bytes} {rs rs' : List (Broadcast G)}
theorem Track.mono (h : Track l th ts msg start rs v) (u : l ⊆ l') : Track l' th ts msg start rs v := by
  induction h with
  | first a => exact .first (u a)
  | next _ b ih => exact .next ih (u b)
theorem Track.opened (h : Track l th ts msg start rs v) : (.inl (.opening th false ts msg), start) ∈ l := by
  induction h with
  | first a => exact a
  | next _ _ ih => exact ih
/-- A hash of a phase fixes all that lies before it. -/
theorem Track.unique (A : l.Apart) (h : Track l th ts msg start rs v) (h' : Track l th' ts' msg' start' rs' v) :
    th = th' ∧ ts = ts' ∧ msg = msg' ∧ start = start' ∧ rs = rs' := by
  induction h generalizing rs' with
  | first a =>
    cases h' with
    | first a' => cases A.eq a a'; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | next _ b' => cases A.eq a b'
  | next c b ih =>
    cases h' with
    | first a' => cases A.eq b a'
    | next c' b' => cases A.eq b b'; obtain ⟨e₁, e₂, e₃, e₄, rfl⟩ := ih c'; exact ⟨e₁, e₂, e₃, e₄, rfl⟩
theorem Track.ne_chain (A : l.Apart) (h : Track l th ts msg start rs v) (c : Chain l t nonces rid first p v) : False := by
  obtain ⟨_, _, _, a⟩ := c.view
  cases h with
  | first b => cases A.eq a b
  | next _ b => cases A.eq a b
theorem Track.ne_rid (A : l.Apart) (h : Track l th ts msg start rs v) (a : (.inl (.rid t nonces), v) ∈ l) : False := by
  cases h with
  | first b => cases A.eq a b
  | next _ b => cases A.eq a b

/-- What a context adds: the step that follows, the key less its mask, and the sum. -/
abbrev Added := Step × (ℕ → Moulin.Fp) × Vals
/-- v is the context of the four-round phase that opened on the hash th of its batch, with the first hash start, after the sums of c. -/
inductive Ctx (l : Heard G) (th : Dig) (ts : List ℕ) (msg : Bytes) (start : Dig) : List Added → Dig → Prop
  | first : (.inl (.opening th true ts msg), start) ∈ l → Ctx l th ts msg start [] start
  | next {c u x v} : Ctx l th ts msg start c u → (.inl (.context u x.1 x.2.1 x.2.2), v) ∈ l → Ctx l th ts msg start (x :: c) v
variable {c c' : List Added}
theorem Ctx.mono (h : Ctx l th ts msg start c v) (u : l ⊆ l') : Ctx l' th ts msg start c v := by
  induction h with
  | first a => exact .first (u a)
  | next _ b ih => exact .next ih (u b)
theorem Ctx.opened (h : Ctx l th ts msg start c v) : (.inl (.opening th true ts msg), start) ∈ l := by
  induction h with
  | first a => exact a
  | next _ _ ih => exact ih
theorem Ctx.tail {x} (h : Ctx l th ts msg start (x :: c) v) : ∃ u, Ctx l th ts msg start c u ∧ (.inl (.context u x.1 x.2.1 x.2.2), v) ∈ l := by
  cases h with | next a b => exact ⟨_, a, b⟩
/-- A context fixes all that lies before it. -/
theorem Ctx.unique (A : l.Apart) (h : Ctx l th ts msg start c v) (h' : Ctx l th' ts' msg' start' c' v) :
    th = th' ∧ ts = ts' ∧ msg = msg' ∧ start = start' ∧ c = c' := by
  induction h generalizing c' with
  | first a =>
    cases h' with
    | first a' => cases A.eq a a'; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | next _ b' => cases A.eq a b'
  | next d b ih =>
    cases h' with
    | first a' => cases A.eq b a'
    | next d' b' =>
      obtain ⟨rfl, e₁, e₂, e₃⟩ := Hashed.context.inj (A.eq b b')
      obtain ⟨a₁, a₂, a₃, a₄, rfl⟩ := ih d'
      exact ⟨a₁, a₂, a₃, a₄, congrArg (· :: _) (Prod.ext e₁ (Prod.ext e₂ e₃))⟩
/-- The record of a context is an opening of four rounds or a later context. -/
theorem Ctx.kind (A : l.Apart) (h : Ctx l th ts msg start c v) {x : Hashed G} (a : (.inl x, v) ∈ l) :
    x = .opening th true ts msg ∨ ∃ u s m y, x = .context u s m y := by
  cases h with
  | first b => exact .inl (A.eq a b)
  | next _ b => exact .inr ⟨_, _, _, _, A.eq a b⟩
theorem Ctx.ne_chain (A : l.Apart) (h : Ctx l th ts msg start c v) (d : Chain l t nonces rid first p v) : False := by
  obtain ⟨_, _, _, a⟩ := d.view
  obtain e | ⟨_, _, _, _, e⟩ := h.kind A a <;> cases e
theorem Ctx.ne_rid (A : l.Apart) (h : Ctx l th ts msg start c v) (a : (.inl (.rid t nonces), v) ∈ l) : False := by
  obtain e | ⟨_, _, _, _, e⟩ := h.kind A a <;> cases e
theorem Ctx.ne_deposit (A : l.Apart) (h : Ctx l th ts msg start c v) {m} (a : (.inl (.deposit rid m), v) ∈ l) : False := by
  obtain e | ⟨_, _, _, _, e⟩ := h.kind A a <;> cases e
theorem Ctx.ne_track (A : l.Apart) (h : Ctx l th ts msg start c v) (d : Track l th' ts' msg' start' rs v) : False := by
  cases d with
  | first a => obtain e | ⟨_, _, _, _, e⟩ := h.kind A a <;> cases e
  | next _ a => obtain e | ⟨_, _, _, _, e⟩ := h.kind A a <;> cases e
theorem deposit_eq (A : l.Apart) {m m'} (a : (.inl (.deposit rid m), v) ∈ l) (b : (.inl (.deposit rid' m'), v) ∈ l) : rid = rid' ∧ m = m' :=
  Hashed.deposit.inj (A.eq a b)
end MoulinHelped.Sealed

import Graupel.Moves.Witness.LimitLog
/-! # The calls of a party's code in a move -/
noncomputable section
namespace Graupel.Reshare.Moves.Control.Paths
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.Control (Said capsulesIn)
variable {E : Evaluator} {L : Line} {kem : Kem} {α : Type} {c : Core E L} {run : ℕ}

/-- Calls of oracles, draws, streams and tags. -/
def Plain : Ask E L kem.CT → Prop | .oracle _ | .key (.draw ..) | .key (.point ..) | .key (.tag ..) | .key (.test ..) => True | _ => False
variable {C : Ask E L kem.CT → Prop}
theorem only_whenever {n : ℕ} {p : Fin n → Prop} {f : Fin n → Reshare.Steps E L kem.CT α} (h : ∀ k, Only C (f k)) : Only C (whenever p f) :=
  only_each fun k => by split_ifs; exacts [(h k).map, only_pure]
theorem only_elim {β : Type} {o : Option β} {f : β → Reshare.Steps E L kem.CT Unit} (h : ∀ b, o = some b → Only C (f b)) : Only C (o.elim (pure ()) f) := by
  cases o
  exacts [only_pure, h _ rfl]
theorem only_tags (h : ∀ x, Plain x → C x) {o : Role L} {P rid name view} : Only C (o.tags run P rid name view) :=
  only_whenever fun _ => only_call (h _ trivial)
theorem only_heard (h : ∀ x, Plain x → C x) {o : Role L} {P rid name view t} : Only C (o.heard run P rid name view t) :=
  Only.map (only_whenever fun _ => only_call (h _ (by trivial)))
theorem action_order {pk q} : action (CT := kem.CT) c (order (kem := kem) pk q) = if pk = c.table.pk then some (.start q) else none := by
  have z (p : L.Place) : Fin.ofNat (L.last + 1) (committee (EK := kem.EK) p).label = p := Fin.ofNat_val_eq_self p
  simp only [action, order, z, Threshold.Holding.mk.injEq, and_true]
theorem told_order {pk} {q : Request L} : told (order (kem := kem) pk q) = {q.old, q.new} :=
  congrArg₂ ({·, ·}) (Fin.ofNat_val_eq_self _) (Fin.ofNat_val_eq_self _)
theorem step_order {pk q} : c.step run (order (kem := kem) pk q) = pure (.inr .refused, c) ∨
    ∃ me, c.step run (order (kem := kem) pk q) = Prod.map .inr id <$> greet c run q me := by
  unfold Core.step
  rw [action_order]
  split_ifs
  swap; · exact .inl rfl
  dsimp only
  split_ifs
  swap; · exact .inl rfl
  cases c.role q
  exacts [.inl rfl, .inr ⟨_, rfl⟩]

/-! ## Capsules -/
section
variable (s : Seat L) (y : kem.CT) (r : L.Place)
/-- The machine that a number names in a move from committee 0 to committee r. -/
abbrev place : Number → Seat L := (Request.mk 0 0 ∅ r).seat
/-- For the code of machine d: a capsule to another machine than s differs from y and costs one, and only s opens y. -/
def sending (d : Seat L) : Rule (Ask.Ans (E := E) (L := L) (CT := kem.CT)) ℕ :=
  ⟨fun | .key (.send _ _ _ k _ dest) => fun n => 0 < n ∧ dest = place r k | .key (.link _ me k _ got) => fun _ => k ≠ me ∧ (d ≠ s → got ≠ y) | _ => fun _ => True,
   fun | .key (.send _ _ _ _ _ dest) => fun n c n' => n' = n - 1 ∧ (dest ≠ s → c ≠ y) | _ => fun n _ n' => n' = n⟩
/-- The request of such a move, or a message that brings y to s alone. -/
def Fine (d : Seat L) (x : Input' L kem) : Prop := (∃ pk name P, x = order pk ⟨0, name, P, r⟩) ∨
  ∃ m, x = .inr (.inr m) ∧ ∀ u caps, m = .greetings u caps → d ≠ s → ∀ k, caps k ≠ some y
def Clean (o : Said kem.CT) : Prop := ∀ me, place r me ≠ s → capsulesIn o me ≠ some y
variable {s y r}
theorem walk_sending {d x n N} (fine : Fine s y r d x) (room : n + 256 ≤ N) :
    Walk (sending s y r d) (c.step run x) N fun z => n ≤ z.2 ∧ Clean s y r (some z.1.1) := by
  rcases fine with ⟨pk, name, P, rfl⟩ | ⟨m, rfl, fine⟩
  · rcases step_order (c := c) (run := run) with e | ⟨me, e⟩ <;> rw [e]
    · exact ⟨by omega, fun _ _ => nofun⟩
    refine Walk.map fun fresh => ⟨trivial, fun tid _ e => ⟨trivial, fun u _ e' => ?_⟩⟩
    subst e e'
    refine (walk_each (I := fun m n => m ≤ n) (G := fun k o => place r k ≠ s → o ≠ some y) (fun k m n i => ?_) room).bind fun z a => a
    split_ifs
    exacts [⟨⟨by omega, rfl⟩, fun _ _ e => ⟨by have := e.1; omega, fun ne h => e.2 ne (Option.some.inj h)⟩⟩, ⟨by omega, fun _ => nofun⟩]
  let C : Ask E L kem.CT → Prop | .key (.send ..) => False | .key (.link _ me k _ got) => k ≠ me ∧ (d ≠ s → got ≠ y) | _ => True
  have plain (x) (h : Plain x) : C x := by rcases x with _ | _ | (_ | _ | _ | _ | _ | _ | _ | _) <;> trivial
  have only : Only C (advance c run m) := by
    unfold advance
    dsimp only
    split
    · split_ifs with ok; swap; · exact only_pure
      refine (only_call trivial).bind fun _ => Only.bind (only_each fun k => ?_) fun _ => (only_tags plain).map
      exact only_elim fun got e => only_call ⟨((ok.2.2 k).1 (by rw [e]; rfl)).1, fun ne h => fine _ _ rfl ne k (h ▸ e)⟩
    all_goals repeat' first
      | split_ifs | exact only_pure | exact (only_tags plain).map | refine (only_heard plain).bind fun _ => ?_
      | refine Only.bind (only_whenever fun _ => only_call (by trivial)) fun _ => ?_ | refine (only_call trivial).bind fun _ => ?_
  have other : Leaves (fun z => ∀ u caps, z.1 ≠ .greeting u caps) (advance (CT := kem.CT) c run m) := by
    unfold advance
    dsimp only
    split
    all_goals repeat' first
      | split_ifs | with_reducible refine leaves_skip fun _ => ?_ | with_reducible refine Leaves.map _ (.of_forall (fun _ => ?_) _)
      | exact leaves_pure nofun | exact nofun
  refine Walk.map (((only.keeps (I := (· = N)) (fun x _ a e => ?_) rfl).leaves other).mono fun z a => ⟨by have := a.1; omega, fun me _ => ?_⟩)
  · rcases x with _ | _ | (_ | _ | _ | _ | _ | _ | _ | _) <;> first | exact a.elim | exact ⟨a, fun _ _ e' => e'.trans e⟩
  · rcases z with ⟨⟨_ | _ | _ | _ | _ | _ | _ | _, _⟩, _⟩ <;> first | exact (a.2 _ _ rfl).elim | exact nofun
end

/-! ## Hashed inputs -/
/-- The digest with this number in each byte. -/
abbrev mark (n : ℕ) : Digest := fun _ => .ofNat 256 n
/-- The code hashes inputs in K alone, and it stores one share at most, for a committee of size N, if may holds. -/
def hashing (K : Hashed E L → Prop) (may : Prop) (N : ℕ) : Rule (Ask.Ans (E := E) (L := L) (CT := kem.CT)) Bool :=
  ⟨fun | .hash x => fun _ => K x | .key (.keep _ _ _ _ N') => fun b => may ∧ N' = N ∧ b = false | _ => fun _ => True,
   fun | .hash x => fun b v b' => v = kinds x ∧ b' = b | .key (.keep ..) => fun _ _ b' => b' = true | _ => fun b _ b' => b' = b⟩
/-- The names that a stage holds under the hash kinds. -/
def Named' (q : Request L) : Stage L → Prop
  | .idle => True | .greeted o tid _ => o.q = q ∧ tid = mark 3 | .joined o rid | .added o rid .. => o.q = q ∧ rid = mark 4
  | .weighed o _ view .. | .listed o _ view .. => o.q = q ∧ view = mark 5
/-- The inputs that a step on x hashes. -/
def Needs (t : Table) (q : Request L) (names : L.Place → Digest) : Input' L kem → Hashed E L → Prop
  | .inl _, z => z = .inr (q.task names)
  | .inr (.inr (.greetings u _)), z => z = .inr (.run (mark 3) u)
  | .inr (.inr (.bytes b)), z => z = .inr (.view (mark 4) b)
  | .inr (.inr (.lists l)), z => z = .inr (.handle (mark 5) l) ∨ z = .inr (.group t.toPublished (L.t q.new) (L.n q.new) (mark 6))
  | _, _ => False
/-- Calls that neither hash nor store a share. -/
def Still : Ask E L kem.CT → Prop | .hash _ | .key (.keep ..) => False | _ => True
theorem Plain.still (x : Ask E L kem.CT) (h : Plain x) : Still x := by rcases x with _ | _ | (_ | _ | _ | _ | _ | _ | _ | _) <;> trivial
theorem Only.still {K may N} {p : Reshare.Steps E L kem.CT α} (o : Only Still p) (b) : Walk (hashing K may N) p b fun z => z.2 = b :=
  o.keeps (I := (· = b)) (fun x _ a e => by
    rcases x with _ | _ | (_ | _ | _ | _ | _ | _ | _ | _) <;> first | exact a.elim | exact ⟨trivial, fun _ _ e' => e'.trans e⟩) rfl
theorem Named'.put {q : Request L} {x : Stage L} (h : Named' q x) : (c.put run x).table = c.table ∧ Named' q ((c.put run x).runs run) :=
  ⟨rfl, by simpa [Core.put] using h⟩
theorem still_then {K may N} {β : Type} {p : Reshare.Steps E L kem.CT α} {f : α → Reshare.Steps E L kem.CT β} {b P} (o : Only Still p)
    (h : ∀ a, Walk (hashing K may N) (f a) b P) : Walk (hashing K may N) (p >>= f) b P := (o.still b).bind fun y e => e ▸ h y.1
attribute [local irreducible] whenever each Role.tags Role.heard in
theorem advance_hashing {q : Request L} {m : Msg kem.CT} (good : Named' q (c.runs run)) :
    Walk (hashing (Needs c.table q c.names (.inr (.inr m))) (∃ l, (.inr (.inr m) : Input' L kem) = .inr (.inr (.lists l))) (L.n q.new)) (advance c run m) false fun z =>
      z.1.2.table = c.table ∧ Named' q (z.1.2.runs run) := by
  have idle := Named'.put (c := c) (run := run) (q := q) (x := .idle) trivial
  unfold advance
  dsimp only
  split
  all_goals rename_i h; try rw [h] at good
  · split_ifs; swap; · exact idle
    refine walk_ask (by rw [good.2]; rfl) fun rid _ e => still_then (only_each fun k => only_elim fun _ _ => only_call (by trivial)) fun _ => ?_
    exact still_then (only_tags Plain.still) fun _ => Named'.put (x := .joined ..) ⟨good.1, e.1⟩
  · split_ifs; · exact idle
    refine still_then (only_heard Plain.still) fun _ => ?_
    split_ifs; swap; · exact idle
    refine still_then (only_call (by trivial)) fun _ => still_then (only_whenever fun _ => only_call (by trivial)) fun _ => ?_
    exact still_then (only_tags Plain.still) fun _ => idle
  · refine walk_ite (fun _ => still_then (only_heard Plain.still) fun y => walk_ite (fun _ => ?_) fun _ => idle) fun _ => idle
    refine still_then (only_whenever fun _ => only_call (by trivial)) fun _ => still_then (only_call (by trivial)) fun _ => ?_
    exact Named'.put (x := .added ..) good
  · split_ifs; swap; · exact idle
    refine walk_ask (by rw [good.2]; rfl) fun view _ e => still_then (only_call (by trivial)) fun _ => ?_
    exact still_then (only_tags Plain.still) fun _ => Named'.put (x := .weighed ..) ⟨good.1, e.1⟩
  · refine still_then (only_heard Plain.still) fun _ => ?_
    split_ifs
    exacts [Named'.put (x := .listed ..) good, idle]
  · split_ifs; swap; · exact idle
    refine walk_ask (.inl (by rw [good.2])) fun _ _ e => walk_ask ⟨⟨_, rfl⟩, by rw [good.1], e.2⟩ fun _ _ _ => ?_
    exact walk_ask (.inr (by rw [good.1, e.1]; rfl)) fun _ _ _ => still_then (only_tags Plain.still) fun _ => idle
  · exact ⟨rfl, good⟩
attribute [local irreducible] whenever in
theorem order_hashing {q : Request L} {pk may} (good : Named' q (c.runs run)) :
    Walk (hashing (Needs c.table q c.names (order (kem := kem) pk q)) may (L.n q.new)) (c.step run (order (kem := kem) pk q)) false fun z =>
      z.1.2.table = c.table ∧ Named' q (z.1.2.runs run) := by
  rcases step_order (c := c) (run := run) with e | ⟨me, e⟩ <;> rw [e]
  · exact ⟨rfl, good⟩
  refine Walk.map fun fresh => walk_ask rfl fun tid _ e => still_then (only_call (by trivial)) fun _ => ?_
  exact still_then (only_whenever fun _ => only_call (by trivial)) fun _ => Named'.put (x := .greeted ..) ⟨rfl, e.1⟩
end Graupel.Reshare.Moves.Control.Paths

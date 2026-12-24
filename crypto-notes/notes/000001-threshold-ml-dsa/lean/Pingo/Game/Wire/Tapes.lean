import Pingo.Game.Wire.Events
import Common.Threshold.Proof.Simulate

/-! # Pingo: the tapes in the state of the mirror never change -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family} {α β : Type}

section Truth
variable (C : Finset (Party Γ)) (key : KeyOnly.Public) (part : Party Γ → Finset (Party Γ) → Part) (l : Ledger Γ)
theorem leaves_seq {Q : Type} {R : Q → Type} {P : β → Prop} {p : Common.Prog Q R α} {k : α → Common.Prog Q R β}
    (h : ∀ a, Leaves P (k a)) : Leaves P (p >>= k) := (Leaves.of_forall (fun _ => trivial) p).bind fun a _ => h a
theorem leaves_fmap {Q : Type} {R : Q → Type} {P : β → Prop} {p : Common.Prog Q R α} {f : α → β}
    (h : ∀ a, P (f a)) : Leaves P (f <$> p) := leaves_seq h
theorem leaves_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} (h : (x : Q) → Common.Prog Q' R' (R x))
    {p : Common.Prog Q R α} (hp : Leaves P p) : Leaves P (p.via h) := by
  induction p with
  | ret a => exact hp
  | draw d k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact leaves_seq fun r => ih r (hp r)
theorem covering_tapes (ct : Dig) (j i : Place Γ) (s : Truth Γ) : Leaves (·.2.tapes = s.tapes) (covering ct j i s) := by
  unfold covering
  cases s.cover ct j i
  · exact leaves_fmap fun _ => rfl
  · exact rfl
theorem truth_tapes (x : Inner Γ) (s : Truth Γ) : Leaves (·.2.tapes = s.tapes) (truth C key part l x s) := by
  have elim : ∀ {γ δ : Type} {P : δ → Prop} (o : Option γ) {p : Common.P δ} {f : γ → Common.P δ},
      Leaves P p → (∀ a, Leaves P (f a)) → Leaves P (o.elim p f) := fun o _ _ h h' => by cases o; exacts [h, h' _]
  have elim' : ∀ {γ δ : Type} (o : Option γ) {p : δ × Truth Γ} {f : γ → δ × Truth Γ},
      p.2.tapes = s.tapes → (∀ a, (f a).2.tapes = s.tapes) → (o.elim p f).2.tapes = s.tapes :=
    fun o _ _ h h' => by cases o; exacts [h, h' _]
  cases x with
  | gate ct j i => exact elim _ rfl fun _ => (covering_tapes ct j i s).map _
  | reply ct j known =>
    refine elim _ rfl fun y => ?_
    obtain ⟨pid, b, L⟩ := y
    dsimp only
    generalize List.finRange Γ.row.T = m
    have : ∀ r : Sd × Truth Γ, r.2.tapes = s.tapes → Leaves (·.2.tapes = s.tapes) (m.foldlM (fun r p =>
        if j ∈ Γ.keepers b ∧ ¬ Γ.Active b p ∧ L.S p ∉ C then (fun u => (r.1 + u.1, u.2)) <$> covering ct p j r.2 else pure r) r) := by
      induction m with
      | nil => exact fun r h => h
      | cons p m ih =>
        intro r h
        refine Leaves.bind (P := (·.2.tapes = s.tapes)) ?_ ih
        dsimp only; split
        · exact Leaves.map _ ((covering_tapes ct p j r.2).mono fun _ e => e.trans h)
        · exact h
    exact this _ rfl
  | leaf => exact leaves_seq fun _ => leaves_seq fun _ => rfl
  | toss | commit => exact leaves_fmap fun _ => rfl
  | cells => exact elim _ rfl fun _ => leaves_seq fun _ => leaves_seq fun _ => rfl
  | opens => exact elim _ rfl fun _ => elim _ rfl fun _ => leaves_seq fun _ => rfl
  | score => exact elim _ rfl fun _ => leaves_seq fun _ => rfl
  | prove => exact elim _ rfl fun _ => leaves_seq fun _ => elim' _ rfl fun _ => by dsimp only; split <;> rfl
  | weights | coin => exact elim' _ rfl fun _ => rfl
  | respond =>
    refine elim _ rfl fun _ => ?_
    dsimp only; split <;> exact leaves_seq fun _ => rfl
  | tryKey =>
    refine elim' _ rfl fun _ => ?_
    dsimp only; split
    · split <;> rfl
    · rfl
  | _ => exact rfl
end Truth

/-- The piece of the mirror leaves the tapes as they are. -/
structure Still (x : M Γ α) : Prop where
  keeps : ∀ s, Leaves (·.2.truth.tapes = s.truth.tapes) (x s)
namespace Still
theorem pure (a : α) : Still (pure a : M Γ α) := ⟨fun _ => rfl⟩
theorem get : Still (get : M Γ _) := ⟨fun _ => rfl⟩
theorem bind {x : M Γ α} {f : α → M Γ β} (h : Still x) (h' : ∀ a, Still (f a)) : Still (x >>= f) :=
  ⟨fun s => (h.keeps s).bind fun r e => ((h' r.1).keeps r.2).mono fun _ e' => e'.trans e⟩
theorem map {x : M Γ α} {f : α → β} (h : Still x) : Still (f <$> x) := bind_pure_comp f x ▸ bind h fun _ => pure _
theorem elim {o : Option β} {x : M Γ α} {f : β → M Γ α} (h : Still x) (h' : ∀ a, Still (f a)) : Still (o.elim x f) := by
  cases o; exacts [h, h' _]
theorem ite {c : Prop} [Decidable c] {x y : M Γ α} (h : Still x) (h' : Still y) : Still (if c then x else y) := by
  split <;> assumption
theorem modify {f : Mir Γ → Mir Γ} (h : ∀ s, (f s).truth.tapes = s.truth.tapes) : Still (modify f : M Γ Unit) := ⟨h⟩
theorem alter {f : Truth Γ → Truth Γ} (h : ∀ s, (f s).tapes = s.tapes) : Still (M.alter f) := ⟨fun s => h s.truth⟩
theorem mapM {l : List α} {f : α → M Γ β} (h : ∀ a, Still (f a)) : Still (l.mapM f) := by
  induction l with
  | nil => exact pure _
  | cons a l ih => rw [List.mapM_cons]; exact bind (h a) fun _ => bind ih fun _ => pure _
theorem forM {l : List α} {f : α → M Γ PUnit} (h : ∀ a, Still (f a)) : Still (l.forM f) := by
  induction l with
  | nil => exact pure _
  | cons a l ih => exact bind (h a) fun _ => ih
theorem foldlM {l : List α} {f : β → α → M Γ β} {b : β} (h : ∀ b a, Still (f b a)) : Still (l.foldlM f b) := by
  induction l generalizing b with
  | nil => exact pure _
  | cons a l ih => exact bind (h b a) fun _ => ih
theorem serve {Q : Type} {R : Q → Type} {h : (x : Q) → M Γ (R x)} (hh : ∀ x, Still (h x)) (p : Common.Prog Q R α) :
    Still (fun s => p.serve h s : M Γ α) :=
  ⟨fun s => Leaves.serve (B := (·.truth.tapes = s.truth.tapes)) h
    (fun x t e => ((hh x).keeps t).mono fun _ e' => e'.trans e) p s rfl⟩
theorem cal (x : Cal Γ) : Still (M.cal x) := ⟨fun _ _ => rfl⟩
theorem draw (p : PMF β) : Still (M.draw p : M Γ β) := ⟨fun _ _ => rfl⟩
theorem book : Still (M.book : M Γ _) := map get
theorem change (f : Book Γ → Book Γ) : Still (M.change f) := ⟨fun _ => rfl⟩
theorem mint (z : Ora Γ) : Still (M.mint z) := bind get fun _ => by split; exacts [draw _, cal _]
theorem program (z : Other Γ) (a : z.Ans) : Still (M.program z a) := change _

attribute [local irreducible] StateT.bind StateT.pure StateT.map StateT.get StateT.modifyGet List.mapM List.forM List.foldlM
  Option.elim M.cal M.draw M.book M.change M.alter M.mint M.program

section Inner
variable (C : Finset (Party Γ)) (key : KeyOnly.Public) (part : Party Γ → Finset (Party Γ) → Part)
theorem covering (L : Layout Γ) (ct : Dig) (j i : Place Γ) : Still (M.covering L ct j i) := by
  unfold M.covering
  repeat' first
    | apply bind | apply map | apply ite | apply elim | apply mapM | apply forM | apply foldlM | apply pure | apply get | apply book | apply change
    | apply mint
    | exact alter fun _ => rfl | exact modify fun _ => rfl | intro _ | split | dsimp only
attribute [local irreducible] M.covering
theorem truth (l : Ledger Γ) (x : Inner Γ) : Still (M.truth C key part l x) := by
  cases x
  case toss | cells | gate | reply | respond =>
    unfold M.truth
    repeat' first
      | apply bind | apply map | apply ite | apply elim | apply mapM | apply forM | apply foldlM | apply pure | apply get | apply book | apply change
      | apply mint | apply draw | apply covering
      | exact alter fun _ => rfl | exact modify fun _ => rfl | intro _ | split | dsimp only
  all_goals exact ⟨fun s => Leaves.map _ (leaves_via _ (truth_tapes C key part l _ s.truth))⟩
attribute [local irreducible] M.truth
theorem inner (x : Inner Γ) : Still (M.inner C key part x) := by
  unfold M.inner
  repeat' first
    | apply bind | apply map | apply ite | apply elim | apply mapM | apply forM | apply foldlM | apply pure | apply get | apply book | apply change
    | apply truth
    | exact alter fun _ => rfl | exact modify fun _ => rfl | intro _ | split | dsimp only
attribute [local irreducible] M.inner
theorem guess (z : Other Γ) : Still (M.guess C key part z) := by
  unfold M.guess
  repeat' first
    | apply bind | apply map | apply ite | apply elim | apply mapM | apply forM | apply foldlM | apply pure | apply get | apply book | apply change
    | apply inner
    | exact alter fun _ => rfl | exact modify fun _ => rfl | intro _ | split | dsimp only
attribute [local irreducible] M.guess
theorem again (P : Other Γ → Prop) : Still (M.again C key part P) := by
  unfold M.again
  repeat' first
    | apply bind | apply map | apply ite | apply elim | apply mapM | apply forM | apply foldlM | apply pure | apply get | apply book | apply change
    | apply guess
    | exact alter fun _ => rfl | exact modify fun _ => rfl | intro _ | split | dsimp only
theorem fresh (z : Ora Γ) : Still (M.fresh C key part z) := by
  unfold M.fresh
  repeat' first
    | apply bind | apply map | apply ite | apply elim | apply mapM | apply forM | apply foldlM | apply pure | apply get | apply book | apply change
    | apply guess | apply mint
    | exact alter fun _ => rfl | exact modify fun _ => rfl | intro _ | split | dsimp only
attribute [local irreducible] M.again M.fresh
theorem oracle (z : Ora Γ) : Still (M.oracle C key part z) := by
  rcases z with _ | _ | _ | _ | (_ | _ | _ | _ | _ | y)
  case other.fips => exact cal (.fips y)
  all_goals exact bind book fun _ => elim (bind (fresh C key part _) fun _ => bind (change _) fun _ => pure _) fun _ => pure _
theorem other (z : Other Γ) : Still (M.other C key part z) := oracle C key part _
end Inner
attribute [local irreducible] M.covering M.truth M.inner M.guess M.again M.fresh M.oracle M.other

section Acts
variable (C : Finset (Party Γ)) (key : KeyOnly.Public) (part : Party Γ → Finset (Party Γ) → Part) (L : Layout Γ) (j : Place Γ)
theorem opening (x m lst a) : Still (M.opening C key part L x m lst a) := by
  unfold M.opening
  repeat' first
    | apply bind | apply map | apply ite | apply elim | apply mapM | apply forM | apply foldlM | apply pure | apply get | apply book | apply change
    | apply mint | apply program | apply inner
    | exact alter fun _ => rfl | exact modify fun _ => rfl | intro _ | split | dsimp only
theorem enter (pid ct b) : Still (M.enter C key part j pid ct b) := by
  unfold M.enter
  repeat' first
    | apply bind | apply map | apply ite | apply elim | apply mapM | apply forM | apply foldlM | apply pure | apply get | apply book | apply change
    | apply inner | apply again
    | exact alter fun _ => rfl | exact modify fun _ => rfl | intro _ | split | dsimp only
theorem closing (pid ct b p) : Still (M.closing C key part L pid ct b p) := by
  unfold M.closing
  repeat' first
    | apply bind | apply map | apply ite | apply elim | apply mapM | apply forM | apply foldlM | apply pure | apply get | apply book | apply change
    | apply other
    | exact alter fun _ => rfl | exact modify fun _ => rfl | intro _ | split | dsimp only
attribute [local irreducible] M.closing
theorem expose (pid ct b msg p) : Still (M.expose C key part L pid ct b msg p) := by
  unfold M.expose
  repeat' first
    | apply bind | apply map | apply ite | apply elim | apply mapM | apply forM | apply foldlM | apply pure | apply get | apply book | apply change
    | apply closing | apply inner | apply program
    | exact alter fun _ => rfl | exact modify fun _ => rfl | intro _ | split | dsimp only
theorem folding (ct) (n l h v) : Still (M.folding C key part j ct n l h v) := by
  induction n generalizing l h v with
  | zero => exact pure _
  | succ n ih =>
    unfold M.folding
    repeat' first
      | apply bind | apply map | apply ite | apply elim | apply mapM | apply forM | apply foldlM | apply pure | apply get | apply book | apply change
      | apply oracle | apply inner | apply ih
      | exact alter fun _ => rfl | exact modify fun _ => rfl | intro _ | split | dsimp only
attribute [local irreducible] M.opening M.enter M.expose M.folding
theorem vault (y z msg) (x : Act Γ) : Still (M.vault C key part L j y z msg x) := by
  unfold M.vault
  repeat' first
    | apply bind | apply map | apply ite | apply elim | apply mapM | apply forM | apply foldlM | apply pure | apply get | apply book | apply change
    | apply cal | apply inner | apply again | apply draw | apply mint | apply opening | apply enter | apply program | apply expose | apply other | apply oracle | apply folding
    | exact alter fun _ => rfl | exact modify fun _ => rfl | intro _ | split | dsimp only
end Acts
attribute [local irreducible] M.vault

variable (C : Finset (Party Γ)) (p : Public Γ.X) (part : Party Γ → Finset (Party Γ) → Part)
theorem stepping (i n x) : Still (M.stepping C p part i n x) := by
  unfold M.stepping
  repeat' first
    | apply bind | apply map | apply ite | apply elim | apply mapM | apply forM | apply foldlM | apply pure | apply get | apply book | apply change
    | apply cal | apply serve | apply oracle | apply vault
    | exact alter fun _ => rfl | exact modify fun _ => rfl | intro _ | split | dsimp only
theorem resource (who) (x : Ask Γ) : Still (M.resource C p part who x) := by
  unfold M.resource
  repeat' first
    | apply bind | apply map | apply ite | apply elim | apply mapM | apply forM | apply foldlM | apply pure | apply get | apply book | apply change
    | apply inner
    | exact alter fun _ => rfl | exact modify fun _ => rfl | intro _ | split | dsimp only
attribute [local irreducible] M.stepping M.resource
theorem move (x : Move (scheme Γ)) : Still (M.move C p part x) := by
  unfold M.move
  repeat' first
    | apply bind | apply map | apply ite | apply elim | apply mapM | apply forM | apply foldlM | apply pure | apply get | apply book | apply change
    | apply oracle | apply stepping | apply resource
    | exact alter fun _ => rfl | exact modify fun _ => rfl | intro _ | split | dsimp only
end Still
end Pingo.Game

import MoulinCores.Statement.Engine.Heard
import MoulinCores.Statement.Engine.KeyedFirst
import MoulinCores.Statement.Engine.KeyedSecond
import Common.Tools.Calls

/-! # The counts of an adversary are met with moves made -/
noncomputable section
namespace MoulinCores.Run.Budgets
open Common Finset Classical SeedEngine SeedEngine.Setting Frame
variable {Q α β : Type} {R : Q → Type}

/-- The program makes the listed calls in turn, and then puts out `a`. -/
def script (a : α) : List Q → Prog Q R α | [] => .ret a | c :: l => .ask c fun _ => script a l
theorem calls (o : Q → Bool) (a : α) (l : List Q) : (script (R := R) a l).Calls o l.length := by
  induction l with
  | nil => trivial
  | cons c l ih =>
    have := Bool.toNat_le (o c)
    exact ⟨by rw [List.length_cons]; omega, fun _ => ih.mono (by rw [List.length_cons]; omega)⟩
theorem few (f : (c : Q) → R c → Option β) (a : α) (l : List Q) {m : ℕ} {S : Finset β} (h : #S + l.length ≤ m) : Few f m (script a l) S := by
  induction l generalizing S with
  | nil => exact h
  | cons c l ih =>
    refine fun r => ih ((Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add_left (?_ : _ ≤ 1) _)) _).trans (by rw [List.length_cons] at h; omega))
    cases f c r <;> simp
theorem names (f : (c : Q) → R c → Option β) (a : α) (l : List Q) : Few f l.length (script a l) ∅ := few f a l (by simp)

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (K : F.Supply C C') {B : Type} {RB : B → Type}
/-- **Each list of `n` moves meets all counts at `n`,** in the games on the engine of both kinds, with questions, on the engine as specified and on keys. -/
theorem met (a : α) :
    (∀ l, let P : F.MailPlayer C C' α := script a l; let n := l.length; MailCalls P n n n n ∧ Names P n) ∧
    (∀ l, let P : First.MailPlayer F C C' α := script a l; let n := l.length; First.MailCalls P n n n n ∧ First.Names P n) ∧
    (∀ l, let P : F.MailHearer C C' α := script a l; let n := l.length; HeardCalls P n n n n n) ∧
    (∀ l, let P : K.Player B RB α := script a l; let n := l.length; Supply.Calls P n n n n n n) ∧
    (∀ l, let P : First.Supplied.Caller K B RB α := script a l; let n := l.length; First.Supplied.Calls P n n n n n n) ∧
    (∀ l, let P : Keyed.Player K B RB α := script a l; let n := l.length; Keyed.Calls P n n n n n n n n) ∧
    ∀ l, let P : First.Keyed.Caller K B RB α := script a l; let n := l.length; First.Keyed.Calls P n n n n n n n :=
  ⟨fun l => ⟨⟨calls _ a l, calls _ a l, calls _ a l, calls _ a l⟩, names _ a l⟩, fun l => ⟨⟨calls _ a l, calls _ a l, calls _ a l, calls _ a l⟩, names _ a l⟩,
    fun l => ⟨calls _ a l, calls _ a l, calls _ a l, calls _ a l, names _ a l⟩,
    fun l => ⟨calls _ a l, calls _ a l, calls _ a l, calls _ a l, calls _ a l, names _ a l⟩,
    fun l => ⟨calls _ a l, calls _ a l, calls _ a l, calls _ a l, calls _ a l, names _ a l⟩,
    fun l => ⟨calls _ a l, calls _ a l, calls _ a l, calls _ a l, calls _ a l, names _ a l, calls _ a l, calls _ a l⟩,
    fun l => ⟨calls _ a l, calls _ a l, calls _ a l, calls _ a l, calls _ a l, names _ a l, calls _ a l⟩⟩

end MoulinCores.Run.Budgets

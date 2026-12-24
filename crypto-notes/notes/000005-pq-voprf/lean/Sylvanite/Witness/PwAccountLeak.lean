import Sylvanite.Spec.Passwords.AccountInd
import Sylvanite.Proof.Math.Passwords.BridgeDefs
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
/-! Accounts with other passwords and histories leak the same in the class of the later steps. -/
namespace Sylvanite.Pw.Account.Wit
open Final

/-- From step `N` on: the password told, and all in the clear but `p` and `p'`, may be tried; the one told may be set. -/
def allBut (N : ℕ) (p p' : Bytes) : Mode := ⟨N, .univ, {x | x = .inl 0 ∨ ∃ q, p ≠ q ∧ p' ≠ q ∧ x = .inr q}, {.inl 0}⟩

/-- Two accounts leak the same if they have no step from `N` on and the same blurred notes, and nothing but the password
told is left to set. -/
theorem level {N} {p p' : Bytes} {l l'} (h : p.length < 2 ^ 20) (h' : p'.length < 2 ^ 20) (a : ∀ e ∈ l.head?, e.1 < N)
    (a' : ∀ e ∈ l'.head?, e.1 < N) (n : (Book.notes ⟨[p], l⟩).blur N = (Book.notes ⟨[p'], l'⟩).blur N)
    (x : ∀ y, (Book.notes ⟨[p], l⟩).next = some y → y = .inl 0) :
    Book.shows ⟨[p], l⟩ (allBut N p p') = Book.shows ⟨[p'], l'⟩ (allBut N p p') := by
  have t {l : List (ℕ × Entry)} (a : ∀ e ∈ l.head?, e.1 < N) : l.takeWhile (N ≤ ·.1) = [] := by
    cases l; · rfl
    exact List.takeWhile_cons_of_neg (by simpa using a)
  have e : (Book.notes ⟨[p'], l'⟩).next = (Book.notes ⟨[p], l⟩).next := (congrArg Notes.next n).symm
  refine Shown.ext ((t a).trans (t a').symm) n (funext ?_) (funext₂ fun u v => ?_)
  · rintro ((_ | _) | _) <;> simp [Book.shows, allBut, Book.read]
    omega
  · simp only [Book.shows, allBut, e, Mode.offered, eq_iff_iff]
    erw [t a, t a']
    refine and_congr_right fun i => and_congr_right fun j => ?_
    obtain rfl : v = .inl 0 := by
      rcases j with j | j | ⟨_, j⟩
      exacts [j, x v j, nomatch j]
    rcases i with rfl | ⟨q, y, z, rfl⟩ <;> simp [Book.read, *, eq_comm]

/-- One account was enrolled and passed a change; the other has changed its password once before. -/
def short : List (ℕ × Entry) :=
  [(9, .pass 5 (.inl 0) false), (8, .offer (.inl 0)), (5, .store 4), (4, .offer (.inr [])), (4, .era), (2, .named)]
def long : List (ℕ × Entry) :=
  [(15, .pass 13 (.inl 0) false), (14, .offer (.inl 0)), (13, .store 12), (12, .renewed), (12, .offer (.inr [1])), (12, .era),
    (11, .pass 7 (.inr [1]) false), (10, .offer (.inr [1])), (7, .store 6), (6, .offer (.inr [])), (6, .era), (3, .named)]

theorem histories_level {p p' : Bytes} (h : p.length < 2 ^ 20) (h' : p'.length < 2 ^ 20) :
    Book.shows ⟨[p], short⟩ (allBut 16 p p') = Book.shows ⟨[p'], long⟩ (allBut 16 p p') :=
  level h h' (by simp [short]) (by simp [long]) rfl fun _ e => (Option.some.inj e).symm

/-- The class of all steps tells them apart, and the later class shows a lost or replaced record, a check without one and a move. -/
theorem items_show (p : Bytes) (m : Mode) :
    Book.shows ⟨[p], short⟩ { m with since := 0 } ≠ Book.shows ⟨[p], long⟩ { m with since := 0 } ∧
    ∀ e ∈ [Entry.lose, .store 4, .unknown, .pass 5 (.inl 0) true],
      Book.shows ⟨[p], short⟩ { m with since := 16 } ≠ Book.shows ⟨[p], (10, e) :: short⟩ { m with since := 16 } := by
  refine ⟨fun e => (nomatch congrArg (·.recent.length) e), ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨fun e => (nomatch congrArg (·.notes.record) e), fun e => (nomatch congrArg (·.notes.base) e),
    fun e => (nomatch congrArg (·.notes.unknown) e), fun e => nomatch congrArg (·.notes.moves) e⟩

/-- A later class admits the renewal that ends a change and refuses the one that ends a move, which would show the handle
(`move_links`) and lose as in `handle_loses`. -/
theorem move_barred (p : Bytes) (m : Mode) : let m := { m with since := 16 }
    m.admits (Book.shows ⟨[p], short⟩ m) .renew ∧
    ¬m.admits (Book.shows ⟨[p], (10, .pass 5 (.inl 0) true) :: short⟩ m) .renew :=
  ⟨⟨.inr nofun, nofun⟩, fun h => (h.2 rfl).elim nofun nofun⟩

/-- A password in sight shows whether it is the one to set. -/
theorem try_shows {p p' : Bytes} (h : p ≠ p') {m : Mode} (t : .inr p ∈ m.tried) (s : .inl 0 ∈ m.set) (l l') :
    Book.shows ⟨[p], l⟩ m ≠ Book.shows ⟨[p'], l'⟩ m := fun e => by
  have := congrFun₂ (congrArg Shown.same e) (.inr p) (.inl 0)
  simp [Book.shows, Book.read, Mode.offered, t, s, h] at this

end Sylvanite.Pw.Account.Wit

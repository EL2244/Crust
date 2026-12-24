import Common.Tools.Calls
/-! # Counting the calls of code with a state

Tools for counts of calls (`Prog.Calls`) of code written in `StateT σ (Prog Q R)`. `Moves o c n` says that from every
state the code `c` makes at most `n` calls that `o` marks. Binds add counts, maps keep them, a call counts by its mark, a
draw counts nothing, and a loop of code that makes no marked call makes none.

A proof that code makes no marked call runs `repeat' first` over these rules and the leaves of the code at hand:
binds, maps, branches, loops, `intro`, `split` and `dsimp only`. -/
noncomputable section
namespace Freshet.Dealing.Count
open Common Classical

variable {σ Q α β γ δ : Type} {R : Q → Type} {o o' : Q → Bool}

/-! ## Programs with no marked call -/
theorem calls0_bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : p.Calls o 0) (hf : ∀ x, (f x).Calls o 0) :
    (p >>= f).Calls o 0 := hp.bind hf
theorem calls0_map {p : Prog Q R α} {f : α → β} (hp : p.Calls o 0) : (f <$> p).Calls o 0 := Prog.Calls.map hp
theorem calls0_ite {c : Prop} [Decidable c] {p p' : Prog Q R α} (h : p.Calls o 0) (h' : p'.Calls o 0) :
    (if c then p else p').Calls o 0 := by split <;> assumption
theorem calls0_dite {c : Prop} [Decidable c] {p : c → Prog Q R α} {p' : ¬c → Prog Q R α} (h : ∀ hc, (p hc).Calls o 0)
    (h' : ∀ hc, (p' hc).Calls o 0) : (dite c p p').Calls o 0 := by split; exacts [h _, h' _]
theorem calls0_each {n : ℕ} {f : Fin n → Prog Q R α} (hf : ∀ i, (f i).Calls o 0) : (each n f).Calls o 0 := by
  simpa using Prog.Calls.each hf


/-! ## Code with a state -/
/-- From every state, the code `c` makes at most `n` calls that `o` marks. -/
structure Moves (o : Q → Bool) (c : StateT σ (Prog Q R) α) (n : ℕ) : Prop where
  out : ∀ s, (c.run s).Calls o n

namespace Moves
variable {c : StateT σ (Prog Q R) α} {f : α → StateT σ (Prog Q R) β} {a b n : ℕ}
theorem mono (h : Moves o c a) (l : a ≤ b) : Moves o c b := ⟨fun s => (h.out s).mono l⟩
/-- A smaller mark counts fewer calls. -/
theorem of_le (ho : ∀ x, o x → o' x) (h : Moves o' c n) : Moves o c n := ⟨fun s => (h.out s).of_le ho⟩
/-- Code that makes no call of a larger mark makes none of a smaller one, under any bound. -/
theorem quiet (h : Moves o' c 0) (ho : ∀ x, o x → o' x) (n : ℕ) : Moves o c n := (h.of_le ho).mono (Nat.zero_le _)
theorem fn {g : σ → Prog Q R (α × σ)} (h : ∀ s, (g s).Calls o n) : Moves o (g : StateT σ (Prog Q R) α) n := ⟨h⟩
theorem pure (x : α) (n : ℕ) : Moves o (Pure.pure x : StateT σ (Prog Q R) α) n := ⟨fun _ => Prog.Calls.pure _ _⟩
theorem bind (h : Moves o c a) (hf : ∀ x, Moves o (f x) b) : Moves o (c >>= f) (a + b) :=
  ⟨fun s => (h.out s).bind fun r => (hf r.1).out r.2⟩
theorem bind0 (h : Moves o c 0) (hf : ∀ x, Moves o (f x) n) : Moves o (c >>= f) n := (h.bind hf).mono (by omega)
theorem bindL (h : Moves o c n) (hf : ∀ x, Moves o (f x) 0) : Moves o (c >>= f) n := h.bind hf
theorem map {g : α → β} (h : Moves o c n) : Moves o (g <$> c) n := by
  rw [← bind_pure_comp]; exact h.bindL fun _ => pure ..
theorem ite {c : Prop} [Decidable c] {x y : StateT σ (Prog Q R) α} (h : Moves o x n) (h' : Moves o y n) :
    Moves o (if c then x else y) n := by split <;> assumption
theorem dite {c : Prop} [Decidable c] {x : c → StateT σ (Prog Q R) α} {y : ¬c → StateT σ (Prog Q R) α}
    (h : ∀ hc, Moves o (x hc) n) (h' : ∀ hc, Moves o (y hc) n) : Moves o (dite c x y) n := by split; exacts [h _, h' _]
theorem get (n : ℕ) : Moves o (MonadState.get : StateT σ (Prog Q R) σ) n := ⟨fun _ => Prog.Calls.pure _ _⟩
theorem set (s : σ) (n : ℕ) : Moves o (MonadState.set s : StateT σ (Prog Q R) PUnit) n := ⟨fun _ => Prog.Calls.pure _ _⟩
theorem modify (g : σ → σ) (n : ℕ) : Moves o (_root_.modify g : StateT σ (Prog Q R) PUnit) n :=
  ⟨fun _ => Prog.Calls.pure _ _⟩
theorem lift {p : Prog Q R α} (h : p.Calls o n) : Moves o (StateT.lift p : StateT σ (Prog Q R) α) n :=
  ⟨fun _ => h.bind_le (fun _ => Prog.Calls.pure _ 0) (by omega)⟩
theorem sample (p : PMF α) (n : ℕ) : Moves o (StateT.lift (Common.sample p) : StateT σ (Prog Q R) α) n :=
  lift (Prog.Calls.sample _ _)
theorem call (x : Q) : Moves o (StateT.lift (Common.call x) : StateT σ (Prog Q R) (R x)) (o x).toNat :=
  lift (Prog.Calls.call x)
/-- A loop whose steps make no marked call makes none. -/
theorem forM {l : List γ} {g : γ → StateT σ (Prog Q R) PUnit} (h : ∀ x, Moves o (g x) 0) : Moves o (l.forM g) n := by
  induction l with
  | nil => exact pure ..
  | cons x l ih => exact bind0 (h x) fun _ => ih
/-- A loop costs the count of a step for each step. -/
theorem forN {l : List γ} {g : γ → StateT σ (Prog Q R) PUnit} (h : ∀ x, Moves o (g x) n) :
    Moves o (l.forM g) (l.length * n) := by
  induction l with
  | nil => exact pure ..
  | cons x l ih => exact (bind (h x) fun _ => ih).mono (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem foldlM {l : List γ} {g : δ → γ → StateT σ (Prog Q R) δ} (init : δ) (h : ∀ d x, Moves o (g d x) 0) :
    Moves o (l.foldlM g init) n := by
  induction l generalizing init with
  | nil => exact pure ..
  | cons x l ih => exact bind0 (h init x) fun d => ih d
theorem mapM {l : List γ} {g : γ → StateT σ (Prog Q R) δ} (h : ∀ x, Moves o (g x) 0) : Moves o (l.mapM g) n := by
  induction l generalizing n with
  | nil => exact pure ..
  | cons x l ih => rw [List.mapM_cons]; exact bind0 (h x) fun _ => bind0 ih fun _ => pure ..
/-- `μ = H(H(pk) ‖ M')` makes two calls of the hash. -/
theorem digest {hash : Bytes → StateT σ (Prog Q R) Out} {k : ℕ} (hh : ∀ x, Moves o (hash x) k) (pk : PK) (m : Bytes) :
    Moves o (Common.digest hash pk m) (2 * k) :=
  ((hh _).bind fun _ => (hh _).bindL fun _ => pure ..).mono (by omega)
/-- The commitment hash and the challenge make two calls of the hash. -/
theorem challengeOf {hash : Bytes → StateT σ (Prog Q R) Out} {k : ℕ} (hh : ∀ x, Moves o (hash x) k) (mu : Bytes)
    (w1 : Vec 6 (ZMod 16)) : Moves o (Common.challengeOf hash mu w1) (2 * k) :=
  ((hh _).bind fun _ => (hh _).bindL fun _ => pure ..).mono (by omega)
end Moves

end Freshet.Dealing.Count

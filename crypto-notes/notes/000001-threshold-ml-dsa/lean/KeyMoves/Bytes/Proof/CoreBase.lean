import KeyMoves.Bytes.Proof.Joint
import KeyMoves.Bytes.Proof.HopsObeys

/-! # Hosts between the ideal KEM and the namer, and static counts -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open scoped ENNReal
open GyreHelped.Links.Kem (Ask)

section
variable {Q α β : Type} {R : Q → Type}
/-- The program draws nothing, makes calls that meet `ok` only, and spends at most `n` on each path. -/
def Flat (ok : Q → Prop) (c : Q → ℕ) : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw .., _ => False
  | .ask x k, n => ok x ∧ c x ≤ n ∧ ∀ r, Flat ok c (k r) (n - c x)
variable {ok : Q → Prop} {c : Q → ℕ} {p : Prog Q R α} {n m : ℕ}
theorem Flat.mono (h : Flat ok c p n) (le : n ≤ m) : Flat ok c p m := by
  induction p generalizing n m with
  | ret a => trivial
  | draw => exact h
  | ask x k ih => exact ⟨h.1, h.2.1.trans le, fun r => ih r (h.2.2 r) (Nat.sub_le_sub_right le _)⟩
theorem Flat.bind {f : α → Prog Q R β} (h : Flat ok c p n) (hf : ∀ a, Flat ok c (f a) m) : Flat ok c (p >>= f) (n + m) := by
  induction p generalizing n with
  | ret a => exact (hf a).mono (Nat.le_add_left ..)
  | draw => exact h
  | ask x k ih => exact ⟨h.1, h.2.1.trans (Nat.le_add_right ..), fun r => (ih r (h.2.2 r)).mono (by have := h.2.1; omega)⟩
theorem Flat.noDraw (h : Flat ok c p n) : NoDraw p := by
  induction p generalizing n with
  | ret a => trivial
  | draw => exact h
  | ask x k ih => exact fun r => ih r (h.2.2 r)
theorem Flat.spent (h : Flat ok c p n) : p.Spent c n := by
  induction p generalizing n with
  | ret a => trivial
  | draw => exact h.elim
  | ask x k ih => exact ⟨h.2.1, fun r => ih r (h.2.2 r)⟩
theorem Flat.calls {o : Q → Bool} (h : Flat ok c p n) (i : ∀ x, ok x → (o x).toNat = c x) : p.Calls o n := by
  induction p generalizing n with
  | ret a => trivial
  | draw => exact h.elim
  | ask x k ih => exact ⟨i x h.1 ▸ h.2.1, fun r => i x h.1 ▸ ih r (h.2.2 r)⟩
/-- A program with one choice for each draw of another. -/
inductive Sub : Prog Q R α → Prog Q R α → Prop
  | ret (a) : Sub (.ret a) (.ret a)
  | draw {γ : Type} {l : PMF γ} {k : γ → Prog Q R α} {p} (b) : Sub p (k b) → Sub p (.draw l k)
  | ask {x} {k k' : R x → Prog Q R α} : (∀ r, Sub (k r) (k' r)) → Sub (.ask x k) (.ask x k')
end

variable {T : Sorts} {F : Frame T} {α σ : Type}
abbrev first (T : Sorts) : Held T := (({}, {}), 0)
/-- The world with the calls ahead of each act. -/
def longer (P : Public) (view : σ → State (On T)) (f : (ℕ → T.V) → Act (On T) → Proofs → σ → Code F (List (Val (On T)) × List ℕ × σ)) (m : @Move T)
    (z : σ × (ℕ → T.V)) : Prog (Call F) Call.Ans (@Answer T × σ × (ℕ → T.V)) := match m with
  | .act x _ => if Wire x then ahead P (view z.1) x >>= fun _ => world f m z else world f m z
  | _ => world f m z
def untell : (c : Told F) → Prog (Call F) Call.Ans c.Ans | .inl c => call c | .inr _ => pure ()

/-- Coins and a uniform secret for each slot. -/
abbrev Caps (F : Frame T) := F.Slot → F.suite.Coins × GyreHelped.Links.Key
variable (keys : Keys F) (links : Links F)
def ctOf (t : Caps F) (x : F.Slot) : ℕ := (F.suite.enc (keys x.host).1 (t x).1).1
/-- The ideal KEM on fixed draws. -/
def idealKem (t : Caps F) : (a : Ask F.suite.capsule (Fin F.n) F.Slot) → a.Reply
  | .link x => (ctOf keys t x, (t ((GyreHelped.Links.Kem.owner (κ := F.suite.capsule) Frame.Slot.host (ctOf keys t) x.host (ctOf keys t x)).getD x)).2)
  | .open k c => (GyreHelped.Links.Kem.owner (κ := F.suite.capsule) Frame.Slot.host (ctOf keys t) k c).elim (F.suite.dec (keys k).2 c) fun x => (t x).2
def eagerHost (t : Caps F) : (c : Call F) → Sigs × Tbl F × Unit → PMF (c.Ans × Sigs × Tbl F × Unit) :=
  answers (pub keys links) true (fun _ => none) (fun a u => .pure (idealKem keys t a, u)) fun _ p d u => (signOf links p d).map (·, u)
/-- The mean of a test of the result, with the ideal KEM and strict signatures. -/
def eager (p : Prog (Call F) Call.Ans α) (φ : α → ℝ≥0∞) : ℝ≥0∞ :=
  mean (unif (Caps F)) fun t => mean (lawWith (eagerHost keys links t) p (start F)) fun r => φ r.1

abbrev Read (F : Frame T) := F.Slot → Option (ℕ × GyreHelped.Links.Key)
/-- The secret under a ciphertext: that of a slot that was read, or else the decapsulation. -/
def openRead (l : Read F) (p : Fin F.n) (c : ℕ) : GyreHelped.Links.Key :=
  if h : ∃ x a, x.host = p ∧ l x = some (c, a) then h.choose_spec.choose else F.suite.dec (keys p).2 c
variable (G : Scene F)
/-- The oracles where a slot is drawn at its first read. -/
def lazyHost : (c : Call F) → List (Place × ℕ) × Tbl F × Read F → PMF (c.Ans × List (Place × ℕ) × Tbl F × Read F)
  | .val z, u => (ro (Table.law F) (.inl z) u.2.1).map fun r => (r.1, u.1, r.2, u.2.2)
  | .str o, u => (ro (Table.law F) (.inr (.inl o)) u.2.1).map fun r => (r.1, u.1, r.2, u.2.2)
  | .coins p K j n, u => (ro (Table.law F) (.inr (.inr (p, K, j, n))) u.2.1).map fun r => (r.1, u.1, r.2, u.2.2)
  | .kem (.link x), u => match u.2.2 x with
    | some a => .pure (a, u)
    | none => (unif (F.suite.Coins × GyreHelped.Links.Key)).map fun y => let a := ((F.suite.enc (G.keys x.host).1 y.1).1, y.2)
        (a, u.1, u.2.1, update u.2.2 x (some a))
  | .kem (.open p c), u => .pure (openRead G.keys u.2.2 p c, u)
  | .opens _, u => .pure (none, u)
  | .sign p d, u => (G.signLaw p d).map fun s => (s, (p, d) :: u.1, u.2)
  | .check vk d s, u => .pure (G.strict u.1 vk d s, u)
def lazily (p : Prog (Call F) Call.Ans α) (φ : α → ℝ≥0∞) : ℝ≥0∞ := mean (lawWith (lazyHost G) p ([], fun _ => none, fun _ => none)) fun r => φ r.1
def Beg.marks (o : Act (On T) → Bool) : Beg T → Bool | .act x => o x | _ => false

end KeyMoves.Bytes

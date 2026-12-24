import Proof.Dsa.Keys
import Proof.Top.Xof
import Proof.Top.Trunk
/-! # The symbolic values (atoms) of the tree checker for ML-DSA -/
namespace PQ.Dsa
open Spec Spec.Dsa Math.Dsa Top
open Spec.Keccak (little)
variable [π : Perm]

inductive Op where
  | pre (kind n : Nat) | cnt (kind n : Nat) | offs (n : Nat) | chal (n : Nat) | any | len
  | rows | inr | com (c : Nat) | rej (c : Nat) | tailw (c : Nat) | link | good | turn (c : Nat)
  deriving DecidableEq

inductive X where
  | call (tag : List Nat) (args : List Arg)
  | fact (op : Op) (xs : List Str) (ws : List Nat)
  deriving DecidableEq

def room (kind : Nat) : Nat := if kind = 0 then 1024 else 256
def tailWord (v : Nat) : Nat := v % 65536 + 0x1f0000

def Rejected (P : Params) (sk μ ρ : Bytes) (κ : Nat) : Prop :=
  P.l ∣ κ ∧ ∀ A, expandA P (part sk 0 32) = some A → ∀ m, m * P.l < κ →
    attempt P (skDecode P sk) A μ ρ (m * P.l) = some none ∧ FullC P (commitHash P A μ ρ (m * P.l))

def Op.Mean (T : Target) (P : Params) (v w : List Bytes) (b : Bytes) : Op → Prop
  | .pre kind n => b.length = room kind ∧ Begins kind b (firsts kind v[0]! n)
  | .cnt kind n => b = word (firsts kind v[0]! n).length
  | .offs n => b.length = 128 ∧ ∀ os, Math.Dsa.challenge P.τ (take (shake256 v[0]!) n) = some os → offsetsOf P.τ b = os
  | .chal n => (Math.Dsa.challenge P.τ (take (shake256 v[0]!) n)).isSome
  | .any => True
  | .len => little v[0]! = w[0]!.length
  | .rows => Entries P (part v[0]! 0 32) v
  | .inr => InRange P v[0]!
  | .com c => ∃ m : Committed T P 0 v[0]! v[1]! v[2]! (little v[3]! + c), v[4]! = H (v[1]! ++ glued P.k m.w1) (P.lam / 4) ∧
      (∀ j < P.l, v[5 + j]! = m.mask j) ∧ ∀ i < P.k, v[5 + P.l + i]! = m.w1 i ∧ v[5 + P.l + P.k + i]! = m.low i
  | .rej c => Rejected P v[0]! v[1]! v[2]! (little v[3]! + c)
  | .tailw c => b = word (tailWord (little v[0]! + c))
  | .link => little v[1]! = little v[0]! * P.l ∧ little v[0]! ≤ 1024 ∧ little v[1]! < 8192
  | .good => ∀ A, expandA P (part v[0]! 0 32) = some A →
      signLoop P (skDecode P v[0]!) A v[1]! v[2]! 0 = some (v[3]! ++ packHints P.ω (masks P.k v[4]!))
  | .turn c => v[2]! = H (part v[0]! 32 32 ++ v[5]! ++ v[1]!) 64 ∧ (∀ x t, w = [x, t] → v[1]! = mu (part v[0]! 64 64) x t ∧ x.length < 256) ∧
      (InRange P v[0]! ∧ FullA P (part v[0]! 0 32)) ∧
      Rejected P v[0]! v[1]! v[2]! (little v[3]! + c) ∧ little v[3]! + c < 1024 * P.l ∧
      ∃ A, expandA P (part v[0]! 0 32) = some A ∧ commitHash P A v[1]! v[2]! (little v[3]! + c) = v[4]!

def argBelow (k : Nat) : Arg → Bool
  | .part l => l.below k
  | .whole a => Nat.blt a k
  | .at l ix _ _ => l.below k && ix.below k

def X.below : X → Nat → Bool
  | .call _ args, k => args.all (argBelow k)
  | .fact _ xs ws, k => xs.all (·.below k) && ws.all (Nat.blt · k)

def vals (τ : List Bytes) (xs : List Str) : List Bytes := xs.map (·.bytes τ)

def X.Sat (T : Target) (P : Params) (M : List Nat → Meaning) : X → List Bytes → Bytes → Prop
  | .call tag args, τ, b => ∃ i o, Args τ args i ∧ (M tag).post i o ∧ o.map (·.length) = (M tag).sig.outSizes ∧ b = o.flatten
  | .fact op xs ws, τ, b => op.Mean T P (vals τ xs) (ws.map (τ.getD · [])) b

variable {τ ρ : List Bytes}

variable {π}

theorem mt_iff {l : Str} {b} (h : l.below τ.length = true) : Mt (τ ++ ρ) l b ↔ Mt τ l b :=
  ⟨fun m => ⟨h, Str.opt_mono h ▸ m.fit⟩, fun m => m.mono ρ⟩

theorem arg_iff {a : Arg} {b} (h : argBelow τ.length a = true) : a.Is (τ ++ ρ) b ↔ a.Is τ b := by
  cases a with
  | part l => exact mt_iff h
  | whole a =>
    have : a < τ.length := by simpa [argBelow] using h
    simp only [Arg.Is, getD_old this, this, true_and, List.length_append, and_iff_right_iff_imp]; omega
  | «at» l ix k n =>
    simp only [argBelow, Bool.and_eq_true] at h
    simp only [Arg.Is, mt_iff h.1, Str.nat_mono h.2, h.2, Str.below_le (show τ.length ≤ (τ ++ ρ).length by simp) h.2]

theorem args_iff : ∀ {a : List Arg} {i}, a.all (argBelow τ.length) = true → (Args (τ ++ ρ) a i ↔ Args τ a i)
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => .rfl
  | _ :: _, _ :: _, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h; exact and_congr (arg_iff h.1) (args_iff h.2)

theorem args_below : ∀ {a : List Arg} {i}, Args τ a i → a.all (argBelow τ.length) = true
  | [], _, _ => rfl
  | a :: _, _ :: _, h => by
    rw [List.all_cons, args_below h.2, Bool.and_true]
    cases a with
    | part => exact h.1.below
    | whole => simpa [argBelow] using h.1.1
    | «at» => obtain ⟨x, _, _, m, _⟩ := h.1; simp [argBelow, x, m.below]

theorem vals_mono {xs : List Str} (h : xs.all (·.below τ.length) = true) : vals (τ ++ ρ) xs = vals τ xs :=
  List.map_congr_left fun x hx => Str.bytes_mono (List.all_eq_true.1 h x hx)

variable [π]

def sem (T : Target) (P : Params) (M : List Nat → Meaning) : Sem X where
  below := X.below
  Sat := X.Sat T P M
  le {n k k'} h b := by
    cases n <;> simp only [X.below, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at b ⊢
    · intro a ha; have := b a ha
      cases a <;> simp only [argBelow, Bool.and_eq_true, Nat.blt_eq] at this ⊢
      · exact Str.below_le h this
      · omega
      · exact ⟨Str.below_le h this.1, Str.below_le h this.2⟩
    · exact ⟨fun x hx => Str.below_le h (b.1 x hx), fun x hx => Nat.lt_of_lt_of_le (b.2 x hx) h⟩
  mono {n τ} ρ b h := by
    cases n with
    | call => simp only [X.Sat, args_iff h]
    | fact op xs ws =>
      simp only [X.below, Bool.and_eq_true] at h
      simp only [X.Sat, vals_mono h.1]
      rw [List.map_congr_left fun a ha => getD_old (by simpa using List.all_eq_true.1 h.2 a ha) ρ]

abbrev N := KN ⊕ X
abbrev S := St N

/-! ## Lookups -/

def atomOf : Str → Nat
  | .seg s :: _ => s.a
  | _ => 0

/-- Result j of the call that is atom a. -/
def outAt (sizes : List Nat) (a j : Nat) : Str := [.seg ⟨a, (sizes.take j).sum, sizes.getD j 0⟩]

def callAt (s : S) (a : Nat) (tag : List Nat) : Option (List Arg) :=
  match s.ext a with
  | some (.inr (.call t args)) => if t = tag then some args else none
  | _ => none

/-- x is the first n bytes of an atom with a fact. -/
def factOf (s : S) (x : Str) (n : Nat) : Option (Op × List Str) :=
  match s.ext (atomOf x) with
  | some (.inr (.fact op xs [])) => if x = atom (atomOf x) n then some (op, xs) else none
  | _ => none

def knows (s : S) (op : Op) (xs : List Str) : Bool := look (.sat (.inr (.fact op xs []))) s.known == some true

def learn (s : S) (op : Op) (xs : List Str) : S := { s with known := (.sat (.inr (.fact op xs [])), true) :: s.known }

/-- The first known fact that f accepts. -/
def recall {α : Type} (s : S) (f : Op → List Str → Option α) : Option α :=
  s.known.findSome? fun
    | (.sat (.inr (.fact op xs [])), true) => f op xs
    | _ => none

def const (v n : Nat) : Str := [.const v n]
def sub (x : Str) (o n : Nat) : Str := (x.part o n).norm
def strAt (l : List Str) (j : Nat) : Str := l.getD j []

variable {T P M} {s : S}

abbrev Ok (T P M) (τ : List Bytes) (s : S) := Inv (sem T P M).sponge τ s

variable {π}

theorem bytes_seg {a lo n : Nat} (h : lo + n ≤ (τ.getD a []).length) : Str.bytes τ [.seg ⟨a, lo, n⟩] = part (τ.getD a []) lo n := by
  have e : Str.bytes τ [.seg ⟨a, lo, n⟩] = (List.range n).map fun i => (τ.getD a []).getD (lo + i) 0 :=
    List.map_congr_left fun i hi => by simp [Str.byte, Piece.len, Piece.byte, show i < n by simpa [Str.len, Piece.len] using hi]
  rw [e]
  generalize τ.getD a [] = b at h
  refine List.ext_getElem (by simp [part]; omega) fun i h1 h2 => ?_
  have : i < n := by simpa using h1
  simp [part, List.getElem?_eq_getElem (show lo + i < b.length by omega)]

theorem part_flatten : ∀ (o : List Bytes) (j : Nat), part o.flatten ((o.map (·.length)).take j).sum ((o.map (·.length)).getD j 0) = o[j]! ∧
    ((o.map (·.length)).take j).sum + (o.map (·.length)).getD j 0 ≤ o.flatten.length
  | [], _ => by simp [part]; rfl
  | x :: r, 0 => by simp [part]
  | x :: r, j + 1 => by
    have := part_flatten r j
    simp only [List.map_cons, List.take_succ_cons, List.sum_cons, List.getD_cons_succ, List.flatten_cons, List.getElem!_cons_succ,
      List.length_append, part] at this ⊢
    exact ⟨by rw [← List.drop_drop, List.drop_left, this.1], by omega⟩

theorem callAt_ok (h : Ok T P M τ s) {a tag args} (e : callAt s a tag = some args) : a < τ.length ∧
    ∃ i o, Args τ args i ∧ (M tag).post i o ∧ o.map (·.length) = (M tag).sig.outSizes ∧
      ∀ j, (outAt (M tag).sig.outSizes a j).bytes τ = o[j]! := by
  unfold callAt at e
  split at e
  · split at e <;> cases e
    obtain ⟨l, _, i, o, x, y, z, w⟩ := h.ext ‹_›
    subst_vars
    exact ⟨l, i, o, x, y, z, fun j => by rw [outAt, ← z, bytes_seg (w ▸ (part_flatten o j).2), w, (part_flatten o j).1]⟩
  · cases e

theorem factOf_ok (h : Ok T P M τ s) {x n op xs} (e : factOf s x n = some (op, xs)) :
    ∃ b, op.Mean T P (vals τ xs) [] b ∧ xs.all (·.below τ.length) = true ∧ x.below τ.length = true ∧ (b.length = n → x.bytes τ = b) := by
  unfold factOf at e
  split at e
  · split at e <;> cases e
    obtain ⟨l, b, k⟩ := h.ext ‹_›
    have q : x = atom (atomOf x) n := ‹_›
    generalize atomOf x = a at *
    subst q
    refine ⟨_, k, by simpa [Sem.sponge, sem, X.below] using b, by simp [atom, Str.below, l], fun le => ?_⟩
    rw [atom, bytes_seg (by omega), part, List.drop_zero, List.take_of_length_le (by omega)]
  · cases e

theorem known_ok (h : Ok T P M τ s) {op xs} (e : (Cond.sat (.inr (.fact op xs [])), true) ∈ s.known) :
    op.Mean T P (vals τ xs) [] [] ∧ xs.all (·.below τ.length) = true :=
  ⟨(h.known _ e).2.2 rfl, by simpa [Cond.under, Sem.sponge, sem, X.below] using (h.known _ e).1⟩

theorem knows_ok (h : Ok T P M τ s) {op xs} (e : knows s op xs = true) : op.Mean T P (vals τ xs) [] [] :=
  (h.known.look (eq_of_beq e)).2 rfl

theorem recall_ok (h : Ok T P M τ s) {α : Type} {f : Op → List Str → Option α} {r} (e : recall s f = some r) :
    ∃ op xs, f op xs = some r ∧ op.Mean T P (vals τ xs) [] [] ∧ xs.all (·.below τ.length) = true := by
  obtain ⟨c, hc, e⟩ := List.exists_of_findSome?_eq_some e
  split at e
  · exact ⟨_, _, e, known_ok h hc⟩
  · cases e

theorem learn_ok (h : Ok T P M τ s) {op xs} (b : xs.all (·.below τ.length) = true) (m : op.Mean T P (vals τ xs) [] []) :
    Ok T P M τ (learn s op xs) :=
  ⟨h.n, h.tab, fun e he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨by simpa [Cond.under, Sem.sponge, sem, X.below] using b, ⟨fun _ => rfl, fun _ => m⟩⟩
    · exact h.known e he⟩

theorem vals_at (xs : List Str) (j : Nat) : (vals τ xs)[j]! = (strAt xs j).bytes τ := by
  simp only [vals, strAt, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases xs[j]? <;> rfl

theorem below_at {xs : List Str} {k} (h : xs.all (·.below k) = true) (j : Nat) : (strAt xs j).below k = true := by
  simp only [strAt, List.getD_eq_getElem?_getD]
  cases e : xs[j]? with
  | none => rfl
  | some x => exact List.all_eq_true.1 h x (List.mem_of_getElem? e)

theorem bytes_norm (x : Str) : x.norm.bytes τ = x.bytes τ := by rw [Str.bytes_eq, Str.bytes_eq, Str.opt_norm]
theorem bytes_append (x y : Str) : Str.bytes τ (x ++ y) = x.bytes τ ++ y.bytes τ := by
  rw [Str.bytes_eq, Str.bytes_eq, Str.bytes_eq, Str.opt_append, List.map_append]
theorem bytes_sub (x : Str) (o n : Nat) : (sub x o n).bytes τ = part (x.bytes τ) o n := by
  rw [sub, bytes_norm, Str.bytes_eq, Str.part, Str.opt_take, Str.opt_drop, Str.bytes_eq, part, List.map_take, List.map_drop]
theorem below_sub {x : Str} {k} (h : x.below k = true) (o n : Nat) : (sub x o n).below k = true :=
  Str.below_norm (Str.below_take _ (Str.below_drop _ h))
theorem bytes_const : ∀ (n v : Nat), (const v n).bytes τ = integerToBytes v n := fun n v =>
  eq_of_little (by simp [const, Str.bytes, Str.len, Piece.len]) (by
    rw [little_integerToBytes, ← Str.nat, const, nat_const, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul])
theorem bytes_flat (n : Nat) (f : Nat → Str) : Str.bytes τ ((List.range n).flatMap f) = glued n fun i => (f i).bytes τ := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [glued] at ih ⊢; simp only [List.range_succ, List.flatMap_append, bytes_append, ih, List.flatMap_singleton]

/-- The arguments begin with these strings. -/
theorem args_front : ∀ {xs : List Str} {r i}, Args τ (xs.map .part ++ r) i → xs.all Str.solid = true →
    ∃ i', i = vals τ xs ++ i' ∧ Args τ r i'
  | [], _, _, h, _ => ⟨_, rfl, h⟩
  | x :: xs, _, b :: i, h, s => by
    simp only [List.all_cons, Bool.and_eq_true] at s
    obtain ⟨i', e, k⟩ := args_front h.2 s.2
    exact ⟨i', by rw [e, Mt.eq h.1 s.1]; rfl, k⟩

end PQ.Dsa

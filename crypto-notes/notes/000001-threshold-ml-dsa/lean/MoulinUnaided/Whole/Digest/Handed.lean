import MoulinUnaided.Whole.Digest.Lines
import MoulinUnaided.Whole.Digest.Seeded
/-! # Parts of the game that the adversary may end

This module runs one part of the security game for each place `x` in `Fin (n + 1)`. Part `x` covers the keys whose
first honest party stands at place `x`, and `route` assigns each key generation to a part. Each part runs the protocol
layer on top of its own game below, given by `Λ`. A `free` call carries a query to the game below, and it always goes
to part 0. Beyond the protocol, the adversary may end any part and then receives that part's state in the game below. -/
open _root_.Common Moulin.Engine MoulinUnaided.Whole.DigestLayer.Seeded
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Handed
open Classical Finset MoulinUnaided.Whole.Pairwise
open _root_.Common (ofCoins Two)
open MoulinUnaided.Whole.DigestLayer.Lines (Many Reach on Holds Cross wide widen apart Shares)
open _root_.Common (Game Layer Nothing onBelow)
variable {G : Setup} {It Pad Share Long P σ σ₀ I Q α κ : Type} {R : Q → Type} {n : ℕ}
  [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long]

variable (B : Stack G It Pad Share Long σ₀ R)

variable (A : P → Codes G It Pad Share Long) (Y : Seeded.Says G It) (nb : ℕ) (route : ℕ → ℕ → Option (Fin (n + 1))) (Λ : Many n R α) (S : ∀ x, Reach B (Λ.σ x))
/-- The calls that the adversary makes. `pass` gives a turn to part `x`, and `book` reads the book and view of part `x`.
`free` sends a query to the game below through part 0. It counts as an oracle call only if `B` marks the query as
free. `drop` ends part `x` and returns its state in the game below. -/
inductive Call (B : Stack G It Pad Share Long σ₀ R) (Λ : Many n R α)
  | pass (x : Fin (n + 1)) (y : Seeded.Turn G It B.Other) (off : Dealt) | book (x : Fin (n + 1)) | free (y : Q)
  | drop (x : Fin (n + 1))
/-- The reply type of each call. A `pass` returns an optional output, the book and the progress of the turn. A `book`
returns the book and the view, a `free` call returns an optional oracle answer, and a `drop` returns the state of the
part in the game below. -/
abbrev Call.Reply : Call B Λ → Type
  | .pass .. => (Option B.Out × Seeded.Book G It) × Done (chained G It Pad Share Long) | .book _ => Seeded.Book G It × View G It
  | .free y => Option (R y) | .drop x => Λ.σ x
/-- A call is an oracle call if it is a `free` call that `B` marks as free. No other call is an oracle call. -/
def Call.isOra : Call B Λ → Bool | .free y => B.free y | _ => false
/-- The state over all parts. `born` lists the committees on which a key generation has started, oldest first. `ended`
holds the parts that have ended, and `lines` holds the book and the state below of each part. -/
structure All (G : Setup) (It : Type) (Λ : Many n R α) where
  (born : List ℕ) (ended : Finset (Fin (n + 1))) (lines : (x : Fin (n + 1)) → Seeded.Book G It × Λ.σ x)
/-- Part `x` accepts turn `y` if `x` has not ended and one more condition holds. If `y` starts a key generation on
committee `ρ`, `route` must send the position of `ρ` in `born`, together with `ρ`, to `x`. If `y` starts any other
task, no other part may hold the stored share that `name` names. All other turns need only the first condition. -/
def Admits (p : P) (s : All G It Λ) (x : Fin (n + 1)) (y : Seeded.Turn G It B.Other) : Prop := x ∉ s.ended ∧ match y with
  | .start _ t name => match t.kind with
    | .make ρ => route (s.born.idxOf ρ) ρ = some x
    | _ => ∀ x' ≠ x, ¬ Holds B A p (s.lines x').1.1 name.1
  | _ => True
/-- The list of committees after turn `y` has had result `d`. If `y` starts a key generation on committee `ρ` and `d`
reports that it started, `ρ` is appended unless `l` already contains it. -/
def births {T : Kinds} (l : List ℕ) : Seeded.Turn G It B.Other → Done T → List ℕ
  | .start _ ⟨.make ρ⟩ _, .started => if ρ ∈ l then l else l ++ [ρ]
  | _, _ => l
/-- Serves one call, and `serve` answers the calls that each part makes to its game below. A `pass` that the target part
does not accept returns no output and leaves the state unchanged. A `book` of an ended part returns its book with an
empty view, a `free` call goes to part 0, and a `drop` returns the part's state below and marks the part as ended. -/
def host {Q' : Type} {R' : Q' → Type} (serve : ∀ x (y : Q), Λ.σ x → Prog Q' R' (R y × Λ.σ x)) (p : P) :
    (y : Call B Λ) → All G It Λ → Prog Q' R' (y.Reply × All G It Λ) :=
  let line (x : Fin (n + 1)) (y : Seeded.Call B) (s : All G It Λ) : Prog Q' R' (y.Reply × All G It Λ) :=
    (fun r => (r.1.1, { s with lines := Function.update s.lines x (r.1.2, r.2) })) <$>
      (ofCoins (Seeded.layer (A p) B Y nb y (s.lines x).1)).serve (serve x) (s.lines x).2
  fun | .pass x y off, s => if Admits B A route Λ p s x y then
          (fun r => ((r.1.1, widen x r.1.2), { r.2 with born := births B s.born y r.1.2 })) <$> line x (.pass y off) s
        else pure (((none, (s.lines x).1), .nothing), s)
      | .book x, s => if x ∈ s.ended then pure (((s.lines x).1, ⟨[], fun _ _ => [], []⟩), s) else line x .book s
      | .free y, s => line 0 (.free y) s
      | .drop x, s => pure ((s.lines x).2, { s with ended := insert x s.ended })
/-- The layer over all parts. It starts every part with an empty book and the initial state of its game below. It serves
calls with `host`, and `last` decides the end of the game. -/
abbrev atop (last : P → α → All G It Λ → Prog (Empty ⊕ Λ.Z) (Two Nothing Λ.V) Bool) :
    Layer (P × Unit) (Call.Reply B Λ) α P Nothing Bool where
  σ := P × All G It Λ
  Z := Λ.Z
  V := Λ.V
  ν := Λ.ν
  first p := pure ((p, ()), p, ⟨[], ∅, fun x => ((.empty, fun _ => []), Λ.init x)⟩)
  host y s := (fun r => (r.1, s.1, r.2)) <$> host B A Y nb route Λ Λ.host s.1 y s.2
  last a s := last s.1 a s.2
/-- The adversary wins if its output wins in some part that has not ended. If `keep` is set, it also wins by winning in an
ended part. Two flags also count as wins: `Cross` over the books of all parts, and `Lost` in the book of any part. An
ended part keeps its state. -/
abbrev game (keep : Bool) := atop B A Y nb route Λ fun p a s =>
  (· || decide (Cross B A p (s.lines · |>.1.1) ∨ ∃ x, (s.lines x).1.1.Lost (A p) B)) <$>
    ((List.finRange (n + 1)).filter (keep ∨ · ∉ s.ended)).anyM fun x => Λ.last x a (s.lines x).2

/-- The network over all parts. A query names a part and either a turn for that part or nothing, and nothing ends the
part. The stored share with number `no` belongs to part `no` modulo `n + 1`, and its number within the part is `no / (n + 1)`. Runs
and tasks carry the index of their part. -/
abbrev net : Net G (chained G It Pad Share Long) (P × Unit) (Call.Reply B Λ) where
  Q := Fin (n + 1) × Option (Seeded.Turn G It B.Other)
  μ := P
  R y := y.2.elim (Λ.σ y.1) fun _ => Option B.Out × Seeded.Book G It
  free := Call.isOra B Λ
  notes i := i.1
  ring no := wide (.ofNat (n + 1) no) (B.ring (no / (n + 1)))
  aim | (x, some y), p => (fun z : Seeded.Book G It × View G It => (aim (A p) B Y z.1 z.2 y).map fun a =>
          ⟨wide x a.run, a.seat, apart x a.task, a.step⟩) <$> Coin.call (Call.book x)
      | (_, none), _ => pure none
  go | (x, some y), off, p => (·, p) <$> Coin.call (Call.pass x y off)
     | (x, none), _, p => (fun s => ((s, .nothing), p)) <$> Coin.call (Call.drop x)
/-- The view of the test of echoes (C4) and of the encryptions to one receiver, taken over all parts. An entry counts as
logged if some part logs it, and the dealt vectors that are encrypted add up over the parts. `refit` changes only the part that
the call names. -/
def sight : Sight (net B A Y Λ) (P × All G It Λ) :=
  let one (p : P) (x : Fin (n + 1)) := Seeded.sight (I := Unit) (A p) Y (on B (S x))
  { logged := fun z i e d y => ∃ x, (one z.2.1 x).logged ((), z.2.2.lines x) i e d y
    sealed := fun z d i j => ∑ x, (one z.1 x).sealed (z.2.lines x) d i j
    refit := fun | (x, some y), t, k, π, r => let o := (one r.2.1 x).refit y t k π (r.1, r.2.2.lines x)
                   (o.1, r.2.1, { r.2.2 with lines := Function.update r.2.2.lines x o.2 })
                 | (_, none), _, _, _, r => r }

variable (μ : PMF κ) (par : κ → P)
def others (ask : (z : Λ.Z) → Prog Q R (Λ.V z)) (x : Fin (n + 1)) :
    Layer ((P × Unit) × κ) (Call.Reply B Λ) α Unit R α where
  σ := P × All G It Λ
  Z := Empty
  V := Nothing
  ν z := z.elim
  first _ := (fun k => (((par k, ()), k), par k, ⟨[], ∅, fun x => ((.empty, fun _ => []), Λ.init x)⟩)) <$> sample μ
  host y s := (fun r => (r.1, s.1, r.2)) <$> host B A Y nb route Λ (fun x' q t =>
    if x' = x ∨ B.free q then (·, t) <$> call (Sum.inl q) else (Λ.host x' q t).via fun
      | .inl e => e.elim
      | .inr z => (ask z).via fun q => call (Sum.inl q)) s.1 y s.2
  last a _ := pure a

def Each (p : ∀ {G It Pad Share Long P Q α σ₀ n} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share]
    [Fintype Long] [Nonempty Long] (B : Stack G It Pad Share Long σ₀ R), (P → Codes G It Pad Share Long) → Seeded.Says G It → ℕ → (ℕ → ℕ → Option (Fin (n + 1))) →
    (Λ : Many n R α) → (∀ x, Reach B (Λ.σ x)) → Prop) : Prop :=
  ∀ (G : Setup) (It Pad Share Long P Q α σ₀ : Type) n (R : Q → Type) [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share]
    [Fintype Long] [Nonempty Long] (B : Stack G It Pad Share Long σ₀ R) (A : P → Codes G It Pad Share Long) (Y : Seeded.Says G It) nb route
    (Λ : Many n R α) (S : ∀ x, Reach B (Λ.σ x)), G.Ok → (∀ p, (A p).Ok ∧ Splits (A p) B) → Y.Ok B →
    (∀ x, ∃ Good view Has, (on B (S x)).Lawful (Λ.at x) Good view Has) → p B A Y nb route Λ S
def Passing : Prop := ∀ (G : Setup) (It Pad Share Long P Q α σ₀ κ : Type) n (R : Q → Type) [Fintype Pad] [Nonempty Pad]
  [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long] (B : Stack G It Pad Share Long σ₀ R) (A : P → Codes G It Pad Share Long)
  (Y : Seeded.Says G It) nb route (Λ : Many n R α) (μ : PMF κ) par ask x m c,
  (∀ y, (B.act y).Calls B.free 0 ∧ (B.act y).Calls (!B.free ·) m) → B.look.Calls B.free 0 → B.look.Calls (!B.free ·) m →
  (∀ x q s, ¬ B.free q → Law.Calls (fun _ => true) (Λ.host x q s) c) → (∀ z, Law.Calls B.free (ask z) 1 ∧ Law.Calls (!B.free ·) (ask z) 0) →
  let L := others B A Y nb route Λ μ par ask x
  (∃ ans, L.Reads (Call.isOra B Λ) B.free (fun _ => ()) ans id) ∧
  L.Steps (Call.isOra B Λ) (Sum.elim B.free fun _ => true) (fun _ => True) (3 * m * c) ∧
  L.Steps (Call.isOra B Λ) (onBelow (!B.free ·)) (fun _ => True) (3 * m) ∧ (net B A Y Λ).Costs 0 1
end MoulinUnaided.Whole.DigestLayer.Handed

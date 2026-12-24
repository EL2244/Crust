import OutsideTables.Proof.Wire.Plan
import MoulinTables.Proof.Wire.Locks.Rare.Tools
import MoulinCores.Proof.Counts

/-! # Boards between screens and the code of the translator

The middle board runs the code of the translator, and takes the tokens and seeds that show from cells of their own, the *keys*. It logs each value that a call
of `G` holds for a key that has not shown. The first board agrees with it until such a guess is true, a key is drawn only when it shows, and then it is a fresh
uniform value. -/
noncomputable section
namespace OutsideTables.Wire.Ties
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Blur)
open MoulinTables (Name Item Position Fp)
open scoped ENNReal
variable {p : Profile} (R : Rings p)

/-! ## Keys and cells -/
/-- The tokens `κ^P` and `κ^b` and the seeds, with their named parts, by item and helper. -/
inductive Secret (p : Profile) | tok (n : Name) (a : p.Helper) | two (n : Name) (a : p.Helper) (b : Bool) | seed (n : Name) (a : p.Helper)
abbrev Secret.Val : Secret p → Type | tok .. => R.Tok | two .. => R.K | seed .. => Word
def Secret.law : (c : Secret p) → PMF (c.Val R) | tok .. | two .. | seed .. => unif _
abbrev Guess := (c : Secret p) × c.Val R
abbrev Fine := Secret p ⊕ Cell R
abbrev Fine.Val : Fine R → Type := Two (Secret.Val R) (Cell.Val R)
def Fine.law : (c : Fine R) → PMF (c.Val R) | .inl c => c.law R | .inr c => c.law R
abbrev Code := Prog (Fine R) (Fine.Val R)
abbrev Coarse := Tab (Cell.Val R)
abbrev Cells := Tab (Fine.Val R)
/-- The keys that have shown, and the guesses at other keys. -/
structure Side where (opened : Set (Secret p) := ∅) (log : List (Guess R) := [])
variable {R}
def key (c : Secret p) : Code R (c.Val R) := call (R := Fine.Val R) (.inl c)
def up {α : Type} (q : Work R α) : Code R α := q.via fun c => call (R := Fine.Val R) (.inr c)
/-- The key that a call of `G` must hold, with its value. -/
def guess : Oracle R → Guess R
  | .commit n a e => ⟨.seed n a, e⟩ | .show n a b x => ⟨.two n a b, x⟩ | .wrap n a x => ⟨.tok n a, x⟩ | .cover n a _ x => ⟨.two n a true, x⟩
def Side.hear (S : Side R) (z : Oracle R) : Side R := if (guess z).1 ∈ S.opened then S else { S with log := guess z :: S.log }
def Side.opens (S : Side R) (U : Set (Secret p)) : Side R := { S with opened := S.opened ∪ U }
/-- The calls of `G` on told values. -/
def asked : Post R → List (Oracle R)
  | .oracle z => [z]
  | .seeds _ l e => List.ofFn fun t => .commit l.coin (p.keeper (.coin l.coin) t) (e t)
  | .show _ l i b κ _ => List.ofFn fun t => .show (l.at i).attempt (p.keeper (.attempt (l.at i).attempt) t) b (κ t)
  | _ => []
/-- Some guess is true. -/
def anyTrue : List (Guess R) → Code R Prop
  | [] => pure False
  | g :: l => do let a ← (· = g.2) <$> key g.1; let b ← anyTrue l; pure (a ∨ b)
def both {Z β : Type} {V : Z → Type} (f : Bool → Prog Z V β) : Prog Z V (Bool → β) := do
  let x ← f false; let y ← f true; pure fun b => if b then y else x

/-! ## The code of the translator, with its draws as arguments -/
variable (C : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ)
/-- `fake` after its draw. -/
def fakeWith {Q σ : Type} {A : Q → Type} (W : Desk R) (M : Notes R) (j : p.Holder) (l : Label R) (e : Seeds p) (v : Fp)
    (release : σ → Making R Q A (Option (Vec 5 Fq) × σ)) (s : σ) (u : l.Msg) : Making R Q A (l.Msg × Notes R × σ) := do
  let O := (l.listing.signers \ Cs).erase j
  let total : Making R Q A (l.Msg × Notes R × σ) := match l, u with
    | .list l, _ => do
      let a := p.keeper (.coin l.coin); let c ← mine (.seals l.coin); let H := univ.filter (a · ∉ C)
      pure (fun t => if t ∈ H then e t - (W.naming l.coin.unpair.1).seed l.coin (a t) else 0,
        H.toList.foldl (fun M t => M.put (.commit l.coin (a t) (e t)) (c (a t))) M, s)
    | .mask l i c, _ => (fun r : Fp => (v - r, M, s)) <$> rest C W (.mask l i c)
    | .open .., u => pure (u, M, s)
    | .answer l i c v' y, u => closing C Cs W M l i c v v' y u release s
    | .respond l i .., _ => (·, M, s) <$> mine (.ahead (l.at i).attempt)
  let (m, M, s) ← if O ⊆ M.who l then (fun r => (r.1 - ∑ i ∈ O, M.sent l i, r.2)) <$> total else pure (u, M, s)
  pure (m, { M with who := update M.who l (insert j (M.who l)), sent := update M.sent l (update (M.sent l) j m) }, s)
theorem fake_eq {Q σ : Type} {A : Q → Type} (W : Desk R) (M : Notes R) (j : p.Holder) (l : Label R) (e : Seeds p) (v : Fp)
    (release : σ → Making R Q A (Option (Vec 5 Fq) × σ)) (s : σ) : fake C Cs W M j l e v release s =
    if j ∈ M.who l then pure (M.sent l j, M, s) else sample (unif l.Msg) >>= fakeWith C Cs W M j l e v release s := rfl
/-- The true number, the position and the release under a label. -/
def truths (B : Board R) : Label R → Fp × ℕ × Option (Vec 5 Fq)
  | .mask l i π => (B.number l i π, i, none)
  | .answer l i π v _ => (B.number l i π, i, if B.Passes (l.at i).kit v then some (B.response (l.at i).attempt π.chal) else none)
  | _ => (0, 0, none)
/-- A first message of `j` under `l` on the last board, with the draws `e₀` and `u`. -/
def lockBy (j : p.Holder) (l : Label R) (B : Board R) (e₀ : Seeds p) (u : l.Msg) : Work R (l.Msg × Board R) := do
  let named := B.found C l.listing; let e := l.listing.mix C named e₀; let y := truths B l
  let r ← fakeWith C Cs B.desk B.toNotes j l e y.1 (fun s => pure (y.2.2, insert (l.listing, y.2.1, y.2.2.isSome) s)) B.released u
  let settles := l = .list l.listing ∧ (l.listing.signers \ Cs).erase j ⊆ B.who l ∧ named.isSome
  pure (r.1, { B with toNotes := r.2.1, released := r.2.2, settled := if settles then update B.settled l.listing (some e) else B.settled })
/-- The message is allowed, is the first one of `j`, and completes its label. -/
def Last (B : Board R) (j : p.Holder) (l : Label R) : Prop :=
  B.Allows C Cs cap (.send j l) ∧ j ∉ B.who l ∧ (l.listing.signers \ Cs).erase j ⊆ B.who l
/-- The true `e^P` and `e²`. -/
def opened (B : Board R) (l : Listing p) (i : ℕ) (π : Pick) (v : Fp) : Work R (R.L × R.K) :=
  (fun r : R.L × R.K => ∑ j ∈ l.signers \ Cs, B.sent (.open l i π v) j + r) <$> rest C B.desk (.open l i π v)
/-- The sum of the streams for the wraps at each place, as the last board reads them at the tokens `k`. -/
def streams (B : Board R) (n : Name) (k : p.Place → R.Tok) : Work R (Wrap R) := do
  let a := p.keeper (.attempt n); let y ← mine (.gifts n)
  let w : p.Place → Wrap R ← each (p.h + 1) fun t => if a t ∉ C then B.read (.wrap n (a t) (k t)) else pure 0
  pure fun t b => ∑ t' with a t' ∉ C, (w t' t b - (y (a t')).2.1 t b)
abbrev lock : Host R := board C Cs cap (lockForm C Cs False)

/-! ## The middle board -/
/-- The keys of the honest keepers of an item. -/
def keys {β : Type} [Zero β] (y : Item) (f : p.Helper → Code R β) : Code R (p.Place → β) :=
  each (p.h + 1) fun t => if p.keeper y t ∉ C then f (p.keeper y t) else pure 0
/-- These keys, as a set. -/
def named (y : Item) (f : p.Helper → Secret p) : Set (Secret p) := {c | ∃ t, p.keeper y t ∉ C ∧ c = f (p.keeper y t)}
/-- The last message of an Answer. -/
def answers (j : p.Holder) (l : Listing p) (i : ℕ) (π : Pick) (v : Fp) (e : R.L × R.K) (B : Board R) (S : Side R) :
    Code R ((Label.answer l i π v e).Msg × Board R × Side R) := do
  let n := (l.at i).attempt; let a := p.keeper (.attempt n); let part := (B.desk.naming n.unpair.1).token n; let b := decide (B.Passes (l.at i).kit v)
  let go (u : p.Place → R.Tok × (Bool → R.K)) (S : Side R) := (fun r => (r.1, r.2, S)) <$> up (lockBy C Cs j (.answer l i π v e) B 0 u)
  let e' ← up (opened C Cs B l i π v)
  if v = B.number l i π ∧ e.1 = e'.1 then do
    let k ← keys C (.attempt n) fun a => key (.tok n a); let S := S.opens (named C (.attempt n) (.tok n))
    let w ← up (streams C B n k); let u ← sample (unif (p.Place → Bool → R.K))
    if e.2 = e'.2 then do
      let k' ← keys C (.attempt n) fun a => key (.two n a b)
      go (fun t => (k t - (part (a t)).1, if a t ∉ C then update (u t) b (k' t - (part (a t)).2 b + w t b) else u t))
        (S.opens (named C (.attempt n) (.two n · b)))
    else go (fun t => (k t - (part (a t)).1, u t)) S
  else do go (← sample (unif _)) S
/-- A post that opens no key. -/
def plain (x : Post R) (s : Board R × Side R) : Code R (x.Reply × Board R × Side R) :=
  (fun r => (r.1, r.2, (asked x).foldl Side.hear s.2)) <$> up (lock C Cs cap x s.1)
/-- The last message of a List. -/
def lists (j : p.Holder) (l : Listing p) (B : Board R) (S : Side R) : Code R ((Label.list l : Label R).Msg × Board R × Side R) := do
  let k ← keys C (.coin l.coin) fun a => key (.seed l.coin a)
  (fun r => (r.1, r.2, S.opens (named C (.coin l.coin) (.seed l.coin)))) <$> up (lockBy C Cs j (.list l) B k 0)
/-- The middle board. -/
def mid : (x : Post R) → Board R × Side R → Code R (x.Reply × Board R × Side R)
  | .send j (.list l), s => if Last C Cs cap s.1 j (.list l) then lists C Cs j l s.1 s.2 else plain C Cs cap (.send j (.list l)) s
  | .send j (.answer l i π v e), s =>
    if Last C Cs cap s.1 j (.answer l i π v e) then answers C Cs j l i π v e s.1 s.2 else plain C Cs cap (.send j (.answer l i π v e)) s
  | x, s => plain C Cs cap x s

/-! ## Reads that are ignored -/
/-- The items whose secrets a post reads, and the board that names their parts. -/
def touched (B : Board R) : Post R → List Item
  | .hand _ b J => (List.range J.order.attempts).map (fun i => .attempt (nameOf b i)) ++ (List.range J.order.coins).map fun i => .coin (nameOf b i)
  | .send j l => if Last C Cs cap B j l then match l with
      | .list l => [.coin l.coin] | .answer l i .. | .respond l i .. => [.attempt (l.at i).attempt] | _ => []
    else []
  | _ => []
def naming (B : Board R) : Post R → Board R | .hand _ b J => B.withJob b J | _ => B
/-- On the first board: all secrets of an item, and `G` at the commitments of all helpers. -/
def touch (B : Board R) : Item → Work R Unit
  | .attempt n => do
    let _ ← mine (.gifts n); let κ ← B.tokens n
    let _ ← each p.M fun a => both fun b => (mine (.oracle (.show n a b ((κ a).2 b))) : Work R Word)
  | .coin n => do
    let e ← hidden (.seeds n)
    let _ ← each p.M fun a => (mine (.oracle (.commit n a (e a + (B.desk.naming n.unpair.1).seed n a))) : Work R Long)
  | .kit _ => pure ()
/-- On the middle board: all keys and commitments of an item. -/
def touch' : Item → Code R Unit
  | .attempt n => do
    let _ ← up (mine (.gifts n)); let _ ← each p.M fun a => do pure (← key (.tok n a), ← both fun b => (key (.two n a b) : Code R R.K))
  | .coin n => do let _ ← each p.M fun a => (key (.seed n a) : Code R Word); let _ ← up (mine (.seals n))
  | .kit _ => pure ()
/-- The release of a response reads the streams for `y` at once. -/
def after (B : Board R) : Post R → Work R Unit
  | .send j (.answer l i π v e) => if Last C Cs cap B j (.answer l i π v e) then do
      let e' ← opened C Cs B l i π v
      if v = B.number l i π ∧ e = e' ∧ B.Passes (l.at i).kit v then (fun _ => ()) <$> B.responded C l i π v else pure ()
    else pure ()
  | _ => pure ()
/-- The first board, with these reads. -/
def first : Host R := fun x B => do
  if B.Allows C Cs cap x then (touched C Cs cap B x).forM (touch (naming B x))
  let r ← board C Cs cap (screenForm C Cs) x B
  after C Cs cap B x
  pure r
/-- The last message of Respond reads the rows, as on the first board. -/
def rowed : (x : Post R) → Board R × Side R → Code R (x.Reply × Board R × Side R)
  | .send j (.respond l i π v), s => if Last C Cs cap s.1 j (.respond l i π v) then
      up (rest C s.1.desk (.respond l i π v)) >>= fun _ => mid C Cs cap (.send j (.respond l i π v)) s else mid C Cs cap (.send j (.respond l i π v)) s
  | x, s => mid C Cs cap x s
/-- The middle board, with these reads. -/
def second (x : Post R) (s : Board R × Side R) : Code R (x.Reply × Board R × Side R) := do
  if s.1.Allows C Cs cap x then (touched C Cs cap s.1 x).forM touch'
  rowed C Cs cap x s

/-! ## Chances -/
def win (h : Host R) (E : Caller R Prop) : ℝ≥0∞ := mean (lawWith (under (ro (Cell.law R)) h) E ({}, fun _ => none)) fun r => ind r.1
/-- The chance that a guess in the log is true. -/
def risk (s : (Board R × Side R) × Cells R) : ℝ≥0∞ := lazy (Fine.law R) (anyTrue s.1.2.log) s.2 True
abbrev Mid := (x : Post R) → Board R × Side R → Code R (x.Reply × Board R × Side R)
def win' (h : Mid (R := R)) (E : Caller R Prop) : ℝ≥0∞ := mean (lawWith (under (ro (Fine.law R)) h) E (({}, {}), fun _ => none)) fun r => ind r.1
def lose (h : Mid (R := R)) (E : Caller R Prop) : ℝ≥0∞ := mean (lawWith (under (ro (Fine.law R)) h) E (({}, {}), fun _ => none)) fun r => risk r.2
/-- What the steps read of the premises. -/
structure Given : Prop where (ok : p.Ok) (helpers : #C ≤ p.h) (holders : #Cs < p.T)

/-! ## The steps -/
/-- The two boards agree until a guess is true. -/
def Swap : Prop := ∀ (p : Profile) (R : Rings p) (C : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (E : Caller R Prop), Given C Cs →
  win (first C Cs cap) E ≤ win' (second C Cs cap) E + lose (second C Cs cap) E
/-- Keys that show are fresh uniform values. -/
def Moves : Prop := ∀ (p : Profile) (R : Rings p) (C : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (E : Caller R Prop), Given C Cs →
  win' (mid C Cs cap) E ≤ win (lock C Cs cap) E
/-- Each call of `G` on a told value adds at most `ε`. -/
def Rare : Prop := ∀ (p : Profile) (R : Rings p) (C : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (E : Caller R Prop) (ε ε' : ℝ) (g u : ℕ),
  R.Ok ε ε' → E.Calls g u → lose (mid C Cs cap) E ≤ (g + (p.h + 1) * u : ℕ) * .ofReal ε

end OutsideTables.Wire.Ties

import Basic
namespace Moulin.Ident
open Classical

variable {N : Nat}

structure Params where
  T : Nat
  f : Nat

/-- Put e = N − T and j0 = ⌊min(f, e)/2⌋ (specs/moulin-majority.md, section 10). -/
def Params.e (P : Params) (N : Nat) : Nat := N - P.T
def Params.j0 (P : Params) (N : Nat) : Nat := min P.f (P.e N) / 2

/-- The values at the parties' points of the polynomials of degree at most `f`. The only fact used is
that two of them that agree at more than `f` points are equal (proved for polynomials over a field
in `Poly.lean`). -/
structure Code (N : Nat) (F : Type) (f : Nat) where
  cw : (Fin N → F) → Prop
  mds : ∀ p q, cw p → cw q → f < card (fun i => decide (p i = q i)) → p = q

/-- a list of shares: one value from each party for each coordinate, in one field -/
structure Shares (N : Nat) (f : Nat) where
  F : Type
  code : Code N F f
  words : List (Fin N → F)

noncomputable def agree {F : Type} (Y : PSet N) (p w : Fin N → F) : PSet N := fun i => Y i && decide (p i = w i)
noncomputable def off {F : Type} (Y : PSet N) (p w : Fin N → F) : PSet N := fun i => Y i && !decide (p i = w i)

/-- Fit: the listed shares of a value lie on one polynomial of the stated degree (specs/moulin-majority.md, section 2). -/
def Fit {F : Type} {f} (K : Code N F f) (U : PSet N) (w : Fin N → F) : Prop :=
  ∃ p, K.cw p ∧ ∀ i, U i = true → p i = w i

/-- Decode(Y) returns the polynomial of degree at most f that misses at most ⌊(|Y| − f − 1)/2⌋ of
them, or ⊥ (specs/moulin-majority.md, section 9). For `|Y| ≤ f` the floor is negative and no polynomial serves. -/
def DecodesTo {F : Type} {f} (K : Code N F f) (Y : PSet N) (w p : Fin N → F) : Prop :=
  K.cw p ∧ f + 1 ≤ card Y ∧ card (off Y p w) ≤ (card Y - f - 1) / 2

/-- The first coordinate at which the shares of U fail Fit. -/
def FirstMisfit {f} (L : Shares N f) (U : PSet N) (w : Fin N → L.F) : Prop :=
  ∃ pre post, L.words = pre ++ w :: post ∧ (∀ v ∈ pre, Fit L.code U v) ∧ ¬ Fit L.code U w

/-- Aside is the pairs in Match with no end in Id. -/
def aside (Match : List (Pair N)) (Id : PSet N) : List (Pair N) := restrict Match Id
/-- Y is the parties of U in no pair of Aside, with `U = W ∖ Id`. -/
def ySet (W : PSet N) (Match : List (Pair N)) (Id : PSet N) : PSet N := diff (diff W Id) (ends (aside Match Id))

/-- step 3 passes: Decode(Y) is a polynomial that meets at least 2f + 1 − |Id| − |Aside| shares of Y -/
def Passes {f} (L : Shares N f) (W : PSet N) (Match : List (Pair N)) (Id : PSet N) (w p : Fin N → L.F) : Prop :=
  DecodesTo L.code (ySet W Match Id) w p ∧
    2 * f + 1 ≤ card (agree (ySet W Match Id) p w) + card Id + (aside Match Id).length

/-- Algorithm 11 (specs/moulin-majority.md, section 9): from `Id` to the final `Id` and the open coordinate, if any -/
inductive Judge {f} (L : Shares N f) (W : PSet N) (Match : List (Pair N)) :
    PSet N → PSet N → Option (Fin N → L.F) → Prop
  | nothing (Id) : (∀ w ∈ L.words, Fit L.code (diff W Id) w) → Judge L W Match Id Id none
  | isOpen (Id w) : FirstMisfit L (diff W Id) w → (¬ ∃ p, Passes L W Match Id w p) →
      Judge L W Match Id Id (some w)
  | grow (Id w p Id' r) : FirstMisfit L (diff W Id) w → Passes L W Match Id w p →
      Judge L W Match (union Id (off (diff W Id) p w)) Id' r → Judge L W Match Id Id' r

/-- the coordinator's state; Match is kept in the plan of the batch that Choose opened -/
structure State (N : Nat) where
  Id : PSet N
  Disp : List (Pair N)
  Late : List (Fin N)
  Susp : PSet N
  wide : Bool
  stuck : Bool
  failed : Bool

def State.init : State N := ⟨emp, [], [], emp, false, false, false⟩

/-- what one call of Choose fixes for a batch -/
structure Plan (N : Nat) where
  W : PSet N
  S : PSet N
  Match : List (Pair N)
  /-- `O' ∪ Cov`, the parties that are not allowed -/
  X : PSet N

/-- the findings of one failure -/
structure Finding (N : Nat) (f : Nat) where
  silent : List (Fin N)
  pairs : List (Pair N)
  cheaters : PSet N
  list : Option (Shares N f)

def Finding.none {f} : Finding N f := ⟨[], [], emp, Option.none⟩

def samePair (p q : Pair N) : Bool :=
  (decide (p.1 = q.1) && decide (p.2 = q.2)) || (decide (p.1 = q.2) && decide (p.2 = q.1))
def addPair (D : List (Pair N)) (p : Pair N) : List (Pair N) := if D.any (samePair p) then D else D ++ [p]
/-- add new pairs to Disp, in order of arrival -/
def addPairs (D ps : List (Pair N)) : List (Pair N) := ps.foldl addPair D
/-- the number of distinct pairs that hold `x`, counted by their other ends -/
def degree (D : List (Pair N)) (x : Fin N) : Nat := card (fun y => D.any (samePair (x, y)))

/-- Note, step 1: set failed, add new pairs to Disp, add to Id the new cheaters and each party in more
than f distinct pairs, and move silent parties to the end of Late. -/
def note1 (P : Params) (s : State N) (fd : Finding N P.f) : State N :=
  { s with
    failed := true
    Disp := addPairs s.Disp fd.pairs
    Id := union (union s.Id fd.cheaters) (fun x => decide (P.f < degree (addPairs s.Disp fd.pairs) x))
    Late := s.Late.filter (fun x => decide (x ∉ fd.silent)) ++ fd.silent }

def Grew (a b : PSet N) : Prop := ∃ x, b x = true ∧ a x = false

/-- Algorithm 12 (Note), specs/moulin-majority.md, section 10 -/
inductive Notes (P : Params) (s : State N) (pl : Plan N) (fd : Finding N P.f) : State N → Prop
  | noList : fd.list = none → Notes P s pl fd (note1 P s fd)
  | stop (L Id' r) : fd.list = some L → Judge L pl.W pl.Match (note1 P s fd).Id Id' r →
      (r = none ∨ Grew s.Id Id') → Notes P s pl fd { note1 P s fd with Id := Id' }
  | pop (L Id' w x rest) : fd.list = some L → Judge L pl.W pl.Match (note1 P s fd).Id Id' (some w) →
      ¬ Grew s.Id Id' → s.wide = true → (note1 P s fd).Late = x :: rest →
      Notes P s pl fd { note1 P s fd with Id := Id', Late := rest }
  | setStuck (L Id' w) : fd.list = some L → Judge L pl.W pl.Match (note1 P s fd).Id Id' (some w) →
      ¬ Grew s.Id Id' → s.wide = true → (note1 P s fd).Late = [] →
      Notes P s pl fd { note1 P s fd with Id := Id', stuck := true }
  | suspect (L Id' w p) : fd.list = some L → Judge L pl.W pl.Match (note1 P s fd).Id Id' (some w) →
      ¬ Grew s.Id Id' → s.wide = false → DecodesTo L.code pl.W w p →
      Notes P s pl fd { note1 P s fd with Id := Id', Susp := union s.Susp (off pl.W p w) }
  | widen (L Id' w) : fd.list = some L → Judge L pl.W pl.Match (note1 P s fd).Id Id' (some w) →
      ¬ Grew s.Id Id' → s.wide = false → (¬ ∃ p, DecodesTo L.code pl.W w p) →
      Notes P s pl fd { note1 P s fd with Id := Id', wide := true, Susp := emp }

/-- `O = Id ∪ Late ∪ Susp` -/
def State.O1 (s : State N) : PSet N := union (union s.Id (ofList s.Late)) s.Susp
/-- `|O| + |Apart(Disp[O])|` -/
def State.psi (s : State N) : Nat := card s.O1 + (apart (restrict s.Disp s.O1)).length

/-- Choose, step 1 -/
noncomputable def choose1 (P : Params) (s : State N) : State N :=
  let s' : State N := if ¬ IsEmpty s.Susp ∧ P.j0 N < s.psi then { s with wide := true, Susp := emp } else s
  if P.f ≤ 2 * card s.Id then { s' with wide := false } else s'

/-- Disp[O] has a cover of at most e − |O| parties (false if `|O| > e`) -/
def Fits (e : Nat) (D : List (Pair N)) (O : PSet N) : Prop :=
  ∃ c, Covers c (restrict D O) ∧ card c + card O ≤ e

/-- Choose, step 2, on the reversed queue -/
noncomputable def addLate (e : Nat) (D : List (Pair N)) (O : PSet N) : List (Fin N) → PSet N
  | [] => O
  | i :: r => if Fits e D (union O (single i)) then addLate e D (union O (single i)) r else O

noncomputable def State.O2 (s : State N) (e : Nat) : PSet N :=
  addLate e s.Disp (union s.Id s.Susp) s.Late.reverse

/-- the first `n` parties of a set, in order of index -/
def firstOf (n : Nat) (a : PSet N) : PSet N := ofList (((List.finRange N).filter a).take n)

/-- `O'` for the prefix of length `n` -/
noncomputable def State.O3 (s : State N) (e n : Nat) : PSet N :=
  union (s.O2 e) (ends ((apart (restrict s.Disp (s.O2 e))).take n))

/-- Algorithm 13 (Choose), specs/moulin-majority.md, section 10; `none` is ⊥ -/
inductive Chooses (P : Params) (s : State N) : State N → Option (Plan N) → Prop
  | stuck : (choose1 P s).stuck = true → Chooses P s (choose1 P s) none
  | noPrefix : (∀ n, ¬ Fits (P.e N) (choose1 P s).Disp ((choose1 P s).O3 (P.e N) n)) →
      Chooses P s (choose1 P s) none
  | plan (t : State N) (n : Nat) (Cov : PSet N) (M2 : List (Pair N)) (S : PSet N) :
      t = choose1 P s → t.stuck = false →
      n ≤ (apart (restrict t.Disp (t.O2 (P.e N)))).length →
      Fits (P.e N) t.Disp (t.O3 (P.e N) n) →
      (∀ n', n < n' → n' ≤ (apart (restrict t.Disp (t.O2 (P.e N)))).length →
        ¬ Fits (P.e N) t.Disp (t.O3 (P.e N) n')) →
      LeastCover Cov (restrict t.Disp (t.O3 (P.e N) n)) →
      (∀ p ∈ M2, p ∈ restrict t.Disp (t.O3 (P.e N) n)) → Matching M2 → Sub Cov (ends M2) →
      Sub (if t.wide then compl (union (t.O3 (P.e N) n) Cov)
            else firstOf P.T (compl (union (t.O3 (P.e N) n) Cov))) S →
      Sub S (compl (union (t.O3 (P.e N) n) Cov)) →
      Chooses P s t (some
        { W := if t.wide then compl (union (t.O3 (P.e N) n) Cov)
               else firstOf P.T (compl (union (t.O3 (P.e N) n) Cov))
          S := S
          Match := (apart (restrict t.Disp (t.O2 (P.e N)))).take n ++ M2
          X := union (t.O3 (P.e N) n) Cov })

/-- `C`: the corrupt parties; `B ⊇ C`: the parties that are corrupt or are ever noted as silent (they miss a
deadline, refuse a task, do not approve, or cannot be reached before a batch opens) -/
structure World (N : Nat) where
  C : PSet N
  B : PSet N
  sub : Sub C B

/-- What the rounds guarantee about findings (premises of specs/moulin-majority.md, section 9): silent parties are corrupt or late,
each pair has a corrupt end, cheaters are corrupt, all lie in the task's `S`, and an inconsistent list comes alone, fails Fit over `W`,
and holds true shares at honest parties. -/
structure Sound {f} (wd : World N) (pl : Plan N) (fd : Finding N f) : Prop where
  silent : ∀ x ∈ fd.silent, pl.S x = true ∧ wd.B x = true
  pairs : ∀ p ∈ fd.pairs, pl.S p.1 = true ∧ pl.S p.2 = true ∧ p.1 ≠ p.2 ∧ meets wd.C p = true
  cheaters : ∀ x, fd.cheaters x = true → pl.S x = true ∧ wd.C x = true
  list : ∀ L, fd.list = some L → fd.silent = [] ∧ fd.pairs = [] ∧ IsEmpty fd.cheaters ∧
    (∀ w ∈ L.words, Fit L.code (diff pl.W wd.C) w) ∧ ∃ w ∈ L.words, ¬ Fit L.code pl.W w

def HasFinding {f} (fd : Finding N f) : Prop :=
  fd.silent ≠ [] ∨ fd.pairs ≠ [] ∨ ¬ IsEmpty fd.cheaters ∨ fd.list.isSome = true

/-- Reachable states, with the number of sets that failed with a finding. -/
inductive Run (P : Params) (wd : World N) : State N → Nat → Prop
  | init : Run P wd State.init 0
  | finding {s n t pl u} (fd : Finding N P.f) : Run P wd s n → Chooses P s t (some pl) →
      Sound wd pl fd → HasFinding fd → Notes P t pl fd u → Run P wd u (n + 1)
  /-- a failure with no finding (step 4 of Algorithm 10): Note runs, nothing is counted -/
  | noFinding {s n t pl u} : Run P wd s n → Chooses P s t (some pl) →
      Notes P t pl Finding.none u → Run P wd u n
  /-- the batch is spent or retired: no Note, Choose again -/
  | retire {s n t pl} : Run P wd s n → Chooses P s t (some pl) → Run P wd t n
  /-- a signature clears `failed` -/
  | signed {s n} : Run P wd s n → Run P wd { s with failed := false } n

def binom2 (n : Nat) : Nat := n * (n - 1) / 2
/-- Φ = j if 2j ≤ e, Φ = e − j + C(2j − e + 2, 2) − 1 otherwise (specs/moulin-majority.md, section 10). -/
def Phi (e j : Nat) : Nat := if 2 * j ≤ e then j else e - j + binom2 (2 * j - e + 2) - 1
def bound (P : Params) (N j : Nat) : Nat :=
  if j ≤ P.j0 N then j else P.j0 N + 1 + Phi (P.e N) j

theorem bound_values : bound ⟨3, 1⟩ 5 1 = 2 ∧ bound ⟨17, 8⟩ 25 8 = 49 ∧ bound ⟨86, 42⟩ 128 42 = 967 := by
  decide

end Moulin.Ident

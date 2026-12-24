import LargeFew.Proof.Wire.Locks.Record
import LargeFew.Proof.Guess.Ring

/-! # Cells, guesses and the boards between the true locks and the translator -/
noncomputable section
namespace LargeFew.Wire.Locks
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name)
open LargeTables (Long)
open LargeFew.Wire.Sum (Rec Post)
open scoped ENNReal
variable {p : Profile} (R : Rings p)

/-- The place of the stream of a body, or of a tag. -/
inductive Spot (p : Profile) | body (v : View p) (i : ℕ) (j : p.Signer) | tell (v : View p) (i : ℕ) (j : p.Signer)
abbrev Spot.Val : Spot p → Type | body .. => (p.Signer → Bool → R.K) × Tag | tell .. => Tag
/-- The streams for s₁, or those for one attempt. -/
abbrev Piece (p : Profile) := p.Helper → p.Signer → Vec 5 Fq
abbrev Which := Option (Fin p.most × Slot R)
inductive Cell | table (z : Table R) | spot (y : Spot p) | part (x : p.Req) (o : Which R)
variable {R} in
abbrev Cell.Val : Cell R → Type | table z => z.Val | spot y => y.Val R | part .. => Piece p
variable {R} in
def Cell.law : (c : Cell R) → PMF c.Val | table z => z.law | spot (.body ..) | spot (.tell ..) | part .. => unif _
abbrev OnC := Prog (Cell R) Cell.Val
abbrev Cells := Tab (Cell.Val (R := R))
inductive Guess | xi (v : View p) (l : p.Signer) (k : Xi R.w R.s) | sigma (v : View p) (i : ℕ) (l : p.Signer) (b : Bool) (k : R.K)
/-- For a view with a false number: values r and a depth e, such that the key is r plus 2^e times its cell. -/
abbrev Leak := Option ((p.Signer → Option (Xi R.w R.s)) × List R.P)
/-- The record, the notes, the guesses at keys that were shut, the leaks and the sum of their weights. -/
structure St where
  (B : Rec R := {}) (M : Sums R := {}) (log : List (Guess R) := []) (leak : View p → Leak R := fun _ => none) (acc : ℝ≥0∞ := 0)

variable {R} (C : Finset p.Helper) (Cs : Finset p.Signer) {α : Type}
def cell (c : Cell R) : OnC R c.Val := call (R := Cell.Val) c
def onC (q : Bare R α) : OnC R α := q.via fun | .inr z => cell (.table z)
def Soft : Cell R → Prop | .table (.hash (.body ..)) | .table (.hash (.lock ..)) | .table (.hash (.tell ..)) | .table (.ahead ..) | .spot _ => True | _ => False
def Guess.key : Guess R → KeyAt p | xi v l _ => .xi v l | sigma v i l b _ => .sigma v i l b
def KeyAt.cell : KeyAt p → Cell R | xi v l => .table (.xi v l) | sigma v i l b => .table (.sigma v i l b)
def keyOf (e : Leak R) (l : p.Signer) (η : Xi R.w R.s) : Xi R.w R.s := e.elim η fun e => (e.1 l).elim η (· + 2 ^ Guess.depth R.wide e.2 • η)
def Guess.check (leak : View p → Leak R) : Guess R → OnC R Prop
  | xi v l k => (fun η => k = keyOf (leak v) l η) <$> cell (.table (.xi v l))
  | sigma v i l b k => (k = ·) <$> cell (.table (.sigma v i l b))
def allTrue : List (Guess R) → OnC R Prop
  | [] => pure True
  | q :: l => do let a ← q.check fun _ => none; let b ← allTrue l; pure (a ∧ b)
def anyTrue (leak : View p → Leak R) : List (Guess R) → OnC R Prop
  | [] => pure False
  | q :: l => do let a ← q.check leak; let b ← anyTrue leak l; pure (a ∨ b)
def Shaped : Hash R → Prop | .commit .. => False | .body _ i _ k => k.1.length = i | _ => True
def guesses : Hash R → List (Guess R)
  | .commit .. => []
  | .body v _ j k => .xi v j k.2 :: k.1.zipIdx.flatMap fun x => [.xi (home v x.2) j x.1.1, .sigma (home v x.2) x.2 j false x.1.2]
  | .lock v i j k | .tell v i j k => [.sigma v i j true k]
/-- The first key of a call that is shut. -/
def shut (B : Rec R) (z : Hash R) : Option (Guess R) := if Shaped z then (guesses z).find? fun q => decide (¬ Opened Cs B q.key) else none

/-! ## The parts of the last message -/
def front (M : Sums R) (y : p.Helper → Wires R) (D : Fin 16 → Long) (v : View p) : Bare R ((Slot R → Rows R) × Sums R) := do
  let l := v.list; let σ ← Sums.rest C y l.coin.1
  let W ← sample (unif (Fin 16 → R.P)); let E ← sample (unif (Fin 16 → R.P × R.K))
  pure (σ, { M with
    masked := update M.masked l fun i => if Masks v i then withNumber (W i) (D i) else M.masked l i
    opened := update M.opened l fun i => if Opens v i then E i else M.opened l i })
def omega (M : Sums R) (v : View p) (key : Fin 16 → R.P) (i : Fin 16) : R.P :=
  ((said R v).2 i).1 - (M.opened v.list i).1 + key i * (M.masked v.list i - (said R (before v)).1 i)
def cuts (σ : Slot R → Rows R) (j : p.Signer) (v : View p) (T : p.Signer → R.P) (t : p.Signer → p.Signer → R.P) (o : p.Signer) : Cut R :=
  ∑ i ∈ honest Cs v, cut (Sums.split (honest Cs v) j (fun o => T o - (terms σ v).2.2.1 o) t i o)
def xis (v : View p) : Bare R (p.Signer → Xi R.w R.s) := each p.N' fun o => if o ∈ honest Cs v ∧ ∃ i, Answers v i then look (.xi v o) else pure 0
def factored (M : Sums R) (v : View p) (key : Fin 16 → R.P) (β : Fin 16 → p.Signer → R.P) (o : p.Signer) : R.P :=
  ∑ i : Fin 16, if Answers v i then β i o * omega M v key i else 0
/-- The sums for ξ on the keys ξ, with the values ω. -/
def totals (M : Sums R) (v : View p) (ξ : p.Signer → Xi R.w R.s) : OnC R ((p.Signer → R.P) × List R.P) := do
  let key ← sample (unif (Fin 16 → R.P)); let β ← sample (unif (Fin 16 → p.Signer → R.P))
  pure (fun o => R.wide.top (ξ o) + factored M v key β o, (answers v).toList.map (omega M v key))
def shownKeys (M : Sums R) (v : View p) (d : Shown) (u : Fin 16 → p.Signer → Bool → R.K) : Bare R (Fin 16 → p.Signer → Bool → R.K) :=
  each 16 fun i => ((d.2 i).filter fun _ => decide (((said R v).2 i).2 = (M.opened v.list i).2)).elim (pure (u i)) fun z =>
    each p.N' fun o => update (u i o) z.isSome <$> if o ∈ honest Cs v then look (.sigma v i o z.isSome) else pure 0
def pack (σ : Slot R → Rows R) (M : Sums R) (v : View p) (c : p.Signer → Cut R) (u : Fin 16 → p.Signer → Bool → R.K) : Msg R :=
  (M.masked v.list - (terms σ v).1, M.opened v.list - (terms σ v).2.1, c, u - (terms σ v).2.2.2)
/-- The streams of all honest locks are set on the responses z. -/
def setLocks (M : Sums R) (v : View p) (i : ℕ) (z : p.Signer → Vec 5 Fq) : Bare R (Sums R) :=
  (honest Cs v).toList.foldlM (fun (M : Sums R) l => do
    pure { M with set := update M.set (v, i, l, ← look (.sigma v i l true)) (some ((← look (.ahead v i l)) - z l)) }) M
/-- The responses, from the sum Z and the shares of all but the first honest signer. -/
def shared (v : View p) (Z : Vec 5 Fq) (t : p.Signer → Vec 5 Fq) (l : p.Signer) : Vec 5 Fq := Sums.split (honest Cs v) ((honest Cs v).min.getD l) Z t l
abbrev Mid (R : Rings p) := Sums R → View p → OnC R ((p.Signer → R.P) × Leak R)
abbrev Shares (R : Rings p) := View p → ℕ → p.Signer → Vec 5 Fq → OnC R (p.Signer → Vec 5 Fq)
def closeBy (mid : Mid R) (sh : Shares R) (M : Sums R) (y : p.Helper → Wires R) (j : p.Signer) (v : View p) (d : Shown) : OnC R (Msg R × Sums R × Leak R) := do
  let f ← onC (front C M y (fun i => (d.1 i).getD 0) v)
  let T ← mid f.2 v; let t ← sample (unif (p.Signer → p.Signer → R.P))
  let u ← onC (shownKeys Cs f.2 v d (← sample (unif (Fin 16 → p.Signer → Bool → R.K))))
  let M ← (List.finRange 16).foldlM (fun (M : Sums R) (i : Fin 16) => (d.2 i).join.elim (pure M) fun Z => do
    onC (setLocks Cs M v i (← sh v i j (Z - response f.1 v i)))) f.2
  pure (pack f.1 M v (cuts Cs f.1 j v T.1 t) u, M, T.2)
def bodiesBy (own : (y : Spot p) → OnC R (y.Val R)) (v : View p) (j : p.Signer) : OnC R (Message R) := do
  let b : Fin 16 → (p.Signer → Bool → R.K) × Tag ← each 16 fun i => if Answers v i then do
      let tag : Tag ← own (.tell v i j)
      (· + (0, tag)) <$> own (.body v i j)
    else pure 0
  pure (only v (0, 0, 0, fun i => (b i).1), fun i => (b i).2)
/-- The sums on the keys in their cells. -/
def midKeys : Mid R := fun M v => do (fun r => (r.1, none)) <$> totals M v (← onC (xis Cs v))
/-- All answered numbers are true, by the notes. -/
def Right (M : Sums R) (v : View p) : Prop := ∀ i : Fin 16, Answers v i → R.wide.number (M.masked v.list i - (said R (before v)).1 i) = 0
/-- At a false number the sums are formed on fresh values. -/
def midFresh : Mid R := fun M v => if Right M v then midKeys Cs M v else do
  let r ← sample (unif (p.Signer → Xi R.w R.s))
  (fun t => (t.1, some (fun o => if o ∈ honest Cs v then some (r o) else none, t.2))) <$> totals M v fun o => if o ∈ honest Cs v then r o else 0
def byStreams : Shares R := fun v i _ Z =>
  (fun r : p.Helper → p.Signer → Rows R => shared Cs v Z fun l => response (weigh v.list.coin.1 C (r · l)) v i) <$> cell (.table (.streams v.list.coin.1))
def byDraws : Shares R := fun v _ j Z => Sums.split (honest Cs v) j Z <$> sample (unif (p.Signer → Vec 5 Fq))
def ownTrue : (y : Spot p) → OnC R (y.Val R)
  | .tell v i j => onC do look (.hash (.tell v i j (← look (.sigma v i j true))))
  | .body v i j => onC do look (.hash (.body v i j (← chain v i j)))
def ownSpot (y : Spot p) : OnC R (y.Val R) := cell (.spot y)
def readH (M : Sums R) : (z : Hash R) → OnC R z.Val | .lock v i j k => onC (M.read v i j k) | z => cell (.table (.hash z))
def spotH (M : Sums R) : (z : Hash R) → OnC R z.Val | .body v i j _ => cell (.spot (.body v i j)) | .tell v i j _ => cell (.spot (.tell v i j)) | z => readH M z
/-- A board. The second kind reads the streams of bodies and tags from cells of their own, and answers apart what holds a shut key. -/
def board (second : Bool) (mid : Mid R) (sh : Shares R) : (x : Post R) → St R → OnC R (x.Reply × St R)
  | .other z, s => (·, s) <$> if Toss.Mine z then cell (.table z) else sample z.law
  | .hash z, s => (·, { s with log := (shut Cs s.B z).toList ++ s.log }) <$>
      if second ∧ Shaped z ∧ shut Cs s.B z = none then do if ← allTrue (guesses z) then spotH s.M z else readH s.M z else readH s.M z
  | .hand a x J Ω done, s => (fun r => (r.1, { s with B := s.B.after (.hand a x J Ω done) r.1, M := r.2 })) <$> onC (s.M.handing C done Ω a x)
  | .step j v y d, s => do
    let r : Msg R × Sums R × Leak R ← d.elim ((·, s.M, none) <$> sample (unif (Msg R))) fun d =>
      (fun r => (r.1 - ∑ l ∈ (honest Cs v).erase j, s.M.sent v l, r.2)) <$> closeBy C Cs mid sh s.M y j v d
    let b ← bodiesBy (if second then ownSpot else ownTrue) v j
    pure ((only v r.1, 0) + b, { s with
      B := s.B.after (.step j v y d) 0, M := { r.2.1 with sent := update r.2.1.sent v (update (r.2.1.sent v) j r.1) }
      leak := update s.leak v (r.2.2.or (s.leak v)), acc := s.acc + r.2.2.elim 0 fun e => Guess.weight R.wide e.2 })
  | .respond j v i, s => (·, s) <$> cell (.table (.ahead v i j))
  | .show j v i k ok, s => if Opened Cs s.B (.sigma v i j true) then (fun y => (k = y ∧ ok, s)) <$> cell (.table (.sigma v i j true)) else
      let s' := { s with log := .sigma v i j true k :: s.log }
      if second then pure (False, s') else (fun y => (k = y ∧ ok, s')) <$> cell (.table (.sigma v i j true))
/-- The run of a caller beside a board on cells, and a test at its end. -/
def ends {σ : Type} (h : (x : Post R) → σ → OnC R (x.Reply × σ)) (s : σ) (D : Prog (Post R) Post.Reply Prop) (test : Prop × σ → OnC R Prop) : ℝ≥0∞ :=
  lazy Cell.law (D.serve h s >>= test) (fun _ => none) True
def lost (r : Prop × St R) : OnC R Prop := anyTrue r.2.leak r.2.log
/-- A board on the tables, on cells. -/
def lifted {σ : Type} (h : (x : Post R) → σ → OnCells R (x.Reply × σ)) (x : Post R) (s : σ) : OnC R (x.Reply × σ) := (h x s).via fun z => cell (.table z)

/-! ## Forms -/
theorem onC_eq (q : Bare R α) : (onCells q).via (fun z => cell (.table z)) = onC q := by
  rw [onCells, via_via]; congr 1; funext z; rcases z with z | z
  · exact z.elim
  · exact via_call ..
theorem onC_bodies (v : View p) (j : p.Signer) : onC (R := R) (bodies v j) = bodiesBy ownTrue v j := by
  simp only [onC, bodies, bodiesBy, ownTrue, via_bind, via_each, via_ite, via_pure, via_map, bind_assoc, map_bind]
theorem onC_closing (M : Sums R) (y j v d) : onC (M.closing C Cs y j v d) = (fun r => (r.1, r.2.1)) <$> closeBy C Cs (midKeys Cs) (byDraws Cs) M y j v d := by
  have f (σ : Slot R → Rows R) (l : List (Fin 16)) (M : Sums R) : onC (l.foldlM (fun (M : Sums R) (i : Fin 16) => (d.2 i).join.elim (pure M) fun Z => M.unlock Cs j v i (Z - response σ v i)) M) =
      l.foldlM (fun (M : Sums R) (i : Fin 16) => (d.2 i).join.elim (pure M) fun Z => do
        onC (setLocks Cs M v i (← byDraws Cs v i j (Z - response σ v i)))) M := by
    induction l generalizing M with
    | nil => rfl
    | cons i l ih =>
      simp only [List.foldlM_cons, ← ih]
      simp only [onC, via_bind]
      cases (d.2 i).join <;> rfl
  simp only [Sums.closing, closeBy, midKeys, totals, front, ← f]
  simp only [onC, via_bind, via_sample, via_pure, bind_assoc, pure_bind, map_bind, map_pure]
  rfl

end LargeFew.Wire.Locks

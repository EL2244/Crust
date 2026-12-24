import Graupel.Adaptive.Keygen.Statement.Game
/-! # Key generation under adaptive corruption: the game with one party, and the layer that plays all others

Fewer than T parties fall, so one of the T uploaders never falls. The proof splits the win by the least such uploader h.
The layer guess runs the code of all other parties itself. What is left is a game in which h alone runs key generation.
This game keeps the secrets of h and the points that h deals. It shows a point once its party has fallen, it shows the
list on each point, and it starts signing at all parties when its caller names the rest of each share. It is a step of
the proof, and no protocol that parties run. -/
noncomputable section
namespace Graupel.Adaptive.Keygen
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Held Names Draw Point View Reply Stream Message Lists Host follows through Fits lead)
open Graupel.Release (Entry)
variable (T N : ℕ) (h : Party)

/-! ## The game with one party -/
/-- The state of party h. The point for party i is given i + lift i. In the game lift is 0, and the reduction uses it. -/
structure Solo where
  (draw : Draw) (given lift : Party → Point) (held : Held) (round : ℕ) (sent : ℕ → Option View) (changed : Bool)
namespace Solo
variable (C : Finset Party) (s : Solo)
def start (f : Draw) (x y : Party → Point) : Solo := ⟨f, x, y, 0, 21, fun _ => none, false⟩
def view : View := (s.sent s.round).getD .start
def point (i : Party) : Point := s.given i + s.lift i
/-- The tests that the proof reads. The caller runs all others. -/
def Passes (v : View) : ℕ → Prop
  | 23 => ∀ b, v.came (.bit b) = 1
  | 25 => Fits (s.draw.projected v.bits)
  | 26 => v.K1 T ∧ v.K2 T ∧ v.K3 T
  | 28 => v.K4 T
  | _ => True
def note : Reply → Solo
  | .opened _ _ x => { s with given := through T N h s.draw.dealt fun j => if j ∈ C then x j - s.lift j else s.given j }
  | _ => s
def send (ι : ℕ) (v : View) : Message × Solo :=
  let x := v.share s.held s.draw.own (if h = 0 then 1 else 0) ι
  (if ι = 24 then
      { padded := x, rows := s.draw.rows v.table, points := fun c => if c ∈ C ∧ c.val < N ∧ c ∉ follows T N h then s.point c else 0 }
    else if ι = 26 then { padded := x, shown := s.draw.projected v.bits } else { padded := x },
    { s with round := ι, sent := update s.sent ι v })
/-- One step of h, up to its message in round 31. -/
def step (r : Reply) : Code (Option Message × Solo) := if s.round = 31 then pure (none, s) else
  (s.view.take s.round r).elim (pure (none, s)) fun p => (fun v =>
    if s.Passes T v s.round then let y := (s.note T N h C r).send T N h C (s.round + 1) v; (some y.1, y.2)
    else (none, { s with round := 0 })) <$> onViews p
/-- The list on the point for party i, once h has sent in round 28. It does not read lift. -/
def list (i : Party) : Option Lists := (s.sent 28).map fun v => v.list (s.given i)
/-- The check share of h and the values that its list names sum to 0. The value at the place of h is the one added to its share. -/
def Ready : Prop := ¬ s.changed ∧ s.round = 31 ∧ s.view.check s.held + (s.view.commits h + ∑ j with j.val < N ∧ j ≠ h, s.view.commits j) = 0
end Solo
/-- The handle, the keys of pairs with a fallen party, and the part of each share that does not read the point of h. -/
structure Rest where (handle : Digest) (keys : Party × Party → Key) (shares : Party → RQ)
variable {E : Evaluator} (F : Primitives E)
inductive Solo.Call
  | move (x : Move (scheme F T N)) | stream (z : Stream) | reply (r : Reply) | list (i : Party) | point (i : Party) | change (d : Rest)
abbrev Solo.Call.Ans : Solo.Call T N F → Type
  | move x => x.Reply | stream z => z.Ans | reply _ => Option Message | list _ => Option Lists | point _ => Option Point
  | change _ => Unit
/-- No step runs before the change, and h does not fall. -/
def Solo.Open (s : Solo) : Move (scheme F T N) → Prop | .step .. => s.changed | .corrupt i => i ≠ h | _ => True
/-- The states of all parties after the change, for the uniform keys K. -/
def Solo.seated (s : Solo) (K : Party × Party → Key) (d : Rest) (g : Config (scheme F T N)) : Config (scheme F T N) :=
  let t := s.view.table; let C := fallen T N F g
  ⟨{ g.log with pub := t }, fun i => holding ⟨i, T, N, t, d.handle, coefficientElement (s.point i).1 + d.shares i,
    fun j => (if i ∈ C ∨ j ∈ C then d.keys else K) (min i j, max i j)⟩, ()⟩
/-- The answers of the game with one party. -/
def Solo.answer (K : Party × Party → Key) : (x : Solo.Call T N F) → Solo × Config (scheme F T N) × List Entry →
    Code (x.Ans × Solo × Config (scheme F T N) × List Entry)
  | .move x, (s, u) => if s.Open T N h F x then (fun r => (r.1, s, r.2)) <$> signing T N F x u else pure (refusal T N F x, s, u)
  | .stream z, s => (·, s) <$> call (Sum.inr z)
  | .reply r, (s, u) => (fun y => (y.1, y.2, u)) <$> s.step T N h (fallen T N F u.1) r
  | .list i, (s, u) => pure (s.list i, s, u)
  | .point i, (s, u) => pure (if i ∈ fallen T N F u.1 then some (s.point i) else none, s, u)
  | .change d, (s, g, l) => pure ((), if s.Ready N h then ({ s with changed := true }, s.seated T N F K d g, l) else (s, g, l))
/-- The game as a protocol over the static ideal engine, in which all parties but h count as corrupt. -/
def solo (c : Count) : Host (Forgery types) where
  S := (Party × Party → Key) × Solo × Config (scheme F T N) × List Entry
  Z := Ask
  Q := Solo.Call T N F
  I := Unit
  V := Ask.Ans
  R := Solo.Call.Ans T N F
  ν := laws Query.law Stream.dist
  init := do
    let f ← sample Draw.law; let x ← sample (unif _); let K ← sample (unif _)
    pure ((), K, .start f x 0, ⟨⟨View.start.table, []⟩, blank T N, ()⟩, [])
  enter x s := pure (s.1, { s.2.1 with held := x h, round := 22 }, s.2.2)
  answer x s := (fun r => (r.1, s.1, r.2)) <$> Solo.answer T N h F s.1 x s.2
  last f s := (s.2.1.changed ∧ ·) <$> onQuery ((model F T N).forged 4 (c.new T N F s.2.2.2) f s.2.2.1)
/-- All parties of the committee but h. -/
def others : Finset Party := {j | j.val < N ∧ j ≠ h}
abbrev Solo.Caller := Prog (Solo.Call T N F ⊕ Names) (Tamper.Named (Solo.Call.Ans T N F) Names)

/-! ## The layer that plays all other parties -/
variable (loads : Table → Prop) (D : Tape)
/-- The coins, the state of key generation with 0 for all secrets of h, and the fallen parties. -/
structure Desk where (coins : Party → D.Ω) (run : Run) (fallen : Finset Party)
def ask (x : Solo.Call T N F) : Solo.Caller T N F x.Ans := call (Sum.inl x)
def toSolo : (z : Ask) → Solo.Caller T N F z.Ans
  | .inl z => ask T N F (.move (.oracle z)) | .inr z => ask T N F (.stream z)
/-- A point with the list y on all weights. -/
def listed (y : Lists) : Point := (0, fun l c => (y l c).val)
/-- The reply for the layer's own step of h, which deals 0, and the reply that goes to h, which names each committed value. -/
def undealt : Reply → Reply | .opened came ω _ => .opened came ω 0 | r => r
def valued (s : Run) (O : Finset Party) : Reply → Reply | .commits c => .commits fun j => if j ∈ O then s.vow j else c j | r => r
/-- Before party i lists, the layer takes the list on its point from h. -/
def fetch (s : Run) (i : Party) : Solo.Caller T N F Run := if s.round i ≠ 28 then pure s else
  (·.elim s fun y => { s with given := update s.given h (update (s.given h) i (listed y)) }) <$> ask T N F (.list i)
/-- After the layer's own step from s. A message of h comes from the game, but for its list. The first store names the change. -/
def finish (s : Run) (i : Party) (r : Reply) (O : Finset Party) :
    Option (Message ⊕ Secrets) × Run → Solo.Caller T N F (Option Message × Run)
  | (some (.inl m), s') => if i ≠ h then pure (some m, s') else
      (·.elim (none, { s with round := update s.round h 0 }) fun m' => (some { m' with list := m.list },
        if s'.round h = 31 then { s' with vow := update s'.vow h (m'.padded.2.2.2 + s'.vow h) } else s')) <$> ask T N F (.reply (valued s O r))
  | (some (.inr p), s') => if s.handle.isSome then pure (none, s') else (fun _ => (none, s')) <$>
      ask T N F (.change ⟨p.handle, s'.keys, fun j => (s'.secrets T N j (s.view i)).share⟩)
  | (none, s') => pure (none, s')
def stepping (C : Finset Party) (s : Run) (i : Party) (r : Reply) (O : Finset Party) (u : Moulin.F) :
    Solo.Caller T N F (Option Message × Run) := do
  let s ← fetch T N h F s i
  finish T N h F s i r O (← (s.step T N C loads i (if i = h then undealt r else r) O u).via (toSolo T N F))
/-- What the fall of party i shows, from its states u and its point x in the game. -/
def Desk.shows (k : Desk D) (i : Party) (u : State E × List (State E)) (x : Option Point) : Inside D × State E × List (State E) :=
  let y := k.run.inside T k.coins i
  ({ y with gets := update y.gets h (x.getD 0), keys := u.1.secrets.keys }, if k.run.round i = 32 then u else blank T N i)
/-- The answers to the calls of Game. A fall of h is refused. -/
def playing : (x : Call T N F) → Desk D → Solo.Caller T N F (Call.Ans T N D F x × Desk D)
  | .move x, k => if Open T N F k.run x then (·, k) <$> ask T N F (.move x) else pure (refusal T N F x, k)
  | .stream z, k => (·, k) <$> ask T N F (.stream z)
  | .reply i r O u, k => if i ∉ Graupel.Keygen.Whole.honest N k.fallen then pure (none, k) else
      (fun y => (y.1, { k with run := y.2 })) <$> stepping T N h F loads k.fallen k.run i r O u
  | .fall i, k => if N ≤ i.val then pure (none, k) else ask T N F (.move (.corrupt i)) >>= (·.elim (pure (none, k)) fun u =>
      (fun x => (some (k.shows T N h D i u x), { k with fallen := insert i k.fallen })) <$> ask T N F (.point i))
/-- The first state of the layer. -/
def Desk.law : PMF (Desk D) := do
  let ω ← indep fun _ => D.law; let x ← unif _
  pure ⟨ω, .start (update (D.read ∘ ω) h ⟨0, 0, 0, 0, 0, 0, 0⟩) (update x h 0) 0, ∅⟩
/-- The forgery goes on only if h is the least party that has not fallen. Else its signature is one that no key accepts. -/
def kept (C : Finset Party) (f : Forgery types) : Forgery types :=
  if lead N C = h then f else { f with sig := ⟨[], 0, fun _ => false⟩ }
/-- The layer over the ideal engine. It draws the shares of the honest parties but h, and names all shares. -/
def guessing : (x : Call T N F ⊕ Names) → Bool × Desk D → Solo.Caller T N F (Tamper.Named (Call.Ans T N D F) Names x × Bool × Desk D)
  | .inl x, k => (fun r => (r.1, k.1, r.2)) <$> playing T N h F loads D x k.2
  | .inr σ, k => if k.1 then pure ((), k) else do
      let σ := mixed k.2.fallen σ (← sample (unif _))
      let _ ← call (Sum.inr σ)
      pure ((), true, { k.2 with run := { k.2.run with held := fun j => if j = h then 0 else σ (some j), round := fun _ => 22 } })
def guess {c : Count} (A : Adversary T N loads D F c) : (solo T N h F c).Adversary := fun _ => do
  let r ← (A ()).serve (guessing T N h F loads D) (false, ← sample (Desk.law h D))
  pure (kept N h r.2.2.fallen r.1)
end Graupel.Adaptive.Keygen

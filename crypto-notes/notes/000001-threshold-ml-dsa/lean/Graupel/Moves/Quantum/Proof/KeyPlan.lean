import Graupel.Moves.Quantum.Proof.KeySane
/-! # A step on keys from names that are fixed at the start: the hosts and the plan

Each key that step i hides is the name of a handle, and all names are drawn at the start. A handle is tied to the two
machines whose corruption shows it. In the world free no read depends on a name that is not shown: a public read at (k, x)
takes a point that the number of shown handles with the name k selects. The hosts of Hide for the levels i - 1 and i agree
with free in world false, until the comparison stops. -/
noncomputable section
namespace Graupel.Reshare.Moves.Named
open Classical Finset Common Common.Hop Graupel.Reshare.Moves.Rare
open Function hiding eval
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {α β σ Q C Z Z' H Y₀ : Type} {R : Q → Type} {Y : C → Type} {V : Z → Type} {V' : Z' → Type}

/-! ## Runs, and two ways to read one program -/
/-- The mean of φ at the end of p, on drawn tables and when the function f answers the calls. -/
def runs (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) (φ : α → σ → ℝ≥0∞) : ℝ≥0∞ :=
  mean (lazy ν (p.serve h s) fun _ => none) fun r => φ r.1 r.2
def walks (f : (x : Q) → σ → R x × σ) (φ : α → σ → ℝ≥0∞) : Prog Q R α → σ → ℝ≥0∞
  | .ret a, s => φ a s
  | .draw q k, s => mean q fun b => walks f φ (k b) s
  | .ask x k, s => walks f φ (k (f x s).1) (f x s).2
/-- A point of a table, with the map that reads a value from it. -/
abbrev Pt (V : Z → Type) (Y₀ : Type) := Σ z : Z, V z → Y₀
def Pt.read (p : Pt V Y₀) : Prog Z V Y₀ := p.2 <$> call p.1
/-- The program can end with b, for some values of its calls. -/
def Ends (p : Prog C Y β) (b : β) : Prop := ∃ g, b ∈ (fixed g p).support
/-- Each call meets no other earlier call in either table, until all results are related. t holds the earlier calls. -/
def Det (a : (c : C) → Pt V (Y c)) (a' : (c : C) → Pt V' (Y c)) (Rel : β → β → Prop) : Prog C Y β → Tab Y → Prop
  | .ret b, _ => Rel b b
  | .draw q k, t => ∀ b ∈ q.support, Det a a' Rel (k b) t
  | .ask c k, t => ((∀ c', t c' ≠ none → (a c').1 = (a c).1 ∨ (a' c').1 = (a' c).1 → c' = c) ∧
      ∀ y, (∀ y' ∈ t c, y' = y) → Det a a' Rel (k y) (update t c (some y))) ∨ ∀ b b', Ends (.ask c k) b → Ends (.ask c k) b' → Rel b b'

/-! ## Handles -/
/-- The points that are written, each with a handle and an offset, and the ends of each handle that is made. -/
structure Ghost (L : Line) (kem : Kem) (H : Type) where (W : Spot L kem.CT → Option (H × Key)) (tied : H → Option (Seat L × Seat L))
/-- The points that hold a key. -/
def keyed : (z : Spot L kem.CT) → Option (Key → z.Ans)
  | .own (.inr _) => some id | .own (.inl (.inr _, .pair ..)) => some id | .own (.inl (.inr _, .stored ..)) => some id | _ => none
/-- The read of the half of a pair key under the capsule that the machine got. -/
def probed (v : Vault L kem) : Door L kem → Option (Option (Label L kem.CT) × Key × Steady.Twin kem)
  | .key s _ (.link r me k tid got) => ((v.ring s).sent r k).map fun y => let κ := opened .own v s r me k tid got y
      (aim v s (.got got) κ (half me k tid y.1 got k me), κ, k, me, tid, if me < k then y.1 else got, if me < k then got else y.1)
  | _ => none
def probe (v : Vault L kem) (x : Door L kem) : Prog (Raw L kem) Raw.Ans Key := (probed v x).elim (pure 0) fun p => call (p.1, p.2.1, p.2.2.input)
/-- The handles, the inputs that may go with each, the keys at the start from a draw and the names, the first ghost, and the
ghost before a call, which may read the value of that half. -/
structure Naming (L : Line) (kem : Kem) where
  (H : Type) [fin : Fintype H] (may : H → PrfIn kem.CT → Prop) (early : (Early L → Key) → (H → Key) → Early L → Key)
  (first : Ghost L kem H) (plant : Door L kem → Vault L kem → Ghost L kem H → Key → Ghost L kem H)
attribute [instance] Naming.fin
/-- The order, the form and the counts of calls. -/
structure Turns (L : Line) where (room : Room L) (joins : Party → Party → ℕ) (keeps : Party → ℕ)
def Turns.Lets (ρ : Turns L) (x : Door L kem) : Prop := ρ.room.Lets x ∧ (∀ s ek c, x = .key s ek c → Steady.Shaped s c) ∧
  (∀ a b, (Steady.Door.joins a b x).toNat ≤ ρ.joins a b) ∧ ∀ j, (Steady.Door.keeps j x).toNat ≤ ρ.keeps j
def Turns.next (ρ : Turns L) (x : Door L kem) : Turns L :=
  ⟨ρ.room.next x, fun a b => ρ.joins a b - (Steady.Door.joins a b x).toNat, fun j => ρ.keeps j - (Steady.Door.keeps j x).toNat⟩
variable (L) in
def Turns.first (m : ℕ) (n : L.Place → ℕ) (u : ℕ) : Turns L := ⟨.first L m m n, fun _ _ => 2 * u, fun _ => u⟩
/-- The names, the stores, the ledger, the calls that are left, the ghost, whether the comparison stopped at a call out of
order or at a key with no handle, and the handles at whose name it stopped. -/
structure State (N : Naming L kem) where
  (f : N.H → Key) (v : Vault L kem) (l : List (Mark L kem.CT)) (ρ : Turns L) (γ : Ghost L kem N.H) (foul : Prop) (blame : N.H → Prop)
/-- The name of a read, if level w hides it. -/
def within (w : ℕ) (r : Option (Label L kem.CT)) : Option (Label L kem.CT) := r.filter fun h => Steady.Shut w h
/-- Two pairs of machines with the same members. -/
def Alike (e e' : Seat L × Seat L) : Prop := e = e' ∨ e = e'.swap
variable (F : Prims E L kem.CT) (i : ℕ) {N : Naming L kem}
/-- Some mark ends the comparison of step i. -/
def Spoilt (l : List (Mark L kem.CT)) : Prop := Ever l fun t e => Steady.Bad t e (decide (i < 3))
namespace State
variable (s : State N)
def Shown (η : N.H) : Prop := ∃ e ∈ s.γ.tied η, e.1 ∈ s.v.fallen ∨ e.2 ∈ s.v.fallen
def Hit (k : Key) (x : PrfIn kem.CT) : Prop := ∃ η, ¬ s.Shown η ∧ s.f η = k ∧ N.may η x
def rank (k : Key) (x : PrfIn kem.CT) : ℕ := #{η | s.Shown η ∧ s.f η = k ∧ N.may η x}
/-- The key k of the name h is the name of a handle with the same ends, which may go with x and all inputs of its tag. -/
def Covers (h : Label L kem.CT) (k : Key) (x : PrfIn kem.CT) : Prop :=
  ∃ η, s.f η = k ∧ (∀ y, tagOf y = tagOf x → N.may η y) ∧ ∃ e ∈ s.γ.tied η, Alike e h.ends
def Lost : Prop := s.foul ∨ ∃ η, s.blame η
def Stop : Prop := s.Lost ∨ Spoilt i s.l
variable (x : Door L kem)
def Fresh : Prop := ¬ s.Lost ∧ ¬ Spoilt i (warned s.l s.v x ++ s.l)
/-- The call reads under a hidden name of step i whose key has no such handle. -/
def Misfit : Prop := (∃ h k y, (some h, k, y) ∈ raws F s.v x ∧ s.v.Hidden h ∧ Steady.Shut i h ∧ ¬ Steady.Shut (i - 1) h ∧ ¬ s.Covers h k y) ∨
  ∃ a ek r rid handle share n, x = .key a ek (.keep r rid handle share n) ∧ ¬ Steady.Shut (i - 1) (.hk a : Label L kem.CT) ∧
    ∃ c, ¬ s.Covers (.hk a) (s.v.ring a).hk (.coinKey handle c)
/-- The call reads the public table at the name of a handle that is not shown. -/
def Exposes (η : N.H) : Prop := ∃ r k y, (r, k, y) ∈ raws F s.v x ∧ within i r = none ∧ ¬ s.Shown η ∧ s.f η = k ∧ N.may η y
def after (γ : Ghost L kem N.H) (r : x.Reply × Vault L kem) : State N := { s with
  v := r.2, l := ledger F s.l s.v r.2 x r.1, ρ := s.ρ.next x, γ := γ
  foul := s.foul ∨ s.Fresh i x ∧ (¬ s.ρ.Lets x ∨ s.Misfit F i x)
  blame := fun η => s.blame η ∨ s.Fresh i x ∧ s.ρ.Lets x ∧ s.Exposes F i x η }
end State
/-- A read with the ghost at its time. -/
abbrev Sight (N : Naming L kem) := Ghost L kem N.H × Raw L kem
abbrev Sight.Ans (c : Sight N) : Type := c.2.Ans
/-- One call to the stores, on such reads, and as a function of their values. -/
def code (x : Door L kem) (s : State N) : Prog (Sight N) Sight.Ans (x.Reply × State N) :=
  (probe s.v x).via (fun ρ => call (s.γ, ρ)) >>= fun c => let γ := N.plant x s.v s.γ c
    (fun r => (r.1, s.after F i x γ r)) <$> (stores F raw x s.v).via fun ρ => call (γ, ρ)
def planted (G : (c : Sight N) → c.Ans) (x : Door L kem) (s : State N) : Ghost L kem N.H :=
  N.plant x s.v s.γ (eval (fun ρ => G (s.γ, ρ)) (probe s.v x))
def pass (G : (c : Sight N) → c.Ans) (x : Door L kem) (s : State N) : x.Reply × State N :=
  let r := turn F (fun ρ => G (planted G x s, ρ)) x s.v; (r.1, s.after F i x (planted G x s) r)

/-! ## The worlds -/
/-- The tables of the levels, and further points for each key and input. -/
abbrev Cell (L : Line) (kem : Kem) := Spot L kem.CT ⊕ Key × PrfIn kem.CT × ℕ
abbrev Cell.Ans : Cell L kem → Type := Two Spot.Ans fun z => z.2.1.Ans
def Cell.law : (z : Cell L kem) → PMF z.Ans := laws Spot.law fun z => z.2.1.dist
instance : ∀ z : Cell L kem, Countable z.Ans | .inl _ => inferInstance | .inr z => prf_countable z.2.1
abbrev Points (N : Naming L kem) := State N → (ρ : Raw L kem) → Pt (Cell.Ans (L := L) (kem := kem)) ρ.Ans
/-- The value of a read at a written point, for the names f. -/
def written (f : N.H → Key) (I : Option Digest → Prop) (c : Sight N) : Option c.Ans := (within (i - 1) c.2.1).bind fun h =>
  let p := place I h c.2.2.2; (c.1.W p.1).bind fun w => (keyed p.1).map fun m => p.2 (m (xor (f w.1) w.2))
def reader (pt : Points N) (s : State N) (c : Sight N) : Prog (Cell L kem) Cell.Ans c.Ans :=
  (written i s.f s.v.Inner c).elim (pt s c.2).read pure
/-- The point of a read at level w, where pub gives that of a public read. -/
def point (w : ℕ) (pub : Points N) : Points N := fun s ρ =>
  (within w ρ.1).elim (pub s ρ) fun h => ⟨.inl (place s.v.Inner h ρ.2.2).1, (place s.v.Inner h ρ.2.2).2⟩
def open' : Points N := fun _ ρ => ⟨.inl (.own (.inl (.inl ρ.2.1, ρ.2.2))), id⟩
def ranked : Points N := fun s ρ => ⟨.inr (ρ.2.1, ρ.2.2, s.rank ρ.2.1 ρ.2.2), id⟩
/-- The point of a look in world b of the host for level w. -/
def looked (w : ℕ) (b : Bool) : Points N := fun s ρ =>
  if ¬ b ∧ ¬ s.Stop i ∧ s.Hit ρ.2.1 ρ.2.2 ∧ within i ρ.1 = none then ranked s ρ else point w open' s ρ
/-- The messages of Hide ask for the encapsulation keys or call the stores. -/
abbrev Sent (L : Line) (kem : Kem) : Unit ⊕ Door L kem → Type := Two (fun _ => Seat L → kem.EK) Door.Reply
abbrev Asked (kem : Kem) : Key × PrfIn kem.CT → Type := fun z => z.2.Ans
abbrev Visit (L : Line) (kem : Kem) := Hide.Call (Unit ⊕ Door L kem) (Key × PrfIn kem.CT)
abbrev Visit.Ans : Visit L kem → Type := Hide.Call.Reply (Sent L kem) (Asked kem)
abbrev Guest (L : Line) (kem : Kem) := Prog (Visit L kem) Visit.Ans
/-- A world from the points of calls and of looks. -/
def world (send look : Points N) : (c : Visit L kem) → State N → Prog (Cell L kem) Cell.Ans (c.Ans × State N)
  | .send (.inl _), s => pure (s.v.keys, s)
  | .send (.inr x), s => (code F i x s).via (reader i send s)
  | .ask p, s | .look p, s => (·, s) <$> reader i look s (s.γ, s.v.shown p.1 p.2, p)
def hosted (w : ℕ) (b : Bool) := world (N := N) F i (point w open') (looked i w b)
def free := world (N := N) F i (point i ranked) (point i ranked)
/-- The values of reads in free, on the tables g. -/
def freely (g : (z : Cell L kem) → z.Ans) (s : State N) (c : Sight N) : c.Ans := eval g (reader i (point i ranked) s c)
variable (N) (m : ℕ) (n : L.Place → ℕ) (u : ℕ)
def begin (κ : Pairs L kem) (e : Early L → Key) (f : N.H → Key) : State N :=
  ⟨f, start κ (N.early e f), [], .first L m n u, N.first, False, fun _ => False⟩
/-- The mean over the start and the run. -/
def total (h : (c : Visit L kem) → State N → Prog (Cell L kem) Cell.Ans (c.Ans × State N)) (p : Guest L kem α) (φ : α → State N → ℝ≥0∞) : ℝ≥0∞ :=
  mean (pairsLaw L kem) fun κ => mean (unif (Early L → Key)) fun e => mean (unif (N.H → Key)) fun f => runs Cell.law h p (begin N m n u κ e f) φ
/-- A caller of the stores as a player of Hide. -/
def visit : (x : Steady.Hatch L kem) → Guest L kem x.Reply
  | .inl x => .ask (.send (.inr x)) .ret | .inr z => .ask (.ask z) .ret
def guest (B : Steady.Opener' L kem) : Guest L kem Bool := .ask (.send (.inl ())) fun ek => (B ek).via visit
/-- The player keeps the order, the form and the counts. -/
def Meek : Turns L → Guest L kem α → Prop
  | _, .ret _ => True
  | ρ, .draw q k => ∀ y ∈ q.support, Meek ρ (k y)
  | ρ, .ask (.send (.inr x)) k => ρ.Lets x ∧ ∀ y, Meek (ρ.next x) (k y)
  | ρ, .ask (.send (.inl _)) k | ρ, .ask (.ask _) k | ρ, .ask (.look _) k => ∀ y, Meek ρ (k y)

/-! ## What a naming must meet -/
/-- Each written point has the form of its step, and its handle has the ends of the key that it enters. -/
def Fit (γ : Ghost L kem H) (l : List (Mark L kem.CT)) : Prop := ∀ z η c, γ.W z = some (η, c) → ∃ e ∈ γ.tied η,
  (∃ s, z = .own (.inr s) ∧ e = (s, s) ∧ i = 2) ∨
  (∃ ct a b p q tid lo hi r, z = cell (.capsule ct a b) (.pair p q tid lo hi) ∧ e = (a, b) ∧ .aimed a r p q tid b ∈ l ∧ i = 4) ∨
  ∃ tid lo hi a b rid p q c', z = cell (.link tid lo hi a b) (.stored rid p q) ∧ Alike e (a, b) ∧ Alike e ((c', p), c', q) ∧ i = 5
/-- Two states of the stores that differ in keys alone. -/
structure Like (v v' : Vault L kem) : Prop where
  (keys : v'.keys = v.keys) (fallen : v'.fallen = v.fallen) (dest : v'.dest = v.dest) (link : v'.link = v.link) (origin : v'.origin = v.origin)
  (inner : v'.inner = v.inner) (dk : ∀ a, (v'.ring a).dk = (v.ring a).dk) (sent : ∀ a, (v'.ring a).sent = (v.ring a).sent)
  (label : ∀ a u, v'.label a u = v.label a u) (used : ∀ h y, (∃ k, .used h k y true ∈ v'.log) ↔ ∃ k, .used h k y true ∈ v.log)
/-- The machines whose corruption shows a key of the start. -/
def endsOf : Early L → Seat L × Seat L | .inl s => (s, s) | .inr p => ((0, p.1), 0, p.2)
/-- No point is written, and the keys at the start are uniform. -/
def Static : Prop := (∀ z, N.first.W z = none) ∧ (∀ x v γ c, (N.plant x v γ c).W = γ.W) ∧
  ∀ φ : (Early L → Key) → ℝ≥0∞, mean (unif _) φ = mean (unif (Early L → Key)) fun e => mean (unif (N.H → Key)) fun f => φ (N.early e f)
/-- The keys at the start do not read the names. A handle is written at one point, and a point is written before it is read. -/
def Written : Prop := (∀ e f, N.early e f = e) ∧ ∃ Ok : Ghost L kem N.H → Prop, Ok N.first ∧ ∀ γ, Ok γ →
  (∀ z z' η c c', γ.W z = some (η, c) → γ.W z' = some (η, c') → z = z') ∧
  (∀ z, γ.W z ≠ none → (∃ s, z = .own (.inr s) ∧ Steady.Shut (i - 1) (.hk s : Label L kem.CT)) ∨
    ∃ h y, z = cell h y ∧ Steady.Shut (i - 1) h ∧ (Paired y ∨ ∃ r p q, y = .stored r p q)) ∧
  ∀ x v c, Ok (N.plant x v γ c) ∧ ∀ z, (N.plant x v γ c).W z = γ.W z ∨ γ.W z = none ∧
    ∃ h y, z = cell h y ∧ (∀ k, .used h k y true ∉ v.log) ∧ ∀ p ∈ probed v x, p.2.2.input ≠ y
variable {N} in
def Base (κ : Pairs L kem) (s : State N) : Prop := (∃ Q, Sane κ Q s.ρ.room (s.v, s.l)) ∧ Fit i s.γ s.l
structure Laws (b : ℕ) : Prop where
  few : ∀ x, #{η | N.may η x} ≤ b
  stays : ∀ x v γ c η e, γ.tied η = some e → (N.plant x v γ c).tied η = some e
  fit₀ : Fit i N.first []
  fit : ∀ κ Q ρ v l x γ c, Sane κ Q ρ (v, l) → ρ.Lets x → .odd ∉ warned l v x ++ l → Fit i γ l → Fit i (N.plant x v γ c) l
  blind : ∀ x v v' γ c c', Like v v' → (c' = c ∨ ∃ s ek r me k tid got y h, x = .key s ek (.link r me k tid got) ∧ (v.ring s).sent r k = some y ∧
    v.label s (.got got) = some h ∧ γ.W (cell h (half me k tid y.1 got k me)) ≠ none) → N.plant x v' γ c' = N.plant x v γ c
  start : ∀ e f η y z, N.early e (update f η y) z ≠ N.early e f z → N.first.tied η = some (endsOf z)
  drawn : Static N ∨ Written i N
  covers : ∀ g κ e f m n, ∃ I : State N → Prop, I (begin N m n u κ e f) ∧ ∀ s x, I s → Base i κ s → s.Fresh i x → s.ρ.Lets x →
    ¬ s.Misfit F i x ∧ (¬ (pass F i (freely i g s) x s).2.Stop i → I (pass F i (freely i g s) x s).2)

/-! ## The parts -/
/-- Two ways to read a program give related results. -/
def Twins : Prop := ∀ (C Z Z' β : Type) (Y : C → Type) (V : Z → Type) (V' : Z' → Type) (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z))
  (a : (c : C) → Pt V (Y c)) (a' : (c : C) → Pt V' (Y c)) (Rel : β → β → Prop) (p : Prog C Y β),
  (∀ c, (ν (a c).1).map (a c).2 = (ν' (a' c).1).map (a' c).2) → Det a a' Rel p (fun _ => none) →
  Coupled Rel 1 0 (lazy ν (p.via fun c => (a c).read) fun _ => none) (lazy ν' (p.via fun c => (a' c).read) fun _ => none)
variable {N} in
/-- Both runs have stopped in one way. -/
def Split (s s' : State N) : Prop := (s.Lost ↔ s'.Lost) ∧ (s.Lost ∨ ∃ t, t <:+ s.l ∧ t <:+ s'.l ∧ Spoilt i t)
/-- One statement for all steps on keys and all namings that meet the laws. -/
def Every (p : ∀ {E : Evaluator} {L : Line} {kem : Kem}, Prims E L kem.CT → ℕ → Naming L kem → (m : ℕ) → (L.Place → ℕ) → (u b : ℕ) → Prop) : Prop :=
  ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) i N m n u b, 1 ≤ i → i ≠ 3 → Laws F i N u b → p F i N m n u b
/-- World false of each host agrees with free until the comparison stops. -/
def Falses : Prop := Every fun {_ L kem} F i N m n u _ => ∀ w, w = i - 1 ∨ w = i → ∀ (α : Type) (p : Guest L kem α) (φ φ' : α → State N → ℝ≥0∞),
  (∀ a s, φ a s ≤ 1) → (∀ a s, φ a s ≤ φ' a s) → (∀ a a' s s', Split i s s' → φ a s ≤ φ' a' s') →
  total N m n u (hosted F i w false) p φ ≤ total N m n u (free F i) p φ' ∧ total N m n u (free F i) p φ ≤ total N m n u (hosted F i w false) p φ'
/-- In free no program names a point that is hit, and a meek one seldom loses. -/
def Frees : Prop := Every fun {_ L kem} F i N m n u b =>
  (∀ p : Guest L kem (Option (Key × PrfIn kem.CT)),
    total N m n u (free F i) p (fun o s => ind (∃ z ∈ o, ¬ s.Stop i ∧ s.Hit z.1 z.2)) ≤ b * (2 ^ 256 : ℝ≥0∞)⁻¹) ∧
  ∀ p : Guest L kem Bool, Meek (.first L m n u) p → total N m n u (free F i) p (fun _ s => ind s.Lost) ≤ 256 * m * (b * (2 ^ 256 : ℝ≥0∞)⁻¹)
/-- World true of each host is its level. -/
def Trues : Prop := Every fun {_ L kem} F i N m n u _ => ∀ w, w = i - 1 ∨ w = i → ∀ fin (B : Steady.Opener' L kem),
  ENNReal.ofReal ((Steady.level F w fin).chance B) = total N m n u (hosted F i w true) (guest B) fun b s => ind (fin b s.l)
/-- Step i has a naming with the bound b. -/
def Exists' (i : ℕ) (b : Line → ℕ → ℕ) : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) u, ∃ N, Laws F i N u (b L u)
def Namings : Prop := Exists' 1 (fun L _ => 128 * (L.last + 1) + 1) ∧ Exists' 2 (fun L _ => L.last + 1) ∧ Exists' 4 (fun _ u => 4 * u) ∧
  Exists' 5 fun _ u => 2 * u

/-! ## First facts -/
variable {N}
theorem eval_code (G : (c : Sight N) → c.Ans) (x s) : eval G (code F i x s) = pass F i G x s := by
  have e : eval G ((probe s.v x).via fun ρ => call (s.γ, ρ)) = eval (fun ρ => G (s.γ, ρ)) (probe s.v x) := eval_via ..
  rw [code, eval_bind, e]; dsimp only
  rw [eval_map, eval_via]; simp only [eval_call, eval_stores]; rfl
theorem noDraw_probe (v : Vault L kem) (x) : NoDraw (probe v x) := by unfold probe; cases probed v x; exacts [trivial, noDraw_call _]
theorem noDraw_code (x) (s : State N) : NoDraw (code F i x s) :=
  noDraw_bind (noDraw_via (noDraw_probe ..) fun _ => noDraw_call _) fun _ => noDraw_map _ (noDraw_via (noDraw_stores ..) fun _ => noDraw_call _)
theorem noDraw_reader (pt : Points N) (s c) : NoDraw (reader i pt s c) := by
  unfold reader; cases written i s.f s.v.Inner c; exacts [noDraw_map _ (noDraw_call _), trivial]
theorem noDraw_world (send look : Points N) (c s) : NoDraw (world F i send look c s) := by
  rcases c with (_ | x) | p | p
  exacts [trivial, noDraw_via (noDraw_code ..) (noDraw_reader i send s), noDraw_map _ (noDraw_reader ..), noDraw_map _ (noDraw_reader ..)]
theorem pass_l (G : (c : Sight N) → c.Ans) (x s) : (pass F i G x s).2.l = added F (fun ρ => G (planted G x s, ρ)) x (s.v, s.l) ++ s.l :=
  ledger_turn ..
theorem probed_raw {v : Vault L kem} {x p} (e : probed v x = some p) : (p.1, p.2.1, p.2.2.input) ∈ raws F v x := by
  unfold probed at e
  split at e
  · obtain ⟨y, z, rfl⟩ := Option.map_eq_some_iff.1 e
    simp only [raws, firsts, reads, z]; exact List.mem_cons_self
  · cases e
end Graupel.Reshare.Moves.Named

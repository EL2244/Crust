import RobustTables.Statement.Rate
import RobustTables.Proof.Ends.Plan
import MoulinTables.Proof.Use.Sound
import MoulinTables.Proof.Honest.Pass

/-! # The rate of the verdict: the plan

Each nonce has a *worth*, a lower bound on its chance to pass over a fresh challenge and a fresh kit. A *gauge* reads the true values at the end of a run. It adds a cost for each
committed attempt and a value for each complete list. On a sound end the counts of the books lie under this sum. The sum is carried down to the ideal steps, where all hidden values are
cells of one random table. There a nonce is fresh at its Commit, and the coin and the kits of a list are fresh when the list is complete, so the mean of the sum is small. -/
noncomputable section
namespace RobustTables.Rate
open Common Common.KeyOnly MoulinTables Finset Function Classical Firm
open MoulinCores (Chal bits)
open RobustTables.Ends (Told)
open Moulin (Digits)
open scoped ENNReal
variable {p : Profile} {α β : Type}

/-! ## Code that reads the true values -/
/-- The hash, the shifts and the items. -/
inductive Look (p : Profile) | hash (z : Bytes) | shift (κ : Toss) (l : Listing p) (i : ℕ) | nonce (a : Name) | kit (κ : Name) | coin (n : Name)
abbrev Look.Val : Look p → Type | hash _ => Out | shift .. => Plus | nonce _ => Nonce p.seeds | kit _ => Kit p.seeds | coin _ => Toss
abbrev Reader (p : Profile) := Prog (Look p) Look.Val
def see (z : Look p) : Reader p z.Val := call z
/-- The values in the vault. A shift that is missing is drawn. -/
def reads : (z : Look p) → Vault p → P (z.Val × Vault p)
  | .hash z, V => (·, V) <$> call z
  | .shift κ l i, V => sample (Vault.answer 0 (.plus κ l i) V)
  | .nonce a, V => pure (V.nonces a, V) | .kit κ, V => pure (V.kits κ, V) | .coin n, V => pure (V.coins n, V)
/-- The call names no item outside the list. -/
def Look.In (l : Listing p) : Look p → Prop
  | nonce a => .attempt a ∈ l.items | kit κ => .kit κ ∈ l.items | coin n => n = l.coin | _ => True
/-- Each call on each path meets `t`. -/
def Only {Q : Type} {R : Q → Type} (t : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Only t (k b) | .ask x k => t x ∧ ∀ r, Only t (k r)

/-! ## Gauges -/
/-- A cost for each committed attempt with a bound `a` on its mean, and a value for each complete list with a bound `b` on its mean. -/
structure Gauge (p : Profile) where (cost : Pair → ℝ≥0∞) (a : ℝ≥0∞) (val : Listing p → Reader p ℝ≥0∞) (b : ℝ≥0∞)
/-- The sum over the attempts `S` and the lists `L`. What is left under the cap counts at the bounds on the means. -/
def Gauge.total (G : Gauge p) (Q : ℕ) (S : Set Name) (L : Set (Listing p)) : Reader p ℝ≥0∞ :=
  if h : S.Finite ∧ L.Finite ∧ S.ncard ≤ Q ∧ L.ncard ≤ Q then do
    let u : List ℝ≥0∞ ← h.1.toFinset.toList.mapM fun a => (fun n : Nonce p.seeds => G.cost n.x) <$> see (.nonce a)
    let v : List ℝ≥0∞ ← h.2.1.toFinset.toList.mapM G.val
    pure (u.sum + G.a * (Q - S.ncard : ℕ) + v.sum + G.b * (Q - L.ncard : ℕ))
  else pure 0
/-- A coin with the chance `t / 2 Q`, cut at 1. -/
def weighed {Z : Type} {V : Z → Type} (Q : ℕ) (t : ℝ≥0∞) : Prog Z V Prop := (· = true) <$> sample (biased (t / (2 * Q)))
/-- The lists on which all honest signers have sent List. -/
def complete (C : Finset p.Party) (called : p.Party → Set (View p)) : Set (Listing p) := {l | l.Valid ∧ ∀ j ∈ l.signers \ C, l.base ∈ called j}
/-- The last test, as code that reads. -/
def Gauge.last (G : Gauge p) (C : Finset p.Party) (Q : ℕ) (B : Book p) : Reader p Prop := G.total Q B.committed (complete C B.called) >>= weighed Q
/-- The last test on a vault. -/
def Gauge.test (G : Gauge p) (C : Finset p.Party) (Q : ℕ) (B : Book p) (V : Vault p) : P Prop := Prod.fst <$> (G.last C Q B).serve reads V

/-- A lower bound on the chance of a pass under a fresh kit with a small known error. -/
def gain (p : Profile) (s x : Pair) (c : Chal) : ℝ≥0∞ := .ofReal (0.563 * Honest.kept .three (widest p.seeds) (logRatio .three (shift c s) x))
/-- The worth of a nonce. -/
def worth (p : Profile) (s x : Pair) : ℝ≥0∞ := mean (given ballLaw Admitted) (gain p s x)
/-- Pick at position `i` under the coin `κ`. -/
def pickAt (A : Mat) (l : Listing p) (κ : Toss) (mu : Bytes) (i : ℕ) (w : Digits) : Reader p (Option Chal) := do
  let y : Plus ← see (.shift κ l i)
  firstAdmitted <$> each 16 fun j => Prod.snd <$> challengeOf (fun z => see (.hash z)) mu (p.candidate A w y j)
/-- The walk along the live positions on true values. It adds their worths, and 1 if none passes. -/
def walk (key : Key) (l : Listing p) (κ : Toss) (mu : Bytes) : List Position → ℕ → Reader p ℝ≥0∞
  | [], _ => pure 1
  | x :: rest, i => do
    let n : Nonce p.seeds ← see (.nonce x.attempt)
    (← pickAt key.1.2 l κ mu i x.commit).elim (pure 1) fun c => do
      let φ : Kit p.seeds ← see (.kit x.kit)
      if φ.Passes .three (index p.seeds (statistic key.2 n c + φ.mask)) then pure (worth p key.2 n.x)
      else (worth p key.2 n.x + ·) <$> walk key l κ mu rest (i + 1)
/-- The value 1 if some position has no pick. -/
def gap (key : Key) (l : Listing p) (κ : Toss) (mu : Bytes) : List Position → ℕ → Reader p ℝ≥0∞
  | [], _ => pure 0
  | x :: rest, i => do (← pickAt key.1.2 l κ mu i x.commit).elim (pure 1) fun _ => gap key l κ mu rest (i + 1)
/-- Reads the coin and the digest of the message. -/
def onList (key : Key) (l : Listing p) (f : Toss → Bytes → Reader p β) : Reader p β := do
  let κ : Toss ← see (.coin l.coin); f κ (← digest (fun z => see (.hash z)) key.pub.pk l.msg)
/-- The error for points that are not fresh, in a table of `N` points. -/
def stale (N : ℕ) : ℝ≥0∞ := .ofReal ((N + 600) * bits 370)
def rateGauge (p : Profile) (key : Key) (N : ℕ) : Gauge p :=
  ⟨fun x => 1 - worth p key.2 x, .ofReal 0.44, fun l => onList key l fun κ mu => walk key l κ mu l.positions 0, 1 + stale N⟩
def blankGauge (p : Profile) (key : Key) (n₁ N : ℕ) : Gauge p :=
  ⟨0, 0, fun l => if l.positions.length ≤ n₁ then onList key l fun κ mu => gap key l κ mu l.positions 0 else pure 0,
    min 1 (.ofReal (n₁ * (1 - challengeShare) ^ 16)) + stale N⟩

/-! ## The ideal steps, as code that calls the vault -/
/-- The hash, the calls of the vault, and a reveal. -/
abbrev Act (p : Profile) := Bytes ⊕ (Ask p ⊕ Item)
abbrev Act.Reply : Act p → Type := Two (fun _ => Out) (Two Ask.Reply Hidden)
abbrev Steps (p : Profile) := Prog (Act p) Act.Reply
def act (x : Act p) : Steps p x.Reply := call (R := Act.Reply) x
/-- Any law for the sums that Commit shows. -/
abbrev Draws (p : Profile) := Name → Finset p.Party → Split p → Nonce p.seeds → PMF (Vec 5 Fq × Vec 6 Fq)
/-- The host of the base game, with its calls of the vault left open. -/
def baseAct (C C' : Finset p.Party) (Q : ℕ) : (x : Bytes ⊕ Base p) → (Spare × Told) × Book p →
    Steps p (Two (fun _ => Out) Base.Reply x × (Spare × Told) × Book p)
  | .inl z, s => (·, s) <$> act (.inl z)
  | .inr (.call x), ((U, said), B) => if U.Lets x then (fun r => (r.1, (U.after x, recorded said x r.1), r.2)) <$>
      (Book.step C C' Q x B).via (fun | .inl z => act (.inl z) | .inr y => act (.inr (.inl y))) else pure (x.refuse, (U, said), B)
  | .inr (.reveal y), ((U, said), B) => if y ∈ B.made ∧ y ∉ U.used ∧ ∀ n, y ≠ .coin n then
      (fun v => (some v, ({ U with shown := insert y U.shown }, said), B)) <$> act (.inr (.inr y)) else pure (none, (U, said), B)
  | .inr (.again n), s => pure (s.1.2 n, s)
def baseCode (C C' : Finset p.Party) (Q : ℕ) (A : BasePlayer p α) : Steps p (α × (Spare × Told) × Book p) :=
  A.serve (baseAct C C' Q) (({}, fun _ => none), {})
/-- The vault, where Commit draws by `D`. -/
def keepBy (key : Key) (D : Draws p) : (x : Act p) → Vault p → P (x.Reply × Vault p)
  | .inl z, V => (·, V) <$> call z
  | .inr (.inl (.commit a C s)), V => (·, V) <$> sample (D a C s (V.nonces a))
  | .inr (.inl x), V => sample (Vault.answer key x V)
  | .inr (.inr y), V => pure (hidden V y, V)

/-! ## The rules -/
/-- The items that were made and those whose hidden values were read, the committed attempts and the complete lists. -/
structure Ghost (p : Profile) where (made opened : Set Item := ∅) (tried : Finset Name := ∅) (lists : Finset (Listing p) := ∅)
def Ghost.Allows (u : Ghost p) : Act p → Prop
  | .inr (.inl (.nonce a _)) => .attempt a ∉ u.made | .inr (.inl (.kit κ _)) => .kit κ ∉ u.made | .inr (.inl (.coin n)) => .coin n ∉ u.made
  | .inr (.inl (.commit a ..)) => .attempt a ∈ u.made ∧ .attempt a ∉ u.opened ∧ a ∉ u.tried
  | .inr (.inl (.complete l)) => l ∉ u.lists ∧ .coin l.coin ∈ u.made ∧ .coin l.coin ∉ u.opened ∧ l.positions.length ≤ 16 ∧ l.items.Nodup ∧
      ∀ x ∈ l.positions, .attempt x.attempt ∈ u.made ∧ .kit x.kit ∈ u.made ∧ .kit x.kit ∉ u.opened
  | _ => True
def Ghost.note (u : Ghost p) : Act p → Ghost p
  | .inr (.inl (.nonce a _)) => { u with made := insert (.attempt a) u.made }
  | .inr (.inl (.kit κ _)) => { u with made := insert (.kit κ) u.made }
  | .inr (.inl (.coin n)) => { u with made := insert (.coin n) u.made }
  | .inr (.inl (.commit a ..)) => { u with opened := insert (.attempt a) u.opened, tried := insert a u.tried }
  | .inr (.inl (.complete l)) => { u with opened := insert (.coin l.coin) u.opened, lists := insert l u.lists }
  | .inr (.inl (.mask a κ _)) | .inr (.inl (.verdict a κ ..)) => { u with opened := insert (.attempt a) (insert (.kit κ) u.opened) }
  | .inr (.inr y) => { u with opened := insert y u.opened }
  | _ => u
/-- Each call is allowed, and each result meets `t` with the last record. -/
def Ruled (t : α → Ghost p → Prop) : Steps p α → Ghost p → Prop
  | .ret a, u => t a u
  | .draw _ k, u => ∀ b, Ruled t (k b) u
  | .ask x k, u => u.Allows x ∧ ∀ r, Ruled t (k r) (u.note x)

/-! ## Hidden values as cells of one table -/
inductive Cell (p : Profile) | hash (z : Bytes) | shift (κ : Toss) (l : Listing p) (i : ℕ) | nonce (a : Name) | kit (κ : Name) | coin (n : Name)
abbrev Cell.Val : Cell p → Type | hash _ => Out | shift .. => Plus | nonce _ => Pair × Vec 5 Fq | kit _ => (Fp × Fp) × ℕ × ℕ | coin _ => Toss
def Cell.law : (z : Cell p) → PMF z.Val
  | hash _ | shift .. | coin _ => unif _ | nonce a => Hidden.law (.attempt a) | kit κ => Hidden.law (.kit κ)
abbrev OnCells (p : Profile) := Prog (Cell p) Cell.Val
def cell (z : Cell p) : OnCells p z.Val := call z
/-- What has shown of the items that were made. -/
structure Faces (p : Profile) where
  (covers : Name → Option (Cover p.seeds) := fun _ => none) (faces : Name → Option (Face p.seeds) := fun _ => none) (coins : Set Name := ∅)
/-- The nonce with a true reply. -/
def nonceOf {m : ℕ} (s : Pair) (r : Cover m) (c : Pair × Vec 5 Fq) : Nonce m := ⟨r, c.1, (fun i => (product c.1 s i : Short)) - ∑ U, r.known U - r.reply, c.2⟩
/-- The values from the cells. An item that was not made holds zeros, as in the vault. -/
def fromCells (key : Key) (s : Faces p) : (z : Look p) → OnCells p z.Val
  | .hash z => cell (.hash z) | .shift κ l i => cell (.shift κ l i)
  | .nonce a => (s.covers a).elim (pure (({} : Vault p).nonces a)) fun r => nonceOf key.2 r <$> cell (.nonce a)
  | .kit κ => (s.faces κ).elim (pure (({} : Vault p).kits κ)) fun φ => (fun c : (Fp × Fp) × ℕ × ℕ => ⟨φ, c.1, c.2⟩) <$> cell (.kit κ)
  | .coin n => if n ∈ s.coins then cell (.coin n) else pure 0
/-- The vault on cells. -/
def lateBy (key : Key) (D : Draws p) : (x : Act p) → Faces p → OnCells p (x.Reply × Faces p) := fun x s => let rd := fromCells key s
  match x with
  | .inl z => (·, s) <$> cell (.hash z)
  | .inr (.inl .key) => pure (if KeyTest key.2 then some key.pub else none, s)
  | .inr (.inl (.nonce a known)) => (fun e => (e, { s with covers := update s.covers a (some ⟨known, e⟩) })) <$> sample (unif _)
  | .inr (.inl (.kit κ known)) => (fun r : (Fin p.seeds → Fp) × Dial => (r, { s with faces := update s.faces κ (some ⟨fun U => (known U, r.1 U), r.2⟩) })) <$> sample (unif _)
  | .inr (.inl (.coin n)) => pure ((), { s with coins := insert n s.coins })
  | .inr (.inl (.commit a C u)) => do let n : Nonce p.seeds ← rd (.nonce a); (·, s) <$> sample (D a C u n)
  | .inr (.inl (.plus κ l i)) => (·, s) <$> cell (.shift κ l i)
  | .inr (.inl (.complete l)) => (·, s) <$> rd (.coin l.coin)
  | .inr (.inl (.mask a κ c)) => do let n : Nonce p.seeds ← rd (.nonce a); let φ : Kit p.seeds ← rd (.kit κ); pure (statistic key.2 n c + φ.mask, s)
  | .inr (.inl (.verdict a κ c D)) => do
    let n : Nonce p.seeds ← rd (.nonce a); let φ : Kit p.seeds ← rd (.kit κ)
    pure (if φ.Passes .three (index p.seeds D) then some (n.mask + modq (scale c key.2.1)) else none, s)
  | .inr (.inr (.attempt a)) => (fun n : Nonce p.seeds => ((n.x, n.mask), s)) <$> rd (.nonce a)
  | .inr (.inr (.kit κ)) => (fun φ : Kit p.seeds => ((φ.hidden, φ.coin), s)) <$> rd (.kit κ)
  | .inr (.inr (.coin _)) => pure ((), s)
/-- The mean of a value that is read from cells, from the table `T` on. -/
def expect (key : Key) (s : Faces p) (T : Tab (Cell.Val (p := p))) (c : Reader p ℝ≥0∞) : ℝ≥0∞ := mean (lazy Cell.law (c.via (fromCells key s)) T) id
/-- The coin and the kits of the list were made and not read, the kits have small known errors, and the nonces were made. -/
def Unread (s : Faces p) (T : Tab (Cell.Val (p := p))) (l : Listing p) : Prop := l.coin ∈ s.coins ∧ T (.coin l.coin) = none ∧ l.positions.length ≤ 16 ∧ l.items.Nodup ∧
  ∀ x ∈ l.positions, s.covers x.attempt ≠ none ∧ (∃ φ ∈ s.faces x.kit, φ.Small) ∧ T (.kit x.kit) = none
/-- What the bound on the mean asks of a gauge, for tables of at most `N` points. -/
structure Gauge.Ok (G : Gauge p) (key : Key) (N : ℕ) : Prop where
  cost : (∀ x, G.cost x ≤ 1) ∧ G.a ≤ 1 ∧ mean Row.three.table G.cost ≤ G.a
  top : G.b ≤ 17 ∧ ∀ l, l.positions.length ≤ 16 → Leaves (· ≤ 17) (G.val l)
  only : ∀ l, Only (Look.In l) (G.val l)
  fresh : ∀ s T l, Tab.size T ≤ N → Unread s T l → expect key s T (G.val l) ≤ G.b

/-! ## The books against the book -/
/-- The attempts that a list has taken from the stock. -/
def taken (y : Listing p × (Name → Vec 5 Fq) × Ending p) : List Name := (y.1.positions.take (y.2.2.spent y.1.positions.length)).map (·.attempt)
def failed (B : Books p) : ℕ := B.batches.countP fun y => y.2.isLeft
def struck (B : Books p) : ℕ := B.lists.countP fun y => match y.2.2 with | .event .. => true | _ => false
/-- Facts on the books alone, at each end. -/
structure Tidy (Q β n₁ : ℕ) (B : Books p) : Prop where
  nodup : (B.given.map (·.attempt)).Nodup
  split : (B.given.map (·.attempt)).Perm (B.lists.flatMap taken ++ B.attempts.map (·.attempt))
  cap : B.given.length ≤ Q
  coins : (B.lists.map (·.1.coin)).Nodup
  sizes : ∀ y ∈ B.lists, 1 ≤ y.1.positions.length ∧ y.1.positions.length ≤ min n₁ 16 ∧ y.1.items.Nodup
  events : B.events = failed B + struck B
/-- The committed attempts and the complete lists, at each end. -/
structure Ledger (C : Finset p.Party) (Q β : ℕ) (B : Books p) (K : Book p) : Prop where
  given : ∀ y ∈ B.given, y.attempt ∈ K.committed
  dropped : ∃ D : Finset Name, #D ≤ β * failed B ∧ ∀ a ∈ K.committed, a ∈ B.given.map (·.attempt) ∨ a ∈ D
  cap : K.committed.ncard ≤ Q
  lists : ∀ l ∈ complete C K.called, l ∈ B.lists.map (·.1)
  complete : ∀ y ∈ B.lists, (∀ e m, y.2.2 ≠ .event e m) → y.1 ∈ complete C K.called
/-- The values of the sum under a fixed hash. -/
def Gauge.values (G : Gauge p) (C : Finset p.Party) (Q : ℕ) (H : Bytes → Out) (K : Book p) (V : Vault p) : Set ℝ≥0∞ :=
  (fixed (V := fun _ => Out) H (Prod.fst <$> (G.total Q K.committed (complete C K.called)).serve reads V)).support

/-! ## The steps -/
/-- From the holders on messages to the ideal steps, for any sampler and any test on the committed attempts, the views and the vault. -/
def Down : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (ν : Shares → PMF Pair) (key : Key) (α : Type) (A : X.Player α)
  (h h' m : ℕ), X.Fine C C' ε → A.Calls h h' m → ∃ (D : Draws p) (B : BasePlayer p α),
    (Law.Calls Sum.isLeft B (h + 1088 * m) ∧ Law.Calls Sum.isRight B (66 * m)) ∧ ∀ test : Set Name → (p.Party → Set (View p)) → Vault p → P Prop,
    Pr (do let r ← closed ν (played C C' Q key A); test r.2.2.1.desk.book.committed r.2.2.1.desk.book.called r.2.2.2) ≤
      Pr (do let r ← (baseCode C C' Q B).serve (keepBy key D) {}; test r.1.2.2.committed r.1.2.2.called r.2) + (3 * h' + 34 * m) * ε
/-- The base game keeps the rules, and the record holds the committed attempts and the complete lists. -/
def Rules : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (α : Type) (A : BasePlayer p α), p.Ok → C ⊆ C' → #C' ≤ p.f →
  Ruled (fun r u => ↑u.tried = r.2.2.committed ∧ ↑u.lists = complete C r.2.2.called) (baseCode C C' Q A) {}
def Counted : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (α : Type) (A : BasePlayer p α) (h m : ℕ),
  Law.Calls Sum.isLeft A h → Law.Calls Sum.isRight A m → Law.Calls (fun _ => true) (baseCode C C' Q A) (h + 600 * m)
/-- A call of a random table that nobody reads changes no later result. -/
def Touch : Prop := ∀ (Z α : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (β : Type) (c : Prog Z V β) (d : Prog Z V α) (T : Tab V) (φ : α → ℝ≥0∞),
  mean (lawWith (ro ν) c T) (fun r => mean (lazy ν d r.2) φ) = mean (lazy ν d T) φ
/-- Hidden values may be drawn when they are first read. It is exact. -/
def DrawLate : Prop := ∀ (p : Profile) (key : Key) (D : Draws p) (α : Type) (c : Steps p α) (t : α → Ghost p → Prop) (last : α → Reader p Prop), Ruled t c {} →
  law (do let r ← c.serve (keepBy key D) {}; Prod.fst <$> (last r.1).serve reads r.2) (fun _ => none) True ≤
    lazy Cell.law (do let r ← c.serve (lateBy key D) {}; (last r.1).via (fromCells key r.2)) (fun _ => none) True
/-- The mean of the sum. The last term pays for kits with large known errors. -/
def MeanBound : Prop := ∀ (p : Profile) (key : Key) (D : Draws p) (G : Gauge p) (Q n : ℕ) (α : Type) (c : Steps p α) (S : α → Set Name) (L : α → Set (Listing p)),
  G.Ok key (2 * n) → Ruled (fun r u => ↑u.tried = S r ∧ ↑u.lists = L r) c {} → Law.Calls (fun _ => true) c n →
  mean (lazy Cell.law (do let r ← c.serve (lateBy key D) {}; (G.total Q (S r.1) (L r.1)).via (fromCells key r.2)) fun _ => none) id ≤
    Q * (G.a + G.b) + n * (18 * Q * .ofReal (bits 340))
/-- The law of a pick from fresh values. -/
def pickLaw : PMF (Option Chal) := firstAdmitted <$> each 16 fun _ => ballLaw
/-- Under a fresh shift the pick is fresh. The table changes at points of the hash and at this shift alone. -/
def FreshPick : Prop := ∀ (p : Profile) (key : Key) (s : Faces p) (T : Tab (Cell.Val (p := p))) (l : Listing p) (κ : Toss) (mu : Bytes) (i : ℕ) (w : Digits) (N : ℕ),
  let law := lawWith (ro Cell.law) ((pickAt key.1.2 l κ mu i w).via (fromCells key s)) T
  (p.Ok → Spread key.1.2 → mu.length = 64 → Tab.size T ≤ N → T (.shift κ l i) = none → ∀ F : Option Chal → ℝ≥0∞, (∀ c, F c ≤ 1) →
    mean law (fun r => F r.1) ≤ mean pickLaw F + .ofReal ((N + 33) * bits 378)) ∧
  ∀ r ∈ law.support, Tab.size r.2 ≤ Tab.size T + 33 ∧ (∀ z, (∀ x, z ≠ .hash x) → z ≠ .shift κ l i → r.2 z = T z) ∧ ∀ c ∈ r.1, Fit c
/-- The facts on worths. -/
def Worths : Prop := ∀ (p : Profile) (s : Pair), p.Ok → size s.1 ≤ 4 → size s.2 ≤ 4 → KeyTest s →
  (∀ x c, gain p s x c ≤ 1) ∧ ENNReal.ofReal 0.56 ≤ mean Row.three.table (worth p s) ∧
  (∀ x, mean pickLaw (fun c => c.elim 0 (gain p s x)) = mean pickLaw fun c => c.elim 0 fun _ => worth p s x) ∧
  ∀ (r : Cover p.seeds) (c : Pair × Vec 5 Fq) (φ : Face p.seeds) (ch : Chal), Fit ch → φ.Small → gain p s c.1 ch ≤ mean (Hidden.law (.kit 0)) fun y =>
    ind ((Kit.mk φ y.1 y.2).Passes .three (index p.seeds (statistic s (nonceOf s r c) ch + (Kit.mk φ y.1 y.2).mask)))
def RateOk : Prop := ∀ (p : Profile) (key : Key) (N : ℕ), p.Ok → Usable key → KeyTest key.2 → stale N ≤ 1 → (rateGauge p key N).Ok key N
def BlankOk : Prop := ∀ (p : Profile) (key : Key) (n₁ N : ℕ), p.Ok → Spread key.1.2 → stale N ≤ 1 → (blankGauge p key n₁ N).Ok key N
/-- The books are tidy at each end. Under the rule on starts little stock is left, and a rule that stops at `s` passes has no more. Under a key that fails its test the books are empty.
Each step gives or drops at most `β` attempts outside its audit. -/
def Tidies : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (ε : ℝ) (H : Bytes → Out) (ν : Shares → PMF Pair) (key : Key)
  (next : Books p → Turn p) (n β n₁ : ℕ), X.Ok ε → X.Sized next β n₁ → ∀ r ∈ (ends C Z C' Q H ν key next n).support, let B := r.1.1
    Tidy Q β n₁ B ∧ (∀ σ, X.Starts next σ → B.attempts.length ≤ σ + β) ∧
    (∀ c, (∀ n e, c n e ≤ 1) → ∀ s, (∀ B l plan, next B = .list l plan → B.count c < s) → B.count c ≤ s) ∧ (¬ KeyTest key.2 → B.lists = []) ∧
    B.given.length + β * failed B ≤ β * n
def Ledgers : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (ε : ℝ) (H : Bytes → Out) (ν : Shares → PMF Pair) (key : Key)
  (next : Books p → Turn p) (n β n₁ : ℕ), X.Fine C C' ε → X.Sized next β n₁ → ∀ r ∈ (ends C Z C' Q H ν key next n).support,
    Ledger C Q β r.1.1 r.2.1.2.1.desk.book
/-- On a sound end the counts lie under the sum of the gauge. -/
def Beneath : Prop := ∀ (p : Profile) (C : Finset p.Party) (Q β n₁ N : ℕ) (H : Bytes → Out) (key : Key) (B : Books p) (K : Book p) (V : Vault p),
  Tidy Q β n₁ B → Ledger C Q β B K → (∀ y ∈ B.lists, y.2.2.Sound C H key V y.1 y.2.1) → B.events ≤ p.f →
  ((∀ x, worth p key.2 x ≤ 1) → ∀ t ∈ (rateGauge p key N).values C Q H K V,
    ENNReal.ofReal 0.56 * B.count Ending.tested + .ofReal 1.44 * Q ≤ t + (B.count Ending.passed +
      ENNReal.ofReal 0.44 * (p.f * max β n₁ + B.attempts.length + B.count Ending.skipped)) ∧
    ENNReal.ofReal 0.56 * B.count Ending.spent + .ofReal 1.44 * Q ≤ t + (B.count Ending.passed +
      ENNReal.ofReal 0.44 * B.attempts.length + .ofReal (p.f * max (0.44 * β : ℝ) n₁) + B.count Ending.skipped)) ∧
  ∀ t ∈ (blankGauge p key n₁ N).values C Q H K V, let b := min 1 (ENNReal.ofReal (n₁ * (1 - challengeShare) ^ 16))
    B.count Ending.blank + b * Q ≤ t + b * B.lists.length
/-- From a bound on sound ends to a bound on means. The gauge counts up to `L`, apart from the cap `Q` of the run. -/
def Master : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Z : X.Cheats) (Q L : ℕ) (ε : ℝ) (ν : Shares → PMF Pair) (key : Key)
  (next : Books p → Turn p) (n h h' m : ℕ) (G : Gauge p) (u v : Books p → ℝ≥0∞) (c δ : ℝ≥0∞), X.Fine C C' ε → (together C Z Q next n).Calls h h' m →
  G.Ok key (2 * (h + 40688 * m)) → c ≠ ⊤ → L * (G.a + G.b) ≤ c + L * δ →
  (∀ H, ∀ r ∈ (ends C Z C' Q H ν key next n).support, u r.1.1 + c ≤ 2 * L + v r.1.1 ∧ (Sound C next H key r.1.1 r.1.2 r.2.1 r.2.2 →
    ∀ t ∈ G.values C L H r.2.1.2.1.desk.book r.2.1.2.2, u r.1.1 + c ≤ t + v r.1.1)) →
  mean (ran C Z C' Q ν key next n) u ≤ mean (ran C Z C' Q ν key next n) v +
    L * (.ofReal (2 * (X.slip ε h' m + (3 * h' + 34 * m) * ε)) + δ + (h + 40688 * m : ℕ) * (18 * .ofReal (bits 340)))

end RobustTables.Rate

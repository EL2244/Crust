import OutsideTables.Statement.Wire.Translator
import Common.Tools.OracleTable

/-! # Messages apart from the book: the board, its forms and the steps between them -/
noncomputable section
namespace OutsideTables.Wire
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Chal bits)
open MoulinTables (Name Item Position Row Fp Split gram)
variable {p : Profile} (R : Rings p)

/-! ## The table of calls -/
/-- The table after the calls of one test. -/
def Seen.notes {ι : Type} (T : Seen p) (n : Name) (a : ι → p.Helper) (x : ι → Word) (c : ι → Long) (L : List ι) : Seen p :=
  L.foldl (fun T t => T.note (n, a t, c t) (x t)) T
theorem fold_hears {R : Rings p} {ι : Type} (M : Notes R) (n : Name) (a : ι → p.Helper) (x : ι → Word) (c : ι → Long) (L : List ι) :
    L.foldl (fun M t => M.hear (.commit n (a t) (x t)) (c t)) M = { M with log := M.log.notes n a x c L } := by
  induction L generalizing M with
  | nil => rfl
  | cons t L ih => rw [List.foldl_cons, ih]; rfl

/-! ## The board -/
/-- The true key, the named points of the key and the matrix. -/
structure Keyed where (values : KeyPart R) (named : p.Helper → KeyPart R) (A : Mat)
/-- A batch: its request, what is named, the true values of its items and the noises of all makers. -/
structure Job where (order : Order p) (ν : Named R) (values : Mine R) (noise : Name → p.Helper → Pair)
inductive Post
  | oracle (z : Oracle R) | mac (b : Name) (a : p.Helper) (j : p.Holder) (s : Sealed p) | key (K : Keyed R) | enrol (a : p.Helper) (S : Finset p.Holder)
  | hand (a : p.Helper) (b : Name) (J : Job R) | send (j : p.Holder) (l : Label R) | seeds (j : p.Holder) (l : Listing p) (e : Seeds p)
  | show (j : p.Holder) (l : Listing p) (i : ℕ) (b : Bool) (κ : p.Place → R.K) (c : p.Place → Word)
variable {R} in
abbrev Post.Reply : Post R → Type
  | oracle z => z.Val | mac .. => Word | key _ => Unit | enrol .. => Rows R | hand .. => Option (Handed R) | send _ l => l.Msg | seeds .. | «show» .. => Prop
structure Board extends Notes R where
  key : Option (Keyed R) := none
  jobs : Name → Option (Job R) := fun _ => none
  handed : Set (p.Helper × Name) := ∅
  count : ℕ := 0
  settled : Listing p → Option (Seeds p) := fun _ => none
  released : Set (Listing p × ℕ × Bool) := ∅
/-- The hidden parts of the tokens of an attempt and of the seeds of a coin, for each keeper. -/
inductive Hidden | tokens (n : Name) | seeds (n : Name)
abbrev Hidden.Val : Hidden → Type | tokens _ => p.Helper → R.Tok × (Bool → R.K) | seeds _ => p.Helper → Word
/-- All cells. The oracle `G` and the MACs are those of `Own`. -/
abbrev Cell := (Hidden ⊕ Table R) ⊕ Own R
abbrev Cell.Val : Cell R → Type := Two (Two (Hidden.Val R) Table.Val) Own.Val
def Cell.law : (c : Cell R) → PMF (c.Val R)
  | .inl (.inl (.tokens _)) | .inl (.inl (.seeds _)) => unif _ | .inl (.inr z) => z.law | .inr z => z.law
abbrev Work := Making R (Hidden ⊕ Table R) (Two (Hidden.Val R) Table.Val)
abbrev Host := (x : Post R) → Board R → Work R (x.Reply × Board R)
abbrev Caller := Prog (Post R) Post.Reply
variable {R}
def hidden (z : Hidden) : Work R (z.Val R) := call (R := Cell.Val R) (.inl (.inl z))
def tab (z : Table R) : Work R z.Val := call (R := Cell.Val R) (.inl (.inr z))
/-- Code of the protocol, on cells. -/
def lift {α : Type} (c : With R Empty (fun _ => Unit) α) : Work R α := c.via fun
  | .inl e => e.elim | .inr (.oracle z) => mine (.oracle z) | .inr (.mac b a j s) => mine (.mac b a j s) | .inr z => tab z
/-- The chance that a caller beside a host returns a true proposition. -/
def odds (h : Host R) (E : Caller R Prop) : ℝ := (lazy (Cell.law R) (Prod.fst <$> E.serve h {}) (fun _ => none) True).toReal
/-- At most `g` calls of `G` and `u` tests. -/
def Caller.Calls (E : Caller R Prop) (g u : ℕ) : Prop :=
  Law.Calls (fun | .oracle _ => true | _ => false) E g ∧ Law.Calls (fun | .seeds .. | .show .. => true | _ => false) E u

variable (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ)
/-- Bits are bits, and a noise is zero off its list of makers and at corrupt helpers. -/
def Job.Fine (J : Job R) : Prop := (∀ n j, J.values.bit n j = 0 ∨ J.values.bit n j = 1) ∧
  ∀ n a, (a ∉ p.wide n \ C → (J.noise n a).1 = 0) ∧ (a ∉ p.narrow n \ C → (J.noise n a).2 = 0)
namespace Board
variable (B : Board R)
def matrix : Mat := (B.key.map (·.A)).getD 0
/-- The part of a desk that the translator's code reads. -/
def desk : Desk R :=
  { book := { orders b := (B.jobs b).map (·.order) }, key := (B.key.map (·.named)).getD fun _ => {}, named b := (B.jobs b).map (·.ν), handed := B.handed }
/-- The true values of the key and of the batch `b`, with the lock keys and the screens and factors `g`. -/
def values (b : Name) (lock : R.L × R.K) (g : Name → GuardP R × Guard2 R) : Mine R :=
  let v := ((B.jobs b).map (·.values)).getD {}; let k := (B.key.map (·.values)).getD {}
  { v with s₁ := k.s₁, gram := k.gram, lock _ := lock, wiresP n := ((v.wiresP n).1, (g n).1), wires2 n := (g n).2 }
def noise (n : Name) : p.Helper → Pair := ((B.jobs n.unpair.1).map (·.noise n)).getD 0
/-- The commitments that a helper has sent. -/
def sealed (b : Name) (a : p.Helper) : Sealed p := (B.given b a).getD 0
/-- All honest helpers have handed the item to `S`. -/
def Holds (S : Finset p.Holder) (y : Item) : Prop :=
  ∃ J ∈ B.jobs (batch y), J.order.Has (batch y) y ∧ J.order.signers = S ∧ ∀ a ∉ C, (a, batch y) ∈ B.handed
/-- A signer lists a coin once, masks and opens a kit once, answers an attempt and a kit once, and keeps the order of steps at a position. -/
def Sends (j : p.Holder) : Label R → Prop
  | .list l => #l.signers = p.T ∧ B.Holds C l.signers (.coin l.coin) ∧ (∀ y ∈ l.items, B.Holds C l.signers y) ∧
      (∀ t, let a := p.keeper (.coin l.coin) t; a ∉ C → l.sealed t = (B.sealed l.coin.unpair.1 a).2 l.coin.unpair.2 t) ∧
      ∀ l', l'.coin = l.coin → j ∉ B.who (.list l')
  | .mask l i _ => j ∈ B.who (.list l) ∧ i < l.positions.length ∧ ∀ l' i' π', (l'.at i').kit = (l.at i).kit → j ∉ B.who (.mask l' i' π')
  | .open l i π _ => j ∈ B.who (.mask l i π) ∧ ∀ v', j ∉ B.who (.open l i π v')
  | .answer l i π v _ => j ∈ B.who (.open l i π v) ∧
      ∀ l' i' π' v' e', (l'.at i').attempt = (l.at i).attempt ∨ (l'.at i').kit = (l.at i).kit → j ∉ B.who (.answer l' i' π' v' e')
  | .respond l i π v => ∃ e, j ∈ B.who (.answer l i π v e)
def Allows : Post R → Prop
  | .oracle _ | .mac .. => True
  | .key _ => B.key = none
  | .enrol a S => a ∉ C ∧ B.key ≠ none ∧ #S = p.T
  | .hand a b J => a ∉ C ∧ B.key ≠ none ∧ J.order.Fits ∧ (a, b) ∉ B.handed ∧ J.Fine C ∧
      (B.jobs b = some J ∨ B.jobs b = none ∧ B.count + J.order.attempts ≤ cap)
  | .send j l => j ∈ l.listing.signers \ Cs ∧ B.Sends C j l
  | .seeds j l _ => j ∈ B.who (.list l)
  | .show j l i b _ c => (∃ π v e, j ∈ B.who (.answer l i π v e)) ∧ let n := (l.at i).attempt
      ∀ t, let a := p.keeper (.attempt n) t; a ∉ C → c t = (B.sealed n.unpair.1 a).1 n.unpair.2 t b
/-- The board once the job of a batch stands. -/
def withJob (b : Name) (J : Job R) : Board R := if B.jobs b = none then { B with
    jobs := update B.jobs b (some J), count := B.count + J.order.attempts
    image := fun n => if n.unpair.1 = b then Common.image B.matrix (∑ a, J.noise n a) else B.image n } else B
def note (j : p.Holder) (l : Label R) (m : l.Msg) : Board R :=
  { B with who := update B.who l (insert j (B.who l)), sent := update B.sent l (update (B.sent l) j m) }
end Board
def Post.refuse : (x : Post R) → x.Reply
  | oracle (.commit ..) | oracle (.show ..) | oracle (.wrap ..) | oracle (.cover ..) | mac .. | enrol .. | send .. => 0
  | key _ => () | hand .. => none | seeds .. | «show» .. => False
variable (R) in
/-- What differs between the boards: the messages, and a further condition on the two tests. -/
structure Form where
  enrol : p.Helper → Finset p.Holder → Board R → Work R (Rows R)
  hand : p.Helper → Name → Job R → Board R → Work R (Handed R × Board R)
  send : (j : p.Holder) → (l : Label R) → Board R → Work R (l.Msg × Board R)
  gated : Prop := False
def board (F : Form R) : Host R := fun x B => if B.Allows C Cs cap x then match x with
    | .oracle z => (fun v => (v, { B with toNotes := B.hear z v })) <$> B.read z
    | .mac b a j s => (·, B) <$> mine (.mac b a j s)
    | .key K => pure ((), { B with key := some K })
    | .enrol a S => (·, B) <$> F.enrol a S B
    | .hand a b J => (fun r => (some r.1, { r.2 with
        handed := insert (a, b) r.2.handed, given := update r.2.given b (update (r.2.given b) a (some r.1.sealed)) })) <$> F.hand a b J (B.withJob b J)
    | .send j l => F.send j l B
    | .seeds _ l e => (fun r => (r.1 ∧ (F.gated → B.settled l = some e), { B with toNotes := r.2 })) <$> B.reads e l.coin (· = l.sealed)
    | .show _ l i b κ c => let n := (l.at i).attempt
      (fun g => (g = c ∧ (F.gated → (l, i, b) ∈ B.released), B)) <$> each (p.h + 1) fun t => B.read (.show n (p.keeper (.attempt n) t) b (κ t))
  else pure (x.refuse, B)

/-! ## The forms -/
/-- The points of a helper. -/
def Board.points (B : Board R) (b : Name) (a : p.Helper) : Work R (Mine R) := do
  let lock ← tab .locks; let g ← each p.most fun i => tab (.guards (nameOf b i)); let ν := B.desk.naming b
  pure ((B.values b lock fun n => beyond g n.unpair.2).fill C' ν.slot ν.points a)
/-- The messages of the protocol. -/
def realForm : Form R where
  enrol a S B := do lift (enrol Cs (← B.points C' 0 a) a S)
  hand a b J B := do
    (·, B) <$> lift (hand C Cs (← B.points C' b a) (B.desk.naming b) B.matrix a (fun n => pure (J.noise n a)) b J.order)
  send j l B := (fun m => (m, B.note j l m)) <$> lift (send C Cs j l)
/-- A message is uniform, or completes the sum `total`, which may read a uniform value. A repeat gives the same message. -/
def sendBy (total : (l : Label R) → l.Msg → Board R → Work R l.Msg) (j : p.Holder) (l : Label R) (B : Board R) : Work R (l.Msg × Board R) :=
  if j ∈ B.who l then pure (B.sent l j, B) else do
    let u ← sample (unif l.Msg); let O := (l.listing.signers \ Cs).erase j
    let m ← if O ⊆ B.who l then (· - ∑ i ∈ O, B.sent l i) <$> total l u B else pure u
    pure (m, B.note j l m)
/-- A hand-off whose terms `d_a` are uniform or complete `Ω`, from its other parts. -/
def handBy (gift : Name → Work R (Gift R × (Bool → Word))) (kits : ℕ → Work R (Rows R)) (commit : Name → Work R Long) (a : p.Helper) (b : Name)
    (x : Order p) (B : Board R) : Work R (Handed R × Board R) := do
  let g ← each p.most fun i => let n := nameOf b i; if i < x.attempts then do
      let y ← gift n; let u ← sample (unif (Vec 6 Fq)); let O := (p.narrow n \ C).erase a
      let d := if a ∉ p.narrow n then 0 else if ∀ l ∈ O, (l, b) ∈ B.handed then B.image n - ∑ l ∈ O, B.terms n l else u
      pure ((y.1.1, d, y.1.2.2), y.2)
    else pure (0 : Gift R × (Bool → Word))
  let k ← each p.most fun t => if R.κ * t < x.kits then kits t else pure 0
  let c ← each p.most fun i => if i < x.coins then commit (nameOf b i) else pure 0
  let s := own (fun i _ => beyond (g · |>.2) i, fun i _ => beyond c i) b x a
  let macs ← each p.N fun j => if j ∈ x.signers \ Cs then mine (.mac b a j s) else pure 0
  pure (⟨(g · |>.1), k, s, macs⟩, { B with
    terms := fun n => if n.unpair.1 = b then update (B.terms n) a (beyond (g · |>.1.2.1) n.unpair.2) else B.terms n })
/-- The value at the place of an honest keeper, and zero at the others. -/
def honest {β : Type} [Zero β] (y : Item) (g : p.Helper → β) (t : p.Place) : β := if p.keeper y t ∈ C then 0 else g (p.keeper y t)
/-- **No pads of signers and none among `R₂`.** -/
def padForm : Form R where
  enrol := (realForm C C' Cs).enrol
  hand a b J B := do
    let m ← B.points C' b a; let ν := B.desk.naming b; let S := J.order.signers
    handBy C Cs (fun n => lift (gift C Cs m ν B.matrix a S n (J.noise n a)))
      (fun t => m.rows J.order.kits (.kits b t) a (S \ Cs) <$> tab (.rows (.kits b t))) (fun n => lift (sealing Cs ν a S n)) a b J.order B
  send := sendBy Cs fun l _ _ => do
    let S := l.listing.signers; let x := l.position; let z := homes (R := R) S x
    let r ← each 3 fun g => tab (.rows (z g)); let π ← tab (.parts x.attempt); let e ← tab (.seeds l.listing.coin)
    pure (∑ j ∈ S \ Cs, term (fun k => (k.grid R).weigh (R.senders (z k.group) k) C (r k.group k · j)) (honest C (.attempt x.attempt) (π · j))
      (honest C (.coin l.listing.coin) (e · j)) l)
/-- The true values under a label. -/
def Board.held (B : Board R) (l : Label R) (lock : R.L × R.K) (g : GuardP R × Guard2 R) : Held R := fun k =>
  let z := homes (R := R) l.listing.signers l.position k.group
  (B.values z.batch lock fun _ => g).vectors (((B.jobs z.batch).map (·.order.kits)).getD 0) z k
/-- **Rows are uniform,** and sums of shares are values less what is known. -/
def rowForm : Form R where
  enrol a S _ := rowsOf (.enrol S) a
  hand a b J B := let ν := B.desk.naming b; let S := J.order.signers
    handBy C Cs (fun n => do let y ← lift (gift C Cs {} ν B.matrix a S n (J.noise n a)); pure ((← rowsOf (.attempt n) a, y.1.2), y.2))
      (fun t => rowsOf (.kits b t) a) (fun n => lift (sealing Cs ν a S n)) a b J.order B
  send := sendBy Cs fun l _ B => do
    let S := l.listing.signers; let x := l.position
    let lock ← tab .locks; let g ← tab (.guards x.kit); let π ← tab (.parts x.attempt); let e ← tab (.seeds l.listing.coin)
    pure (term (B.held l lock g) (honest C (.attempt x.attempt) fun a => ∑ j ∈ S \ Cs, π a j)
      (honest C (.coin l.listing.coin) fun a => ∑ j ∈ S \ Cs, e a j) l - (← rest C B.desk l))
/-- The tokens of the keepers of an attempt, with their named parts. -/
def Board.tokens (B : Board R) (n : Name) : Work R (p.Helper → R.Tok × (Bool → R.K)) :=
  (· + (B.desk.naming n.unpair.1).token n) <$> hidden (.tokens n)
/-- The hand-off once tokens and seeds are single hidden values. -/
def partHand (a : p.Helper) (b : Name) (J : Job R) (B : Board R) : Work R (Handed R × Board R) :=
  handBy C Cs (fun n => do
      let r ← rowsOf (.attempt n) a; let y ← mine (.gifts n); let u := if a ∈ p.wide n then (y a).1 else 0
      if ∃ t, p.keeper (.attempt n) t = a then do
        let κ ← B.tokens n; let c₀ : Word ← mine (.oracle (.show n a false ((κ a).2 false))); let c₁ : Word ← mine (.oracle (.show n a true ((κ a).2 true)))
        pure ((r, 0, u, (y a).2.1), fun b => if b then c₁ else c₀)
      else pure ((r, 0, u, 0), 0))
    (fun t => rowsOf (.kits b t) a)
    (fun n => if ∃ t, p.keeper (.coin n) t = a then do mine (.oracle (.commit n a ((← hidden (.seeds n)) a + (B.desk.naming b).seed n a))) else pure 0)
    a b J.order B
/-- The sums of the streams for the wraps, by keeper. -/
def Board.wraps (B : Board R) (n : Name) : Work R (p.Place → Wrap R) := do
  let κ ← B.tokens n; let y ← mine (.gifts n)
  each (p.h + 1) fun t => let a := p.keeper (.attempt n) t
    if a ∈ C then pure 0 else (fun w : Wrap R => w - (y a).2.1) <$> mine (.oracle (.wrap n a (κ a).1))
/-- The response `Z`, the true number and the release under a label. -/
def Board.response (B : Board R) (n : Name) (c : Chal) : Vec 5 Fq := modq (∑ a, B.noise n a).1 + scale c (B.values 0 0 0).s₁
def Board.number (B : Board R) (l : Listing p) (i : ℕ) (π : Pick) : Fp := term (B.held (.mask l i π) 0 0) 0 0 (.mask l i π : Label R)
def Board.Passes (B : Board R) (κ : Name) (v : Fp) : Prop := (B.values κ.unpair.1 0 0).bit κ (cellOf p v) = 1
/-- The sum of the honest messages of Respond. -/
def Board.responded (B : Board R) (l : Listing p) (i : ℕ) (π : Pick) (v : Fp) : Work R (Vec 5 Fq) := do
  let n := (l.at i).attempt; let κ ← B.tokens n; let y ← mine (.gifts n); let r : Vec 5 Fq ← rest C B.desk (.respond l i π v)
  let V : p.Place → Vec 5 Fq ← each (p.h + 1) fun t => let a := p.keeper (.attempt n) t
    if a ∈ C then pure 0 else mine (.oracle (.cover n a (κ a).1 ((κ a).2 true)))
  pure (B.response n π.chal - r - ∑ a ∈ p.wide n \ C, (y a).1 - ∑ t, V t)
/-- **The messages for `y` and for the wraps are uniform,** and tokens and seeds are single values. -/
def partForm : Form R where
  enrol := (rowForm C Cs).enrol
  hand := partHand C Cs
  send := sendBy Cs fun l _ B => match l with
    | .list l => honest C (.coin l.coin) <$> hidden (.seeds l.coin)
    | .respond l i π v => B.responded C l i π v
    | l => do
      let x := l.position; let lock ← tab .locks; let g ← tab (.guards x.kit); let κ ← hidden (.tokens x.attempt)
      let w ← match l with | .answer .. => B.wraps C x.attempt | _ => pure 0
      pure (term (B.held l lock g) (fun t => (0, w t, honest C (.attempt x.attempt) κ t)) 0 l - (← rest C B.desk l))
/-- **No screen, factor or lock key.** The sums under Open are uniform, and those under Answer are tokens or uniform. -/
def screenForm : Form R where
  enrol := (rowForm C Cs).enrol
  hand := partHand C Cs
  send := sendBy Cs fun l u B => match l, u with
    | .list l, _ => honest C (.coin l.coin) <$> hidden (.seeds l.coin)
    | .mask l i π, _ => (fun r : Fp => B.number l i π - r) <$> rest C B.desk (.mask l i π)
    | .open .., u => pure u
    | .answer l i π v e, u => do
      let x := l.at i; let κ := honest C (.attempt x.attempt) (← hidden (.tokens x.attempt)); let w ← B.wraps C x.attempt
      let e' : R.L × R.K := ∑ j ∈ l.signers \ Cs, B.sent (.open l i π v) j + (← rest C B.desk (.open l i π v))
      let r : p.Place → R.Tok × (Bool → R.K) ← rest C B.desk (.answer l i π v e); let b := decide (B.Passes x.kit v)
      pure ((fun t => (if v = B.number l i π ∧ e.1 = e'.1 then (κ t).1 else (u t).1,
        if e.2 = e'.2 then update (u t).2 b ((κ t).2 b + ∑ t', w t' t b) else (u t).2)) - r)
    | .respond l i π v, _ => B.responded C l i π v
/-- **The code of the translator, on the true values.** If `gated` holds, the tests also ask what the functionality asks. -/
def lockForm (gated : Prop) : Form R where
  enrol := (rowForm C Cs).enrol
  hand a b J B := (fun r => (r.1, { B with toNotes := r.2 })) <$> handing C Cs B.desk B.toNotes a b J.order
  send j l B := do
    let named := B.found C l.listing; let e := l.listing.mix C named (← sample (unif (Seeds p)))
    let (v, i, z) : Fp × ℕ × Option (Vec 5 Fq) := match l with
      | .mask l i π => (B.number l i π, i, none)
      | .answer l i π v _ => (B.number l i π, i, if B.Passes (l.at i).kit v then some (B.response (l.at i).attempt π.chal) else none)
      | _ => (0, 0, none)
    let (m, M, released) ← fake C Cs B.desk B.toNotes j l e v (fun s => pure (z, insert (l.listing, i, z.isSome) s)) B.released
    let settles := l = .list l.listing ∧ (l.listing.signers \ Cs).erase j ⊆ B.who l ∧ named.isSome
    pure (m, { B with toNotes := M, released, settled := if settles then update B.settled l.listing (some e) else B.settled })
  gated := gated

/-! ## The steps between boards -/
/-- A bound between two forms, for all callers with these counts. -/
def Step (F F' : ∀ {p : Profile} {R : Rings p}, Finset p.Helper → Finset p.Helper → Finset p.Holder → Form R) (δ : ℕ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (ε ε' : ℝ) (E : Caller R Prop) (g u : ℕ), Fine C C' Cs R ε ε' →
    E.Calls g u → odds (board C Cs cap (F C C' Cs)) E ≤ odds (board C Cs cap (F' C C' Cs)) E + δ cap (g + (p.h + 1) * u) ε ε'
def StepPads : Prop := Step realForm padForm fun _ _ _ _ => 0
def StepRows : Prop := Step padForm (fun C _ Cs => rowForm C Cs) fun _ _ _ _ => 0
def StepParts : Prop := Step (fun C _ Cs => rowForm C Cs) (fun C _ Cs => partForm C Cs) fun _ _ _ _ => 0
def StepScreens : Prop := Step (fun C _ Cs => partForm C Cs) (fun C _ Cs => screenForm C Cs) fun cap _ ε ε' => (cap + 1) * ε + cap * ε'
def StepTies : Prop := Step (fun C _ Cs => screenForm C Cs) (fun C _ Cs => lockForm C Cs False) fun _ n ε _ => n * ε
def StepGates : Prop := Step (fun C _ Cs => lockForm C Cs False) (fun C _ Cs => lockForm C Cs True) fun _ n ε _ => n * ε + (n + 1) ^ 2 * bits 511
/-- The two ends. The game is a caller beside the real board, but for a forged MAC, and beside the last board this caller reads only what the ideal steps show. -/
def StepEnds : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (ε ε' : ℝ) (α : Type) (Ev : Event p α)
  (P' : Player R α) (h g m u : ℕ), Fine C C' Cs R ε ε' → P'.Calls h g m u → ∃ E : Caller R Prop, E.Calls g u ∧
    Pr (onWire C C' Cs cap Ev P') ≤ odds (board C Cs cap (realForm C C' Cs)) E + u * ε ∧
    odds (board C Cs cap (lockForm C Cs True)) E ≤ Pr (onSteps C Cs cap Ev (translate C C' Cs cap P'))

theorem realizes_of (a : StepPads) (b : StepRows) (c : StepParts) (d : StepScreens) (e : StepTies) (f : StepGates) (ends : StepEnds) : Realizes :=
  fun p R C C' Cs cap α Ev P' h g m u ε ε' fine calls => by
    obtain ⟨E, hE, e₁, e₂⟩ := ends p R C C' Cs cap ε ε' α Ev P' h g m u fine calls
    have := a p R C C' Cs cap ε ε' E g u fine hE; have := b p R C C' Cs cap ε ε' E g u fine hE; have := c p R C C' Cs cap ε ε' E g u fine hE
    have := d p R C C' Cs cap ε ε' E g u fine hE; have := e p R C C' Cs cap ε ε' E g u fine hE; have := f p R C C' Cs cap ε ε' E g u fine hE
    simp only [layer] at *
    linarith
/-- The event of the two games. -/
def forged (p : Profile) : Event p (Bytes × Sig) := fun key x _ k _ signed => do pure ((← accepts call 55 key.pub.pk x.1 x.2) ∧ k ≠ none ∧ x.1 ∉ signed)
theorem translates_of (r : Realizes) : Translates := fun p R C C' Cs cap P' h g m u ε ε' fine calls => by
  have a : game C C' Cs cap P' = onWire C C' Cs cap (forged p) P' := by
    unfold game onWire; congr 1
  have b (A : Adversary p (Bytes × Sig)) : OutsideTables.game C Cs cap A = onSteps C Cs cap (forged p) A := by
    unfold OutsideTables.game onSteps; congr 1
  rw [a, b]; exact r p R C C' Cs cap _ _ P' h g m u ε ε' fine calls
theorem onMessages_of (t : Translates) (c : TranslatorCalls) (u : Unforgeable) (v : InNumbers) : UnforgeableOnMessages :=
  fun p R C C' Cs cap P' h g m w ε ε' a fine hN calls => by
    have b : Bounded C Cs := ⟨fine.ok, fine.card ▸ card_le_card fine.sub, fine.few⟩
    have k := c p R C C' Cs cap _ P' h g m w calls
    have := t p R C C' Cs cap P' h g m w ε ε' fine calls
    exact ⟨by linarith [u p C Cs cap _ _ _ b hN k], by linarith [v p C Cs cap _ _ _ a b hN k]⟩

end OutsideTables.Wire

import Glaze.Game.Statement.KeyGen

/-! # Glaze under Rime's key generation, at `T = N`

Sections 5 and 6 of specs/rime.md, with the pieces of specs/rime-variants.md (section 3). Each party makes one piece and holds it alone. In four rounds the parties
commit to coins, open them under a signature on the view of round 1, send the images of their pieces under pads, and open the pads. Each party then signs the *data*: the view,
the salt, the matrix and all images. Recover loads a key from data that all parties signed. It may run in any number of *processes*, and each starts with
an empty memory. A party takes the first of 64 samples that passes the key check, in round 3 and again at each load, by the program of the process.
Under a key a process runs the code of `scheme₃`, and all keys share the oracles.

**Ideal here** (`board`).
* Signatures: a list of what each party signed. So the term for ML-DSA-87 is absent.
* Boxes: a party keeps the samples behind the data that it signed, where specs/rime.md seals a seed under a MAC. Seeds of parties are absent.
* Pair keys: the two parties of a pair read one uniform key for each salt. So ML-KEM, tags, key identifiers and their terms are absent.
* The coins of `Statement/Pool`, apart for each certified key. A party takes the coins of a pool once, in all its processes, which asks fresh nonces of each session of the engine.
  The caps on attempts, answers and pools also count over all processes. No claim puts the engine under this layer.
* A view is the list of entries, where specs/rime.md hashes it. A run draws its coin, samples and opening directly and exactly, so the sampler never fails.
  There is one description, the setting `Γ`. Each process forms `κ` by its one rule.

**Differences from specs/rime.md.** There the lesser party of a pair picks the KEM key after the coins open, so a corrupt party can try many pair keys. Here it cannot, so this
resource is stronger than an ideal KEM. A pad is added modulo `q`, an opening has 32 bytes where that file has 48, and there are no acknowledgements. The two specifications have no
suite at these sizes: a set of 20 parties has no name there, and Piece takes variances in steps of 1/256, which `7.2²` and `1.475²` miss. The index 7 marks this layer. -/
noncomputable section
namespace Glaze.Game.RimeKeys
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {ρ : Row} {Γ : Setting}

/-! ## Pieces, messages and oracles -/
abbrev Image := Common.Vec 6 Fq
abbrev Samples := Fin 64 → Pair
def samples : PMF Samples := each 64 fun _ => gauss₂ 7.2 1.475
/-- The first sample that passes. -/
def piece (test : Pair → Prop) (x : Samples) : Option Pair := (List.ofFn x).find? (test ·)
/-- The deal in which party `i` holds `s i`. There is no estimate. -/
def dealOf (s : Party ρ → Pair) : Deal ρ := ⟨fun U => ∑ i ∈ U.1ᶜ, s i, 0⟩
/-- An entry. Round 1 reads `digest`, rounds 2 and 4 read `bytes`, and round 3 reads `digest` and `hidden`. The other fields count only as a part of the view, as
nonces, keys and tags do. -/
structure Entry where (digest : Dig := 0) (bytes : B32 := 0) (hidden : Image := 0)
abbrev Entries (ρ : Row) := Party ρ → Entry
abbrev Trail (ρ : Row) := List (Entries ρ)
/-- The entries of round `s`. -/
def Trail.step (t : Trail ρ) (s : ℕ) : Entries ρ := t.getD (s - 1) fun _ => {}
/-- The recovery data, short of signatures and boxes. -/
structure Data (ρ : Row) where (view : Trail ρ) (salt : Dig) (a : Rho × Mat) (images : Party ρ → Image)
def Data.first (x : Data ρ) : Entries ρ := x.view.step 1
def Data.k (x : Data ρ) : Public := (x.a, ∑ l, x.images l)
/-- What a party signs: its entry of round 2 on the view of round 1, or the data. -/
abbrev Item (ρ : Row) := Entries ρ × Entry ⊕ Data ρ
/-- The oracles of key generation. `matrix` is ExpandA. -/
inductive Ora₇ (ρ : Row)
  | coin (i : Party ρ) (c : B32) | salt (v : Entries ρ) (coins : Party ρ → B32) | matrix (rho : Rho) | pad (t : Trail ρ) (i : Party ρ) (op : B32)
abbrev Ora₇.Ans : Ora₇ ρ → Type | coin .. => Dig | salt .. => Dig × Rho | matrix _ => Mat | pad .. => Dig × Image
def Ora₇.law : (z : Ora₇ ρ) → PMF z.Ans | coin .. | salt .. | matrix _ | pad .. => Common.unif _

/-! ## The ideal resources -/
structure Board (Γ : Setting) where
  (signed : Party Γ.ρ → Set (Item Γ.ρ) := fun _ => ∅) (keys : Dig × Party Γ.ρ × Party Γ.ρ → Option B32 := fun _ => none)
  (coins : Data Γ.ρ → Ideal Γ := fun _ => {})
/-- Check accepts: all parties signed the data. -/
def Board.Certified (z : Board Γ) (x : Data Γ.ρ) : Prop := ∀ l, .inr x ∈ z.signed l
inductive Ask₇ (Γ : Setting)
  | sign (x : Item Γ.ρ) | check (l : Party Γ.ρ) (x : Item Γ.ρ) | key (salt : Dig) (l : Party Γ.ρ) | coins (x : Data Γ.ρ) (y : Ask₃ Γ)
abbrev Ask₇.Ans : Ask₇ Γ → Type | sign _ => Unit | check .. => Prop | key .. => B32 | coins _ y => y.1.Ans
/-- The resources. A call of the coins for data that are not certified finds no pool and leaves none. -/
def board {Q : Type} {R : Q → Type} (bad : Party Γ.ρ → Prop) : Option (Party Γ.ρ) → (x : Ask₇ Γ) → Board Γ → Prog Q R (x.Ans × Board Γ)
  | c, .sign x, z => pure ((), c.elim z fun i => { z with signed := update z.signed i (insert x (z.signed i)) })
  | _, .check l x, z => pure (x ∈ z.signed l, z)
  | c, .key salt l, z => c.elim (pure (0, z)) fun i =>
      (fun r => (r.1, { z with keys := r.2 })) <$> cell z.keys (salt, min i l, max i l) (sample (Common.unif B32))
  | c, .coins x y, z => if z.Certified x then (fun r => (r.1, { z with coins := update z.coins x r.2 })) <$> sample (ideal₂ bad c y.1 (z.coins x))
      else (·.1, z) <$> sample (ideal₂ bad c y.1 {})

/-! ## The steps of a party -/
/-- A request to sign names the data, and the command `other` is Recover. -/
abbrev types₇ (Γ : Setting) : Types := { types Γ with Pub := Unit, Aux := Data Γ.ρ }
def plainRequest (r : Threshold.Request (types₇ Γ)) : Threshold.Request (types Γ) :=
  ⟨⟨r.share.key, r.share.com.T, r.share.com.parties, r.share.com.label⟩, r.signers, r.msg, ()⟩
inductive In₇ (Γ : Setting) | next (es : Entries Γ.ρ) | session (x : Data Γ.ρ) (y : (scheme₃ Γ).In)
inductive Said₇ (Γ : Setting) | quiet | entry (b : Entry) | signed (x : Data Γ.ρ) | loaded (x : Data Γ.ρ) | inner (y : (scheme₃ Γ).Out)
/-- The public state of a run: its view and its last entry. -/
structure Run (ρ : Row) where (trail : Trail ρ) (own : Entry)
inductive Op₇ (Γ : Setting)
  | ora (z : Ora₇ Γ.ρ) | sign (x : Item Γ.ρ) | check (l : Party Γ.ρ) (x : Item Γ.ρ) | toss | coin (v : Entries Γ.ρ)
  | hide (t : Trail Γ.ρ) (salt : Dig) (A : Mat) | «open» (t : Trail Γ.ρ) | keep (x : Data Γ.ρ) | load (x : Data Γ.ρ)
  | session (x : Data Γ.ρ) (y : Command (types Γ) ⊕ (scheme₃ Γ).In)
abbrev Op₇.Ans : Op₇ Γ → Type
  | ora z => z.Ans | sign _ => Unit | check .. | keep _ | load _ => Prop | toss => Dig | coin _ | «open» _ => B32
  | hide .. => Option (Dig × Image) | session .. => Option (scheme₃ Γ).Out
abbrev Code₇ (Γ : Setting) := Prog (Op₇ Γ) Op₇.Ans
def op₇ (x : Op₇ Γ) : Code₇ Γ x.Ans := call x
/-- The salt and the matrix, from the coins. -/
def expand (t : Trail Γ.ρ) : Code₇ Γ (Dig × Rho × Mat) := do
  let (salt, rho) ← op₇ (.ora (.salt (t.step 1) fun l => (t.step 2 l).bytes)); pure (salt, rho, ← op₇ (.ora (.matrix rho)))
/-- Rounds 2 to 4 and the certification of party `i`, on the entries `es` of the round before. A failed check ends the run. -/
def advance (hides : Prop) (i : Party Γ.ρ) (r : Run Γ.ρ) (es : Entries Γ.ρ) : Code₇ Γ (Said₇ Γ × Option (Run Γ.ρ)) :=
  let t := r.trail ++ [es]; let v := t.step 1; let stop := pure (.quiet, none); let post (b : Entry) := pure (.entry b, some ⟨t, b⟩)
  if es i ≠ r.own then stop else match t.length with
  | 1 => do let c ← op₇ (.coin v); op₇ (.sign (.inl (v, { bytes := c }))); post { bytes := c }
  | 2 => do
    let ok ← each _ fun l => op₇ (.check l (.inl (v, es l))); let d ← each _ fun l => op₇ (.ora (.coin l (es l).bytes))
    if (∀ l, ok l) ∧ ∀ l, d l = (v l).digest then
      let (salt, _, A) ← expand t; (← op₇ (.hide t salt A)).elim stop fun h => post { digest := h.1, hidden := h.2 }
    else stop
  | 3 => do post { bytes := ← op₇ (.open t) }
  | 4 => do
    let pads ← each _ fun l => op₇ (.ora (.pad (t.take 2) l (es l).bytes))
    if ∀ l, (pads l).1 = (t.step 3 l).digest then
      let (salt, a) ← expand t; let x : Data Γ.ρ := ⟨t, salt, a, fun l => (t.step 3 l).hidden - if hides then (pads l).2 else 0⟩
      if ← op₇ (.keep x) then op₇ (.sign (.inr x)); pure (.signed x, none) else stop
    else stop
  | _ => stop
/-- The checks and the public state of party `i` in one run. -/
def control₇ (hides : Prop) (i : Party Γ.ρ) : Command (types₇ Γ) ⊕ In₇ Γ → Option (Run Γ.ρ) → Code₇ Γ (Said₇ Γ × Option (Run Γ.ρ)) :=
  let inner (x y r) : Code₇ Γ (Said₇ Γ × Option (Run Γ.ρ)) := (fun o => (o.elim .quiet .inner, r)) <$> op₇ (.session x y)
  fun
  | .inl (.keygen ..), _ => do let d ← op₇ .toss; pure (.entry { digest := d }, some ⟨[], { digest := d }⟩)
  | .inl (.sign q), r => inner q.aux (.inl (.sign (plainRequest q))) r
  | .inl (.other x), r => do
      if ∀ l, (← each _ fun l => op₇ (.check l (.inr x))) l then pure (if ← op₇ (.load x) then .loaded x else .quiet, r) else pure (.quiet, r)
  | .inl _, r => pure (.quiet, r)
  | .inr (.next es), r => r.elim (pure (.quiet, none)) (advance hides i · es)
  | .inr (.session x y), r => inner x (.inr y) r

/-- The secrets of a run. -/
structure Secrets where (coin op : B32 := 0) (drawn : Samples := 0)
/-- The boxes of a party, and the states of its processes under their keys. -/
abbrev Stored (Γ : Setting) := (Data Γ.ρ → Option Samples) × (Data Γ.ρ × ℕ → Option (scheme₃ Γ).State)
/-- The label of a run names its process. -/
def process (run : ℕ) : ℕ := run.unpair.1
abbrev Hashes₇ (Γ : Setting) : (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ora₇ Γ.ρ → Type := Two (Hashes₃ Γ) Ora₇.Ans
abbrev Calls₇ (Γ : Setting) := Prog (_ ⊕ Ask₇ Γ) (Two (Hashes₇ Γ) Ask₇.Ans)
def ora₇ (z : Ora₇ Γ.ρ) : Calls₇ Γ z.Ans := call (R := Two (Hashes₇ Γ) Ask₇.Ans) (.inl (.inr z))
def ask₇ (x : Ask₇ Γ) : Calls₇ Γ x.Ans := call (R := Two (Hashes₇ Γ) Ask₇.Ans) (.inr x)
/-- Load: the piece is drawn again, and its image must be the listed one. -/
def Data.load (x : Data ρ) (test : Pair → Prop) (i : Party ρ) (d : Samples) : Option Pair := (piece test d).filter (image x.a.2 · = x.images i)
/-- The first state of a process of `i` that holds the piece `s`. -/
def Data.start (x : Data Γ.ρ) (i : Party Γ.ρ) (s : Pair) (pair : Party Γ.ρ → B32) : (scheme₃ Γ).State :=
  (((x.k, {}, { key := (dealOf (Pi.single i s)).heldBy i, pair }), fun _ => none), 0, fun _ => none)
/-- How party `i` answers the operations of the run `run`, whose process checks a piece by `test`. Images go under pads if `hides` holds. A process loads a key once. -/
def operate₇ (test : Pair → Prop) (hides : Prop) (i : Party Γ.ρ) (run : ℕ) : (x : Op₇ Γ) → Secrets × Stored Γ → Calls₇ Γ (x.Ans × Secrets × Stored Γ)
  | .ora z, s => (·, s) <$> ora₇ z
  | .sign x, s => (·, s) <$> ask₇ (.sign x)
  | .check l x, s => (·, s) <$> ask₇ (.check l x)
  | .toss, s => do let c ← sample (Common.unif B32); (·, { coin := c }, s.2) <$> ora₇ (.coin i c)
  | .coin _, s => pure (s.1.coin, s)
  | .hide t _ A, s => do
    let drawn ← sample samples
    (piece test drawn).elim (pure (none, s)) fun p => do
      let op ← sample (Common.unif B32)
      (fun pad => (some (pad.1, image A p + if hides then pad.2 else 0), { s.1 with op, drawn }, s.2)) <$> ora₇ (.pad t i op)
  | .open _, s => pure (s.1.op, s)
  | .keep x, s => pure (if x.load test i s.1.drawn = none then (False, s) else (True, s.1, update s.2.1 x (some s.1.drawn), s.2.2))
  | .load x, s => ((s.2.1 x).bind (x.load test i)).elim (pure (False, s)) fun p => do
    let pair ← each _ fun l => ask₇ (.key x.salt l); let y := (x, process run)
    pure (True, s.1, s.2.1, update s.2.2 y ((s.2.2 y).or (some (x.start i p pair))))
  | .session x y, s => (s.2.2 (x, process run)).elim (pure (none, s)) fun z =>
      (fun r => (some r.1.1, s.1, s.2.1, update s.2.2 (x, process run) (some r.2))) <$> ((scheme₃ Γ).step i run y () z).via fun
        | .inl y => call (R := Two (Hashes₇ Γ) Ask₇.Ans) (.inl (.inl y)) | .inr y => ask₇ (.coins x y)

/-! ## The scheme and the game -/
/-- Glaze under Rime's key generation, over ideal coins. Process `p` runs the check `tests p`. -/
abbrev scheme₇ (Γ : Setting) (tests : ℕ → Pair → Prop) (hides : Prop := True) : Scheme (types₇ Γ) _ (Hashes₇ Γ) where
  In := In₇ Γ
  Out := Said₇ Γ
  State := (ℕ → Option (Run Γ.ρ) × Secrets) × Stored Γ
  Shared := Board Γ
  Ask := Ask₇ Γ
  Ans := Ask₇.Ans
  setup := pure ((), fun _ => (fun _ => (none, {}), fun _ => none, fun _ => none), {})
  card _ i := i
  coins := pure ()
  step i run x _ s := (fun r => ((r.1.1, match r.1.1 with | .loaded x => [.key x.k.pk] | _ => []), update s.1 run (r.1.2, r.2.1), r.2.2)) <$>
    (control₇ hides i x (s.1 run).1).serve (operate₇ (tests (process run)) hides i run) ((s.1 run).2, s.2)
  ideal := board
  verify _ key M σ := onOracles (accepts (world₃ Γ).hash 55 key M σ)
variable {tests : ℕ → Pair → Prop} {hides : Prop}
/-- The steps of sessions under the data `x`, in all processes. -/
def under (x : Data Γ.ρ) (w : Log (scheme₇ Γ tests hides)) : Log (scheme₃ Γ) := ⟨(x.k, 0), w.events.filterMap fun
  | .step i run (.inr (.session x' y)) (.inner o) _ => if x' = x then some (.step i run (.inr y) o []) else none | _ => none⟩
/-- Static corruption. Party `i` starts at most `runs i` runs of key generation, and the caps of `model₃` hold under each key. -/
def model₇ (Γ : Setting) (tests : ℕ → Pair → Prop) (hides : Prop) (runs : Party Γ.ρ → ℕ) (Qa Qs Qr : ℕ) : Model (scheme₇ Γ tests hides) :=
  { Model.static fun c => c.T - 1 with
    allows w i run
      | .inl (.keygen ..) => w.events.countP (fun | .step l _ (.inl (.keygen ..)) _ _ => l = i | _ => false) < runs i
      | .inr (.session x y) => (model₃ Γ Qa Qs Qr).allows (under x w) i run (.inr y)
      | _ => True }
/-- The adversary wins with data that Check accepts and a stock signature under their key, on a message that no honest party approved under these data. -/
def forged : Goal (scheme₇ Γ tests hides) (Data Γ.ρ × Bytes × Sig) := fun (x, M, σ) g => do
  pure ((← onOracles (accepts (world₃ Γ).hash 55 x.k.pk M σ)) ∧ g.shared.Certified x ∧
    ∀ i run r, g.log.Started i run (.sign r) → r.aux = x → (plainRequest r).share = holding x.k → r.msg ≠ M)

end Glaze.Game.RimeKeys

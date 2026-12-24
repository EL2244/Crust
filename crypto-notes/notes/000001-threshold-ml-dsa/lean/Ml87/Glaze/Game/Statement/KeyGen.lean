import Ml87.Glaze.Game.Statement.Shifted
-- A copy of `Glaze.Game.Statement.KeyGen` at the constants of ML-DSA-87.
/-! # Glaze: key generation with no dealer, at `T < N`

The section "Key generation" of the proof, with the eight steps of proofs/rime-wider.md (section 4.2). In each step a party signs one message together
with its *view*, the messages of all earlier steps. It goes on only if all parties signed their messages on this view. A party may run key generation many
times and sign under each key that is certified. Under a key it runs the code of `scheme₃`, and all keys share the oracles.

**Ideal here** (`board`).
* Signatures: a list of what each party signed. So an echo is a signature on the view. These signatures call no hash, and the term for identity signatures is absent.
* Channels: a seed goes to its holder in secret, and the two parties of a pair read one uniform mask for each view of step 1. So ML-KEM, the keys of step 1, the
  pads and their terms are absent.
* The coins of `Statement/Pool`, apart for each certified key.
* A view is the list of messages, where proofs/glaze.md hashes it. A run draws its coin, seeds, noise and fresh string directly, where that file reads them
  from one secret. Oracles for pieces and noises answer with exact Gaussian draws, so no draw fails. No variance of the key is rounded, where that file rounds
  each to a multiple of `2⁻¹⁶`. There is one description, the setting `Γ`. It names one row for each size of signer set,
  and all keys serve these sizes.

**The salt.** A pair key also hashes the salt, as step 4 of key generation in proofs/glaze.md asks. Without it, a coalition that deals all seeds of a pair could
fix their key before the coins open,
where `Statement/Shifted` draws it. The claims cover the protocol with the salt.

As in `Statement/Protocol`, `control₅` holds the checks and the public state, and `operate₅` the secrets. The index 5 marks this layer, above `scheme₃` and the
dealer's seeds in `scheme₄`. -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {ρ : Row} {Γ : Setting}

/-! ## Messages and oracles -/
/-- A pair modulo `q`. -/
abbrev Residue := Common.Vec 7 Fq × Common.Vec 8 Fq
def modPair (x : Pair) : Residue := (modq x.1, modq x.2)
def centredPair (x : Residue) : Pair := (centred x.1, centred x.2)
/-- The two contributions of a party: to `u₀`, and to the image. -/
abbrev Part := Residue × Common.Vec 8 Fq
/-- A row with no recentring has the second contribution alone. -/
def trim (ρ : Row) (x : Part) : Part := if ρ.α₀ = none then (0, x.2) else x
/-- The place of ciphertexts in step 1 and of sealed seeds in step 2. Over ideal channels the network fills it, and it counts only as a part of the view. -/
abbrev Tag (ρ : Row) := (Party ρ → Bytes) × (PieceSet ρ × Party ρ → B32)
/-- A message. Each step reads the fields that it names. -/
structure Body (ρ : Row) where
  (digest : Dig := 0) (digests : PieceSet ρ → Dig := 0) (bytes : B32 := 0) (part : Part := 0) (tag : Tag ρ := (fun _ => [], 0))
/-- The messages of all parties in one step, and a view. -/
abbrev Entries (ρ : Row) := Party ρ → Body ρ
abbrev Trail (ρ : Row) := List (Entries ρ)
/-- The messages of step `s`. -/
def Trail.step (t : Trail ρ) (s : ℕ) : Entries ρ := t.getD (s - 1) fun _ => {}
/-- The identifier of a key: the view of step 1, the salt, the matrix with its seed, `t` and `u₀`. -/
structure Ident (ρ : Row) where (first : Entries ρ) (salt : Dig) (k : Public) (u : Residue)
/-- What a party signs: a message on a view, or an identifier. -/
abbrev Item (ρ : Row) := Trail ρ × Body ρ ⊕ Ident ρ
/-- The least party outside `U` deals its seed. -/
def Deals (i : Party ρ) (U : PieceSet ρ) : Prop := U.1ᶜ.min = i
/-- The seeds of the pieces that all parties of `G` hold. -/
def among (s : SeedList ρ) (G : Finset (Party ρ)) : SeedList ρ := fun U => if Disjoint U.1 G then s U else none
/-- The oracles of key generation. `matrix` is ExpandA. -/
inductive Ora₅ (ρ : Row)
  | coin (i : Party ρ) (c : B32) | digest (v : Entries ρ) (U : PieceSet ρ) (s : B32) | salt (v : Entries ρ) (coins : Party ρ → B32)
  | matrix (rho : Rho) | piece (s : B32) (salt : Dig) (U : PieceSet ρ) | noiseKey (G : Finset (Party ρ)) (s : SeedList ρ)
  | noise (key : B32) (salt : Dig) (G : Finset (Party ρ)) | pairKey (i l : Party ρ) (s : SeedList ρ) (salt : Dig)
  | commit (i : Party ρ) (t : Trail ρ) (x : Part) (fresh : B32)
abbrev Ora₅.Ans : Ora₅ ρ → Type
  | coin .. | digest .. | commit .. => Dig | salt .. => Dig × Rho | matrix _ => Mat | piece .. | noise .. => Pair | noiseKey .. | pairKey .. => B32
def Ora₅.law : (z : Ora₅ ρ) → PMF z.Ans
  | coin .. | digest .. | commit .. | salt .. | matrix _ | noiseKey .. | pairKey .. => Common.unif _
  | piece .. => wide ρ ρ.α | noise _ _ G => (ρ.noise G).elim (pure 0) fun a => wide ρ a
/-- The noise `ψ` of one party. -/
def ownNoise (ρ : Row) : PMF Pair := ρ.α₀.elim (pure 0) fun a => wide ρ (a / ρ.m)
/-- One value for each index of a finite type. -/
def across {M : Type → Type 1} [Monad M] {ι β : Type} [Fintype ι] (f : ι → M β) : M (ι → β) :=
  (· ∘ Fintype.equivFin ι) <$> each _ fun k => f ((Fintype.equivFin ι).symm k)

/-! ## The ideal resources -/
structure Board (Γ : Setting) where
  (signed : Party Γ.ρ → Set (Item Γ.ρ) := fun _ => ∅) (mail : Entries Γ.ρ × PieceSet Γ.ρ × Party Γ.ρ → Option B32 := fun _ => none)
  (masks : Entries Γ.ρ × Party Γ.ρ × Party Γ.ρ → Option Part := fun _ => none) (coins : Ident Γ.ρ → Ideal Γ := fun _ => {})
/-- All parties signed the identifier. -/
def Board.Certified (z : Board Γ) (x : Ident Γ.ρ) : Prop := ∀ l, .inr x ∈ z.signed l
inductive Ask₅ (Γ : Setting)
  | sign (x : Item Γ.ρ) | check (l : Party Γ.ρ) (x : Item Γ.ρ) | send (v : Entries Γ.ρ) (U : PieceSet Γ.ρ) (l : Party Γ.ρ) (s : B32)
  | read (v : Entries Γ.ρ) (U : PieceSet Γ.ρ) | mask (v : Entries Γ.ρ) (l : Party Γ.ρ) | coins (x : Ident Γ.ρ) (y : Ask₃ Γ)
abbrev Ask₅.Ans : Ask₅ Γ → Type
  | sign _ | send .. => Unit | check .. => Prop | read .. => Option B32 | mask .. => Part | coins _ y => y.1.Ans
/-- The resources. A call of the coins for a key that is not certified finds no pool and leaves none. -/
def board {Q : Type} {R : Q → Type} (bad : Party Γ.ρ → Prop) : Option (Party Γ.ρ) → (x : Ask₅ Γ) → Board Γ → Prog Q R (x.Ans × Board Γ)
  | c, .sign x, z => pure ((), c.elim z fun i => { z with signed := update z.signed i (insert x (z.signed i)) })
  | _, .check l x, z => pure (x ∈ z.signed l, z)
  | c, .send v U l s, z => pure ((), if ∃ i ∈ c, Deals i U then { z with mail := update z.mail (v, U, l) (some s) } else z)
  | c, .read v U, z => pure (c.bind fun i => z.mail (v, U, i), z)
  | c, .mask v l, z => c.elim (pure (0, z)) fun i =>
      (fun r => (r.1, { z with masks := r.2 })) <$> cell z.masks (v, min i l, max i l) (sample (Common.unif Part))
  | c, .coins x y, z => if z.Certified x then (fun r => (r.1, { z with coins := update z.coins x r.2 })) <$> sample (ideal₂ bad c y.1 (z.coins x))
      else (·.1, z) <$> sample (ideal₂ bad c y.1 {})

/-! ## The steps of a party -/
/-- A request to sign names the key by its identifier. -/
abbrev types₅ (Γ : Setting) : Types := { types Γ with Pub := Unit, Aux := Ident Γ.ρ × Tag Γ.ρ }
def plainRequest (r : Threshold.Request (types₅ Γ)) : Threshold.Request (types Γ) :=
  ⟨⟨r.share.key, r.share.com.T, r.share.com.parties, r.share.com.label⟩, r.signers, r.msg, ()⟩
inductive In₅ (Γ : Setting) | next (es : Entries Γ.ρ) | seal (tag : Tag Γ.ρ) | last | session (x : Ident Γ.ρ) (y : (scheme₃ Γ).In)
inductive Said₅ (Γ : Setting) | quiet | signed (x : Item Γ.ρ) | loaded (x : Ident Γ.ρ) | inner (y : (scheme₃ Γ).Out)
/-- The public state of a run: its view, its last message, the identifier that it signed, and whether the message of step 2 is still to be sent. -/
structure Run (ρ : Row) where (trail : Trail ρ) (own : Body ρ) (ident : Option (Ident ρ) := none) (dealt : Bool := false)
inductive Op₅ (Γ : Setting)
  | ora (z : Ora₅ Γ.ρ) | sign (x : Item Γ.ρ) | check (l : Party Γ.ρ) (x : Item Γ.ρ) | toss | deal (v : Entries Γ.ρ) | digests (v : Entries Γ.ρ)
  | coin (v : Entries Γ.ρ) | commit (t : Trail Γ.ρ) (salt : Dig) (A : Mat) | «open» (t : Trail Γ.ρ) | test (x : Ident Γ.ρ) | load (x : Ident Γ.ρ)
  | session (x : Ident Γ.ρ) (y : Command (types Γ) ⊕ (scheme₃ Γ).In)
abbrev Op₅.Ans : Op₅ Γ → Type
  | ora z => z.Ans | sign _ | deal _ | load _ => Unit | check .. | test _ => Prop | toss | commit .. => Dig
  | digests _ => Option (PieceSet Γ.ρ → Dig) | coin _ => B32 | «open» _ => Part × B32 | session .. => Option (scheme₃ Γ).Out
abbrev Code₅ (Γ : Setting) := Prog (Op₅ Γ) Op₅.Ans
def op₅ (x : Op₅ Γ) : Code₅ Γ x.Ans := call x
/-- Signs and sends a message on the view `t`. -/
def post (t : Trail Γ.ρ) (b : Body Γ.ρ) : Code₅ Γ (Said₅ Γ × Option (Run Γ.ρ)) := do
  op₅ (.sign (.inl (t, b))); pure (.signed (.inl (t, b)), some { trail := t, own := b })
/-- The salt and the matrix, from the coins. -/
def expand (t : Trail Γ.ρ) : Code₅ Γ (Dig × Rho × Mat) := do
  let (salt, rho) ← op₅ (.ora (.salt (t.step 1) fun l => (t.step 4 l).bytes)); pure (salt, rho, ← op₅ (.ora (.matrix rho)))
/-- Steps 2 to 8 of party `i`, on the messages `es` of the step before. A failed check ends the run. The check of openings is on if `binds` holds. -/
def advance (binds : Prop) (i : Party Γ.ρ) (r : Run Γ.ρ) (es : Entries Γ.ρ) : Code₅ Γ (Said₅ Γ × Option (Run Γ.ρ)) := do
  let ok ← each _ fun l => op₅ (.check l (.inl (r.trail, es l)))
  let t := r.trail ++ [es]; let v := t.step 1; let stop := pure (.quiet, none)
  if ¬ ((∀ l, ok l) ∧ es i = r.own ∧ ¬ r.dealt) then stop else match t.length + 1 with
  | 2 => do op₅ (.deal v); pure (.quiet, some { r with trail := t, dealt := true })
  | 3 => do (← op₅ (.digests v)).elim stop fun d => post t { digests := d }
  | 4 => if ∀ U : PieceSet Γ.ρ, i ∉ U.1 → ∀ l ∉ U.1, (es l).digests U = r.own.digests U then do post t { bytes := ← op₅ (.coin v) } else stop
  | 5 => do
    let d ← each _ fun l => op₅ (.ora (.coin l (es l).bytes))
    if ∀ l, d l = (v l).digest then let (salt, _, A) ← expand t; post t { digest := ← op₅ (.commit t salt A) } else stop
  | 6 => post t {}
  | 7 => do let (x, s) ← op₅ (.open t); post t { part := x, bytes := s }
  | 8 => do
    let d ← each _ fun l => op₅ (.ora (.commit l (t.take 4) (es l).part (es l).bytes))
    if binds → ∀ l, d l = (t.step 5 l).digest then
      let (salt, a) ← expand t; let y := ∑ l, trim Γ.ρ (es l).part
      let x : Ident Γ.ρ := ⟨v, salt, (a, y.2 - image a.2 (centredPair y.1)), y.1⟩
      if ← op₅ (.test x) then op₅ (.sign (.inr x)); pure (.signed (.inr x), some { trail := t, own := {}, ident := some x }) else stop
    else stop
  | _ => stop
/-- The checks and the public state of party `i` in one run. Step 2 deals the seeds and then sends its message. The last delivery
loads the key if all parties signed its identifier. -/
def control₅ (binds : Prop) (i : Party Γ.ρ) : Command (types₅ Γ) ⊕ In₅ Γ → Option (Run Γ.ρ) → Code₅ Γ (Said₅ Γ × Option (Run Γ.ρ)) :=
  let inner (x y r) : Code₅ Γ (Said₅ Γ × Option (Run Γ.ρ)) := (fun o => (o.elim .quiet .inner, r)) <$> op₅ (.session x y)
  fun
  | .inl (.keygen _ a), _ => do post [] { digest := ← op₅ .toss, tag := a.2 }
  | .inl (.sign q), r => inner q.aux.1 (.inl (.sign (plainRequest q))) r
  | .inl _, r => pure (.quiet, r)
  | .inr (.next es), r => r.elim (pure (.quiet, none)) (advance binds i · es)
  | .inr (.seal tag), r => (r.filter (·.dealt)).elim (pure (.quiet, none)) fun r => post r.trail { tag }
  | .inr .last, r => (r.bind (·.ident)).elim (pure (.quiet, none)) fun x => do
      if ∀ l, (← each _ fun l => op₅ (.check l (.inr x))) l then op₅ (.load x); pure (.loaded x, none) else pure (.quiet, none)
  | .inr (.session x y), r => inner x (.inr y) r

/-- The secrets of a run. -/
structure Secrets (ρ : Row) where
  (coin fresh : B32 := 0) (seeds : SeedList ρ := fun _ => none) (key : Deal ρ := ⟨0, 0⟩) (pair : Party ρ → B32 := 0) (part : Part := 0)
/-- The states of a party under its keys. -/
abbrev Loaded (Γ : Setting) := Ident Γ.ρ → Option (scheme₃ Γ).State
abbrev Hashes₅ (Γ : Setting) : (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ora₅ Γ.ρ → Type := Two (Hashes₃ Γ) Ora₅.Ans
abbrev Calls₅ (Γ : Setting) := Prog (_ ⊕ Ask₅ Γ) (Two (Hashes₅ Γ) Ask₅.Ans)
def ora₅ (z : Ora₅ Γ.ρ) : Calls₅ Γ z.Ans := call (R := Two (Hashes₅ Γ) Ask₅.Ans) (.inl (.inr z))
def ask₅ (x : Ask₅ Γ) : Calls₅ Γ x.Ans := call (R := Two (Hashes₅ Γ) Ask₅.Ans) (.inr x)
/-- How party `i` answers the operations of the run `run`, with the check `test` of a rest. -/
def operate₅ (test : ℕ → Pair → Prop) (i : Party Γ.ρ) (run : ℕ) : (x : Op₅ Γ) → Secrets Γ.ρ × Loaded Γ → Calls₅ Γ (x.Ans × Secrets Γ.ρ × Loaded Γ)
  | .ora z, s => (·, s) <$> ora₅ z
  | .sign x, s => (·, s) <$> ask₅ (.sign x)
  | .check l x, s => (·, s) <$> ask₅ (.check l x)
  | .toss, s => do let c ← sample (Common.unif B32); (·, { coin := c }, s.2) <$> ora₅ (.coin i c)
  | .deal v, s => do
    let x ← sample (Common.unif (PieceSet Γ.ρ → B32))
    let _ ← across fun (U, l) => if Deals i U ∧ l ∉ U.1 then ask₅ (.send v U l (x U)) else pure ()
    pure ((), s)
  | .digests v, s => do
    let seeds ← across fun U : PieceSet Γ.ρ => if i ∈ U.1 then pure none else ask₅ (.read v U)
    if ∀ U, i ∉ U.1 → seeds U ≠ none then
      (fun d => (some d, { s.1 with seeds }, s.2)) <$> across fun U => (seeds U).elim (pure 0) fun x => ora₅ (.digest v U x)
    else pure (none, s)
  | .coin _, s => pure (s.1.coin, s)
  | .commit t salt A, s => do
    let p ← across fun U => (s.1.seeds U).elim (pure 0) fun x => ora₅ (.piece x salt U)
    let e ← across fun G => if i ∉ G ∨ Γ.ρ.noise G = none then pure 0 else do
      (∑ U with Disjoint U.1 G, p U + ·) <$> ora₅ (.noise (← ora₅ (.noiseKey G (among s.1.seeds G))) salt G)
    let pair ← each _ fun l => ora₅ (.pairKey (min i l) (max i l) (among s.1.seeds {i, l}) salt)
    let ψ ← sample (ownNoise Γ.ρ); let σ := ∑ U with Deals i U, p U
    let r ← forMembers (univ.erase i) 0 fun l => ask₅ (.mask (t.step 1) l)
    let part := trim Γ.ρ ((modPair (σ + ψ), image A σ) + signed univ i r)
    let fresh ← sample (Common.unif B32)
    (·, { s.1 with key := ⟨p, e⟩, pair, part, fresh }, s.2) <$> ora₅ (.commit i t part fresh)
  | .open _, s => pure ((s.1.part, s.1.fresh), s)
  | .test x, s => pure (Clear Γ.Δ test (shift s.1.key (centredPair x.u)) i, s)
  | .load x, s => pure ((), s.1, update s.2 x
      (some (((x.k, {}, { key := shift s.1.key (centredPair x.u), pair := s.1.pair }), fun _ => none), 0, fun _ => none)))
  | .session x y, s => (s.2 x).elim (pure (none, s)) fun z => (fun r => (some r.1.1, s.1, update s.2 x (some r.2))) <$>
      ((scheme₃ Γ).step i run y () z).via fun
        | .inl y => call (R := Two (Hashes₅ Γ) Ask₅.Ans) (.inl (.inl y)) | .inr y => ask₅ (.coins x y)

/-! ## The scheme and the game -/
/-- Glaze with key generation, over ideal coins. -/
abbrev scheme₅ (Γ : Setting) (test : ℕ → Pair → Prop) (binds : Prop := True) : Scheme (types₅ Γ) _ (Hashes₅ Γ) where
  In := In₅ Γ
  Out := Said₅ Γ
  State := (ℕ → Option (Run Γ.ρ) × Secrets Γ.ρ) × Loaded Γ
  Shared := Board Γ
  Ask := Ask₅ Γ
  Ans := Ask₅.Ans
  setup := pure ((), fun _ => (fun _ => (none, {}), fun _ => none), {})
  card _ i := i
  coins := pure ()
  step i run x _ s := (fun r => ((r.1.1, match r.1.1 with | .loaded x => [.key x.k.pk] | _ => []), update s.1 run (r.1.2, r.2.1), r.2.2)) <$>
    (control₅ binds i x (s.1 run).1).serve (operate₅ test i run) ((s.1 run).2, s.2)
  ideal := board
  verify _ key M σ := onOracles (accepts (world₃ Γ).hash 75 key M σ)
variable {test : ℕ → Pair → Prop} {binds : Prop}
/-- The steps of sessions under the key `x`. -/
def under (x : Ident Γ.ρ) (w : Log (scheme₅ Γ test binds)) : Log (scheme₃ Γ) := ⟨(x.k, centredPair x.u), w.events.filterMap fun
  | .step i run (.inr (.session x' y)) (.inner o) _ => if x' = x then some (.step i run (.inr y) o []) else none | _ => none⟩
/-- The views of step 1 on which all honest parties opened their coins. -/
def numbered (w : Log (scheme₅ Γ test binds)) : Finset (Entries Γ.ρ) :=
  let opened := w.events.filterMap fun
    | .step i _ _ (.signed (.inl (t, _))) _ => if t.length = 3 then some (i, t.step 1) else none | _ => none
  {v ∈ (opened.map (·.2)).toFinset | ∀ i, ¬ w.Corrupt i → (i, v) ∈ opened}
/-- Static corruption. An honest party starts at most `R₀` runs of key generation, and the caps of `model₃` hold under each key. -/
def model₅ (Γ : Setting) (test : ℕ → Pair → Prop) (binds : Prop) (R₀ Qa Qs Qr : ℕ) : Model (scheme₅ Γ test binds) :=
  { Model.static fun c => c.T - 1 with
    allows w i run
      | .inl (.keygen ..) => w.events.countP (fun | .step l _ (.inl (.keygen ..)) _ _ => l = i | _ => false) < R₀
      | .inr (.session x y) => (model₃ Γ Qa Qs Qr).allows (under x w) i run (.inr y)
      | _ => True }
/-- The adversary wins with a stock signature under a certified key, on a message that no honest party approved under this key, if the coins of at most
`R` key generations opened. -/
def forged (R : ℕ) : Goal (scheme₅ Γ test binds) (Ident Γ.ρ × Bytes × Sig) := fun (x, M, σ) g => do
  pure ((← onOracles (accepts (world₃ Γ).hash 75 x.k.pk M σ)) ∧ g.shared.Certified x ∧ #(numbered g.log) ≤ R ∧
    ∀ i run r, g.log.Started i run (.sign r) → (plainRequest r).share = holding x.k → r.msg ≠ M)

end Glaze.Game.Generated

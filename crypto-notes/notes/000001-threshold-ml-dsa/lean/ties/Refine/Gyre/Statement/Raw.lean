import Refine.Gyre.Statement.Hash
import Refine.Gyre.Statement.Many
/-! # The game on the bytes of cSHAKE256

The other games take a table with one random function for each label, of which four give values of the field. Here the oracle is one random function on a
customization string and an input, and it gives bytes. The parties read it under the strings of hash.rs and through its sampler, as `Hash.table` reads cSHAKE256, and
the adversary reads the bytes under any string. This game is the game on a table, so the bound with many records holds for it.

A value has `3 * 2 ^ 26` bytes. Under the four strings of streams it is uniform among those that hold `2 ^ 25` triples below `q`, which all do but a share under
`2 ^ (-2 ^ 28)`, since a triple is refused with chance under `2 ^ -10` (arithmetic outside Lean). Calls are classical. As written, `plain` draws a whole value for each new call. -/
noncomputable section
namespace Refine.Gyre.Raw
open Common Classical gyre
open _root_.Gyre _root_.Gyre.Party.Many
open Party (Label Input Table text byte)
open Circuit (nth)
open Fips204 (ml65 verifyInternal pkOf)

abbrev Block := Fin (3 * 2 ^ 26) → Fin 256
/-- The customization string of a label. -/
def tag (l : Label) : Input := ⟨text (Hash.label l), by revert l; decide +kernel⟩
/-- The triples that the sampler keeps before triple `i`. -/
def before (f : ℕ → Fin 256) (i : ℕ) : ℕ := Nat.count (Hash.triple f · < q) i
def Full (f : Block) : Prop := 2 ^ 25 ≤ before (nth f) (2 ^ 26)
def Streams (s : Input) : Prop := ∃ l ∈ [Label.challenge, .points, .pads, .give], tag l = s
abbrev Cell (s : Input) := {f : Block // Streams s → Full f}
instance (s : Input) : Nonempty (Cell s) := ⟨⟨0, fun _ => le_trans (by norm_num) (Nat.count_iff_forall.2 fun i _ => by simp [Hash.triple, nth, q]).ge⟩⟩
/-- A customization string and an input. -/
abbrev Point := Input × Input
abbrev Reply (x : Point) := Cell x.1
abbrev Oracle := (x : Point) → Reply x
/-- The table that the parties read. -/
def read (r : Oracle) : Table := fun x => Hash.out x.1 (nth (r (tag x.1, x.2)).1)

variable {p : Engine.Setup}
abbrev Attacker (p : Engine.Setup) := (Fin p.N → Bytes) → Prog (Move p ⊕ Point) (Two Move.Reply Reply) (Bytes × Bytes × Bytes)
/-- A host that also gives the bytes of the oracle. -/
def host {σ : Type} (r : Oracle) (h : (x : Move p) → σ → Prog Empty (fun _ => Unit) (x.Reply × σ)) :
    (x : Move p ⊕ Point) → σ → Prog Empty (fun _ => Unit) (Two Move.Reply Reply x × σ)
  | .inl x, s => h x s
  | .inr x, s => pure (r x, s)
/-- `Many.onBytes`, with the table read from the oracle. -/
def game (p : Engine.Setup) (κ : Party.Fixed) (K : ℕ) (machine : Table → Machine) (wide : Bool) (X : Fips204.Xof) (b : Fips204.Bound) (NG N : ℕ)
    (𝒜 : Attacker p) : ℝ := Env.closed.Pr do
  let r ← sample (unif Oracle); let ids ← sample (unif (Fin p.N → Party.Seed)); let links ← sample (unif (Fin K → Party.Seed))
  let g := read r; let M := machine g
  let ((called, m, sig), s) ← (𝒜 (keys κ ids)).serve (host r (answer κ K ids g M links wide)) ⟨[], [], [], [], [], []⟩
  let some h := s.disk.find? fun x => (M.sharing x.held).name = called | pure False
  let k := M.sharing h.held
  pure (verifyInternal ml65 X b (pkOf false ((k.rho, Fips204.matrixOf X.G b k.rho), k.t)).1 m sig = some true ∧
    s.Open κ ids (Party.oracles κ g) M.sharing M.log NG N h m)

/-! ## The adversary on a table -/
/-- The values `v` in the place of the first kept triples. The top bit of each triple and all other bytes stay. -/
def put (v : Fin (2 ^ 25) → Fq) (f : Block) : Block := fun j => let i := j.val / 3; let k := before (nth f) i
  if Hash.triple (nth f) i < q ∧ k < 2 ^ 25 then byte (((nth v k).val + 2 ^ 23 * ((nth f (3 * i + 2)).val / 128)) / 256 ^ (j.val % 3)) else f j
/-- The value of a label inside a block. -/
def mend : (l : Label) → l.Out → Block → Block
  | .challenge, v, f | .points, v, f | .pads, v, f | .give, v, f => put v f
  | .digest, v, f | .view, v, f | .linkKemSeed, v, f | .linkCoins, v, f | .batchSeed, v, f | .nonce, v, f | .spareSeed, v, f | .hedgeSeed, v, f
  | .hedge, v, f | .signCoins, v, f | .sessionSeed, v, f | .dealtKey, v, f | .keyName, v, f | .keyMask, v, f | .spareMask, v, f | .spareCoins, v, f
  | .padHalf, v, f | .tagKey, v, f | .tag, v, f => fun j => if h : j.val < 64 then v ⟨j, h⟩ else f j
def fit {s : Input} (f : Block) (t : Cell s) : Cell s := if h : Streams s → Full f then ⟨f, h⟩ else t
/-- A call for bytes reads a private block, and under the string of a label one value of the table. -/
def relay : (x : Move p ⊕ Point) → Prog (Move p ⊕ Point) (Two Move.Reply Reply) (Two Move.Reply Reply x)
  | .inl m => call (R := Two Move.Reply Reply) (Sum.inl m)
  | .inr x => do
    let t : Reply x ← call (R := Two Move.Reply Reply) (Sum.inr x)
    if h : ∃ l, tag l = x.1 then (fun (v : h.choose.Out) => fit (mend h.choose v t.1) t) <$> call (R := Two Move.Reply Reply) (Sum.inl (Move.hash (h.choose, x.2)))
    else pure t
def plain (𝒜 : Attacker p) : Party.Many.Attacker p := fun k => aside (fun x => unif (Reply x)) ((𝒜 k).via relay)

/-! ## The claims -/
/-- **The game on bytes is the game on a table**, on any machine. -/
def Reads : Prop := ∀ (p : Engine.Setup) κ K machine wide X b NG N (𝒜 : Attacker p),
  game p κ K machine wide X b NG N 𝒜 = onBytes p κ K machine wide X b NG N (plain 𝒜)
/-- Where a value of the oracle is the first bytes of cSHAKE256, the parties read what hash.rs gives. -/
def Real : Prop := ∀ (r : Oracle) (x : Label × Input), (∀ i, (r (tag x.1, x.2)).1 i = Fips204.Keccak.cshake256 (tag x.1).1 x.2.1 i) → read r x = Hash.table x
/-- The counts of `Many.Bounded`, where `Q` also counts the calls for bytes. -/
def Frames {α : Type} (w : Bytes → ℕ) : Prog (Move p ⊕ Point) (Two Move.Reply Reply) α → ℕ → Prop
  | .ret _, _ => True
  | .draw _ k, F => ∀ x, Frames w (k x) F
  | .ask (.inl (.deliver _ b)) k, F => w b ≤ F ∧ ∀ r, Frames w (k r) (F - w b)
  | .ask _ k, F => ∀ r, Frames w (k r) F
def hashes : Move p ⊕ Point → Bool | .inl (.hash _) | .inr _ => true | _ => false
def Bounded (𝒜 : Attacker p) (Q a F G : ℕ) : Prop := ∀ ids, (𝒜 ids).Calls hashes Q ∧ (𝒜 ids).Calls (fun x => !hashes x) a ∧
  Frames (fun b => b.length / 9 + 1) (𝒜 ids) F ∧ Frames (fun b => Party.Bridge.parsed b.length b) (𝒜 ids) G
/-- A call for bytes costs one call of the table and no other move. -/
def Counts : Prop := ∀ (p : Engine.Setup) (𝒜 : Attacker p) (Q a F G : ℕ), Bounded 𝒜 Q a F G → Party.Many.Bounded (decoded (plain 𝒜)) Q a F G
/-- **The bound of `Many.ToStandard` on the code, against an adversary that reads the bytes.** -/
def ToStandard : Prop := Words64 → ∀ (p : Engine.Setup) (κ : Party.Fixed) K (X : Table → Ext) enc₀ (𝒜 : Attacker p) wide (NG N Q a F G n : ℕ) pre R,
  Stock κ → (∀ g, Answers (X := X g) (Party.oracles κ g)) → Premises wide p κ K Many.decoder enc₀ (decoded (plain 𝒜)) Q a F G Mldsa.used.tries →
  let B := forger p κ K H E Ends enc₀ (decoded (plain 𝒜)) wide N Mldsa.used.tries
  game p κ K (fun g => @Many.code (X g) (Party.oracles κ g)) wide Fips204.real Mldsa.used NG N 𝒜 ≤
    ∑ g ∈ Finset.range NG, Standard.forging Fips204.real Mldsa.used pre R n false (B g) N + NG * Fips204.matrixFails Fips204.real.G Mldsa.used +
      others p κ K H E Ends enc₀ (decoded (plain 𝒜)) wide NG N Q a F G Mldsa.used.tries
end Refine.Gyre.Raw

import Refine.SeedEngine.Statement.Keys
/-! # Keccak side by side, long streams and pads

Long streams are those of section 1 of specs/seed-engine.md, and pads those of Algorithm 2 and section 9. AES-256 lies outside the
translated code, so the claims hold for each function aes that the calls of ext.rs compute. The crate is read with four lanes. -/
noncomputable section
namespace Refine.SeedEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine
open Common (Bytes)
open Fips204.Keccak (State keccakF absorb xorBlock xorByte readByte)
open Refine.Mldsa (st read cshakeHead)

/-! ## Keccak side by side -/
/-- State number l. -/
def side (s : lanes.States) (l : ℕ) : State := Vector.ofFn fun i => ((s.words.val[i.val]!).val[l]!).bv

/-- The calls of lanes.rs. prefix gives the state of cSHAKE256 after a name and a label. -/
def Lanes : Prop :=
  (∀ a b : Slice U8, a.val.length < 32 → b.val.length < 32 →
    lanes.prefix a b ⦃ r => st r = absorb 136 (cshakeHead (bytes a.val) (bytes b.val)) ⦄) ∧
  lanes.States.new ⦃ r => ∀ l < 4, side r l = Vector.replicate 25 0 ⦄ ∧ ∀ s : lanes.States,
  (∀ a, lanes.States.start s a ⦃ r => ∀ l < 4, side r l = st a ⦄) ∧
  (∀ (i : Usize) b, i.val < 4 → lanes.States.absorb s i b ⦃ r =>
    ∀ l < 4, side r l = if l = i.val then xorBlock (side s l) (bytes b.val) else side s l ⦄) ∧
  lanes.States.permute s ⦃ r => ∀ l < 4, side r l = keccakF (side s l) ⦄

/-! ## AES -/
/-- A block cipher: the block that a key gives on a block. -/
abbrev Cipher := Bytes → Bytes → Fin 16 → Fin 256
/-- Counter mode: block i is the encryption of i in 16 bytes. -/
def counter (aes : Cipher) (key : Bytes) : Tape := fun j => aes key (le 16 (j / 16)) (.ofNat 16 j)
/-- Hands count blocks of t from block first on to a sink, in order and n at a time. The last run may be shorter. -/
def handOver {S : Type} (inst : ext.Sink S) (n : ℕ) (t : Tape) (first count : ℕ) (sink : S) : Result S :=
  (List.range ((count + n - 1) / n)).foldlM (init := sink) fun s i => do
    let place ← UScalar.tryMk .Usize (n * i)
    let run ← vec (read t (16 * (first + n * i)) (16 * min n (count - n * i)))
    inst.take s place run.deref
/-- The calls of ext.rs on AES compute aes. -/
structure Aes (X : Ext) (aes : Cipher) : Prop where
  new : ∀ key : Slice U8, key.val.length = 32 → ext.Cipher.new key = .ok ⟨key.val⟩
  encrypt : ∀ c (input out : Slice (Array U8 16#usize)), input.val.length = out.val.length → ext.Cipher.encrypt c input out ⦃ r =>
    r.val.map (fun b => bytes b.val) = input.val.map fun b => List.ofFn (aes (bytes c.key) (bytes b.val)) ⦄
  pour : ∃ n, 1 ≤ n ∧ n ≤ 2 ^ 16 ∧ ∀ (S : Type) (inst : ext.Sink S) c (first : U64) (count : Usize) sink, first.val + count.val < 2 ^ 60 →
    ext.Cipher.pour inst c first count sink = handOver inst n (counter aes (bytes c.key)) first.val count.val sink

/-! ## Long streams -/
/-- The label of a use. -/
def useLabel : program.Use → String
  | .Source => "seed-engine/source" | .Mask => "seed-engine/mask" | .Blind => "seed-engine/blind"
  | .Release => "seed-engine/release" | .RunMask => "seed-engine/runmask" | .RunBlind => "seed-engine/runblind"
/-- The key κ of a long stream. -/
def kappa (seed : Bytes) (u : program.Use) (setup : Bytes) (U : ℕ) (rid : Bytes) : Bytes :=
  read (prf seed (useLabel u) (setup ++ le 4 U ++ rid)) 0 64
/-- The bytes of a long stream, 16 to a block and 1,088 to a page. -/
def longTape (aes : Cipher) (form : keys.Long) (κ : Bytes) : Tape :=
  match form with
  | .Aes => counter aes (κ.take 32)
  | .Keccak => fun j => oracle "seed-engine/long" (κ ++ le 16 (j / 1088)) (j % 1088)
/-- The 128 spare bytes of string number s. short is set for strings of ten bits, which are read modulo p = 1021. -/
def spares (aes : Cipher) (form : keys.Long) (κ : Bytes) (short : Bool) (s : ℕ) : Bytes :=
  match form with
  | .Aes => (List.range 8).flatMap fun a => read (longTape aes form κ) (16 * (2 ^ 64 * (a + 1 + 8 * short.toNat) + s)) 16
  | .Keccak => read (longTape aes form κ) (1088 * (2 ^ 64 * (1 + short.toNat) + s)) 128
/-- The first string of four bytes whose low 23 bits lie under q, or whose low ten bits lie under p. -/
def firstGood (short : Bool) (b : Bytes) : Option ℕ :=
  ((List.range (b.length / 4)).map fun i => number ((b.drop (4 * i)).take 4) % 2 ^ (if short then 10 else 23)).find?
    (· < if short then 1021 else q)
/-- The value that takes the place of string number s. -/
def spare (aes : Cipher) (form : keys.Long) (κ : Bytes) (short : Bool) (s : ℕ) : ℕ := (firstGood short (spares aes form κ short s)).getD 0
/-- The second prime P, and its greatest multiple below 2^64. -/
def wideP : ℕ := 330 * 2 ^ 17 * q + 1
def wideRoom : ℕ := (2 ^ 64 - 1) / wideP * wideP
/-- The same for a string of eight bytes, which is read modulo P: the first of 16 spares under this multiple. -/
def spareWide (aes : Cipher) (form : keys.Long) (κ : Bytes) (s : ℕ) : ℕ :=
  (((List.range 16).map fun i => number (((spares aes form κ false s).drop (8 * i)).take 8)).find? (· < wideRoom)).getD 0
/-- The first of the 16 spares of eight bytes under a bound, or 0, for string number s. -/
def spareUnder (aes : Cipher) (form : keys.Long) (κ : Bytes) (s bound : ℕ) : ℕ :=
  (((List.range 16).map fun i => number (((spares aes form κ false s).drop (8 * i)).take 8)).find? (· < bound)).getD 0
/-- The low 23 bits of string number s. -/
def string (t : Tape) (s : ℕ) : ℕ := number (read t (4 * s) 4) % 2 ^ 23
/-- The residue that string number s of a long stream gives. -/
def residueAt (aes : Cipher) (form : keys.Long) (κ : Bytes) (s : ℕ) : ℕ :=
  if string (longTape aes form κ) s < q then string (longTape aes form κ) s else spare aes form κ false s

/-- r reads streams of this form. Its start is the state after the label, with the padding for 80 bytes of input. -/
structure Reads (r : long.Reader) (form : keys.Long) : Prop where
  form : r.long = form
  start : st r.start = xorByte (xorByte (absorb 136 (cshakeHead [] (text "seed-engine/long"))) 80 0x04) 135 0x80
  pages : r.pages.val.length = 4 * 1088
  numbers : r.numbers.val.length = long.SIDE.val
  blocks : r.blocks.val.length = long.SIDE.val
/-- I k s says that the sink s has taken k of the count blocks of t from block first on. A take of the next whole blocks keeps it. -/
def Keeps {S : Type} (inst : ext.Sink S) (t : Tape) (first count : ℕ) (I : ℕ → S → Prop) : Prop :=
  ∀ s (place : Usize) (b : Slice U8) m, 1 ≤ m → place.val + m ≤ count → I place.val s →
    bytes b.val = read t (16 * (first + place.val)) (16 * m) → inst.take s place b ⦃ I (place.val + m) ⦄
/-- J l i s says that the sink s lists the refused strings l and has taken the values x of the first i. A call of replace on the next
one keeps it. -/
def Mends {S : Type} (inst : long.Strings S) (x : ℕ → ℕ) (J : List ℕ → ℕ → S → Prop) : Prop :=
  ∀ l i s, J l i s → (∀ n ∈ l, n < 2 ^ 60) ∧ inst.refused s ⦃ r => nats r.val = l ⦄ ∧
    ∀ (place : Usize) (v : U32), place.val = i → i < l.length → v.val = x l[i]! → inst.replace s place v ⦃ J l (i + 1) ⦄

/-- The blocks of strings that are best read at once. -/
def chunkOf : keys.Long → ℕ | .Aes => 960 | .Keccak => 1088

/-- keys gives κ for each seed. -/
def Kappas : Prop := Words64 → ∀ (seeds : Slice (Array U8 32#usize)) (sets : Slice U32) u (setup rid : Array U8 64#usize),
  seeds.val.length ≤ sets.val.length → seeds.val.length < 2 ^ 60 → long.keys seeds sets u setup rid ⦃ r =>
    r.val.map (fun a => bytes a.val) =
      List.zipWith (fun a U => kappa (bytes a.val) u (bytes setup.val) U (bytes rid.val)) seeds.val (nats sets.val) ⦄

/-- The reader hands each sink the blocks of the stream in order, and pour_strings then the spares of the strings that it lists. -/
def PoursLong : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → ∀ form, long.Reader.new form ⦃ r => Reads r form ⦄ ∧
  (∀ key (s : Usize), (∀ short, long.spare form key s short ⦃ x => x.val = spare aes form (bytes key.val) short s.val ⦄) ∧
    long.spare_wide form key s ⦃ x => x.val = spareWide aes form (bytes key.val) s.val ⦄) ∧ ∀ r, Reads r form →
  (∀ strings, long.Reader.chunk r strings ⦃ n => n.val = chunkOf form * if strings then 1 else 2 ⦄) ∧
  ∀ (key : Array U8 64#usize) (first count : Usize) (S : Type) (I : ℕ → S → Prop) (sink : S), first.val + count.val < 2 ^ 56 → I 0 sink →
    (∀ inst, Keeps inst (longTape aes form (bytes key.val)) first.val count.val I →
      long.Reader.pour inst r key first count sink ⦃ r' s => Reads r' form ∧ I count.val s ⦄) ∧
    ∀ (inst : long.Strings S) short J, inst.SHORT = .ok short →
      Keeps inst.extSinkInst (longTape aes form (bytes key.val)) first.val count.val I → (∀ s, I count.val s → ∃ l, J l 0 s) →
      Mends inst (fun n => spare aes form (bytes key.val) short ((if short then 12 else 4) * first.val + n)) J →
      long.Reader.pour_strings inst r key first count sink ⦃ r' s => Reads r' form ∧ ∃ l, J l l.length s ⦄

/-! ## Pads -/
/-- The low ten bits of the two bytes from place i on. -/
def double (t : Tape) (i : ℕ) : ℕ := number (read t i 2) % 2 ^ 10
/-- BelowP from place i on, and n values in turn, as for BelowQ. -/
def belowP (t : Tape) (i : ℕ) : Option (ℕ × ℕ) :=
  open Classical in
  if h : ∃ k, double t (i + 2 * k) < 1021 then some (double t (i + 2 * Nat.find h), i + 2 * Nat.find h + 2) else none
def manyBelowP (t : Tape) : ℕ → ℕ → Option (List ℕ × ℕ)
  | 0, i => some ([], i)
  | n + 1, i => (belowP t i).bind fun a => (manyBelowP t n a.2).map fun b => (a.1 :: b.1, b.2)
/-- The same modulo P, on strings of eight bytes. -/
def belowWide (t : Tape) (i : ℕ) : Option (ℕ × ℕ) :=
  open Classical in
  if h : ∃ k, number (read t (i + 8 * k) 8) < wideRoom then some (number (read t (i + 8 * Nat.find h) 8) % wideP, i + 8 * Nat.find h + 8)
  else none
def manyBelowWide (t : Tape) : ℕ → ℕ → Option (List ℕ × ℕ)
  | 0, i => some ([], i)
  | n + 1, i => (belowWide t i).bind fun a => (manyBelowWide t n a.2).map fun b => (a.1 :: b.1, b.2)
/-- The values x plus or minus the pads l, modulo m. -/
def moved (m : ℕ) (plus : Bool) (x l : List ℕ) : List ℕ := List.zipWith (fun a b => (if plus then a + b else a + (m - b)) % m) x l
/-- p holds n streams t side by side, and stream l is read up to the place next l. All have given k blocks of the sponge. -/
def Holds (p : pads.Pads) (n : ℕ) (t : ℕ → Tape) (next : ℕ → ℕ) : Prop :=
  n ≤ 4 ∧ p.given.val.length = n ∧ (∀ l < 4, (p.read.val[l]!).val = next l) ∧ ∃ k < 2 ^ 50, ∀ l < n,
    bytes (p.given.val[l]!).val = read (t l) 0 (136 * k) ∧
    ∀ j, t l (136 * k + j) = readByte (keccakF^[j / 136 + 1] (side p.states l)) (j % 136)
/-- F(k_B; label; set-up, B, r, g) for the key for covers with number b. -/
def coverTape (k : keys.Keys) (b : ℕ) (label : String) (r : ℕ) (g : Bytes) : Tape :=
  prf (keyList k.covers)[b]! label (bytes k.«name».val ++ le 4 (nats k.crews.val)[b]! ++ le 1 r ++ g)

/-- new gives the streams F_{jl}(pad; r, g) toward up to four holders l, and covers those of up to four keys for covers. -/
def StartsPads : Prop := Words64 → ∀ (k : keys.Keys) (these : Slice Usize) (r room : Usize) (g : Array U8 64#usize),
  these.val.length ≤ 4 → room.val < 2 ^ 60 →
  (k.me.val < 256 → (∀ l ∈ these.val, l.val < 256 ∧ l.val < k.pairs.val.length) → pads.Pads.new k these r g room ⦃ p =>
    Holds p these.val.length (fun i => padTape k (nats these.val)[i]! "seed-engine/pad" (le 2 r.val ++ bytes g.val)) fun _ => 0 ⦄) ∧
  ∀ label, (text label).length < 32 → (∀ b ∈ these.val, b.val < k.covers.val.length ∧ b.val < k.crews.val.length) →
    pads.Pads.covers k (toStr label) these r g room ⦃ p =>
      Holds p these.val.length (fun i => coverTape k (nats these.val)[i]! label r.val (bytes g.val)) fun _ => 0 ⦄

/-- add takes the next pad of stream i and leaves the other streams where they are. The pad is bytes, values by BelowQ or BelowP, or
packed values of w bits, which add modulo 2^64. -/
def AddsPads : Prop := Words64 → ∀ p n t next (i : Usize) (plus : Bool), Holds p n t next → i.val < n →
  (∀ x : alloc.vec.Vec U8, next i.val + x.val.length ≤ 2 ^ 56 → pads.Pads.add p i (.Bytes x) plus ⦃ p' r => ∃ y, r = .Bytes y ∧
    bytes y.val = xorBytes (bytes x.val) (read (t i.val) (next i.val) x.val.length) ∧
    Holds p' n t (Function.update next i.val (next i.val + x.val.length)) ⦄) ∧
  (∀ (x : alloc.vec.Vec U32) l j, j ≤ 2 ^ 56 →
    (Red x.val → manyBelowQ (t i.val) x.val.length (next i.val) = some (l, j) → pads.Pads.add p i (.Values x) plus ⦃ p' r =>
      ∃ y, r = .Values y ∧ nats y.val = moved q plus (nats x.val) l ∧ Holds p' n t (Function.update next i.val j) ⦄) ∧
    ((∀ a ∈ x.val, a.val < 1021) → manyBelowP (t i.val) x.val.length (next i.val) = some (l, j) → pads.Pads.add p i (.Short x) plus ⦃ p' r =>
      ∃ y, r = .Short y ∧ nats y.val = moved 1021 plus (nats x.val) l ∧ Holds p' n t (Function.update next i.val j) ⦄)) ∧
  ∀ (x : alloc.vec.Vec U64) (w : Usize), w.val ≤ 56 → x.val.length < 2 ^ 56 → let count := (x.val.length * w.val + 7) / 8
    next i.val + count ≤ 2 ^ 56 → pads.Pads.add p i (.Wide x w) plus ⦃ p' r => ∃ y, r = .Wide y w ∧
      nats y.val = moved (2 ^ 64) plus (nats x.val) (split w.val x.val.length (number (read (t i.val) (next i.val) count))) ∧
      Holds p' n t (Function.update next i.val (next i.val + count)) ⦄
/-- The same for values modulo P. -/
def AddsPrimes : Prop := Words64 → ∀ p n t next (i : Usize) (plus : Bool), Holds p n t next → i.val < n →
  ∀ (x : alloc.vec.Vec U64) l j, j ≤ 2 ^ 56 → (∀ a ∈ x.val, a.val < wideP) →
    manyBelowWide (t i.val) x.val.length (next i.val) = some (l, j) → pads.Pads.add p i (.Primes x) plus ⦃ p' r =>
      ∃ y, r = .Primes y ∧ nats y.val = moved wideP plus (nats x.val) l ∧ Holds p' n t (Function.update next i.val j) ⦄

end Refine.SeedEngine

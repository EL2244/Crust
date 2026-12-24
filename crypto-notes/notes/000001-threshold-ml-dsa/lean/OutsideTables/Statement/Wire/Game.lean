import OutsideTables.Statement.Wire.Rings
import OutsideTables.Statement.Signers

/-! # Frazil for outside signers, on messages: the game

Key generation and batches stay ideal, and give points to the helpers. Enrolment, the hand-off, Take and steps 1 to 6 are now messages and tests, as in sections
1 to 3 of proofs/outside-tables.md. The signers keep the memory of `Book.step`. The ideal List and Mask answer with zeros, which show only that all honest
signers have sent on one view. The ideal Commit and Release do not answer. The adversary adds messages up as it likes, and tells any values. All else is as in
`Claims`: one key, static corruption, classical calls, a uniform matrix, exact noise, ideal names, salts and digests, and no copy of memory.

* Pair keys and seeds are ideal. Streams, pads and MACs of honest pairs, the lock keys, screens and factors are random functions of their labels, which nobody
  else calls. Streams, pads and MACs with a corrupt end are known. They enter messages as known terms and are left out (`Known/Statement` puts them in). Where they enter `G`, as parts of a token
  or seed of an honest keeper, the adversary names their sum.
* Distinct values read independent streams by their types. The rules of sections 1 and 2 on labels and marks, which make this true in bytes, are assumed.
* A label holds the view in place of its digest, and a MAC reads the commitments in place of their hash.
* A helper hands off once for a name, which proofs/outside-tables.md gets from the helper's salt. A pass is possible once all items of the batch are made, and the first hand-off on a
  name names the points of `C⁺`.
* A term `d_a` is sent whole, where that file sends its top digits.
* Holders read the true key. The lock keys of step 2 of key generation in proofs/outside-serac.md are ideal. Step 3, with the MAC on the key and the record of a
  holder, is left out. -/
noncomputable section
namespace OutsideTables.Wire
open Common Common.KeyOnly Common.Negacyclic SeedEngine Finset Function Classical
open MoulinCores (Chal)
open MoulinTables (Name Item Position Row Fp index gram)
open Moulin (Digits)
variable {p : Profile} (R : Rings p)

/-! ## Oracles -/
/-- The label of the pads of a step. -/
inductive Label
  | list (l : Listing p) | mask (l : Listing p) (i : ℕ) (π : Pick) | «open» (l : Listing p) (i : ℕ) (π : Pick) (v : Fp)
  | answer (l : Listing p) (i : ℕ) (π : Pick) (v : Fp) (e : R.L × R.K) | respond (l : Listing p) (i : ℕ) (π : Pick) (v : Fp)
/-- The slices of a wrap, by place and verdict. -/
abbrev Wrap := p.Place → Bool → R.K
/-- The oracle `G`. Each input names its use, its item and its keeper. `cover` is `G(V, κ^P, κ¹)`. -/
inductive Oracle
  | commit (n : Name) (a : p.Helper) (e : Word) | show (n : Name) (a : p.Helper) (b : Bool) (x : R.K)
  | wrap (n : Name) (a : p.Helper) (x : R.Tok) | cover (n : Name) (a : p.Helper) (x : R.Tok) (x' : R.K)
/-- The streams of a keeper with a signer for one attempt: `r_aj(y)`, `r_aj(wrap)`, and the parts of `κ^P`, `κ⁰` and `κ¹`. -/
abbrev Parts := Vec 5 Fq × Wrap R × R.Tok × (Bool → R.K)
/-- All oracles beside `H` and `H₊`. Only `G` is public. -/
inductive Table
  | oracle (z : Oracle R) | rows (z : Home p) | parts (a : Name) | seeds (n : Name) | makers (a : Name) | pads (l : Label R)
  | mac (b : Name) (a : p.Helper) (j : p.Holder) (s : Sealed p) | locks | guards (κ : Name)
variable {R}
abbrev Label.Msg : Label R → Type
  | list _ => Seeds p | mask .. => Fp | «open» .. => R.L × R.K | answer .. => p.Place → R.Tok × (Bool → R.K) | respond .. => Vec 5 Fq
instance (l : Label R) : AddCommGroup l.Msg := match l with | .list _ | .mask .. | .open .. | .answer .. | .respond .. => inferInstance
instance (l : Label R) : Fintype l.Msg := match l with | .list _ | .mask .. | .open .. | .answer .. | .respond .. => inferInstance
abbrev Oracle.Val : Oracle R → Type | commit .. => Long | «show» .. => Word | wrap .. => Wrap R | cover .. => Vec 5 Fq
abbrev Table.Val : Table R → Type
  | oracle z => z.Val | rows _ => Streams R | parts _ => p.Helper → p.Holder → Parts R | seeds _ => p.Helper → p.Holder → Word
  | makers _ => Sym2 p.Helper → Vec 5 Fq × Vec 6 Fq | pads l => Sym2 p.Holder → l.Msg | mac .. => Word | locks => R.L × R.K
  | guards _ => GuardP R × Guard2 R
def Oracle.law : (z : Oracle R) → PMF z.Val | commit .. | «show» .. | wrap .. | cover .. => unif _
/-- Each value is uniform. -/
def Table.law : (z : Table R) → PMF z.Val
  | oracle z => z.law | rows _ | parts _ | seeds _ | makers _ | pads _ | mac .. | locks | guards _ => unif _
variable (R) in
/-- Code that calls a family `Q` of calls and the further oracles. -/
abbrev With (Q : Type) (A : Q → Type) := Prog (Q ⊕ Table R) (Two A Table.Val)
variable {Q : Type} {A : Q → Type}
def look (z : Table R) : With R Q A z.Val := call (R := Two A Table.Val) (.inr z)
variable (C C' : Finset p.Helper) (Cs : Finset p.Holder)

/-! ## What a helper sends -/
variable (R) in
/-- For an attempt: rows, the term `d_a`, the message for `y` and the message for the wraps. -/
abbrev Gift := Rows R × Vec 6 Fq × Vec 5 Fq × Wrap R
variable (R) in
/-- The hand-off (Table 1). -/
structure Handed where (attempts : Fin p.most → Gift R) (kits : Fin p.most → Rows R) (sealed : Sealed p) (macs : p.Holder → Word)
/-- The commitments of the keeper `a` among those of the batch `b`. -/
def own (s : Sealed p) (b : Name) (x : Order p) (a : p.Helper) : Sealed p :=
  (fun i t => if i < x.attempts ∧ p.keeper (.attempt (nameOf b i)) t = a then s.1 i t else 0,
    fun i t => if i < x.coins ∧ p.keeper (.coin (nameOf b i)) t = a then s.2 i t else 0)
/-- A list over the indices of a batch, with zeros beyond it. -/
def beyond {β : Type} [Zero β] (g : Fin p.most → β) (i : ℕ) : β := if h : i < p.most then g ⟨i, h⟩ else 0
section Helper
variable (m : Mine R) (ν : Named R) (M : Mat) (a : p.Helper)
/-- Enrolment. -/
def enrol (S : Finset p.Holder) : With R Q A (Rows R) := m.rows 0 (.enrol S) a (S \ Cs) <$> look (.rows (.enrol S))
/-- The values for the attempt `n` with the noise `y`, and both commitments of a keeper. -/
def gift (S : Finset p.Holder) (n : Name) (y : Pair) : With R Q A (Gift R × (Bool → Word)) := do
  let r ← look (.rows (.attempt n)); let pad ← look (.makers n); let π ← look (.parts n)
  let pads (O : Finset p.Helper) := ∑ l ∈ (O \ C).erase a, signed a l (pad s(a, l))
  let d := if a ∈ p.narrow n then image M y + (pads (p.narrow n)).2 else 0
  let u := if a ∈ p.wide n then modq y.1 + (pads (p.wide n)).1 else 0
  let rows := m.rows 0 (.attempt n) a (S \ Cs) r
  if ∃ t, p.keeper (.attempt n) t = a then do
    let t : Parts R := ∑ j ∈ S \ Cs, π a j; let κ := t.2.2 + ν.token n a
    let cover : Vec 5 Fq ← look (.oracle (.cover n a κ.1 (κ.2 true))); let wrap : Wrap R ← look (.oracle (.wrap n a κ.1))
    let c₀ : Word ← look (.oracle (.show n a false (κ.2 false))); let c₁ : Word ← look (.oracle (.show n a true (κ.2 true)))
    pure ((rows, d, u - t.1 - cover, wrap - t.2.1), fun b => if b then c₁ else c₀)
  else pure ((rows, d, u, 0), 0)
/-- The commitment of a keeper to its seed for the coin `n`. -/
def sealing (S : Finset p.Holder) (n : Name) : With R Q A Long := if ∃ t, p.keeper (.coin n) t = a then do
    let e ← look (.seeds n); look (.oracle (.commit n a (∑ j ∈ S \ Cs, e a j + ν.seed n a)))
  else pure 0
/-- The hand-off of the batch `b`, where `noise n` is the law of the noise for the attempt `n`. -/
def hand (noise : Name → PMF Pair) (b : Name) (x : Order p) : With R Q A (Handed R) := do
  let S := x.signers
  let g ← each p.most fun i => if i < x.attempts then do gift C Cs m ν M a S (nameOf b i) (← sample (noise (nameOf b i))) else pure 0
  let k ← each p.most fun t => if R.κ * t < x.kits then m.rows x.kits (.kits b t) a (S \ Cs) <$> look (.rows (.kits b t)) else pure 0
  let c ← each p.most fun i => if i < x.coins then sealing Cs ν a S (nameOf b i) else pure 0
  let s := own (fun i _ => beyond (g · |>.2) i, fun i _ => beyond c i) b x a
  let macs ← each p.N fun j => if j ∈ S \ Cs then look (.mac b a j s) else pure 0
  pure ⟨(g · |>.1), k, s, macs⟩
end Helper

/-! ## What a signer sends -/
/-- The homes of the values that a step at the position `x` reads. -/
def homes (S : Finset p.Holder) (x : Position) : Fin 3 → Home p := ![.enrol S, .attempt x.attempt, .kits x.kit.unpair.1 (x.kit.unpair.2 / R.κ)]
/-- `⟨c, u⟩ + ⟨c c*, g⟩ + r`, where coefficient `i` of `u` lies in the slot `i mod κ`. -/
def along {V : Type} [AddCommGroup V] (c : Chal) (u : Slot R → Fin 256 → V) (g : Fin 256 → V) (r : V) : V :=
  ∑ i, c i • u (slotOf i) ⟨i / R.κ, (Nat.div_le_self _ _).trans_lt i.2⟩ + ∑ i, mul c (conj c) i • g i + r
/-- The index `j₀` of the verdict bit for the number `v`. -/
def cellOf (p : Profile) (v : Fp) : Fin 128 := .ofNat 128 (index p.seeds v % 128).toNat
/-- The list and the position of a label. -/
def Label.listing : Label R → Listing p | list l | mask l .. | «open» l .. | answer l .. | respond l .. => l
def Label.position : Label R → Position | list l => l.at 0 | mask l i .. | «open» l i .. | answer l i .. | respond l i .. => l.at i
/-- The term under a label. It is linear in the shares `σ`, the streams `π` with the keepers of the attempt and the streams `e` with those of the coin. -/
def term (σ : Held R) (π : p.Place → Parts R) (e : Seeds p) : (l : Label R) → l.Msg := fun l =>
  let s : Slot R := slotOf l.position.kit.unpair.2
  match l with
  | .list _ => e
  -- Step 2: `T(c) + r̂`.
  | .mask _ _ c => along c.chal (σ .second) (σ .keyP 0).1 (σ .wiresP s).1
  -- Step 3: `λ(T(c) + r̂ - D*) - a^P` and `λ'(1 + b_j₀) - a²`.
  | .open _ _ c v => (along c.chal (σ .secondProd) (σ .keyProd 0) (σ .prodP s).1 - v • (σ .keyP 0).2 - (σ .wiresP s).2.1,
      σ .key2 0 + (σ .prod2 s).1 (cellOf p v) - (σ .wires2 s).1)
  -- Step 4: `κ^P + f^P ∘ (e^P + a^P)`, and `κ⁰ + f⁰(e² + a² + λ')` and `κ¹ + f¹(e² + a²)` plus the streams for the wraps.
  | .answer _ _ _ _ y => fun t => ((π t).2.2.1 + R.circ ((σ .wiresP s).2.2 t) y.1 + (σ .prodP s).2 t,
      fun b => (π t).2.2.2 b + (σ .wires2 s).2 t b * y.2 + (σ .prod2 s).2 t b + ∑ t', (π t').2.1 t b)
  -- Step 5: `c s₁ + ∑ r_aj(y)`.
  | .respond _ _ c _ => scale c.chal (σ .key 0) + ∑ t, (π t).1
/-- The message of `j` under the label `l`: its term plus its pads with the other honest signers. -/
def send (j : p.Holder) (l : Label R) : With R Q A l.Msg := do
  let S := l.listing.signers; let x := l.position; let z := homes (R := R) S x
  let r ← each 3 fun g => look (.rows (z g)); let π ← look (.parts x.attempt); let e ← look (.seeds l.listing.coin); let pad ← look (.pads l)
  let honest {β : Type} [Zero β] (y : Item) (g : p.Helper → β) (t : p.Place) : β := if p.keeper y t ∈ C then 0 else g (p.keeper y t)
  pure (term (fun k => (k.grid R).weigh (R.senders (z k.group) k) C (r k.group k · j)) (honest (.attempt x.attempt) (π · j))
    (honest (.coin l.listing.coin) (e · j)) l + ∑ i ∈ (S \ Cs).erase j, signed j i (pad s(j, i)))

/-! ## The game -/
variable (R) in
/-- The adversary calls `G`, asks for the key and names its points, has a helper enrol a set or hand off, tells a signer values that it tests or that a label
holds, or makes another call of the game on ideal steps. -/
inductive Move
  | oracle (z : Oracle R) | key (named : Public → p.Helper → KeyPart R) | enrol (a : p.Helper) (S : Finset p.Holder)
  | hand (a : p.Helper) (b : Name) (ν : Named R) | take (j : p.Holder) (b : Name) (w : ℕ → Digits) (s : Sealed p) (mac : Word)
  | seeds (j : p.Holder) (n : Name) (e : Seeds p) | answer (j : p.Holder) (n i : ℕ) (e : R.L × R.K)
  | show (j : p.Holder) (n i : ℕ) (b : Bool) (tokens : p.Place → R.K) | call (x : Call p)
variable (R) in
abbrev Message := (l : Label R) × l.Msg
abbrev Move.Reply : Move R → Type
  | oracle z => z.Val | key _ => Option Public | enrol .. => Option (Rows R) | hand .. => Option (Handed R) | take .. | seeds .. | «show» .. => Prop
  | answer .. => Option (Message R) | call x => x.Reply × Option (Message R)
variable (R) in
abbrev Player (α : Type) := Prog (Bytes ⊕ Move R) (Two (fun _ => Out) Move.Reply) α
variable (R) in
/-- The book, what the adversary has named, and who has handed off. -/
structure Desk where
  book : Book p := {}
  key : p.Helper → KeyPart R := fun _ => {}
  named : Name → Option (Named R) := fun _ => none
  handed : Set (p.Helper × Name) := ∅
/-- The calls that stand here as they are. -/
def Plain : Call p → Prop | .key | .commit .. | .take .. | .seeds .. | .answer .. | .show .. | .ask .. => False | _ => True
/-- The sender and label of the message that a call sends, given its reply, the book after it and the told values `e`. -/
def sends (B : Book p) (e : R.L × R.K) : (x : Call p) → x.Reply → Option (p.Holder × Label R) :=
  let told (j n i) (f : Listing p → Pick → Fp → Label R) := do let o ← B.lists j n; pure (j, f o.list (← o.picks[i]?) (← o.told i))
  fun
  | .list j n .., some _ => (B.lists j n).map fun o => (j, .list o.list)
  | .mask j n i, some _ => do let o ← B.lists j n; pure (j, .mask o.list i (← o.picks[i]?))
  | .open j n i _, r => if r then told j n i (.open · i) else none
  | .answer j n i, r => if r then told j n i (.answer · i · · e) else none
  | .respond j n i, r => if r then told j n i (.respond · i) else none
  | _, _ => none
namespace Desk
variable (W : Desk R)
def matrix : Mat := (W.book.key.map (·.1.2)).getD 0
/-- What is named for the batch `b`, with the points of the key. The value `ν` counts if nothing is named yet. -/
def naming (b : Name) (ν : Named R := {}) : Named R :=
  let ν := (W.named b).getD ν; { ν with points a := { ν.points a with toKeyPart := W.key a } }
/-- An honest helper has passed the batch, whose request fits and whose items are made, and has not handed off. -/
def Ready (a : p.Helper) (b : Name) (x : Order p) : Prop := a ∉ C ∧ W.book.key ≠ none ∧ x.Fits ∧ (a, b) ∉ W.handed ∧
  ∀ y, x.Has b y → (∀ n, y ≠ .coin n) → y ∈ W.book.made
/-- The commitments that `j` tests in a showing. -/
def shown (j : p.Holder) (n i : ℕ) (b : Bool) : Option (Name × (p.Place → Word)) := (W.book.lists j n).map fun o =>
  let a := (o.list.at i).attempt; (a, fun t => (W.book.kept j a.unpair.1).1 a.unpair.2 t b)
end Desk
/-- The fixed answers of the ideal steps that messages replace. -/
def blank : (x : Ask p) → x.Reply
  | .key | .verdict .. => none | .nonce .. | .kit .. | .commit .. | .plus .. | .complete .. | .mask .. => 0
/-- The ideal steps that stay. -/
def Stays : Ask p → Bool | .commit .. | .complete .. | .mask .. | .verdict .. => false | _ => true
/-- The true values, with the lock keys and the screens and factors `g`. -/
def truth (key : Key) (V : Vault p) (lock : R.L × R.K) (g : Name → GuardP R × Guard2 R) : Mine R where
  s₁ := modq key.2.1
  gram i := Row.three.gain * gram key.2 i
  lock _ := lock
  x₁ n i := (V.items.nonces n).x.1 i
  x₂ n i := (V.items.nonces n).x.2 i
  second n := (V.items.nonces n).second
  wiresP n := ((V.items.kits n).mask, (g n).1)
  wires2 n := (g n).2
  bit n j := if (V.items.kits n).Passes .three j.val then 1 else 0
/-- The points of `a` on the key and on the batch `b`. -/
def points (key : Key) (V : Vault p) (ν : Named R) (b : Name) (a : p.Helper) : With R Q A (Mine R) := do
  let lock ← look .locks; let g ← each p.most fun i => look (.guards (nameOf b i))
  pure ((truth key V lock fun n => beyond g n.unpair.2).fill C' ν.slot ν.points a)
/-- The three tests. Take reads the MACs of the honest helpers, and the reply to List and a showing read the oracle `G`. -/
def macsHold (W : Desk R) (j : p.Holder) (b : Name) (s : Sealed p) (mac : Word) : With R Q A Prop := (W.book.orders b).elim (pure False) fun x =>
  (fun g => mac = ∑ a, g a) <$> each p.M fun a => if a ∈ C then pure 0 else look (.mac b a j (own s b x a))
def seedsHold (W : Desk R) (j : p.Holder) (n : Name) (e : Seeds p) : With R Q A Prop := (W.book.lists j n).elim (pure False) fun o =>
  (· = o.list.sealed) <$> each (p.h + 1) fun t => look (.oracle (.commit n (p.keeper (.coin n) t) (e t)))
def tokensHold (W : Desk R) (j : p.Holder) (n i : ℕ) (b : Bool) (κ : p.Place → R.K) : With R Q A Prop := (W.shown j n i b).elim (pure False) fun c =>
  (· = c.2) <$> each (p.h + 1) fun t => look (.oracle (.show c.1 (p.keeper (.attempt c.1) t) b (κ t)))
variable (cap : ℕ) (key : Key)
/-- A step of the book, with the outcome `gate` of its test. -/
def booked (gate : Prop) (x : Call p) (s : Desk R × Vault p) : With R Bytes (fun _ => Out) (x.Reply × Desk R × Vault p) :=
  (fun r => (r.1.1, { s.1 with book := r.1.2 }, r.2)) <$> (Book.step C Cs cap gate x s.1.book).serve (σ := Vault p) (fun
    | .inl z, V => (·, V) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
    | .inr z, V => if Stays z then sample (Vault.answer key z V) else pure (blank z, V)) s.2
/-- A step of the book with its message. -/
def sending (x : Call p) (e : R.L × R.K) (s : Desk R × Vault p) : With R Bytes (fun _ => Out) ((x.Reply × Option (Message R)) × Desk R × Vault p) := do
  let (r, s) ← booked C Cs cap key True x s
  (sends s.1.book e x r).elim (pure ((r, none), s)) fun y => (fun u => ((r, some ⟨y.2, u⟩), s)) <$> send C Cs y.1 y.2
/-- One move under a key. The first hand-off on a name fixes what is named and counts its attempts against `cap`, the `Q` of proofs/outside-tables.md. If they pass it, no helper
hands off this batch. -/
def move : (x : Move R) → Desk R × Vault p → With R Bytes (fun _ => Out) (x.Reply × Desk R × Vault p)
  | .oracle z, s => (·, s) <$> look (.oracle z)
  | .key named, s => do
    let (k, W, V) ← booked C Cs cap key True .key s
    pure (k, if s.1.book.key = none then { W with key := k.elim W.key named } else W, V)
  | .enrol a S, (W, V) => if a ∉ C ∧ W.book.key ≠ none ∧ #S = p.T then do
      (fun u => (some u, W, V)) <$> enrol Cs (← points C' key V (W.naming 0) 0 a) a S
    else pure (none, W, V)
  | .hand a b ν, (W, V) => (W.book.orders b).elim (pure (none, W, V)) fun x => if W.Ready C a b x then do
      let ν := W.naming b ν
      let (W, _) ← (List.range x.attempts).foldlM (fun s i => (·.2) <$> booked C Cs cap key True (.commit (nameOf b i) (ν.split C' (nameOf b i))) s) (W, V)
      let W := { W with named := update W.named b (some ν) }
      if ∀ i < x.attempts, nameOf b i ∈ W.book.committed then do
        let m ← points C' key V ν b a
        (fun u => (some u, { W with handed := insert (a, b) W.handed }, V)) <$> hand C Cs m ν W.matrix a (m.noise ν · a) b x
      else pure (none, W, V)
    else pure (none, W, V)
  | .take j b w c mac, s => do booked C Cs cap key (← macsHold C s.1 j b c mac) (.take j b w c) s
  | .seeds j n e, s => do booked C Cs cap key (← seedsHold s.1 j n e) (.seeds j n e) s
  | .answer j n i e, s => (fun r => (r.1.2, r.2)) <$> sending C Cs cap key (.answer j n i) e s
  | .show j n i b κ, s => do booked C Cs cap key (← tokensHold s.1 j n i b κ) (.show j n i b) s
  | .call x, s => if Plain x then sending C Cs cap key x 0 s else pure ((x.refuse, none), s)
/-- The run of a player under a key, for a set `C' = C⁺` of `h` helpers. -/
def run {α : Type} (P' : Player R α) : P (α × Desk R × Vault p) := aside Table.law (P'.serve (σ := Desk R × Vault p) (fun
    | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => move C C' Cs cap key x s) ({}, {}))
/-- The game of `Statement/Signers` on messages. -/
def game (P' : Player R (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let ((msg, σ), W, _) ← run C C' Cs cap key P'
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ W.book.key ≠ none ∧ msg ∉ W.book.signed)

end OutsideTables.Wire

import Cost.Statement.KeptBlocks
import Rime.Counted.Claim
/-! # Rime with counted reductions: adversaries that keep states of a sponge

An adversary may keep a sponge's state after whole blocks of a query, classical or in wires. It then pays for each
block that it takes in, and for the end of each query. Here Fast adds a chain of two circuits for each of the two
functions, priced by the layout of Cost.Statement.Circuit. The code step runs on a block and a carry, gives the next
carry, reads no state and makes no call. The code fin runs on the last part, the carry and the state. Neither sees a
kept block but through the carry. A lane is a sponge's state after the kept blocks, below or own, and calls of fin go
on from it. Under each table of true answers (Cost.Statement.KeptBlocks) the chain gives the value of the program's
answer, so the answers, the bounds and their terms are those of Rime.Counted.Claim.

How the count reads.
- The codes of the chains count as text. Like φ, they may follow the prices and the adversary, and change no output.
- A reduction pays takes twice for each block that is taken in, once then and once when the block is dropped. It pays
ends twice for each query.
- Quick still counts the whole string at each query, and no ratio is claimed for it. A marked query, classical or not,
may be priced by its chain (proofs/counted-premises.md, Lemma 7).
- The quantum row covers each program through Wired. The price by steps and ends is Lemma 7 of proofs/counted-premises.md.

The premises and limits of Rime.Counted.Claim hold, but for the premise that the adversary pays each block at each
query. That premise stays in Printed, where Λ counts kept blocks again at each query. These premises are new.
- The adversary pays g to take in a whole block, from the first byte on, and g · max 1 p to end a query on m kept
blocks and a last part of r bytes under a block. The numbers m and r and the part that is read are classical and known
at the end. A last part whose length is in wires costs the reduction one end for each length that it may have. An
adversary that reads on after an end makes the reduction end again at the needs 1, 2, 4 and so on, for four times the
worst ratio at most (proofs/counted-premises.md, Lemma 6).
- Where one permutation serves several events, the reduction's prices add up. It may be a step and an end, and a step
of both kinds, since a block of SHAKE256 with 32 zero bytes is a block of SHAKE128.
- A kept state is used only to take in or drop a block, to copy it, to clear it against an equal state, or to end a
query. A copy or a clearing costs the reduction the carry and the lanes, which no row prices.
- No kept state is picked by an index in wires. Such a pick reads 1,600 wires, where the reduction would read the
carry and 1,600 wires for each lane, twice. The carry has a stated cap, and no row prices the pick.
- An own stream is a sponge with the blocks of its kind, and its secret key fills whole blocks. A point that is a
number follows the key, low end first. Its top mark and the padding fit the byte that a last part leaves. An own key
of SHAKE256 with 1,083 bits or more in its last block needs one permutation more, which no row pays, and no string's
last part is so long. Other points use a second key. The hash of SelfTargetMSIS is SHAKE256. A call below goes on from
a lane as the adversary's query does.
- A lane pays g for a block of either kind, while a last part is paid at 1,088 bits, as each key is. The 1,600 units
of a lane cover a copy of its state, and in a step a copy of the block too.
- Kept wires cost memory alone, which no claim counts: the carry, the lanes, the copies of blocks, and the wires of
each step that is not dropped.
- That four gates a unit cover the laying at each step and end is premise (P2) of proofs/counted-premises.md. -/
open Cost Cost.Circuit Cost.Kept
noncomputable section
set_option exponentiation.threshold 1100
namespace Rime.Counted.Kept
open Classical Finset Common Cost.Val Rime Cost.Circuit.Shape Rime.Counted
open Cost.Circuit (Lent lay Wired)
open Common (Bytes Mat Vec Fq Out)
open Rime.Shake (Signs Replies)
open Cost.Kept (Table value tip Truly)
open Cost.Data (code)

/-- The bytes of a block of SHAKE128 and of SHAKE256. -/
def block (j : ℕ) : ℕ := if j = 0 then 168 else 136
/-- The two codes of a chain. below and own say which of the two lanes it keeps. -/
structure Chain where (step fin : Code) (below own : Bool)
variable (x : Caps) (D : Val → PMF ℤ) (y : Prices) (i j : ℕ) (c : ℕ → ℕ) (C : Chain)
/-- Law 16 calls below, and law 17 the own stream of kind j. The low n bits of u go under the last number of the key,
unless it is 0. -/
def through (u n : ℕ) (w : Table) : Table := let f := tip fun z => if z = 0 then 0 else u % 2 ^ n + 2 ^ n * z
  fun | .inr (16, v) => w (.inl (f v)) | .inr (17, v) => w (.inr (2 + j, f v)) | v => w v
/-- A call on a lane needs that lane, and pays 1,600 units to copy it. The lane below serves the function of kind j alone,
and the own lane points that are numbers alone. -/
def laned : Lent := let L := lends x i; let law : Option ℕ → Option ℕ | some 16 => none | some 17 => some (2 + j) | l => l
  let fits (t : Shape) : Prop := if i = 4 then j = 1 else t.right.left.value = some (num j)
  ⟨fun l t => if l = some 16 ∧ ¬ (C.below ∧ fits t) ∨ l = some 17 ∧ ¬ (C.own ∧ t = .bits t.width) then none else L.out (law l) t,
    fun l => L.squeeze (law l), fun l t u d => L.fee (law l) t u d + if l = some 16 ∨ l = some 17 then 1600 else 0⟩
/-- The carry after m blocks of the number u. -/
def Chain.kept (E : Library) (u : ℕ) : ℕ → Option Val
  | 0 => some (num 0)
  | m + 1 => (Chain.kept E u m).bind fun k => let b := 8 * block j
    Kept.value E (fun _ => none) C.step (pair (pair (num m) (num (u / 2 ^ (b * m) % 2 ^ b))) k)
/-- The units of a step after m blocks: control, steps on m, and lanes. -/
def takes (g m : ℕ) : ℕ := let c (n : ℕ) := c (220 + 70 * j + n); c 0 + c 1 * m.size + c 2 * (g + 1600)
/-- The units for the end of a query on m blocks and r bytes, of whose answer p permutations are read: bytes, steps on m,
keys that grow with the last part, and six tiers. The first tier serves all lengths, and each other the queries of c 0
to c 1 bytes. A tier pays for control, reads of tables, calls, and the parts after the first. -/
def ends (a g m r p : ℕ) : ℕ := let c (n : ℕ) := c (220 + 70 * j + n); let ℓ := block j * m + r
  c 4 * r + c 5 * m.size + c 6 * g * ((8 * r + c 7) / 1088) + ∑ t ∈ range 6, let c (n : ℕ) := c (8 + 9 * t + n)
    if t = 0 ∨ c 0 ≤ ℓ ∧ ℓ ≤ c 1 then c 2 + (c 3 + c 4 * a) * a + c 5 * g + (c 6 + c 7 * a + c 8 * g) * (p - 1) else 0
/-- κ m is the shape of the carry after m blocks, with at most q wires and units of text. A step takes n m units, of which
each lane takes g and 1,600. An end takes n' m r p units. In the state s of the form φ, under each table in T, the
chain gives the value of ans at each string z. -/
def Chained (E : Library) (T : Table → Prop) (ans : Code) (φ : Shape) (a g q : ℕ) (n : ℕ → ℕ) (n' : ℕ → ℕ → ℕ → ℕ) (s : Val) : Prop :=
  ∃ κ : ℕ → Shape, κ 0 = known (num 0) ∧ ∀ m, (κ m).whole ≤ q ∧
    (∃ u ∈ lay ⟨fun _ _ => none, 0, 0⟩ a g C.step (node (node (known (num m)) (Shape.bits (8 * block j))) (κ m)), u.out = κ (m + 1) ∧
      u.pre + (u.back .all).1 + (C.below.toNat + C.own.toNat) * (g + 1600) ≤ n m) ∧ ∀ r < block j,
    (∃ u ∈ lay (laned x i j C) a g C.fin (node (node (known (code (m, r))) (Shape.bits (8 * r + 1))) (node (κ m) (φ.fill s))),
      ∀ d, u.pre + (u.back d).1 ≤ n' m r (perms x j d)) ∧
    ∀ w, T w → ∀ z : Bytes, z.length = block j * m + r → let u := (code z).nat; let b := 8 * block j * m
      ∃ k ∈ C.kept j E u m, Kept.value E (through j u b w) C.fin (pair (pair (code (m, r)) (num (u / 2 ^ b))) (pair k s)) =
        Kept.value E w ans (pair (pair (num 0) (pair (num j) (code z))) s)
section
variable (T : ℕ) (A : Adversary x) (M : Reduction) (I' : Type) {Q' : Type} (R' : Q' → Type) (α' : Type) [Data I'] [Data Q']
  [∀ z, Data (R' z)] [Data α'] [Nonempty α']
/-- Rime.Counted.Fast with all queries marked, and with a chain C j for each kind j. The place 223 + 70 j holds the cap on
its carry. -/
def Fast (below : Q' → Bool) : Prop := let E := library x D y i; let o : Call x → Bool := Sum.isLeft
  ∃ (φ : Shape) (Φ : Val → ℕ) (C : ℕ → Chain), M.size + 16 * φ.text + ∑ j ∈ range 2, ((C j).step.size + (C j).fin.size) ≤ c 0 ∧
  M.Costs I' α' R' E o (2 ^ 23) (c 1) A (2 ^ 18) T (fun s =>
    M.Quick (Replies x.ρ x.W Bytes x.L) R' E o (2 ^ 23) (c 1) (fun z => steps y c (kind x z) (code z).size) s ∧
    Copies x D y i c o M R' φ Φ s ∧ ∀ j < 2, ∀ a ≥ (room x c).size, ∀ g,
      (∀ w, Wired (lends x i) a g M φ (site j w) (fun d => units c a g j w (perms x j d)) s) ∧
      Chained x i j (C j) E (Truly E R' (2 ^ 23)) M.ans φ a g (c (223 + 70 * j)) (takes j c g) (ends j c a g) s) ∧
  Law.Pointwise o (Sum.elim below fun _ => true) (c 3) (layer x D y i o M I' R' α').host
end
variable (c : Row → ℕ → ℕ → ℕ) (T : ℕ → ℕ) (A : Adversary x) (F : Family x Reduction)
/-- All programs of the family meet these costs. -/
def AllFast : Prop := let c := c x.ρ
  (∀ use j, Fast x D y 0 (c 0) (T 0) A (F.forgery use j) (B 2592) (Signs x.L Bytes) (Option (Signed × Bytes)) Sum.isLeft) ∧ ∀ r < x.W.qG,
  (∀ j < x.ρ.n ^ 2, ∀ m < x.W.qRun, Fast x D y 1 (c 1) (T 1) A (F.kem r j m) (B 1568 × B 1568 × Key) Decaps Bool fun _ => false) ∧
  (∀ j, Fast x D y 2 (c 2) (T 2) A (F.prf r j) Unit Use.Ans Bool fun _ => false) ∧
  Fast x D y 3 (c 3) (T 3) A (F.mlwe r) (Mat × Vec 6 Fq) Nothing Bool (fun _ => false) ∧
  Fast x D y 4 (c 4) (T 4) A (F.sis r) (Mat × Vec 6 Fq) (fun _ : Bytes => Out) Solution fun _ => true
/-- **Unforgeability, with kept states.** Rime.Counted.Unforgeable at these costs. -/
def Unforgeable : Prop := Given fun x D => ∃ F : Fin x.ρ.n → Family x Reduction, ∀ y A, Brief x A →
  let T (i) := ownSteps x y (c x.ρ i); let H (h) := advantages x D y Sum.isLeft T A (F h)
  (∀ h, AllFast x D y c T A (F h)) ∧ Later x fun a b e k => Against x A fun v =>
    (Shake.game e x.C x.S k False x.weak).chance A ≤ bound x (H x.W.h) a b v ∧
    (Shake.game e x.C x.S k True x.weak).chance A ≤ ∑ h ∈ univ \ x.W.C, bound x (H h) a b v
end Rime.Counted.Kept

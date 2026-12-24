import Refine.FrazilRobust.Statement.Calls
import Refine.Frazil.Statement.Sources
import Rust.FrazilRobust.Funs.Rebuild
/-! # What a holder draws again from its seeds and its share

The parts of the rows in section 7 of specs/frazil-robust.md. An item is the number of its source and its index. -/
noncomputable section
namespace Refine.FrazilRobust
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P)
open frazil.sources (Want)
open frazil_robust.ahead (Ahead)
open seed_engine.firm.mirror (Mirror)
open seed_engine.program (Wire)
open _root_.MoulinTables.Two (near weigh)
open _root_.MoulinCores (Chal)
open Refine.Frazil.Script (word vec)

/-- The challenge of a hash. -/
def ballOf (hash : Bytes) : Chal := Common.sampleInBall (H hash)
/-- Entries -1, 0 and 1, of which 49 at most are not zero. -/
def Sparse (c : Chal) : Prop := (∀ i, |c i| ≤ 1) ∧ ∑ i, |c i| ≤ 49
/-- T(c) on points u of û and g of g₀Γ. -/
def formOn (c : Chal) (u g : ℕ → Fp) : Fp := weigh c (fun i => u i) fun i => g i
section
variable (aes : Cipher) (k : Keys) (sources : List items.Source)
/-- f on the streams of source number b, or zero if there is none. -/
def onSource {R : Type} [Zero R] (b : ℕ) (f : Streams → R) : R := sources[b]?.elim 0 fun s => f (ofBatch aes k (bytes s.rid.val))
def wishK (x : ℕ × Wish) : K := onSource aes k sources x.1 (·.pointK x.2.1 x.2.2.1 x.2.2.2)
def wishSix (x : ℕ × Wish) : Six := onSource aes k sources x.1 (·.pointSix x.2.1 x.2.2.2)
/-- The part of T(c) plus the mask that a holder draws. -/
def numberPart (sh : Share) (a b : ℕ × ℕ) (hash : Bytes) : Fp :=
  onSource aes k sources a.1 (fun σ => formOn (ballOf hash) (rScaled σ a.2) ((nats sh.gamma.val)[·]!)) + onSource aes k sources b.1 (maskOf · b.2)
end
/-- Its public part, from e_u and e_o. -/
def numberTold (hash : Bytes) (u : List ℕ) (o : ℕ) : Fp :=
  formOn (ballOf hash) (fun i => near P (u[i]! : ZMod (2 ^ 17))) 0 + near P (o : ZMod (2 ^ 22))
/-- The sums of ± r_jl over the other signers, read at the point of the prover j. -/
def masksAt (aes : Cipher) (k : Keys) (x : Feud) (S j : ℕ) : K × Six :=
  let σ := ofBatch aes k x.masks; let others := (rising S).erase j
  ((others.map fun l => let w := maskWish j l 0; σ.form (pointE σ.deg) (pointE σ.deg j) w.2.2 (σ.pieceK w.1)).sum,
    (others.map fun l => let w := maskWish j l 1
      (if j < l then 1 else -1) * σ.form (fun i => inSix (pointP i)) (inSix (pointP j)) w.2.2 (σ.pieceSix w.1)).sum)

variable [X : Ext]
/-- Runs of lanes of drawn wires of the batch s, at a holder. -/
def runsOf (k : Keys) (s : items.Source) (G : seed_engine.program.Plan) (runs : List (ℕ × ℕ × ℕ)) : Calling (List seed_engine.store.Data) := do
  let M ← ask (Mirror.holder G)
  let d ← ask (Mirror.runs M k (sliceOf (vec [s.rid])) (sliceOf (vec (runs.map fun r => (word r.1, word r.2.1, word r.2.2)))))
  let v ← plainly (orElse .Order d)
  demand (v.val.length = runs.length)
  pure v.val
/-- The words of a run of numbers or of bits. -/
def wideIn : seed_engine.store.Data → List U64
  | .Wide x => x.val
  | _ => []
def bitsIn : seed_engine.store.Data → List U64
  | .Words x => x.val
  | _ => []
/-- The parts of the verdict bits of the kits of source number b, each at its cell. -/
def verdictsFrom (sh : Share) (k : Keys) (kits : List ((ℕ × ℕ) × ℕ)) (out : List K) (s : items.Source × ℕ) : Calling (List K) :=
  let here := kits.zipIdx.filter (·.1.1.1 = s.2); let m := degreeOf k.terms
  if here = [] then pure out else do
    let (L, G) ← call (batch.Layout.new sh.group.profile k.terms s.1)
    let d ← runsOf k s.1 G (here.map fun x =>
      (L.kits.val[slotOf s.1 x.1.1.2]?.elim 0 fun l => (nats l.verdicts.val)[x.1.2]!, x.1.1.2 / s.1.slots.val, 1))
    demand (∀ v ∈ d, (bitsIn v).length = m)
    pure ((here.zip d).foldl (fun out x => out.set x.1.2 (lane m 1 (bitsIn x.2) 0)) out)
def verdictParts (sh : Share) (k : Keys) (sources : List items.Source) (kits : List ((ℕ × ℕ) × ℕ)) : Calling (List K) :=
  sources.zipIdx.foldlM (verdictsFrom sh k kits) (List.replicate kits.length 0)

/-- The planes of X from a description and runs ρ, and its public part. -/
def nonceFrom (m : ℕ) (b : Bytes) (ρ : List (List U64)) : List ℕ := planes 2816 (nonceAt m b ρ)
def nonceTold (m : ℕ) (b : Bytes) : List ℕ := nonceFrom m b ((List.range 11).map fun i => List.replicate (m * if i < 5 then 1280 else 1536) 0#u64)
/-- Description number i in a row of them. -/
def textAt (b : Bytes) (i : ℕ) : Bytes := (b.drop (30752 * i)).take 30752
/-- The nonce that the batch in work holds, the descriptions that it holds, and the planes that it gives for this batch and description. -/
def heldNonce (A : Ahead) (y : ℕ) : Option ahead.Nonce := A.nonces.val[y]?.join
def describedIn (A : Ahead) (l : List ℕ) : Bytes := l.flatMap fun y => (heldNonce A y).elim [] (bytes ·.described.val)
def recalled (A : Option Ahead) (s : items.Source) (y : ℕ) (text : Bytes) : Option (List ℕ) :=
  ((A.filter (·.source.rid = s.rid)).bind (heldNonce · y)).bind fun n => if bytes n.described.val = text then some (nats n.x.val.val) else none
/-- The parts of X of these attempts, less the public parts. A nonce comes from memory if batch and description are equal. -/
def nonceParts (sh : Share) (k : Keys) (s : items.Source) (l : List ℕ) (b : Bytes) (A : Option Ahead) : Calling (List (List ℕ)) := do
  let m := degreeOf k.terms
  let (L, G) ← call (batch.Layout.new sh.group.profile k.terms s)
  test (b.length = 30752 * l.length) .Malformed
  let known := l.mapIdx fun i y => recalled A s y (textAt b i)
  let d ← runsOf k s G (((l.zip known).filter (·.2 = none)).flatMap fun x => drawnFor s L x.1)
  demand (∀ v ∈ d.zipIdx, (wideIn v.1).length = m * if v.2 % 11 < 5 then 1280 else 1536)
  pure (known.mapIdx fun i x => lessWide (x.getD (nonceFrom m (textAt b i) (((d.drop (11 * (known.take i).count none)).take 11).map wideIn)))
    (nonceTold m (textAt b i)))
/-- A nonce that is described has its planes. -/
def Recalls (m : ℕ) (A : Option Ahead) : Prop := ∀ x ∈ A, x.nonces.val.length ≤ 128 ∧ ∀ n, some n ∈ x.nonces.val →
  n.described.val = [] ∨ n.described.val.length = 30752 ∧ n.x.val.val.length = m * 2816

/-! ## Claims -/
def wishes (l : List (Usize × Want)) : List (ℕ × Wish) := l.map fun x => (x.1.val, wish x.2)
/-- **Whole values, numbers and masks.** -/
def Redraws : Prop := ∀ aes, Sound aes → ∀ sh k, Holds sh k → let p := sh.group.profile
  (∀ (w : rebuild.Wants) (s : Slice items.Source), Placed (w.k.val.map (·.2)) → Placed (w.p.val.map (·.2)) →
    (∀ x ∈ w.k.val, x.2.slot.val < p.slots.val) → rebuild.Wants.expand w k s ⦃ a b =>
      elsK a.val.val = (wishes w.k.val).map (wishK aes k s.val) ∧ RedSix b.val.val ∧ elsSix b.val.val = (wishes w.p.val).map (wishSix aes k s.val) ⦄) ∧
  (∀ (s : Slice items.Source) (a b : Slice (Usize × Usize)) (hashes : Slice (Array U8 48#usize)), (∀ x ∈ s.val, IsSource sh.group x) →
    a.val.length ≤ 16 → b.val.length = a.val.length → hashes.val.length = a.val.length → (∀ x ∈ a.val ++ b.val, x.2.val < 512) →
    rebuild.numbers (sh, k) s (a, b) hashes ⦃ r => nats r.val.val = (a.val.zip (b.val.zip hashes.val)).map fun x =>
      (numberPart aes k s.val sh (pairIn x.1) (pairIn x.2.1) (bytes x.2.2.val)).val ⦄) ∧
  (∀ (hash : Array U8 48#usize) (u : Slice U32) (o : U32), Sized 256 (2 ^ 17) u.val → o.val < 2 ^ 22 →
    rebuild.number_told hash u o ⦃ r => r.val = (numberTold (bytes hash.val) (nats u.val) o.val).val ⦄) ∧
  ∀ x (S : U32) (provers : Slice Usize), S.val < 2 ^ p.n.val → provers.val.length ≤ 32 → (∀ j ∈ provers.val, S.val.testBit j.val) →
    rebuild.masks k x S provers ⦃ a b => let y := (nats provers.val).map (masksAt aes k (feud x) S.val)
      elsK a.val.val = y.map (·.1) ∧ RedSix b.val.val ∧ elsSix b.val.val = y.map (·.2) ⦄

omit X in
/-- **T(c) and the image of a point of E.** With no points g, the form has no term in Γ, whatever stands for c c*. -/
def Forms : Prop := Words64 →
  (∀ (c cc : Slice I64) (u g : Slice U64) (y : Chal), IntsAre c.val y → Sparse y → Sized 256 P u.val →
    (IntsAre cc.val (Common.Negacyclic.mul y (Common.Negacyclic.conj y)) ∧ Sized 128 P g.val ∨ g.val = []) →
    list.form c cc u g ⦃ r => IsP r (formOn y ((nats u.val)[·]!) ((nats g.val)[·]!)) ⦄) ∧
  (∀ hash, Sparse (ballOf hash)) ∧
  ∀ m z (a : U8), Degree m → ArePowers m z → a.val < 2 ^ m → list.embed z a ⦃ r => elK r = inE m a.val ⦄

/-- **Verdict bits and nonces,** through the engine's runs of lanes. -/
def Reruns : Prop := ∀ aes, Sound aes → ∀ sh k, Holds sh k → let m := degreeOf k.terms
  (∀ (s : Slice items.Source) (kits : Slice (Usize × Usize)) (cells : Slice Usize), (∀ x ∈ s.val, IsSource sh.group x) → kits.val.length ≤ 16 →
    cells.val.length = kits.val.length → (∀ c ∈ cells.val, c.val < 128) → (∀ x ∈ kits.val, ∃ y ∈ s.val[x.1.val]?, x.2.val < y.order.kits.val) →
    Runs (elsK ·.val.val = ·) (rebuild.verdicts (sh, k) s kits cells) (verdictParts sh k s.val ((kits.val.map pairIn).zip (nats cells.val)))) ∧
  (∀ (n : Usize) (b : Slice U8), n.val = m → rebuild.nonce_told n b ⦃ r =>
    if b.val.length = 30752 then ∃ x, r = .Ok x ∧ nats x.val.val = nonceTold m (bytes b.val) else r = .Err .Malformed ⦄) ∧
  (∀ (A : Ahead) (l : Slice Usize), Recalls m (some A) → l.val.length ≤ 128 → Ahead.described A l ⦃ r => bytes r.val = describedIn A (nats l.val) ⦄) ∧
  ∀ s (l : Slice Usize) (b : Slice U8) A, IsSource sh.group s → l.val.length ≤ 128 → (∀ y ∈ l.val, y.val < s.order.attempts.val) → Recalls m A →
    Runs (fun r y => r.val.map (nats ·.val.val) = y) (rebuild.nonces (sh, k) s (l, b) A) (nonceParts sh k s (nats l.val) (bytes b.val) A)

end Refine.FrazilRobust

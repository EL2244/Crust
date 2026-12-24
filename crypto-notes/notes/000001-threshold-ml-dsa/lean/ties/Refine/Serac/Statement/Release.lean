import Refine.Serac.Statement.Answer
import Rust.Serac.Funs.Release
/-! # The release of the second kind

Algorithm 8 of specs/serac.md. The keys and blinds of a release are read from what the engine draws. -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (block deg slotE inSlot bar keyBytes)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open seed_engine.draw (Outside)
open seed_engine.program (Wire)
open Common (Bytes)
open Refine.Mldsa (read)

/-- One value for each wire: the top, the low part, D and the verdict. -/
abbrev Four := K × F × Six × K
/-- The bytes of the first three values, and their reader. -/
def three (x : K × F × Six) : Bytes := kBytes x.1 ++ fBytes x.2.1 ++ sixBytes x.2.2
def front (x : Four) : K × F × Six := (x.1, x.2.1, x.2.2.1)
def parseThree (b : Bytes) : Option (K × F × Six) := do
  pure (kOf (b.take 32), fOf (← unpackQ 11 ((b.drop 32).take 32)), sixFrom (← unpackP 6 (b.drop 64)))
/-- The bytes b under the wrap of keeper l, and z plus σ times its lock. -/
def underWrap (vw : Bytes) (l : ℕ) (keys b : Bytes) : Bytes := xorBytes b (read (oracle "serac/wrap" (vw ++ le 1 l ++ keys)) 0 b.length)
def underLock (vw : Bytes) (l : ℕ) (keys : Bytes) (σ : ℤ) (z : List Fq) : Option (List Fq) :=
  (padQ (oracle "serac/lock" (vw ++ le 1 l ++ keys)) σ z).run' 0

/-- What a signer draws for a release, keeper by keeper: its points of the four keys, of the first blind in each slot and of the other
blinds, and the keys themselves where it is the keeper. -/
structure Secrets where
  keys : ℕ → Four
  top : ℕ → ℕ → K
  blinds : ℕ → F × Six × K
  own : Four
/-- Three wires hold two values in K, one in F and one over P, as the readers a, b and c give them. -/
def HoldKeys (w : Array Wire 3#usize) (a : Wire → Result (Slice seed_engine.k.K)) (b : Wire → Result (Slice seed_engine.fq.F))
    (c : Wire → Result (Slice U64)) (x : Four) : Prop :=
  a w.val[0]! ⦃ l => elsK l.val = [x.1, x.2.2.2] ⦄ ∧ b w.val[1]! ⦃ l => RedF l.val ∧ elsF l.val = [x.2.1] ⦄ ∧
  c w.val[2]! ⦃ l => l.val.length = 6 ∧ RedP l.val ∧ sixFrom (nats l.val) = x.2.2.1 ⦄
/-- The drawn vectors hold σ, for n keepers on κ slots. mine is the number of the holder among the keepers, if it is one. -/
structure Drawn (w : release.Sources) (x : Outside) (n κ : ℕ) (mine : Option ℕ) (σ : Secrets) : Prop where
  keys : w.keys.val.length = n ∧ ∀ i < n, HoldKeys w.keys.val[i]! x.k x.f x.p (σ.keys i)
  own : ∀ i ∈ mine, HoldKeys w.keys.val[i]! x.known_k x.known_f x.known_p σ.own
  top : w.top.val.length = κ ∧ ∀ s < κ, x.k w.top.val[s]! ⦃ l => elsK l.val = (List.range n).map (σ.top s) ⦄
  low : x.f w.blinds.val[0]! ⦃ l => RedF l.val ∧ elsF l.val = (List.range n).map fun i => (σ.blinds i).1 ⦄
  mask : x.p w.blinds.val[1]! ⦃ l => l.val.length = 6 * n ∧ RedP l.val ∧ ∀ i < n, sixFrom ((nats l.val).drop (6 * i)) = (σ.blinds i).2.1 ⦄
  test : x.k w.blinds.val[2]! ⦃ l => elsK l.val = (List.range n).map fun i => (σ.blinds i).2.2 ⦄

section
variable (sh : key.Share) (layer : List Bytes) (S : ℕ) (vw : Bytes) (s : Shown) (a : attempts.Attempt) (rest : List Fq)
/-- The keepers are the first f + 1 signers. -/
def keepers : List ℕ := (listed S).take (f sh.group.profile + 1)
/-- The weight in E at slot i. -/
def atSlot (i : ℕ) : K := weight (pointE (deg sh.group.profile.cores)) (slotE sh.group.profile.cores i) S sh.me.val
/-- The points of W - W* in slot i, by digit, stage and place, 256 to an element. -/
def topGroups (i : ℕ) : List K :=
  let c := sh.group.profile.cores
  bar ((List.range (4 * c.stages.val)).flatMap fun b => (inSlot c (block c) i).map (b * block c + ·)) fun l =>
    lane (deg c) 24 (a.w.val[l / 1536]!).val (l % 1536) + (s.top.testBit l).toNat
/-- The points of the low part less the reply, 11 to an element. -/
def lowGroups : List F := (List.range 140).map fun g =>
  fOf ((((List.zipWith (fun (x : Fq) (y : ℕ) => x - y) rest s.low).drop (11 * g)).take 11).map ZMod.val)
/-- The wire on the top in each slot and the wire on the low part, under one weight for each element. -/
def weighed : Option (List K × F) :=
  let t := oracle "serac/weights" vw
  (do let top ← (List.range (slots sh.group.profile)).mapM fun i =>
        (topGroups sh s a i).foldlM (fun sum x => (sum + x * ·) <$> nextK t) 0
      let low ← (lowGroups s rest).foldlM (fun sum x => (sum + x * ·) <$> nextF t) 0
      pure (top, low) : Draws _).run' 0
/-- x plus σ times the next four pads. -/
def padFour (t : Tape) (σ : ℤ) (x : Four) : Draws Four := do
  let π : Four := (← nextK t, ← nextF t, ← nextSix t, ← nextK t)
  pure (x + σ • π)
/-- The message of a signer, from its points rest of ξ' - 16 c s₂, its point of D and the kit. -/
def releaseMessage (point : Fp) (κ : items.Kit) (σ : Secrets) : Option Bytes := do
  let p := sh.group.profile
  let j := sh.me.val
  let P := padsOf sh layer S vw
  let L := atSlot sh S
  let (top, low) ← weighed sh vw s a rest
  let terms : List Four := (List.range (f p + 1)).map fun i =>
    (∑ b ∈ Finset.range (slots p), σ.top b i * (top[b]! * L b) + (σ.keys i).1 * L 0,
      ((σ.blinds i).1 * low + (σ.keys i).2.1) * inF (weight pointQ 0 S j),
      ((σ.blinds i).2.1 * inSix (point - s.d) + (σ.keys i).2.2.1) * inSix (weight pointP 0 S j),
      (σ.blinds i).2.2 * (failing (deg p.cores) κ s.d * L κ.slot.val) + (σ.keys i).2.2.2 * L 0)
  let x ← P.others.foldlM (fun x l => (x.mapM (padFour (P.tape "serac/release-pad" 0 l) (P.sign l))).run' 0) terms
  let z ← P.others.foldlM (fun z l => (padQ (P.tape "serac/response" 0 l) (P.sign l) z).run' 0) (response sh S s.c a)
  let last := x.flatMap fun y => kBytes y.2.2.2
  let keys := three (front σ.own)
  let (last, z) ← if j ∈ keepers sh S then (underWrap vw j keys last, ·) <$> underLock vw j (keys ++ kBytes σ.own.2.2.2) 1 z
    else pure (last, z)
  pure (x.flatMap (fun y => three (front y)) ++ last ++ qBytes z)
end

/-- The coordinator's sum of the responses with wraps and locks taken off, for n keepers, or a refusal. -/
def released (n : ℕ) (vw : Bytes) (S : ℕ) (all : List Bytes) : Option (Except Abort (List Fq)) :=
  match (List.range n).mapM fun i => (all.mapM fun m => parseThree ((m.drop (101 * i)).take 101)).map fun l => three l.sum,
    all.mapM fun m => unpackQ 1280 (m.drop (133 * n)) with
  | some keys, some sent =>
    let sums := all.foldl (fun b m => xorBytes b ((m.drop (101 * n)).take (32 * n))) (.replicate (32 * n) 0)
    let last := keys.zipIdx.foldl (fun b x => underWrap vw (listed S)[x.2]! x.1 b) sums
    .ok <$> keys.zipIdx.foldlM (fun z x => underLock vw (listed S)[x.2]! (x.1 ++ (last.drop (32 * x.2)).take 32) (-1) z)
      ((List.range 1280).map fun i => (sent.map fun z => ((z[i]! : ℕ) : Fq)).sum)
  | _, _ => some (.error .Malformed)

variable [X : serac.Ext]
/-- The program of sources for the keepers and the slot is built, and under the name of the release it draws σ. -/
def Yields (sh : key.Share) (k : seed_engine.keys.Keys) (S : ℕ) (vw : Bytes) (slot : Usize) (σ : Secrets) : Prop :=
  ∀ (those : Slice Usize) (id : Array U8 64#usize), nats those.val = keepers sh S →
    bytes id.val = digest "serac/release" (bytes sh.group.kid.val ++ vw) → ∃ w x, release.sources k.terms those slot = .ok (.Ok w) ∧
      seed_engine.draw.outside k w.plan id = .ok x ∧
      Drawn w x (f sh.group.profile + 1) (slots sh.group.profile) ((keepers sh S).idxOf? sh.me.val) σ

/-- **The release at a signer.** -/
def Releases : Prop := Words64 → ∀ sh k layer L (st : sign.Step) v a (rest : Slice U32) (point : U64) κ σ (out : alloc.vec.Vec U8) b,
  let p := sh.group.profile
  Signer sh layer L st.signers.val → p.kind = .Second → FitView p st.signers.val v → FitAttempt p a → rest.val.length = 1536 →
  Red rest.val → point.val < wideP → FitKit p κ → out.val.length < 2 ^ 58 → Yields sh k st.signers.val (bytes st.d.val) κ.slot σ →
  releaseMessage sh (keyBytes layer.val) st.signers.val (bytes st.d.val) (shown v) a (resQ rest.val) (resP point) κ σ = some b →
  release.send st sh k layer L v a (rest, point, κ) out ⦃ r o => r = .Ok () ∧ bytes o.val = bytes out.val ++ b ⦄

/-- **The release at the coordinator,** on all messages that reach the response. -/
def Unlocks : Prop := Words64 → ∀ L p vw (S : U32) (all : Slice (alloc.vec.Vec U8)) x, Row p → IsLimits L p → Chosen p S.val →
  all.val.length = T p → (∀ m ∈ all.val, 133 * (f p + 1) ≤ m.val.length) →
  released (f p + 1) (bytes vw.val) S.val (strings all.val) = some x →
  release.open L vw S all ⦃ r => Matches (fun v z => Red v.val ∧ resQ v.val = z) r x ⦄

end Refine.Serac

import Refine.Serac.Statement.Items
import Refine.Serac.Statement.Order
import Rust.Serac.Funs.Sign
/-! # A signer's messages up to the release

Sections 2, 4 and 6 of specs/serac.md: layer keys, digests, steps 1 to 3 of Algorithm 7, Check and the response. -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (block deg slotE slotOf slotF byPlace Pads shifted IsPair keyBytes Ident)
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)
open Fips204 (Rq ntt)
open Refine.Mldsa (read)

/-- The layer keys of a holder, with zeros at its own place. -/
def layerKeys (k : seed_engine.keys.Keys) (kid : Bytes) : List Bytes := (List.range k.terms.n.val).map fun l =>
  if l = k.me.val then List.replicate 32 0 else read (tape k l "serac/layer" kid) 0 32
/-- The digest d at the start of attempt a, after the common part of a reply, and once a kit is named. -/
def first (g : Bytes) (a : ℕ) (h : Bytes) : Bytes := digest "serac/view" (g ++ le 1 a ++ h)
def next (d reply : Bytes) : Bytes := digest "serac/reply" (d ++ reply)
def withKit (d : Bytes) (κ : Ident) : Bytes := digest "serac/kit" (d ++ κ.1 ++ le 2 κ.2)

section
variable (sh : key.Share) (layer : List Bytes) (S : ℕ) (d : Bytes)
/-- The blocks of a stage that the signer opens. -/
def own : List Part := (blocks sh.group.profile S).filter (·.2.2.testBit sh.me.val)
/-- The weight in E over the set O, at the slot of place l. -/
def weightAt (O l : ℕ) : K :=
  let c := sh.group.profile.cores
  weight (pointE (deg c)) (slotE c (slotOf c (block c) (l % block c))) O sh.me.val
/-- Coordinate 0 of the weighted points of W on the block x, digit by digit and within a digit stage by stage. -/
def topBits (a : attempts.Attempt) (x : Part) : ℕ :=
  let p := sh.group.profile
  Nat.ofBits fun i : Fin (4 * stages p * x.2.1) =>
    let l := i.val / x.2.1 % stages p * block p.cores + x.1 + i.val % x.2.1
    pr (deg p.cores) (weightAt sh x.2.2 l * lane (deg p.cores) 24 (a.w.val[i.val / x.2.1 / stages p]!).val l)
/-- The pad with signer l on own block number b. One stream serves the blocks that both open, in turn. -/
def topPad (l b : ℕ) : ℕ :=
  let p := sh.group.profile
  let before := ((own sh S).take b).filter (·.2.2.testBit l)
  if (own sh S)[b]!.2.2.testBit l then
    number (read ((padsOf sh layer S d).tape "serac/top" 0 l) (before.map (topBytes p)).sum (topBytes p (own sh S)[b]!)) else 0
/-- Top. Zeros fill the last byte of each block. -/
def topMessage (a : attempts.Attempt) : Bytes :=
  let p := sh.group.profile
  (own sh S).zipIdx.flatMap fun x => le (topBytes p x.1)
    ((padsOf sh layer S d).others.foldl (fun n l => n ^^^ topPad sh layer S d l x.2) (topBits sh a x.1) % 2 ^ (4 * stages p * x.1.2.1))
/-- The points of ξ' - 16 c s₂ on the stage of a block. -/
def restOf (c : Rq) (x : attempts.Block) : List Fq :=
  shifted x.points.val c (sh.s2.val.drop (x.stage.val * (block sh.group.profile.cores / 256))) (-16) 1
/-- Stage s, from these points. -/
def stageMessage (s : ℕ) (rest : List Fq) : Option Bytes :=
  let P := padsOf sh layer S d
  let values := (own sh S).map fun x => ((rest.drop x.1).take x.2.1).map (weight pointQ 0 x.2.2 sh.me.val * ·)
  let pad (l : ℕ) (x : Part × List Fq) : Draws (List Fq) :=
    if x.1.2.2.testBit l then padQ (P.tape "serac/stage" s l) (P.sign l) x.2 else pure x.2
  (P.others.foldlM (fun v l => (((own sh S).zip v).mapM (pad l)).run' 0) values).map (qBytes ·.flatten)
/-- Mask, from the point of D. -/
def maskMessage (point : Fp) : Option Bytes :=
  let P := padsOf sh layer S d
  (P.others.foldlM (fun x l => (belowWide (P.tape "serac/mask" 0 l) 0).map fun π => x + P.sign l * (π.1 : Fp))
    (point * weight pointP 0 S sh.me.val)).map fun x => pBytes [x]
/-- The terms of the tags of signer v, with their pads. -/
def tagTerms (c : Rq) (a : attempts.Attempt) (v : ℕ) : Option (F × K) :=
  let P := padsOf sh layer S d
  let ζ := a.zeta.val[(listed S).idxOf v]!
  P.others.foldlM (fun x l => let t := P.tape "serac/tag" v l
      (do let π ← nextF t; let π' ← nextK t; pure (x.1 + P.sign l * π, x.2 + π') : Draws _).run' 0)
    ((elF ζ.1 + dot (elsF ((sh.sigmas.val.drop (256 * v)).take 256)) ((ntt c).toList.map inF)) * inF (weight pointQ 0 S sh.me.val),
      elK ζ.2 * weight (pointE (deg sh.group.profile.cores)) 0 S sh.me.val)
/-- The terms for all other signers, and the own terms with the private replies. -/
def tagsMessage (c : Rq) (a : attempts.Attempt) : Option (Bytes × F × K) := do
  let sent ← (padsOf sh layer S d).others.mapM (tagTerms sh layer S d c a)
  let mine ← tagTerms sh layer S d c a sh.me.val
  pure (sent.flatMap fun x => fBytes x.1 ++ kBytes x.2, mine.1 + elF a.shown.1, mine.2 + elK a.shown.2)
/-- z_j = y_j + L_j c s₁(j). -/
def response (c : Rq) (a : attempts.Attempt) : List Fq := shifted a.y.val c sh.s1.val (weight pointQ 0 S sh.me.val) 1
end

/-- Check, on the own terms and the two private sums. -/
def Check (sh : key.Share) (s : Shown) (mine sums : F × K) : Prop :=
  let low : Vector Rq 6 := byPlace 6 fun l => (s.low[l]! : ℕ)
  mine.1 + sums.1 = dot (elsF sh.tag.1.val) ((List.range 256).map (slotF (byPlace 5 0) (low.map ntt))) ∧
  mine.2 + sums.2 = dot (elsK sh.tag.2.val) ((List.range 24).map fun i => digits gen (s.top / 2 ^ (256 * i) % 2 ^ 256))

variable [X : serac.Ext]
/-- **Layer keys and digests.** -/
def Digests : Prop :=
  (∀ k kid, Either k → sign.layer k kid ⦃ r => keyBytes r.val = layerKeys k (bytes kid.val) ⦄) ∧
  (∀ L g (a : Usize) h, sign.first L g a h ⦃ r => bytes r.val = first (bytes g.val) a.val (bytes h.val) ⦄) ∧
  (∀ L d (reply : Slice U8), sign.next L d reply ⦃ r => bytes r.val = next (bytes d.val) (bytes reply.val) ⦄) ∧
  ∀ L d κ, sign.named L d κ ⦃ r => bytes r.val = withKit (bytes d.val) (nameId κ) ⦄

/-- What each step of a signer reads beside the attempt. -/
structure Signer (sh : key.Share) (layer : Slice (Array U8 32#usize)) (L : view.Limits) (S : ℕ) : Prop where
  share : FitShare sh
  layer : layer.val.length = N sh.group.profile
  limits : IsLimits L sh.group.profile
  named : NamesKey L sh.group
  signs : Signs sh.group.profile sh.me.val S

/-- **The steps.** Each call but response, which returns z_j, appends its message to out. -/
def Sends : Prop := Words64 → ∀ sh layer L (st : sign.Step) v (out : alloc.vec.Vec U8),
  let p := sh.group.profile
  let keys := keyBytes layer.val
  let S := st.signers.val
  let d := bytes st.d.val
  Signer sh layer L S → FitView p S v → out.val.length < 2 ^ 58 →
  (∀ a, FitAttempt p a → sign.Step.top st sh layer L v a out ⦃ r => bytes r.val = bytes out.val ++ topMessage sh keys S d a ⦄ ∧
    sign.Step.response st sh v a ⦃ r => Red r.val ∧ resQ r.val = response sh S (shown v).c a ⦄ ∧
    ∀ b x, p.kind = .First → tagsMessage sh keys S d (shown v).c a = some (b, x) →
      sign.Step.tags st sh layer L v a out ⦃ r o => IsPair r x ∧ bytes o.val = bytes out.val ++ b ⦄) ∧
  (∀ x (rest : Slice U32) b, FitBlock p x → rest.val.length = block p.cores →
    stageMessage sh keys S d x.stage.val (restOf sh (shown v).c x) = some b → sign.Step.stage st sh layer L v x rest out ⦃ r o =>
      Red r.val ∧ resQ r.val = restOf sh (shown v).c x ∧ bytes o.val = bytes out.val ++ b ⦄) ∧
  ∀ (point : U64) b, point.val < wideP → maskMessage sh keys S d (resP point) = some b →
    sign.Step.mask st sh layer L point out ⦃ r => bytes r.val = bytes out.val ++ b ⦄

/-- **Check.** -/
def Checks : Prop := Words64 → ∀ (sh : key.Share) S v mine sums x y, FitShare sh → sh.group.profile.kind = .First →
  FitView sh.group.profile S v → IsPair mine x → IsPair sums y → sign.check sh v mine sums ⦃ r => (r = true ↔ Check sh (shown v) x y) ⦄

end Refine.Serac

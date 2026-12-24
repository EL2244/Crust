import Refine.Serac.Statement.Programs
import Rust.Serac.Funs.Nonces
/-! # A batch of nonces

Algorithm 2 of specs/serac.md. -/
noncomputable section
namespace Refine.Serac.Nonces
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine Classical
open seed_engine (Abort keys.Terms keys.Keys name.Salt name.Request run.Run)
open seed_engine.program (Plan Program Wire Public Form)
open Refine.SeedEngine.Batch.Build (word vec)
open Refine.NunatakCores (Build Build.call Build.look Build.times Build.source Build.given Build.open Build.product item word32 deg Serves)
open serac.nonces (Slot Layout)
open Turn

/-! ## The program -/
/-- The calls for count nonces of one slot, among the preparers A. -/
def slot (A count : ℕ) : Build Slot := do
  let lanes := 1280 * count
  let fair ← Build.times 65 (Build.source .All .Bit lanes)
  let lifted ← (List.range 6).mapM fun i => square A (17 - i % 5) lanes
  let r ← Build.call (Program.source_up · (word (256 * count)))
  let s ← Build.call (Program.low · (← item lifted 5).1)
  let forms ← Draw.draw sums nonceCells 5 fair [s]
  let kept ← (forms.zip lifted).mapM fun x => do
    let place ← Build.call (Program.keep_under · (Build.product x.1.1 x.1.2.1 x.1.2.2) (word32 A) 0#usize x.2.1)
    pure (place.2, ← Build.look (Program.ready_public · place.2))
  let x ← Build.given (.Z 17#usize) lanes ((kept.map (·.2)).foldr max 0) 0
  let key ← Build.given (.Z 17#usize) 1280 0 0
  let minus ← Build.given (.Z 17#usize) (256 * count) 0 0
  let shown ← Build.open ⟨vec [], some minus, some (x, key)⟩ A
  pure ⟨vec lifted, vec (kept.map (·.1)), x, key, .make 3#usize [r.1, r.2, minus], shown⟩
def program (p : profile.Profile) (t : keys.Terms) (S A : U32) (count : Usize) : Result (Answer (Layout × Plan)) :=
  if Takes p t S.val A.val count.val 128 then
    planned p t S A ((fun l => ⟨(S, A), count, vec l⟩) <$> bySlot p count.val (slot A.val))
  else .ok (.Err .Order)

/-! ## The turns -/
section
variable (m h : ℕ) (l : Slot)
def mask (i : ℕ) : Wire := l.mask.val[i]!
/-- After Join: minus r, and s₁ from the planes of the share. -/
def joined (key : List U64) : Turn Unit := do
  giveRing m h (mask l 2) 17#usize ((← ring m h (← point (mask l 0))).map (-·))
  giveRing m h l.key 17#usize (pointsG m h 1280 key)
/-- x is the sum of 2^i times the lifted bits, less 31 times the lifted sign. -/
def nonce : Turn Unit := do
  let n := (← ring m h (← point l.lifted.val[0]!.1)).length
  let x ← (List.range 6).foldlM (init := List.replicate n 0) fun x i => do
    pure (plusTimes x (if i < 5 then 2 ^ i else -31) (← lifted m h n l.lifted.val[i]! l.kept.val[i]?))
  giveRing m h l.x 17#usize x
def inTurn (key : List U64) : Turn Unit := do
  let r ← done
  if r = 0 then joined m h l key
  if r = 1 then
    let θ ← l.lifted.val.mapM fun x => do numbers (← told x.2)
    if ∃ x ∈ θ.flatten, Odd x then throw .Test
  let P ← plan
  need (l.x.val < P.nodes.val.length)
  if r = (Batch.node P l.x.val).ready.val then nonce m h l
end
/-- The turn of a preparer, slot by slot. -/
def turn (sh : key.Share) (L : Layout) : Turn Unit := do
  let h := held (← plan) 17
  (L.slots.val.zip sh.ring.val).forM fun x => inTurn (deg sh.group.profile.cores) h x.1 x.2.val

/-! ## Pass -/
/-- The sets, a_j at a signer, and the points of û. -/
structure Nonce where
  (signers preparers : ℕ)
  share : List ℕ
  u : List Fp
/-- The nonces, in the order of their indexes. a_j is pr(k L x) modulo 2^17, with the weight at the slot of the nonce. -/
def made (sh : key.Share) (L : Layout) : Turn (List Nonce) := do
  let (p, S, t) := (sh.group.profile, L.sets.1.val, (← plan).terms)
  need (Valid t ∧ Serves t p.cores)
  let all ← L.slots.val.zipIdx.mapM fun x => do
    let a ← (if S.testBit sh.me.val then ring (degreeOf t) 17 =<< point x.1.x else pure [])
    let (second, e) := (← primes (← point (mask x.1 1)), ← numbers (← told x.1.shown))
    let n := inSlot p L.count.val x.2
    need ((S.testBit sh.me.val → a.length = 1280 * n) ∧ second.length = 256 * n ∧ e.length = 256 * n ∧ ∀ y ∈ e, y < 2 ^ 17)
    pure (a.map fun y => prG _ 17 ((p.scale.val : GR _ 17) * weight (pointG _ 17) (slotG t 17 x.2) S sh.me.val * y),
      List.zipWith (fun (y : Fp) (z : ℕ) => y + (MoulinCores.up z : ℕ)) second e)
  pure ((List.range L.count.val).map fun y => let (s, i) := seat p y
    ⟨S, L.sets.2.val, (all[s]!.1.drop (1280 * i)).take 1280, (all[s]!.2.drop (256 * i)).take 256⟩)

/-! ## Claims -/
/-- The layout has the shape that the script gives. -/
structure Shaped (p : profile.Profile) (L : Layout) : Prop where
  sets : Chosen p L.sets.1.val ∧ L.sets.2.val = everyone p ∧ L.count.val ≤ 128
  slots : L.slots.val.length = (filled p L.count.val).length ∧ ∀ l ∈ L.slots.val, l.lifted.val.length = 6 ∧ l.kept.val.length = 5
def IsNonce (x : items.Nonce) (y : Nonce) : Prop :=
  x.signers.val = y.signers ∧ x.preparers.val = y.preparers ∧ nats x.share.val = y.share ∧ RedP x.u.val ∧ x.u.val.map resP = y.u

variable [X : serac.Ext]
/-- **The program and Join.** new refuses what is not admitted, and else runs the script. -/
def Starts : Prop := Words64 → ∀ L p (S : U32) (count : Usize), Row p → IsLimits L p →
  (∀ t A r, Valid t → program p t S A count = .ok r → Layout.new L t S A count ⦃ x => x = r ∧ ∀ a, x = .Ok a → A.val = everyone p → Shaped p a.1 ⦄) ∧
  ∀ sh k salt q l r, sh.group.profile = p → Valid k.terms → program p k.terms S q.preparers count = .ok l → joins sh k salt q l = .ok r →
    nonces.Batch.start sh k salt q L S count ⦃ x => match r with
      | .Ok a => x = .Ok (⟨a.1.1, a.1.2⟩, a.2)
      | .Err e => x = .Err e ⦄

/-- **Steps and Pass.** They read all bytes as the machine does. -/
def Steps : Prop := Words64 → ∀ sh (b : nonces.Batch) (reply : Slice U8), FitShare sh → Shaped sh.group.profile b.layout →
  nonces.Batch.waits_for_verdict b ⦃ r => (r = true ↔ b.run.stage = .Verdict) ⦄ ∧
  (∀ k a, round (turn sh b.layout) b.run k reply = .ok (some a) → nonces.Batch.step b sh k reply ⦃ r b' => r = a.1 ∧ b' = ⟨a.2, b.layout⟩ ⦄) ∧
  ∀ a, pass (made sh b.layout) b.run reply = .ok (some a) →
    nonces.Batch.finish b sh reply ⦃ r => Matches (fun x y => x.1 = y.1 ∧ List.Forall₂ IsNonce x.2.val y.2 ∧
      ∀ z ∈ x.2.val, FitNonce sh.group.profile sh.me.val z) r a ⦄

end Refine.Serac.Nonces

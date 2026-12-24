import Stateless.Steps.Statement.Game
/-! # The parties as programs over operations

The code of `Statement.Party`, written again over one signature of *operations*: a call of an oracle, a stream of the adder, the
issue and the test of a MAC, a pad, a step of a proof, and the parts in which the real game and the simulator differ. Each game of
the proof of `Realizes` answers these operations in its own way. `Core.run` and `Ext.run` answer them as `Statement.Party` does. -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open Nunatak.Adder (Bit)
open Nunatak.Engine (B32 B64 Stream LevelVals FinalPair encodeTag decodeTag)
open Nunatak.Engine.Check.Field (pair₁ test)
open Stateless.Sessions (Index Item Session Poly Tag Claims Finals Pieces label Opens UpTo)

variable (P : Setup)

/-! ## Operations -/

/-- A point of a MAC: on a link, a cookie or a directed MAC. -/
inductive Mac
  | link (i l : Party) (V : B64) (x : Payload P) | cookie (i : Party) (mu : Dig) (f : Known)
  | directed (i l : Party) (mu : Dig) (f : Known)
variable {P} in
/-- The key of a MAC. -/
def Mac.key : Mac P → KeyName
  | .link i l .. | .directed i l .. => .pair s(i, l) | .cookie i .. => .cookie i
variable {P} in
/-- The value of a MAC, read from values of all draws in any form `M`. -/
def Mac.read {M : Type → Type _} (d : (x : Draw P) → M (Draw.Reply P x)) : Mac P → M B32
  | .link i l V x => d (.link i l V x) | .cookie i mu f => d (.cookie i mu f) | .directed i l mu f => d (.directed i l mu f)
/-- The five levels of a proof. -/
abbrev Levels := Fin 5 → LevelVals P.F
/-- The operations on oracles and stored keys. -/
inductive Core
  | ro (x : Call P) | stream (j : Party) (V : B64)
  | issue (x : Mac P) | check (x : Mac P) (t : B32)
  | seal (i l : Party) (V : B64) (b : Body P) | unseal (i l : Party) (V : B64) (c : Body P)
  | etaMac (j : Party) (V : B64) (η : Tops) | etaCheck (j : Party) (V : B64) (η : Tops) (t : P.F.E)
  | proveD (k₁ k₂ : KeyName) (V₀ VP : B64) (T₁ T₂ : Side)
  | proveE (y : Place) (V V₀ : B64) (k₁ k₂ : KeyName) (sh : Planes) (T₁ T₂ : Side)
  | first (k₁ : KeyName) (VP : B64) (c : Coins P) (T : Side)
  | secondD (k₂ : KeyName) (V₀ VP : B64) (ms : Levels P) (T : Side)
  | secondE (y : Place) (V V₀ : B64) (k₂ : KeyName) (sh : Planes) (ms : Levels P) (T : Side)
abbrev Core.Reply : Core P → Type
  | .ro x => Call.Reply P x | .stream .. => Planes | .issue .. => B32 | .check .. => Prop
  | .seal .. => Body P | .unseal .. => Body P | .etaMac .. => P.F.E | .etaCheck .. => Prop
  | .proveD .. => Levels P × Coins P | .proveE .. => B64 × Levels P × Coins P | .first .. => FinalPair P.F
  | .secondD .. => FinalPair P.F × Coins P | .secondE .. => B64 × FinalPair P.F × Coins P
/-- The operations in which the real game and the simulator differ. -/
inductive Ext (Memo : Type)
  | tags (l : Dig) (p W : Party) (i : Item) | unmask (x : Ctx) (V : B64) (η : Tops) (t : P.F.E)
  | step6 (x : Ctx) (m : Memo) (o : Rounded) | step7 (x : Ctx) (m : Memo) (o : Rounded) (m6 : Claims)
  | step8 (x : Ctx) (m : Memo) (o : Rounded) (m7 : Claims) | step9 (x : Ctx) (m : Memo) (o : Rounded) (m6 : Claims) (m8 : Finals)
abbrev Ext.Reply {Memo : Type} : Ext P Memo → Type
  | .tags .. => Poly → Tag | .unmask .. => Option (Tops × P.F.E × Memo) | .step6 .. => Option Claims
  | .step7 .. => Option Claims | .step8 .. => Option Finals | .step9 .. => Option (Item → Option Sig)
/-- All operations. -/
abbrev Op (Memo : Type) := Core P ⊕ Ext P Memo
abbrev Op.Reply {Memo : Type} : Op P Memo → Type := Two (Core.Reply P) (Ext.Reply P)
/-- A program over the operations. -/
abbrev Code (Memo : Type) := Prog (Op P Memo) (Op.Reply P)

variable {P}
section Run
variable {Q : Type} {R : Q → Type}
/-- A hook of which only the oracles and the draws are read. -/
def bare (ro : (x : Call P) → Prog Q R (Call.Reply P x)) (draw : (x : Draw P) → Prog Q R (Draw.Reply P x)) : Hook P Q R Unit :=
  ⟨ro, draw, 0, fun _ _ _ _ => pure 0, fun _ _ _ _ => failure, fun _ o => o, fun _ _ _ => failure, fun _ _ _ _ => failure,
    fun _ _ _ _ => failure, fun _ _ _ _ _ => failure⟩
/-- The operations as `Statement.Party` runs them, on given oracles and draws. -/
def Core.run (ro : (x : Call P) → Prog Q R (Call.Reply P x)) (draw : (x : Draw P) → Prog Q R (Draw.Reply P x)) :
    (x : Core P) → Prog Q R (Core.Reply P x)
  | .ro x => ro x
  | .stream j V => draw (.adder j V)
  | .issue x => x.read draw
  | .check x t => (t = ·) <$> x.read draw
  | .seal i l V b => (b + ·) <$> draw (.pad i l V)
  | .unseal i l V c => (c - ·) <$> draw (.pad i l V)
  | .etaMac j V η => (P.mac · η) <$> draw (.etaKey j V)
  | .etaCheck j V η t => (t = P.mac · η) <$> draw (.etaKey j V)
  | .proveD k₁ k₂ V₀ VP T₁ T₂ => do prove (bare ro draw) k₁ k₂ (← draw (.salt k₂ V₀)) VP T₁ T₂
  | .proveE y V V₀ k₁ k₂ sh T₁ T₂ => do
    let salt ← draw (.salt k₂ V₀)
    let VP ← ro (.prover y V (some (salt, sh)))
    (VP, ·) <$> prove (bare ro draw) k₁ k₂ salt VP T₁ T₂
  | .first k₁ VP c T => do
    let st ← draw (.proofOne k₁ VP); let w ← weightsAt (bare ro draw) VP c.1
    pure (pair₁ P.F T.1 T.2.1 T.2.2 w st c.2)
  | .secondD k₂ V₀ VP ms T => do verifyTwo (bare ro draw) k₂ (← draw (.salt k₂ V₀)) VP ms T
  | .secondE y V V₀ k₂ sh ms T => do
    let salt ← draw (.salt k₂ V₀)
    let VP ← ro (.prover y V (some (salt, sh)))
    (VP, ·) <$> verifyTwo (bare ro draw) k₂ salt VP ms T
/-- The other operations, as a hook runs them. -/
def Ext.run {Memo : Type} (h : Hook P Q R Memo) : (x : Ext P Memo) → Prog Q R (Ext.Reply P x)
  | .tags l p W i => h.dealTags l p W i
  | .unmask x V η t => (h.unmask x V η t).run
  | .step6 x m o => (h.step6 x m o).run
  | .step7 x m o m6 => (h.step7 x m o m6).run
  | .step8 x m o m7 => (h.step8 x m o m7).run
  | .step9 x m o m6 m8 => (h.step9 x m o m6 m8).run
/-- All operations, as a hook runs them. -/
def Op.run {Memo : Type} (h : Hook P Q R Memo) : (x : Op P Memo) → Prog Q R (Op.Reply P x)
  | .inl x => x.run h.ro h.draw
  | .inr x => x.run h
end Run

/-! ## The parties -/
variable {Memo : Type}
/-- One operation of the first kind. -/
def core (x : Core P) : Code P Memo (Core.Reply P x) := call (R := Op.Reply P) (.inl x)
/-- One operation of the second kind. -/
def ext (x : Ext P Memo) : Code P Memo (Ext.Reply P x) := call (R := Op.Reply P) (.inr x)
/-- A test of a MAC, which refuses if it fails. -/
def checkMac (x : Mac P) (t : B32) : OptionT (Code P Memo) Unit := do need (← OptionT.lift (core (.check x t)))
/-- The first verifier's step, which refuses a point that is a node. -/
def firstOf (k₁ : KeyName) (VP : B64) (c : Coins P) (T : Side) : OptionT (Code P Memo) (FinalPair P.F) := do
  need (∀ j x, c.2 j ≠ P.F.nd x)
  OptionT.lift (core (.first k₁ VP c T))
/-- The session with no message. Steps 1 to 4 read it alone. -/
def _root_.Stateless.Steps.Sess.blank (s : Sess) : Sess := ⟨s.kind, s.plan, { s.S with msg := [] }⟩
/-- 1 for `E₁` and 0 for `E₂`. -/
def one (x : Place) : Bit := if x = 1 then 1 else 0
/-- A message to place `o` alone. -/
def toOne (o : Place) (b : Payload P) : Place → Option (Payload P) := fun x => if x = o then some b else none

section Rounds
variable (F : Pieces) (settle : Memo → Rounded → Rounded) (A : Mat) (s : Sess) (l : Dig)
/-- The halves of `E₁` from stream A. -/
def half₁ (stA : ℕ → Planes) (k : Fin 64) (i : Fin 1536) : List Bit :=
  s.C.first (pieceIndex A s l F s.S.E₂ k i) fun n => (stA n).at k i
/-- The halves of `E₂` from stream B and the halves that it took. -/
def half₂ (stB : ℕ → Planes) (got : Planes) (k : Fin 64) (i : Fin 1536) : List Bit :=
  s.C.second (pieceIndex A s l F s.S.E₁ k i) (fun n => (stB n).at k i) (got.at k i)
/-- The halves of `E₂` as `D` forms them. -/
def dealt₂ (stA stB : ℕ → Planes) (k : Fin 64) (i : Fin 1536) : List Bit :=
  s.C.dealt (half₁ F A s l stA k i) (pieceIndex A s l F s.S.E₁ k i) fun n => (stB n).at k i
/-- The halves of the evaluator in place `y`, as the dealer forms them. -/
def halfD (z : Run P Memo) (y : Place) := if y = 1 then half₁ F A s l z.stA else dealt₂ F A s l z.stA z.stB
/-- The halves of the evaluator in place `y`, as it forms them. -/
def halfE (y : Place) (z : Run P Memo) := if y = 1 then half₁ F A s l z.stA else half₂ F A s l z.stB z.got
/-- The shares that the evaluator in place `y` opens in round `n`, on halves `h`, the numbers `r` and the values `e` opened before. -/
def sharesAt (y : Place) (n : ℕ) (h : Fin 64 → Fin 1536 → List Bit) (r : Fin 64 → Fin 1536 → ℕ) (e : Planes) : Planes :=
  fun k i j => if s.Uses k i ∧ s.C.opensIn n j then
    (s.C.opens[(j : ℕ)]?).elim 0 (s.C.share (one y) (h k i) (r k i) (e.at k i)) else 0
/-- The tables of the three proofs. -/
def dealerSide (isFirst : Bool) (h : Fin 64 → Fin 1536 → List Bit) : Side := tables s fun k i => s.C.dealerRel isFirst (h k i)
def openerSide₁ (h : Fin 64 → Fin 1536 → List Bit) : Side := tables s fun k i => s.C.openerRel₁ (h k i)
def openerSide₂ (y : Place) (r : Fin 64 → Fin 1536 → ℕ) (e sent : Planes) : Side :=
  tables s fun k i => s.C.openerRel₂ (one y) (r k i) (e.at k i) (sent.at k i)

/-- The dealer's part for the evaluator in place `y` in reply `E + 1`. -/
def dealerPart (V : B64) (z : Run P Memo) (ms : Levels P) (c : Coins P) (y : Place) : Code P Memo (Option (Payload P)) := do
  let mac ← core (.etaMac (s.party y) V (topsOf s (halfD F A s l z y)))
  let tags ← each 64 fun k => if s.kind = .attempts ∧ (k : ℕ) < s.list.length then
    ext (.tags l (s.party y) (s.party (across y)) (s.item k)) else pure 0
  pure (some (.sealed (0, ms, c, 0, 0, mac, fun k p => encodeTag (tags k p))))
/-- The dealer's verdict on the proof of the evaluator in place `y`. -/
def dealerVerdict (inbox : Place → Option (Payload P)) (z : Run P Memo) (y : Place) :
    OptionT (Code P Memo) (Option (Payload P)) := do
  let b ← bodyFrom inbox y
  let p ← firstOf (.seed (s.party (across y))) b.2.2.2.1 b.2.2.1 (openerSide₁ s (halfD F A s l z y))
  let x ← OptionT.lift (core (.ro (.verdict b.2.2.2.1 b.2.2.1)))
  pure (some (.sealed (0, 0, 0, x, p, 0, 0)))
/-- Reply `n` of the dealer. -/
def dealerRound (n : ℕ) (inbox : Place → Option (Payload P)) (z : Run P Memo) : OptionT (Code P Memo) (Said P) :=
  if n ≤ s.C.E then
    pure (.only fun y => if y = 2 then some (.sealed (fun k i w => (halfD F A s l z 2 k i).getD w 0, 0)) else none)
  else if n = s.C.E + 1 then OptionT.lift do
    let VP ← core (.ro (.prover 0 (z.views n) none))
    let (ms, c) ← core (.proveD (.seed s.S.E₂) (.seed s.S.E₁) (z.views 0) VP
      (dealerSide s true (halfD F A s l z 1)) (dealerSide s false (halfD F A s l z 2)))
    let one ← dealerPart F A s l (z.views n) z ms c 1
    let two ← dealerPart F A s l (z.views n) z ms c 2
    pure (.only ![none, one, two])
  else do
    let onOne ← dealerVerdict F A s l inbox z 1
    let onTwo ← dealerVerdict F A s l inbox z 2
    pure (.only ![none, onTwo, onOne])

/-- The key of the two evaluators. -/
def pairKey : KeyName := .pair s(s.S.E₁, s.S.E₂)
/-- Replies 1 to `E + 1` of an evaluator, on the numbers `r`. -/
def opener (r : Fin 64 → Fin 1536 → ℕ) (y : Place) (n : ℕ) (inbox : Place → Option (Payload P)) (z : Run P Memo) :
    OptionT (Code P Memo) (Said P × Run P Memo) := do
  let o := across y
  let dealt ← if y = 2 then (·.1) <$> bodyFrom inbox 0 else pure 0
  let heard ← if 2 ≤ n then (·.1) <$> bodyFrom inbox o else pure 0
  let z := { z with got := z.got + dealt, theirs := z.theirs + heard }
  let e := z.mine + z.theirs
  let shares := sharesAt s y n (halfE F A s l y z) r e
  let z := { z with mine := z.mine + shares }
  if n ≤ s.C.E then pure (.only (toOne o (.sealed (shares, 0))), z) else OptionT.lift do
    let (VP, ms, c) ← core (.proveE y (z.views n) (z.views 0) (.seed (s.party o)) (pairKey s) shares
      (openerSide₁ s (halfE F A s l y z)) (openerSide₂ s y r e z.mine))
    pure (.only fun x => if x = o then some (.sealed (shares, ms, 0)) else if x = 0 then
      some (.sealed (0, 0, c, VP, 0)) else none, z)
/-- Reply `E + 2` of an evaluator. -/
def verifier (r : Fin 64 → Fin 1536 → ℕ) (y : Place) (inbox : Place → Option (Payload P)) (z : Run P Memo) :
    OptionT (Code P Memo) (Said P × Run P Memo) := do
  let o := across y
  let b ← bodyFrom inbox o; let d ← bodyFrom inbox 0
  let V := z.views (s.C.E + 1)
  let z := { z with theirs := z.theirs + b.1 }
  let (VP, pairO, c) ← OptionT.lift (core (.secondE o V (z.views 0) (pairKey s) b.1 b.2.1
    (openerSide₂ s o r (z.mine + z.theirs) z.theirs)))
  let hashO ← OptionT.lift (core (.ro (.verdict VP c)))
  let VD ← OptionT.lift (core (.ro (.prover 0 V none)))
  let T := dealerSide s (y = 1) (halfE F A s l y z)
  let (pairD, cD) ← if y = 1 then (·, d.2.2.1) <$> firstOf (.seed s.S.E₂) VD d.2.2.1 T else
    OptionT.lift (core (.secondD (.seed s.S.E₁) (z.views 0) VD d.2.1 T))
  let hashD ← OptionT.lift (core (.ro (.used cD)))
  need (∀ k p, (decodeTag (d.2.2.2.2.2.2 k p)).isSome)
  let tags (i : Item) (p : Poly) : Tag := (decodeTag (d.2.2.2.2.2.2 (Fin.ofNat 64 (s.list.idxOf i)) p)).getD 0
  pure (.only (toOne o (.sealed (0, 0, 0, hashD, pairD, 0, 0))),
    { z with pairD, pairO, hashD, hashO, macD := d.2.2.2.2.2.1, tags })
/-- Replies 0 to `E + 2` of an evaluator. -/
def early (r : Fin 64 → Fin 1536 → ℕ) (y : Place) (n : ℕ) (inbox : Place → Option (Payload P)) (z : Run P Memo) :
    OptionT (Code P Memo) (Said P × Run P Memo) :=
  if n = 0 then pure (.only fun _ => none, z)
  else if n ≤ s.C.E + 1 then opener F A s l r y n inbox z else verifier F A s l r y inbox z
/-- The test of both verdicts in reply `E + 3`, on the other evaluator's message `b` and the dealer's `d`. -/
def Verdicts (y : Place) (b d : Body P) (z : Run P Memo) : Prop :=
  d.2.2.2.1 = z.hashO ∧ test P.F d.2.2.2.2.1 z.pairO ∧ b.2.2.2.1 = z.hashD ∧
    if y = 1 then test P.F z.pairD b.2.2.2.2.1 else test P.F b.2.2.2.2.1 z.pairD
/-- Halves of `η` as planes. -/
def planesOf (η : Tops) : Planes := fun k i w => if hw : (w : ℕ) < 4 then η k i ⟨w, hw⟩ else 0
/-- The halves of `η` in planes. -/
def topsIn (x : Planes) : Tops := fun k i t => x k i (Fin.castLE (by norm_num) t)

variable (g : Index → Vec 5 (ZMod 8))
/-- What the evaluator knows after step 4. -/
def ctxOf (y : Place) (z : Run P Memo) : Ctx := ⟨y, s, l, g, z.tags⟩
/-- Reply `E + 3` of an evaluator. -/
def unmasker (y : Place) (inbox : Place → Option (Payload P)) (z : Run P Memo) : OptionT (Code P Memo) (Said P × Run P Memo) := do
  let b ← bodyFrom inbox (across y); let d ← bodyFrom inbox 0
  need (Verdicts y b d z)
  let (η, mac, memo) ← OptionT.mk (ext (.unmask (ctxOf s l g y z) (z.views (s.C.E + 1)) (topsOf s (halfE F A s l y z)) z.macD))
  pure (.only (toOne (across y) (.sealed (planesOf η, 0, 0, 0, 0, mac, 0))), { z with memo := some memo })
/-- The output of the adder, from the other evaluator's halves of `η` in `x`. -/
def outOf (y : Place) (z : Run P Memo) (x : Planes) : Rounded := fun it i => let k := Fin.ofNat 64 (s.list.idxOf it)
  s.C.output (publicPart A s l F g k i) ((z.mine + z.theirs).at k i) (s.C.eta (halfE F A s l y z k i)) (x.at k i)
/-- Reply `E + 4` of an evaluator. -/
def rounder (y : Place) (memo : Memo) (inbox : Place → Option (Payload P)) (z : Run P Memo) :
    OptionT (Code P Memo) (Said P × Run P Memo) := do
  let b ← bodyFrom inbox (across y)
  need (← OptionT.lift (core (.etaCheck (s.party (across y)) (z.views (s.C.E + 1)) (topsIn b.1) b.2.2.2.2.2.1)))
  let out := settle memo (outOf F A s l g y z b.1)
  let z := { z with out }
  if s.kind = .nonces then pure (⟨fun _ => none, s.list.map fun x => .rounded x.1 (out.g x.1), fun _ => none⟩, z)
  else if y = 2 then (fun m => (.only (toOne (across y) (.six m)), z)) <$> OptionT.mk (ext (.step6 (ctxOf s l g y z) memo out))
  else pure (.only fun _ => none, z)
/-- The facts of replies `E + 5`, `E + 6` and `E + 7`. -/
def facts7 (m7 : Claims) : List Known := (s.list.filter fun i => decide ((m7 i).isSome ∧ ¬ Opens m7 i)).flatMap failedFacts
def facts8 (m7 : Claims) (m8 : Finals) : List Known := s.list.flatMap fun i =>
  if UpTo s.S (Opens m7) i ∧ ¬ Opens m7 i then failedFacts i else if ∃ cl, m8 i = some (cl, none) then [.failedNonce i.1] else []
def facts9 (m8 : Finals) : List Known := s.list.flatMap fun i => if ∃ cl, m8 i = some (cl, none) then [.failedNonce i.1] else []
/-- Replies `E + 5` to `E + 7` of an evaluator. -/
def signer (y : Place) (n : ℕ) (memo : Memo) (inbox : Place → Option (Payload P)) (z : Run P Memo) :
    OptionT (Code P Memo) (Said P × Run P Memo) :=
  match inbox (across y) with
  | some (.six m6) => do
    need (n = s.C.E + 5)
    let m7 ← OptionT.mk (ext (.step7 (ctxOf s l g y z) memo z.out m6))
    pure (⟨toOne (across y) (.seven m7), facts7 s m7, fun _ => none⟩, { z with m6, m7 })
  | some (.seven m7) => do
    need (n = s.C.E + 6)
    let m8 ← OptionT.mk (ext (.step8 (ctxOf s l g y z) memo z.out m7))
    pure (⟨toOne (across y) (.eight m8), facts8 s m7 m8, fun _ => none⟩, z)
  | some (.eight m8) => do
    need (n = s.C.E + 7 ∧ Formed8 s.S z.m7 m8)
    let σ ← OptionT.mk (ext (.step9 (ctxOf s l g y z) memo z.out z.m6 m8))
    pure (⟨fun _ => none, facts9 s m8, σ⟩, z)
  | some (.sealed _) => failure
  | none => pure (.only fun _ => none, z)
/-- Replies from `E + 3` on of an evaluator. -/
def late (y : Place) (n : ℕ) (inbox : Place → Option (Payload P)) (z : Run P Memo) :
    OptionT (Code P Memo) (Said P × Run P Memo) :=
  if n = s.C.E + 3 then unmasker F A s l g y inbox z else do
    let memo ← some' z.memo
    if n = s.C.E + 4 then rounder F settle A s l g y memo inbox z else signer s l g y n memo inbox z

/-- Encrypts a message and adds its MAC. -/
def encrypt (n : ℕ) (V : B64) (x y : Place) (m : Payload P) : Code P Memo (Wire P) := do
  let c ← match m with
    | .sealed b => (fun v => Payload.sealed (shape s n x y v)) <$> core (.seal (s.party x) (s.party y) V b)
    | m => pure m
  pure (c, ← core (.issue (.link (s.party x) (s.party y) V c)))
/-- Tests the MAC and the shape of a message, and decrypts it. -/
def decrypt (n : ℕ) (V : B64) (x y : Place) (w : Wire P) : OptionT (Code P Memo) (Payload P) := do
  checkMac (.link (s.party x) (s.party y) V w.1) w.2
  match w.1 with
  | .sealed c => do
    need (shape s n x y c = c)
    let v ← OptionT.lift (core (.unseal (s.party x) (s.party y) V c))
    pure (.sealed (shape s n x y v))
  | m => pure m
/-- The slot of a message. -/
def slotOf : Option (Wire P) → Code P Memo (Option B64) | some w => some <$> core (.ro (.slot w)) | none => pure none
/-- The part of a delivery from place `x`. -/
def openFrom (y : Place) (n : ℕ) (d : Delivery P) (z : Run P Memo) (x : Place) : OptionT (Code P Memo) (Option (Payload P)) :=
  if x = y then pure none else do
    need (d.slots y x = (← OptionT.lift (slotOf (z.sent x))))
    need (d.slots x y = (← OptionT.lift (slotOf (d.from' x))))
    match d.from' x with
    | some w => some <$> decrypt s n (z.views n) x y w
    | none => pure none
/-- Opens delivery `n` at place `y`. -/
def openDelivery (y : Place) (n : ℕ) (d : Delivery P) (z : Run P Memo) :
    OptionT (Code P Memo) ((Place → Option (Payload P)) × B64) := do
  need (∀ x, d.slots x x = none ∧ ((d.from' x).isSome ↔ s.Due n x y))
  let inbox ← each 3 (openFrom s y n d z)
  pure (inbox, ← OptionT.lift (core (.ro (.next (z.views n) d.slots))))
/-- Draws the streams of round `n` under the view `V`. -/
def streams (y : Place) (n : ℕ) (V : B64) (z : Run P Memo) : Code P Memo (Run P Memo) := do
  let a ← if n ≤ s.C.E + 1 ∧ y ≠ 2 then core (.stream s.S.E₂ V) else pure 0
  let b ← if n ≤ s.C.E + 1 ∧ y ≠ 1 then core (.stream s.S.E₁ V) else pure 0
  pure { z with views := update z.views n V, stA := update z.stA n a, stB := update z.stB n b }
/-- Encrypts the messages of a reply. -/
def sendAll (y : Place) (n : ℕ) (V : B64) (out : Place → Option (Payload P)) : Code P Memo (Place → Option (Wire P)) :=
  each 3 fun x => (out x).elim (pure none) fun m => some <$> encrypt s n V y x m
/-- The plain part of reply `n`, after its streams. Replies up to `E + 2` read the session with no message. -/
def speak (y : Place) (n : ℕ) (inbox : Place → Option (Payload P)) (z : Run P Memo) :
    OptionT (Code P Memo) (Said P × Run P Memo) :=
  if y = 0 then (·, z) <$> dealerRound F A s.blank l n inbox z
  else if n ≤ s.C.E + 2 then early F A s.blank l (publicPart A s.blank l F g) y n inbox z
  else late F settle A s l g y n inbox z
/-- Reply `n` at place `y` under the view `V`. -/
def round (y : Place) (n : ℕ) (V : B64) (inbox : Place → Option (Payload P)) (z : Run P Memo) :
    OptionT (Code P Memo) (Said P × Run P Memo) := do
  let z ← OptionT.lift (streams s.blank y n V z)
  let (said, z) ← speak F settle A s l g y n inbox z
  let sent ← OptionT.lift (sendAll s.blank y n V said.out)
  pure (said, { z with sent })
end Rounds

/-! ## A request -/
/-- A given fact holds at place `y`. -/
def holds (s : Sess) (l : Dig) (y : Place) (f : Given) : OptionT (Code P Memo) Unit :=
  match f.2 with
  | .inl c => checkMac (.cookie (s.party y) l f.1) c
  | .inr (a, b) => do
    checkMac (.directed s.S.D (s.party y) l f.1) a
    checkMac (.directed (s.party (across y)) (s.party y) l f.1) b
/-- The facts that the list of a session for attempts needs are given. -/
def Needed (s : Sess) (fs : List Given) : Prop :=
  ∀ ν, (∀ r ∈ s.S.items ν, (givenG fs ν).isSome ∧ ∀ a : Index, (a : ℕ) < r.1 → Known.failedAttempt (ν, a) ∈ fs.map Prod.fst) ∧
    (s.S.items ν = none → (∃ ν' > ν, (s.S.items ν').isSome) → Known.failedNonce ν ∈ fs.map Prod.fst)
/-- Start. -/
def start (l : Dig) (rq : Request P) : OptionT (Code P Memo) (Place × (Index → Vec 5 (ZMod 8))) := do
  need rq.sess.Valid
  let y ← some' ((List.finRange 3).find? fun y => rq.sess.party y = rq.party)
  if y = 0 ∨ rq.sess.kind = .nonces then pure (y, 0) else do
    rq.facts.forM (holds rq.sess l y)
    need (Needed rq.sess rq.facts)
    pure (y, fun ν => (givenG rq.facts ν).getD 0)
/-- The state of a party before its first reply. -/
def run₀ : Run P Memo := ⟨0, 0, 0, 0, 0, 0, fun _ => none, 0, 0, 0, 0, 0, 0, none, 0, fun _ => none, fun _ => none⟩
/-- The cookie and the directed MACs on a fact. -/
def report (i : Party) (l : Dig) (f : Known) : Code P Memo (Known × B32 × (Party → B32)) := do
  let c ← core (.issue (.cookie i l f))
  let macs ← each 4 fun j => if j = i then pure 0 else core (.issue (.directed i j l f))
  pure (f, c, macs)
variable (F : Pieces) (settle : Memo → Rounded → Rounded) (A : Mat)
/-- One delivery and the reply to it. -/
def step (s : Sess) (l : Dig) (g : Index → Vec 5 (ZMod 8)) (y : Place) (x : Said P × Run P Memo) (d : Delivery P × ℕ) :
    OptionT (Code P Memo) (Said P × Run P Memo) := do
  let (inbox, V) ← openDelivery s.blank y d.2 d.1 x.2
  round F settle A s l g y (d.2 + 1) V inbox x.2
/-- The rounds of a request that started. -/
def rounds (l : Dig) (rq : Request P) (y : Place) (g : Index → Vec 5 (ZMod 8)) : OptionT (Code P Memo) (Steps.Reply P) := do
  need (rq.deliveries.length ≤ rq.sess.last y)
  let V₀ ← OptionT.lift (core (.ro (.first l rq.sess.header)))
  let x₀ ← round F settle A rq.sess l g y 0 V₀ (fun _ => none) run₀
  let (said, z) ← rq.deliveries.zipIdx.foldlM (step F settle A rq.sess l g y) x₀
  let reports ← OptionT.lift (said.facts.mapM (report rq.party l))
  pure ⟨z.sent, reports, said.sig⟩
/-- The notes after a request that started. -/
def noted (z : Notes) (rq : Request P) (l : Dig) (y : Place) : Notes :=
  ⟨insert (rq.party, l) z.took, if y ≠ 0 ∧ rq.sess.kind = .attempts then insert rq.sess.S z.started else z.started,
    insert rq.sess.S.msg z.asked⟩
/-- The honest parties. -/
def host (H : Bytes → Out) (pk : PK) (J : Party) : (x : Asks P) → Notes → Code P Memo (Asks.Reply P x × Notes)
  | .inl x, z => (·, z) <$> core (.ro x)
  | .inr rq, z => if rq.party = J then pure (none, z) else do
    let l := label (muOf H pk rq.sess.S.msg)
    match ← (start l rq).run with
    | none => pure (none, z)
    | some (y, g) => do
      let r ← (rounds F settle A l rq y g).run
      pure (r, noted z rq l y)
/-- A run of a forger's second stage against the honest parties. -/
def play (H : Bytes → Out) (pk : PK) (J : Party) {α : Type} (p : Prog (Asks P) (Asks.Reply P) α) : Code P Memo (α × Notes) :=
  p.serve (host F settle A H pk J) ⟨∅, ∅, ∅⟩

/-- **The code is that of the statement.** -/
def SameCode : Prop := ∀ (P : Setup) {Z : Type} {V : Z → Type} {Memo : Type}
    (h : Hook P (Z ⊕ Own P) (Two V (Own.Reply P)) Memo) (H : Bytes → Out) (A : Mat) (pk : PK) (J : Party) (x : Asks P) (z : Notes),
  (host h.pieces h.settle A H pk J x z).via (Op.run h) = Steps.host H A pk J h x z
end Stateless.Steps.Ops

import Graupel.Adaptive.Quantum.Proof.All
import Graupel.Adaptive.Quantum.Statement.StrongClaim
import Graupel.Proof.Strong.Release.Main
/-! # The strong forms under adaptive corruption: the games, their hops, the counts and the join

Above the ideal signer a packed list wins if it holds a point that no released attempt picked. On single attempts a layer
notes the point that each party picks, and the verdict reads these notes with the memory. -/
noncomputable section
namespace Graupel.Adaptive.Strong
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Proof
open Common (Game Layer Nothing Sends Gains onBelow)
open Common.Hop (Keyed.Call Keyed.early Keyed.late)
open Graupel.Falls.Wide (Setting Memory Dealt Table' Ground Fixed Seeds Sealed names)
open Graupel.Falls.Wide.Steady (Cache Tossed)
open Graupel.OneMore (unpack)
open Graupel.Proof.Sign (Positive eSeed eCell Top Name)
open Graupel.Release (relast recorded)
open Graupel.Release.Marks (Points steerAt)
variable {Q σ α : Type} {R : Q → Type} {E : Evaluator} (F : Primitives E) (n N : ℕ)

/-! ## The real game -/
/-- The key is protected, and the string holds a commitment w₁ whose point μ ‖ w₁ no released attempt picked. -/
def beyondGoal (l : List Mark) : Goal (scheme F n N) (Forgery types) := fun f g => do
  let μ ← digest ask g.log.pub.pk f.msg
  let p ← picked F n N g.log l f.origin f.msg
  pure ((model F n N).Protects g.log true f.origin ∧ ∃ e ∈ unpack f.sig.ct, μ ++ w1Encode e.1 ∉ p)
def beyond := success F n N (beyondGoal F n N)
/-- The same, lost at a collision of the hash, at a repeated string, and if another message has the same μ. The goal reads
no hash of the record. -/
def checked : Game (Given E) (Moves F n N) (Forgery types) := relast (Mirror.checked F n N true) fun f (s : Mirror.Real F n N) => Hop.lower do
  let ok ← beyondGoal F n N (s.entries.map (·, none)) f s.g
  let μ (m : Bytes) := digest ask s.g.log.pub.pk m
  let own ← μ f.msg; let os ← (Mirror.others F n N s.g.log f.msg).mapM μ
  pure (decide (ok ∧ Graupel.Apart F s.hashed ∧ s.strings.Nodup ∧ own ∉ os))

/-! ## The games on single attempts, for any verdict -/
/-- A verdict reads the keys, the memory and the output, and it calls the oracles of the ideal signer. -/
abbrev Verdict (E : Evaluator) (α : Type) := Setting E → Dealt → Memory E → α → Prog Top (Sign.Top.Ans engine) Bool
variable (fin : Verdict E α)
/-- A layer of the form vault with this verdict. view is the identity on its state. -/
def ended (L : Layer (Wide.Public engine) (Wide.Call.Reply (E := E)) Wide.Output Unit R Bool) (view : L.σ → Dealt × Memory E × σ × Cache)
    (up : (z : Top) → Prog (Q ⊕ L.Z) (Two R L.V) (z.Ans engine)) (ok : σ → Prop) :
    Layer (Wide.Public engine) (Wide.Call.Reply (E := E)) α Unit R Bool :=
  relast L fun o s => let s := view s
    (· && decide (¬ s.2.1.bad ∧ ¬ s.2.1.book.bad ∧ ok s.2.2.1)) <$> (fin ⟨F, n, N, .above s.1.1.table⟩ s.1 s.2.1 o).via up
/-- The layers and games on single attempts, with this verdict. -/
def keyed := ended F n N fin (Wide.Steady.keyed F n N true) id (fun z => call (Sum.inr (Ground.top z))) (¬ ·.bad)
def early : Game (Wide.Public engine) (Wide.Call.Reply (E := E)) α := (keyed F n N fin).comp (Keyed.early names PrfInput.dist)
def gated := ended F n N fin (Wide.Steady.gated F n N true) id (fun z => Wide.table (.top z)) fun _ => True
def committed := ended F n N fin (Wide.Steady.committed F n N true) id (fun z => Wide.box (.ora (.inl z))) fun _ => True
def tossing := ended F n N fin (Wide.Steady.tossing F n N true) id (fun z => Wide.table (.top z)) fun s => ¬ s.seals.clash ∧ ¬ s.pads.bad
def realPads : Game (Wide.Public engine) (Wide.Call.Reply (E := E)) α :=
  ended F n N fin (Wide.Steady.realPads F n N true) id (fun z => Wide.table (.top z)) fun s => ¬ s.seals.clash ∧ ¬ s.pads.bad
def idealPads : Game (Wide.Public engine) (Wide.Call.Reply (E := E)) α :=
  ended F n N fin (Wide.Steady.idealPads F n N true) id (fun z => Wide.table (.top z)) fun s => ¬ s.seals.clash ∧ ¬ s.pads.1.bad
/-- A caller with its output in α. -/
abbrev Asker (E : Evaluator) (α : Type) := Wide.Public engine → Prog (Wide.Call E) Wide.Call.Reply α
/-- One statement for all verdicts that draw nothing and make at most eight calls, and for all callers. -/
def Each (p : ∀ (E : Evaluator) (_ : Primitives E) (_ _ : ℕ) (α : Type), Verdict E α → Asker E α → Prop) : Prop :=
  ∀ E F n N α fin B, 1 ≤ n → n ≤ N → N ≤ 128 → (∀ P κ m o, Law.Plain (fun _ => true) (fin P κ m o) 8) → p E F n N α fin B
/-- The same for callers with gains v and at most m requests beside oracle calls. -/
def Gained (p : ∀ (E : Evaluator) (_ : Primitives E) (_ _ : ℕ) (α : Type), Verdict E α → Asker E α → Gains → ℕ → Prop) : Prop :=
  Each fun E F n N α fin B => ∀ v m, Positive v → v.Bounds Wide.Call.isOra B → Sends Wide.Call.isOra B m → p E F n N α fin B v m
def Keys : Prop := Gained fun _ F n N _ fin B v _ =>
  Common.Near ((early F n N fin).chance B) ((Keyed.late names PrfInput.dist).chance ((keyed F n N fin).run B)) (v.hideX 1 0 eSeed) (v.hideE 1 0 eSeed)
def Gates : Prop := Gained fun _ F n N _ fin B v m =>
  Common.Near ((Keyed.late names PrfInput.dist).chance ((keyed F n N fin).run B)) ((Commit.real _).chance ((committed F n N fin).run B))
    (v.hideX 1 (56 * m) eSeed) (v.hideE 1 (56 * m) eSeed)
def Seals : Prop := Gained fun _ F n N _ fin B v m => ∀ x e, Commit.Parts Wide.Call.isOra B x e → (∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) →
  let t := 2 ^ 8 * (m + 2)
  Common.Near ((Commit.real _).chance ((committed F n N fin).run B)) ((Commit.last _).chance ((committed F n N fin).run B))
    (v.hideX 1 t (2 ^ 64 / 2 ^ 384) + x 1 t)
    (v.hideE 1 t (2 ^ 64 / 2 ^ 384) + e 1 t + max 0 (v.search 1 t (2 ^ 64 / 2 ^ 512)) + t / 2 ^ 445 + 1 / 2 ^ 250)
def Waits : Prop := Each fun _ F n N _ fin B =>
  (Commit.last _).chance ((committed F n N fin).run B) ≤ (Toss.Steady.real Wide.coins).chance ((tossing F n N fin).run B)
def Tosses : Prop := Gained fun _ F n N _ fin B v m =>
  Common.Near ((Toss.Steady.real Wide.coins).chance ((tossing F n N fin).run B)) ((realPads F n N fin).chance B)
    (v.freshX 2 (4 * m) (2 ^ 64) (1 / 2 ^ 505)) (v.freshE 2 (4 * m) (2 ^ 64) (1 / 2 ^ 505))
def Padding : Prop := Each fun _ F n N _ fin B => (realPads F n N fin).chance B ≤ (idealPads F n N fin).chance B

/-! ## Notes on picked points -/
/-- A party, its batch, the attempt, the openers and the point that it picked. -/
abbrev Note (E : Evaluator) := Party × Fixed E × Attempt × Seeds × Bytes
/-- The bodies and the μ on which a party took an attempt. -/
abbrev Taken (E : Evaluator) := Party → Fixed E → Attempt → Option (Bodies × Bytes)
/-- The public part of a party's code, on the oracles below. -/
def openly (p : Code E α) : Falls.Lower E α := p.via fun
  | .oracle z => Falls.wide (.ora (.inl z)) | .hash x => pure (F.hash x) | .prf _ x => Falls.wide (.ora (.inr (0, x)))
/-- The layer passes each request on. After a pick it computes the point again by oracle calls, and it returns its notes with
the output. -/
def noting : Layer (Wide.Public engine) (Wide.Call.Reply (E := E)) Wide.Output (Wide.Public engine) (Wide.Call.Reply (E := E))
    (Wide.Output × List (Note E)) where
  σ := Table × Taken E × List (Note E)
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := (fun y => (i, y.2.log.pub, fun _ _ _ => none, [])) <$> (front F n N).first i
  host
    | .ask j B x I msg, s => (fun (r : Option Bytes) => (r, s.1, r.elim s.2.1 fun μ j' B' a =>
        if j' = j ∧ B' = B ∧ a ∈ I then some (x, μ) else s.2.1 j' B' a, s.2.2)) <$> Falls.wide (.ask j B x I msg)
    | .steer j B a o, s => Falls.wide (.steer j B a o) >>= fun (r : Option (Option Pick)) => match r, s.2.1 j B a with
      | some (some _), some y => (fun z => (r, s.1, s.2.1, z.toList.map (j, B, a, o, ·) ++ s.2.2)) <$> openly F
          (pointOf s.1.A y.2 B.t.signers (B.rid ⟨F, n, N, s.1⟩) y.1 o a)
      | _, _ => pure (r, s)
    | x, s => (·, s) <$> Falls.wide x
  last o s := pure (o, s.2.2)
/-- All signers that are not corrupted have sent for the attempt on one input of the lock, with a true value and an
accepting bit. -/
def Freed (P : Setting E) (κ : Dealt) (m : Memory E) (B : Fixed E) (a : Attempt) (o : Seeds) : Prop :=
  ∃ (W : Wide.Content E), ∃ v' ct halves l', W.toFixed = B ∧ .lock W o v' a ct halves ∈ m.book.seen ∧ v' a = some l' ∧
    ∀ k ∈ B.t.signers \ m.book.marked, k ∈ m.book.sent (.lock W o v' a ct halves) ∧ ∃ y ∈ m.live k B a, Wide.frees P κ y l'
/-- The list holds a point outside the set, for the μ of its message. -/
def against (pk : PK) (spent : Bytes → Prop) (o : Wide.Output) : Prog Top (Sign.Top.Ans engine) Bool := o.elim (pure false) fun f =>
  (fun mu => decide (∃ e ∈ unpack f.2.ct, ¬ spent (mu ++ w1Encode e.1))) <$> digest (Up.hashing call) pk f.1
/-- The verdict on notes: a point is spent if the least signer that is not corrupted picked it for such an attempt. -/
def noted : Verdict E (Wide.Output × List (Note E)) := fun P κ m o => against κ.1.table.pk (fun z => ∃ k B a s, (k, B, a, s, z) ∈ o.2 ∧
  Freed P κ m B a s ∧ IsLeast {j | j ∈ B.t.signers ∧ j ∉ m.book.marked} k) o.1

/-! ## The games on sums and with one ideal signer -/
variable (E) in
/-- The game on sums, which notes the point of each attempt and lists the attempts whose μ it lists. -/
def sums : Game (Wide.Public engine) Sums.Call.Reply Wide.Output := let G := Sums.sums E n true
  let up (z : Top) : Prog (Empty ⊕ Sums.Cell) (Two Nothing Sums.Cell.Ans) (z.Ans engine) := call (Sum.inr (Sum.inl z))
  { σ := (Dealt × Sums.Tries (Vec 5 Fq) × List Bytes) × Points, Z := G.Z, V := G.V, ν := G.ν
    first i := (fun y => (y.1, y.2, .start)) <$> G.first i
    host x s := G.host x s.1 >>= fun r => (r.1, r.2, ·) <$> match x, r.1 with
      | .moment y, some w => let T := s.1.1.1.table
        digest (Up.hashing up) T.pk y.m >>= fun mu => (fun o => { s.2 with point := update s.2.point y.τ o.2 }) <$>
          steerAt up T.A mu (roundTo 14 (w + y.uo) + y.sh)
      | .lock τ .., _ => pure (if s.1.2.2.length < r.2.2.2.length then { s.2 with freed := τ :: s.2.freed } else s.2)
      | _, _ => pure s.2
    last o s := (against s.1.1.1.table.pk s.2.Spent o).via up }
/-- The game with one ideal signer, won by a valid signature at a point that is not spent. -/
def sign : Game (Wide.Public engine) (Signer.Reply caps engine) Wide.Output :=
  pointed (κ := Sign.Holder × GeneratorSeed) (Signer.sign caps engine true) id (·.1.pk) fun o (s : Signer.State ..) p =>
    Hop.lower (p.beaten ((Sign.signing caps engine s.1).hash s.2.1.2) s.1.1.pk o)
/-- The oracles answer by v and by the matrix A. -/
def trueSum (v : Bytes → Out) (rho : Key) (A : Mat) : (x : Sums.Call) → x.Reply → Prop
  | .ora z, o => Sign.Low.trueTop v rho A z o | _, _ => True
/-- Under true answers, the caller lists valid signatures with their commitments. -/
def Sound (B : Wide.Public engine → Prog Sums.Call Sums.Call.Reply Wide.Output) : Prop := ∀ v A i, Sign.Low.Gives (trueSum v i.rho A) (Sign.Low.Sound v ⟨i.rho, A, high i.T⟩) (B i)

/-! ## The other hops -/
/-- One statement for all committees and adversaries with at most M moves beside oracle calls. -/
def Sending (α : Type) (p : ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ), Threshold.Adversary (scheme F T N) α → ℕ → Prop) : Prop :=
  ∀ E F T N A M, 1 ≤ T → T ≤ N → N ≤ 128 → Sends Move.isOracle A M → p E F T N A M
/-- Two signatures with one commitment solve MSIS, and otherwise the list is packed. -/
def SplitPoints : Prop := Sending Many fun _ F T N A _ => ∀ k, (∀ x, Leaves (·.2.2.length ≤ k) (A x)) →
  forgePoints F T N A ≤ World.rom.msis65 ((msis F T N k).run A) + beyond F T N ((sorted F T N k).run A)
/-- Two signatures with one hash solve MSIS, or they show two inputs of the hash with equal first 48 bytes. -/
def SplitHashes : Prop := Sending (Forgery types × Sig) fun _ F T N A M => ∀ v : Gains, v.Bounds Move.isOracle A →
  forgeHashes F T N A ≤ World.rom.msis65 ((msisBoth F T N).run A) + v.collide 1 (2 ^ 15 * (M + 2)) (1 / 2 ^ 384) +
    beyond F T N ((alone F T N).run A)
/-- Collisions of the hash, repeated strings and two messages with one μ. -/
def Outer : Prop := Sending (Forgery types) fun _ F T N A M => ∀ v : Gains, v.Bounds Move.isOracle A →
  beyond F T N A ≤ advCollision F T N A + 1 / 2 ^ 257 + v.collide 1 (2 ^ 15 * (M + 2)) (1 / 2 ^ 512) + (checked F T N).chance A
/-- A noted point of an attempt that is freed below was picked by a released attempt above. -/
def Mirrors : Prop := Sending (Forgery types) fun _ F T N A _ => (∀ x, Leaves (fun f : Forgery types => Common.weight f.sig.h ≤ 55) (A x)) →
  (checked F T N).chance A ≤ (early F T N noted).chance ((noting F T N).run ((front F T N).run A))
/-- The point of an attempt that the game on sums lists is noted, and the attempt is freed. -/
def Joins : Prop := Wide.Always fun E F n N _ B =>
  (idealPads F n N noted).chance ((noting F n N).run B) ≤ (sums E n).chance ((Wide.Steady.eager F n N).run B)
def Spares : Prop := Wide.Always fun E F n N _ B =>
  (sums E n).chance ((Wide.Steady.eager F n N).run B) ≤ (sums E n).chance ((Wide.Steady.imitate F n N).run B)
/-- The noise hides the shares, and a sound list that goes beyond the listed points holds a valid signature at a point that is
not spent. -/
def Smudged : Prop := ∀ (E : Evaluator) (n : ℕ) (ε : ℝ) B, 1 ≤ n → n ≤ 128 → 0 ≤ ε → E.Correct ε → Sound B →
  (sums E n).chance B ≤ ε + 1 / 2 ^ 193 + (1.04 * sign.chance ((Sums.toSign E n).run B)) ^ (4095 / 4096 : ℝ)
def Fetches : Prop := ∀ (E : Evaluator) (n : ℕ) B, 1 ≤ n → n ≤ 128 →
  sign.chance ((Sums.toSign E n).run B) ≤ sign.chance ((Sums.Steady.toSign E n).run B)
/-- The small terms beside the key-only forger's advantage. -/
def beside (v : Gains) : ℝ := 3 * v.freshE 1 (OneMore.own caps + 2) caps.tries eCell +
  2 ^ 14 * v.freshX 1 (OneMore.own caps + 2) caps.tries eCell ^ 2 +
    (max 0 (v.search 1 (Sign.own caps) (1 / 2 ^ 512)) + (1 / 2 ^ 198 + 1 / 2 ^ 300))
open Graupel.Falls.Signer.Steady (below beyond within) in
set_option exponentiation.threshold 500 in
/-- The chain below the ideal signer. -/
def Chain : Prop := ∀ (B : Signer.Caller) (v : Gains) (m : ℕ), Positive v → v.Bounds Signer.Call.isOra B → Sends Signer.Call.isOra B m →
  beside (below v m) ≤ 1 / 2 ^ 197 →
  sign.chance B ≤ splitFactor * (advantage openingLwe (toOpening.run B ()) + advantage circular (toCircular.run B ()) + Actual.proved.eK +
    (√(within v m + (advantage generator (toBlocks.run (Signer.tableless B) ()) +
      ∑ j, advantage lockLwe ((Centre.reduction (Sign.setup caps engine) j).run (toLock.run (Signer.freshBlocks B)) ())) +
      rejection (2 ^ (1.21 : ℝ) * advForgery B)) + Signer.Steady.beyond v m) ^ 2)
/-- The layer noting keeps its state at oracle calls, adds 160 oracle calls for each request, and passes the requests on. -/
def Noted : Prop := ∀ (E : Evaluator) (F : Primitives E) n N (B : Wide.Caller E) m, Sends Wide.Call.isOra B m →
  (noting F n N).Profile Wide.Call.isOra Wide.Call.isOra id ∧ (noting F n N).Own Wide.Call.isOra (onBelow Wide.Call.isOra) B (160 * m + 3) ∧
  (noting F n N).Own Wide.Call.isOra (onBelow (!·.isOra)) B m
/-- The first layers keep their states at oracle calls, add 11 k and 7 oracle calls, and pass the other moves on. Their lists
have few hints and are sound below the layers front and imitate. -/
def Packed : Prop := ∀ (E : Evaluator) (F : Primitives E) T N,
  let Fine {α : Type} (P : Layer (Given E) (Moves F T N) α (Given E) (Moves F T N) (Forgery types)) (k : ℕ) : Prop :=
    P.Profile Move.isOracle Move.isOracle id ∧ Nonempty P.σ ∧ ∀ A M, Sends Move.isOracle A M →
      P.Own Move.isOracle (onBelow Move.isOracle) A k ∧ Sends Move.isOracle (P.run A) M ∧
      (∀ x, Leaves (fun f : Forgery types => Common.weight f.sig.h ≤ 55) (P.run A x)) ∧
      Sound ((Wide.Steady.imitate F T N).run ((front F T N).run (P.run A)))
  (∀ k, Fine (sorted F T N k) (11 * k)) ∧ Fine (alone F T N) 7
/-- All hops. -/
structure Hops : Prop where
  (points : SplitPoints) (hashes : SplitHashes) (outer : Outer) (mirrors : Mirrors) (keys : Keys) (gates : Gates) (seals : Seals)
  (waits : Waits) (tosses : Tosses) (pads : Padding) (joins : Joins) (spares : Spares) (smudged : Smudged) (fetches : Fetches)
  (chain : Chain) (noted : Noted) (packed : Packed)
end Graupel.Adaptive.Strong

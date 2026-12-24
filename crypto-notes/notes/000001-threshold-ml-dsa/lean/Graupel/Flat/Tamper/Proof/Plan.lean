import Graupel.Flat.Proof.Plan.All
import Graupel.Flat.Tamper.Statement.Claim
import Graupel.Proof.IdealKeygen.Twice
/-! # Flat Graupel after a choice and a change: the games and the hops

Each game is a game of the proof for a dealt key that also takes the choice and the change. The games down to the noisy
sums test the errors at the change, and they are lost if the test fails. -/
noncomputable section
namespace Graupel.Flat.Tamper
open Classical Finset Function Common Common.Threshold
open Common.Hop (once)
open Graupel.Proof
open Graupel.Proof.Sign (Caps Cover phi)
open Graupel.Tamper (Change Named Near Short any late)
open Graupel.Tamper.Phase (phases)
open Graupel.IdealKeygen (drawn relayed)
open Graupel.Flat.Signer hiding late drawn Named Rows Blocks Last Keyed Fresh Locks Unlock False Early Rejects Ending Few
open Keygen (hide fill blank Reply)
variable (G : Drawing) {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-! ## The games above the ideal signer -/
def randomised (strict : Bool) : Game (Given E) (Reply G F T N) (Forgery types) :=
  let ora (z : Oracle) : Prog (Empty ⊕ Cell) (Two Nothing Cell.Ans) z.Ans := call (Sum.inr (Sum.inl z))
  replaying G F T N C Cell.dist ora false (listing F C ora freshly) [] fun f g l =>
    (Flat.ideal F T N C strict).last f ((g.log, g.state), g.shared, l)
def putDealt (y : Values) (x : Dealt) : Dealt := ⟨put x.κ y, fill y.1 x.table, x.z⟩
def moveDealt (d : Change) (W : WMatrix) (x : Dealt) : Dealt := ⟨d.moved x.κ, changed d x.table W, fun j => d.share C 0 j (x.z j)⟩
/-- A layer that holds the dealer's output beside a state. -/
abbrev renewing {Q α Q' σ Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} [∀ x, Nonempty (R x)] {ν f h l} (o : Q → Bool)
    (up : (z : Top) → Prog (Q' ⊕ Z) (Two R' V) z.Ans) :=
  drawn (late (⟨Dealt × σ, Z, V, ν, f, h, l⟩ : Layer (Table × (Party → RQ)) R α Unit R' Bool) o any false fun (d : Change) s =>
      (fun W => (decide (Short (d.moved s.1.κ)), moveDealt C d W s.1, s.2)) <$> up (.inr (place d F.name s.1.table)))
    (onBelow o) any (fun i => (fun y => (Prod.map blank id y.1, (), none, y.2)) <$> f i) fun (c : G.X) _ s =>
      (fun y => (y.1, s.1, putDealt y s.2.1, s.2.2)) <$> sample (G.draw c s.2.1.κ)
def shares := let L := Flat.shares F T C
  renewing G F C (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Op.isOra
    fun z => call (R := Two (Commit.Call.Reply seals) PrfCall.Ans) (Sum.inl (.ora (.inl z)))
def middle := let L := Flat.middle F T C
  renewing G F C (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Op.isOra fun z => call (Sum.inr (Sum.inr (Sum.inl z)))
def holders := let L := Flat.holders F T C
  renewing G F C (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Sums.Call.isOra fun z => call (Sum.inr z)
def sums := let L := Flat.sums F T C
  renewing G F C (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Sums.Call.isOra fun z => call (Sum.inr z)
def asks := let L := Flat.asks F T C
  renewing G F C (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Sums.Call.isOra fun z => call (Sum.inl (Sum.inl z))
/-- The ideal signer, which keeps the dealer's keys until the choice. -/
def sign (K : Caps) (name : Published → Digest) : Game Published (IdealKeygen.Drawn (Named TopReply Shift) G.X Bodies) Signer.Output :=
  drawn (late (Signer.sign K name) Signer.Call.isOra any false fun (d : Shift) s =>
      (fun W => (true, d.move W s.1, s.2)) <$> call (Sum.inr (Sum.inr (Fixed.wMatrix d.place))))
    (onBelow Signer.Call.isOra) any
    (fun _ => (fun κ => ((blank κ.2).toPublished, κ.1, none, (holderOf κ, seedOf κ.1.sk), Tries.start, ())) <$>
      keyGen (fun z => call (Sum.inr (Sum.inr z))) name)
    fun (c : G.X) κ s => (fun y => (y.1, s.1, ({ s.2.1.1 with Γ := y.2.1 }, seedOf (put κ y).sk), s.2.2)) <$> sample (G.draw c κ)

/-! ## The order of requests -/
/-- F, with the handle h as the hash of each sharing. -/
def handled (h : Digest) : Primitives E := ⟨fun | .sharing .. => h | x => F.hash x, F.prf⟩
/-- Marks the requests for the hash of a sharing. -/
def names : Op E → Bool | .hash (.sharing ..) => true | _ => false
section
variable (g : (z : Top) → z.Ans)
/-- Before the change the caller calls oracles alone, and after it the caller keeps the order on the changed table and the
new handle. t is the table before the change. -/
def Changes (t : Table) : Prog (Op E ⊕ Change) (Named Op.Reply Change) Signer.Output → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Changes t (k b)
  | .ask (.inl x) k => x.isOra ∧ ∀ r, Exact F g x r → Changes t (k r)
  | .ask (.inr d) k => let t' := changed d t (g (.inr (place d F.name t))); let q := Graupel.Tamper.erase (k ())
      Follows (handled F (d.handle.getD (F.hash (.sharing t'.toPublished T N)))) T N C g t' q .start ∧ Law.Calls names q 0
/-- Before the choice the caller calls oracles alone. t is the table that it was shown. -/
def Chooses (t : Table) : Prog ((Op E ⊕ Change) ⊕ G.X) (IdealKeygen.Drawn (Named Op.Reply Change) G.X Bodies) Signer.Output → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Chooses t (k b)
  | .ask (.inl (.inl x)) k => x.isOra ∧ ∀ r, Exact F g x r → Chooses t (k r)
  | .ask (.inl (.inr _)) _ => False
  | .ask (.inr _) k => ∀ b, Changes F T N C g (fill b t) (IdealKeygen.erase (k (some b)))
end
abbrev Caller (G : Drawing) (E : Evaluator) :=
  Table × (Party → RQ) → Prog ((Op E ⊕ Change) ⊕ G.X) (IdealKeygen.Drawn (Named Op.Reply Change) G.X Bodies) Signer.Output
def Obeys (B : Caller G E) : Prop := ∀ g i, Chooses G F T N C g i.1 (B i)

/-! ## The hops above the ideal signer -/
def Always (p : ∀ (G : Drawing) (E : Evaluator) (F : Primitives E) (T N : ℕ) (_ : Finset Party), Keygen.Adversary G F T N → Prop) :
    Prop := ∀ G E F T N C A, T ≤ N → N ≤ 128 → #C < T → p G E F T N C A
def Outer : Prop := Always fun G _ F T N C A =>
  Keygen.forge G F T N C A ≤ outer F T N C A + 1 / 2 ^ 257 + (randomised G F T N C false).chance A
def Mus : Prop := Always fun G _ F T N C A => ∀ qH M : ℕ, Few (onBelow (onBelow Move.isOracle)) A qH M →
  (randomised G F T N C false).chance A ≤ (randomised G F T N C true).chance A + (qH + 2 ^ 13 * (M + 2)) ^ 2 / 2 ^ 512
def Mirrors : Prop := Always fun G _ F T N C A =>
  (randomised G F T N C true).chance A ≤ (Commit.real seals).chance ((shares G F T C).run ((toSteps G F T N C).run A))
def Ordered : Prop := Always fun G _ F T N C A => Obeys G F T N C ((toSteps G F T N C).run A)
def Seals : Prop := ∀ G (E : Evaluator) (F : Primitives E) T C (B : Caller G E) (n M : ℕ),
  Few (onBelow (onBelow Op.isOra)) B n M → let k : ℝ := n + 9 * (M + 2) + 2 ^ 64
  (Commit.real seals).chance ((shares G F T C).run B) ≤ (Commit.last seals).chance ((shares G F T C).run B) +
    (k / 2 ^ 319 + k ^ 2 / 2 ^ 512 + 1 / 2 ^ 257)
def Waits : Prop := ∀ G (E : Evaluator) (F : Primitives E) T N C (B : Caller G E), Obeys G F T N C B →
  (Commit.last seals).chance ((shares G F T C).run B) ≤ (Up.Pad.real (pads C)).chance ((middle G F T C).run B)
def Agrees : Prop := ∀ G (E : Evaluator) (F : Primitives E) T N C (B : Caller G E), #C < T → Obeys G F T N C B →
  (Up.Pad.ideal (pads C)).chance ((middle G F T C).run B) ≤
    (once (V := PrfCall.Ans) (fun c => c.2.dist) false).chance ((holders G F T C).run ((toSums G F C).run B))
def Drawn' : Prop := ∀ G (E : Evaluator) (F : Primitives E) T C B,
  (once (V := PrfCall.Ans) (fun c => c.2.dist) true).chance ((holders G F T C).run B) ≤ Game.chance (sums G F T C) B
variable (E) in
/-- For the best choice at each key, the draw lets some change pass the test on keys that are not sound with chance at most e. -/
def Rare (e : ℝ) : Prop := avg keyGenDist (fun κ => ⨆ c, Graupel.chance (G.draw c κ) fun y =>
  ∃ d : Change, Short (d.moved (put κ y)) ∧ ¬ Sound E (d.moved (put κ y))) ≤ .ofReal e
def Ranged : Prop := ∀ E ε, 0 ≤ ε → (Correct E ε → Rare dealt E (ε + 2 ^ (-193 : ℝ))) ∧
  (Keygen.Correct E ε → Rare ideal E (ε + 2 ^ (-193 : ℝ)))
def Asked : Prop := ∀ G (E : Evaluator) (F : Primitives E) T (C : Finset Party) e B, #C < T → 0 ≤ e → Rare G E e →
  Game.chance (sums G F T C) B ≤ (floods Top.dist Flood.real).chance ((asks G F T C).run B) + e
def Known : Prop := ∀ G (E : Evaluator) (F : Primitives E) T (C : Finset Party) B, #C < T →
  (floods Top.dist (Flood.ideal · caps.bits)).chance ((asks G F T C).run B) ≤
    (sign G caps F.name).chance ((toSigner G E T C caps F.name).run B)

/-! ## The games below the table -/
variable {β σ : Type} (K : Caps)
def core : Game Signer.Given (Named MidReply Turn) Signer.Output := late (Signer.core K) Signer.Call.isOra any false
  fun (d : Turn) s => (fun k => (true, (k, s.1.2), s.2)) <$> sample (d.move s.1.1)
def tried (code : Holder → InCode β σ) (s : σ) : Game Signer.Given (Named InReply Turn) Signer.Output :=
  late (Signer.tried K code s) Signer.Call.isOra any false fun (d : Turn) s => (true, ·, s.2) <$> sample (d.move s.1)
def lateGame (m : Mode) := tried K (lateCode K m) (fun _ => none, ())
def early := tried K (fun k => shooting K (Rejection.real k.s k.Γ) k.toGiven) fun _ => none
def plain : Game Signer.Given (Named InReply Turn) Signer.Output :=
  late (Signer.plain K) Signer.Call.isOra any false fun (d : Turn) s => pure (true, d.plain s.1, s.2)
abbrev Below := Signer.Given → Prog (Signer.Call Inner (Fin 8) ⊕ Turn) (Named InReply Turn) Signer.Output
/-- The replies before the change. -/
def waiting : (x : Signer.Call Inner (Fin 8)) → Prog Inner Inner.Ans (InReply x) | .ora z => call z | x => pure (any x)
/-- On each input, the caller names a matrix that does not part keys with chance at most δ. -/
def Parted (B : Below) (δ : ℝ) : Prop := ∀ i,
  lazy Inner.dist (phases waiting (fun d _ => pure (decide (¬ Parting d.wMatrix))) false (B i)) (fun _ => none) true ≤ .ofReal δ
/-- The caller makes at most n oracle calls. -/
def Calls {I Z γ ρ D : Type} {V : Z → Type} (B : I → Prog (Signer.Call Z γ ⊕ D) (Named (Signer.Call.Reply V ρ) D) Signer.Output)
    (n : ℕ) : Prop := ∀ i, Law.Calls (onBelow Signer.Call.isOra) (B i) n

/-! ## The hops from the ideal signer on -/
def Rows {G : Drawing} (P : Problems G) : Prop := ∀ K name B, (sign G K name).chance B ≤
  splitFactor * ((core K).chance ((toCore G).run B) + (advantage P.opening ((toOpening G K).run B ()) +
    advantage P.circular ((toCircular G K P.rests).run B ()) + 1 / 2 ^ 1480))
def Parts' : Prop := ∀ G B (n : ℕ), (∀ i, Law.Calls (onBelow (onBelow Signer.Call.isOra)) (B i) n) →
  Parted (toInner.run ((toCore G).run B)) ((n + 1) / 2 ^ 4000)
def Blocks : Prop := ∀ K B (n : ℕ), Sized K → Calls B n → (core K).chance B ≤ (tried K (whole K) ()).chance (toInner.run B) +
  advantage generator ((toBlocks K).run B ()) + (n + 2 ^ 67) / 2 ^ 319
def Last : Prop := ∀ K B (n : ℕ), Sized K → Calls B n → (tried K (whole K) ()).chance B ≤ (tried K (lastless K) ()).chance B +
  Lock.advantage (2 ^ K.bits) ((toLast K).run B ()) + (n + 2 ^ 67) / 2 ^ 320
def Keyed : Prop := ∀ K B, (tried K (lastless K) ()).chance B ≤ (lateGame K .keyed).chance B
def Fresh : Prop := ∀ K B (n : ℕ) δ, Sized K → Calls B n → 0 ≤ δ → Parted B δ →
  (lateGame K .keyed).chance B ≤ (lateGame K .set).chance B + ((n + 2 ^ 67) / 2 ^ 325 + 1 / 2 ^ 199) + δ
def Locks : Prop := ∀ K B (n : ℕ), Sized K → Calls B n → (lateGame K .set).chance B ≤ (lateGame K .ideal).chance B +
  ∑ m : Fin 4, Lock.advantage (2 ^ K.bits) ((Lock.reduction (setting K) m.castSucc).run ((toLock K).run B) ()) +
  (n + 2 ^ 67) / 2 ^ 319
def Unlock : Prop := ∀ (K : Caps) [NeZero K.tries] B, Sized K → (lateGame K .ideal).chance B ≤
  (lateGame K .hidden).chance B + K.tries * advantage (unlockProblem K.bits) ((toUnlock K).run B ())
def False' : Prop := ∀ K B, Sized K → (lateGame K .hidden).chance B ≤ (1.04 * (lateGame K .blinded).chance B) ^ (4095 / 4096 : ℝ)
def Early : Prop := ∀ K B, (lateGame K .blinded).chance B ≤ phi ^ K.tries * (early K).chance B + 1 / 2 ^ 200
def Rejects : Prop := ∀ K B, Sized K → (early K).chance B ≤
  2 ^ (0.115 : ℝ) * (2 ^ (0.0001 : ℝ) / keyTestRate * (plain K).chance B) ^ (449 / 450 : ℝ) + 2 ^ (-136.7 : ℝ)
/-- Both endings. -/
def Ending : Prop := ∀ K B (n : ℕ) δ, Sized K → Calls B n → 0 ≤ δ → Parted B δ → (∀ i, Leaves Key.Hinted (B i)) →
  let rest := LastMessage.unseen * ((n + 2 ^ 67) / 2 ^ 325 + δ) + ((n + 2 ^ 67) / 2 ^ 512 + 1 / 2 ^ 197) + δ
  (plain K).chance B ≤ LastMessage.unseen * World.rom.nma65 true ((toForger K).run B) + rest ∧
  (plain K).chance B ≤ |World.rom.mlwe65 (curry ((toKey K).run B))| +
    LastMessage.unseen * World.rom.stmsis65 (Ladder.toStmsis .rom true ((toForger K).run B)) + rest
/-- The counts of calls that pass through the layers, and the bound on hints. -/
def Through : Prop := ∀ G (E : Evaluator) (F : Primitives E) T N C (A : Keygen.Adversary G F T N) (qH M : ℕ),
  Few (onBelow (onBelow Move.isOracle)) A qH M →
  Few (onBelow (onBelow Op.isOra)) ((toSteps G F T N C).run A) (qH + 1792 * M) (673 * M) ∧
  (∀ i, Law.Calls (onBelow (onBelow Signer.Call.isOra)) (central F T N C A i) (qH + 3584 * M + 5)) ∧
  Calls (tableless F T N C A) (qH + 3584 * M + 5) ∧ Calls (freshBlocks F T N C A) (qH + 3584 * M + 5) ∧
  ∀ i, Leaves Key.Hinted (freshBlocks F T N C A i)
/-- An adversary of the game with one change keeps its chance through chosen. -/
def Passes : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C win (A : Adversary F T N),
  chance F T N C win A = Keygen.chance dealt F T N C win (Keygen.chosen F T N A)

structure Hops : Prop where
  (outer : Outer) (mus : Mus) (mirrors : Mirrors) (ordered : Ordered) (seals : Seals) (waits : Waits) (agrees : Agrees)
  (drawn : Drawn') (ranged : Ranged) (asked : Asked) (known : Known) (wide : Rows wide) (narrow : Rows narrow) (parts : Parts')
  (blocks : Blocks) (last : Last) (keyed : Keyed) (fresh : Fresh) (locks : Locks) (unlock : Unlock) (false : False')
  (early : Early) (rejects : Rejects) (ending : Ending) (through : Through) (costs : Costs) (passes : Passes) (chosen : Chosen)
end Graupel.Flat.Tamper

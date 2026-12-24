import Refine.SeedEngineFirm.Statement.Relay
import Refine.SeedEngineFirm.Statement.Safe
import Refine.SeedEngineFirm.Statement.HonestFit
/-! # An honest party beside an honest coordinator

These claims speak of the machines of a party and of the coordinator. The other senders send any bytes. -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest
open Aeneas Aeneas.Std Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-- The rank of a party among the senders, an empty desk before step r, and a step with the public bytes b, if any. -/
def rank (x : Member) : ℕ := (listed (preparers x.plan)).idxOf x.me
def blank (g : Bytes) (r : ℕ) : Desk := ⟨⟨g, some r, fun _ => .none⟩, [], [], [], none, []⟩
def answer (P : Plan) (D : Desk) (m : List Bytes) (b : Bytes) : Desk.Move := if b = [] then coordinateFirm P D m else coordinateWith P D m b
/-- The states that a party on the keys k and the coordinator reach together, with the message of the party that is on its way. Each message
and each reply arrives as it was sent, both grow by the same plans, and their callers give what the calls admit. No call hands in a note of
the lock. -/
inductive Beside (aes : Cipher) (k : keys.Keys) : Member → Desk → Option Bytes → Prop
  | start c s q (held : Slice U8) P (coins : Array U8 64#usize) x out : FirmOk P → Manned P.terms c → q.body.val.length < 2 ^ 32 →
      Member.start aes k c s q (bytes held.val) P (bytes coins.val) = .ok (x, out) → Beside aes k x (blank x.rid 0) (some out)
  | «open» (id coins : Array U8 64#usize) (names : Slice (Array U8 64#usize)) P x : FirmOk P →
      Member.open aes k (bytes id.val) (names.val.map (bytes ·.val)) P (bytes coins.val) = .ok x → Beside aes k x (blank x.rid 1) none
  | send x D out y : Beside aes k x D none → x.send aes k = .ok (.ok out, y) → Beside aes k y D (some out)
  | reply x D out m b replies D' a : Beside aes k x D (some out) → m[rank x]! = out → answer x.plan D m b = (.ok replies, D') →
      x.take aes k replies[rank x]! = .ok a → Beside aes k a.2 D' none
  | grow x D P y : Beside aes k x D none → FirmOk P → x.grow aes k P = (.ok (), y) →
      Beside aes k y { D with publics := fun p => if p < x.plan.publics.val.length then D.publics p else .none } none
  | settle x D : Beside aes k x D none → Beside aes k x.settle.2 D none
  | gift x D y : Beside aes k x D none → Gift x.toParty y → (∀ p ∈ locks x.plan, y.mem.handed p = x.mem.handed p) → Beside aes k (x.on y) D none
  | pour x D t Q s u y : Beside aes k x D none → Stands Q s u → Alike Q x.plan t → x.pour t x.me u = (.ok (), y) → Beside aes k y D none
  | given x D o i v : Beside aes k x D o → (shown x.plan i).given → Beside aes k x { D with publics := Function.update D.publics i v } o

/-- **An entry reads back** as its elements. -/
def EntriesOpen : Prop := ∀ rings d v (salt : Bytes), TallyRings rings → AreEach rings d v → (∀ y ∈ v, y.There) → salt.length = 32 →
  entryOf rings ((List.zipWith wholeBytes rings v).flatten ++ salt) = some v

/-- **The coordinator names no honest sender.** Its message has its length and form, its entry opens its commit, and its preimage opens its
note, whatever the others send. -/
def DeskSpares : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ k x D out m b U, Either k → Beside aes k x D (some out) →
  m[rank x]! = out → (answer x.plan D m b).1 = .error (.named U) → ¬ U.testBit x.me

/-- **The party follows the coordinator.** It takes each reply as well formed, has the same digests and reads the same verdict from a tally.
In a round only a failed tally or a coin that is a node refuses. After the lock it is ready if the coordinator answers. -/
def PartyFollows : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ k x D out m b replies D', Either k → Beside aes k x D (some out) →
  m[rank x]! = out → answer x.plan D m b = (.ok replies, D') →
  (∀ a, x.take aes k replies[rank x]! = .ok a →
    (x.now = .Joining → a.1 = if D'.passed = some false then .error .Test else .ok ()) ∧
    (x.now = .Working → (a.1 = .ok () ∨ a.1 = .error .Test) ∧ a.2.views = D'.views ∧
      ∀ c ∈ revealIn x.plan (x.done + 1), a.2.passed[c]? = D'.passed)) ∧
  (x.now = .Locked → ∃ y, x.finish replies[rank x]! = .ok (.ok D'.g, y) ∧ y.now = .Ready)

/-- **Join passes** if all preparers start on one request and the same held bytes, with keys of one set-up. -/
def JoinPasses : Prop := ∀ aes P setup seed k (c : ℕ → _) (s : ℕ → _) q held (coins m : ℕ → Bytes) (x : ℕ → Member), FirmOk P →
  OneSetup P.terms setup seed (preparers P) k → let U := listed (preparers P)
  (∀ j ∈ U, Member.start aes (k j) (c j) (s j) q held P (coins j) = .ok (x j, m j)) →
  ∃ root D, ∃ (y : ℕ → Member) (e lists : ℕ → Bytes) (D' : Desk),
    coordinateFirm P (blank (firmName q held) 0) (U.map m) = (.ok (U.map fun _ => root), D) ∧
    (∀ j ∈ U, ∃ z, (x j).take aes (k j) root = .ok (.ok (), z) ∧ z.send aes (k j) = .ok (.ok (e j), y j)) ∧
    coordinateFirm P D (U.map e) = (.ok (U.map lists), D') ∧ D'.passed = some true ∧ D'.next = some 1 ∧ ∀ j ∈ U, (y j).Passes [.K] (lists j)

end Refine.SeedEngineFirm.Honest

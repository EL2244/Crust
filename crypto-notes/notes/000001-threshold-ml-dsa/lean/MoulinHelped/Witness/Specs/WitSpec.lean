import MoulinHelped.Proof.Fast.BoxPlan
import MoulinHelped.Proof.Fast.TidyPieces
import MoulinHelped.Witness.Runs.MoreSpec
/-! # Witnesses for the fast phase and the tag test

At 2 of 3 with one helper: a batch becomes ready with its deposit, a fast session runs all four rounds with and
without a corrupt signer, and key generation and a resharing from T parties store tagged, consistent shares. On honest
values the four sums give w, v, verdicts of 0 and z. The witnesses choose oracles and draws, and form no signature. -/
open Common MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset MoulinHelped Shared.Games Moulin.Proof
open Shared.Gauss (Chal)
variable {G : Setup}

/-- One committee of three parties at threshold 2, with the points 1, 2 and 3. -/
def Duo (G : Setup) : Prop := G.Ok ∧ G.n = 3 ∧ G.members 0 = univ ∧ G.threshold 0 = 2 ∧ G.f 0 = 1 ∧ ∀ j : Party G, G.point j = j.val + 1
/-- The plain batch on the committee of the key, with K attempts and two signers. -/
def tb (key : KeyInfo) (K : ℕ) : Task G := .batch (G.members key.committee) key ⟨K, 0, 0, {1, 2}⟩

def Ready : Prop := ∃ (G : Setup) (g : Oracles) (z y : Play G) (key : KeyInfo) (K c : ℕ) (r : Broadcast G) (p : Private G)
    (a : OnlineRun G) (pool : ReadyBatch), Duo G ∧ G.corrupt = ∅ ∧ key.committee = 0 ∧ Reached g z ∧ Stored z 0 key ∧
  (tb key K : Task G).Ok ∧
  ((.sent { sum := depositShare (tb key K) a.party pool a.own.2 } : Response G), y) ∈
    (step Task.plan (at' Task.plan g) (.online (.next c r p)) z).support ∧
  y.2.1.runs[c]? = some a ∧ a.transcript.task = tb key K ∧ a.party ∉ (tb key K : Task G).signers ∧ a.result = some (some pool) ∧
  ∀ j, ∃ b ∈ y.2.1.runs, b.party = j ∧ b.transcript.task = tb key K ∧ ∃ q, b.result = some (some q)
def ShortSigns (bad : Bool) : Prop := ∃ (G : Setup) (g : Oracles) (z : Play G) (key : KeyInfo) (K : ℕ), Duo G ∧
  key.committee = 0 ∧ (if bad then #G.corrupt = 1 ∧ G.corrupt ⊆ (tb key K : Task G).signers else G.corrupt = ∅) ∧ Reached g z ∧
  Stored z 0 key ∧ (tb key K : Task G).Ok ∧
  ∃ y ∈ z.2.1.sessions, y.1 = key.keyNo ∧ y.2.1.task = tb key K ∧ (∃ r ∈ y.2.1.past.head?, r.fast = true) ∧ z.2.1.Signed y.2.1 ∧
    (∀ τ ∈ z.2.1.tags, τ.2.1 ≠ y.2.1) ∧ ∀ j ∈ (tb key K : Task G).signers \ G.corrupt, ∃ a ∈ z.2.1.runs, a.party = j ∧
      a.transcript.task = y.2.1.task ∧ y.2.1.past <:+ a.transcript.past ∧ a.log.length = 4 ∧ (j, a.transcript) ∈ z.2.1.fast.marks.map (·.1)
def KeyTags : Prop := ∃ (G : Setup) (g : Oracles) (z : Play G) (key : KeyInfo), Duo G ∧ G.corrupt = ∅ ∧ key.committee = 0 ∧
  Reached g z ∧ More.Made z.1 key ∧ More.Holds g z.2.1 key
def HandTags : Prop := ∃ (G : Setup) (g : Oracles) (z : Play G) (key : KeyInfo) (S : Finset (Party G)) (ρ no : ℕ),
  G.Ok ∧ Reached g z ∧ Stored z key.committee key ∧ (Task.reshare S key ρ).Ok ∧ #S = G.threshold key.committee ∧
  #(S ∩ G.corrupt) = 1 ∧ #(S \ G.corrupt) = 1 ∧ More.Holds g z.2.1 { key with runNo := no, committee := ρ } ∧
  ∀ j ∈ G.members ρ \ G.corrupt, ∃ a ∈ z.2.1.runs, a.party = j ∧ a.transcript.task = .reshare S key ρ ∧ a.own.1 = no

def keeperKeep (t : Task G) (p : ReadyBatch) (o : Party G → OutputShares) (i : Party G) : OutputShares := Function.update (o i) .part (depositShare t i p (o i))
def hubKeep (t : Task G) (p : ReadyBatch) (o : Party G → OutputShares) : OutputShares :=
  fun x => if x = .part then ∑ j ∈ t.holders \ t.signers, depositShare t j p (o j) else 0
/-- The sum of all signers' fields on their shares. -/
def replied (t : Task G) (p : ReadyBatch) (o : Party G → OutputShares) (h : Party G) (F : Party G → OutputShares → Vals) : Vals :=
  ∑ i ∈ t.signers, F i (additiveShares t i (keeperKeep t p o i)) + F h (hubKeep t p o)
/-- On honest points, with any dealt values, the four sums give w, the test value, verdicts that sum to 0, and, for an
accepted attempt, the response. -/
def Complete : Prop := ∀ (G : Setup) (t : Task G) (p : ReadyBatch) (c : ℕ → OutputShares) (o : Party G → OutputShares) (ts : List ℕ)
    (ch : ℕ → Option Chal) (h : Party G), G.Ok → t.Ok → (∃ S key K, t = .batch S key K ∧ K.slots = 0) → (∀ τ ∈ ts, τ < t.attempts) →
  (∀ j ∈ t.holders, ∀ x, (x = .macKeys ∨ x = .key ∨ ∃ τ, x = .nonce τ ∨ x = .cross τ ∨ x = .noise τ) →
    o j x = curve t.f c (G.point j) x) →
  ∑ j ∈ t.holders, o j .pad = 0 →
  let live := ts.filter (ch · ≠ none)
  let w := replied t p o h fun _ K => ((sentW (G := G) p.A ts (p.on ts)).body K).sum
  let x := replied t p o h fun _ K => ((sentGv t p.maskedKey ch ts live w).body K).sum
  let y := replied t p o h fun i K => ((sentAcc t i ch live x).body K).sum
  let z := replied t p o h fun i K => ((sentShut t i ch live x y).body K).sum
  (∀ τ ∈ ts, ∀ g < 1536, (w (1536 * ts.idxOf τ + g)).2 = imaged p.A τ (c 0) g) ∧
  (∀ τ ∈ live, (x (live.idxOf τ)).1 = testShare t p.maskedKey ((ch τ).getD 0) τ (c 0)) ∧
  (∀ k < 8 * #t.signers * live.length, (y k).2 = 0) ∧
  ∀ τ ∈ live, ∑ j ∈ range 120 with Admitted t.row ((gvOf live x τ).getD 0) j, (c 0 (.noise τ) (1 + j)).1 = 1 →
    ∀ k : Fin (5 * 256), (((z (1280 * live.idxOf τ + k)).1.val : ℕ) : Fq) =
      (c 0 (.nonce τ) k).2 + scale ((ch τ).getD 0) (fun k => (c 0 .key k).2) k

def AsksAt {α : Type} (n : ℕ) : Brief.Caller G α → Prop
  | .ret _ => False
  | .draw p k => ∃ y ∈ p.support, AsksAt n (k y)
  | .ask x k => (∃ c, x = .inr c ∧ Brief.stage c.step = n ∧ c.live ≠ []) ∨ ∃ r, Brief.Fits x r ∧ AsksAt n (k r)
def Reaches : Prop := ∃ (G : Setup) (α : Type) (A : Brief.Caller G α), G.Ok ∧
  Brief.Ruled (fun l x => Brief.Ok l x ∧ Brief.Sums l x) A [] ∧
  ∀ n < 4, AsksAt n A

def All : Prop := Ready ∧ ShortSigns false ∧ ShortSigns true ∧ KeyTags ∧ HandTags ∧ Complete ∧ Reaches
end MoulinHelped.Fast.Witness

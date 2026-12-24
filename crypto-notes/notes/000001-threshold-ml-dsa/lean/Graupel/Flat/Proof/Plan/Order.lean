import Graupel.Flat.Proof.Plan.Upper
import Graupel.Proof.Gauss.Core.SisKeep
import Graupel.Statement.LastMessage.Base
/-! # Flat Graupel: the order in which honest parties send requests, and the hops above the sums -/
noncomputable section
namespace Graupel.Flat
open Classical Finset Function Common Common.Threshold
open Common.Hop (once)
open Graupel.Proof
open Graupel.Proof.Hops.Core (muOf)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-- A commitment to the coin: unused, sent, opened on a list, or bound to a batch. -/
inductive Lot
  | free | sealed (j : Party) (t : Task) (c : Digest) | shown (j : Party) (t : Task) (L : ByParty Digest)
  | bound (j : Party) (t : Task) (L : ByParty Digest) (rid : Digest)
/-- An attempt at one party. first is the view of R1, and second that of R2. -/
inductive Phase (E : Evaluator)
  | new | fixed (x : Place E) | opened (x : Place E) (first : Digest) (μ : Bytes) (W : Rounded)
  | told (x : Place E) (first second : Digest) (μ : Bytes) (r : Report) (o : Pick) | over
/-- The record of all requests so far. passed lists the tests that gave a piece, and named the attempts with a request fix. -/
structure Record (E : Evaluator) where
  (listed : List (HashInput E)) (next : ℕ) (lot : ℕ → Lot) (passed : List ((Digest × Party) × Digest × Digest))
  (named : Finset Name) (phase : Party → Name → Phase E)
def Record.start : Record E := ⟨[], 0, fun _ => .free, [], ∅, fun _ _ => .new⟩
def Record.put (s : Record E) (j : Party) (τ : Name) (x : Phase E) : Record E :=
  { s with phase := update s.phase j (update (s.phase j) τ x) }
variable (g : (z : Top) → z.Ans) (table : Table)
/-- H at the table g. -/
def shakeAt (y : Bytes) : Out := g (.inner (.inl (.H y)))
/-- The pick at the table g. -/
def pickAt (μ : Bytes) (w : Rounded) : Option Pick :=
  let o j := shakeAt g (rankedPoints table.A μ w j); let c j := sampleInBall (shakeAt g (take 48 (o j)))
  (firstGood c).map fun j => (fun i => o j (i.castLE (by decide)), c j)
/-- The record after a request and its reply. -/
def Record.note : (x : Op E) → x.Reply → Record E → Record E
  | .ora _, _, s => s
  | .hash x, _, s => { s with listed := x :: s.listed }
  | .coin n j t _, c, s => { s with next := n + t.extra + 1, lot := update s.lot n (.sealed j t (c.getD 0)) }
  | .reveal n j t _ L, _, s => { s with lot := update s.lot n (.shown j t L) }
  | .test tid j c _, y, s => { s with passed := y.toList.map ((tid, j), c, ·) ++ s.passed }
  | .fix n j t L x, _, s =>
      { s.put j x.name (.fixed x) with lot := update s.lot n (.bound j t L x.name.1), named := insert x.name s.named }
  | .opens j x c msg W, _, s => s.put j x.name (.opened x c.view (muOf (shakeAt g) table.pk msg) W)
  | .tell j x c r o, _, s => match s.phase j x.name with
    | .opened _ first μ _ => s.put j x.name (.told x first c.view μ r o)
    | _ => s
  | .close j x _, _, s => s.put j x.name .over
/-- The digest d is the hash of the listed input x. -/
def Record.Has (s : Record E) (x : HashInput E) (d : Digest) : Prop := x ∈ s.listed ∧ d = F.hash x
/-- The digest that names the key and its sharing. -/
def sharing : Digest := F.hash (.sharing table.toPublished T N)
/-- What holds when an honest party sends a request. -/
def Record.Allows (s : Record E) : Op E → Prop
  | .ora _ | .hash _ | .test .. => True
  | .coin n j t tid => j ∈ t.signers \ C ∧ T ≤ #t.signers ∧ s.next ≤ n ∧ n + t.extra < 2 ^ 64 ∧
      s.Has F (.task (sharing F T N table) t) tid
  | .reveal n j t tid L => (∃ c, s.lot n = .sealed j t c ∧ L j = some c) ∧ On (· ∈ t.signers) L ∧
      tid = F.hash (.task (sharing F T N table) t)
  | .fix n j t L x => let tid := F.hash (.task (sharing F T N table) t); let a := x.name.2
      (s.lot n = .shown j t L ∨ s.lot n = .bound j t L x.name.1) ∧ x.signers = t.signers ∧ t.Has a ∧
      s.phase j x.name = .new ∧ #(insert x.name s.named) ≤ 2 ^ 60 ∧
      x.streams = g (.label (.streams x.id)) ∧ x.block = E.eval j table.toTable x.streams ∧ E.passes x.block ∧
      ∃ (y : Party → Digest) (sid : Digest) (hs : List Digest), (∀ k ∈ t.signers, ((tid, k), (L k).getD 0, y k) ∈ s.passed) ∧
        let coin := g (.label (.coin tid L (t.signers.sort.map y)))
        x.id = g (.label (.blockId coin (.ofNat 8 (a / 7)))) ∧ s.Has F (.batch tid L coin) sid ∧
        s.Has F (.blocks sid hs) x.name.1 ∧ ∃ h ∈ hs[a.val / 7]?, s.Has F (.block x.block) h
  | .opens j x c msg W => s.phase j x.name = .fixed x ∧ c.attempt = x.name.2 ∧ c.ciphertexts = 0 ∧
      ∃ I Ws v, Ws x.name.2 = W ∧ (∃ t, s.Has F (.sums x.name.1 t Ws) v) ∧ s.Has F (.request v I (muOf (shakeAt g) table.pk msg)) c.view
  | .tell j x c r o => ∃ first μ W rs, s.phase j x.name = .opened x first μ W ∧ rs x.name.2 = some r ∧ r.Formed ∧
      s.Has F (.keys first rs) c.view ∧ c.attempt = x.name.2 ∧
      s.Has F (.ciphertext (E.value j table.toTable x.block x.k o.2)) c.ciphertexts ∧
      pickAt g table μ (unmasked table.wMatrix W r.key) = some o
  | .close j x m => ∃ first second v vs h, s.phase j x.name = .told x first second m.μ m.report m.pick ∧
      m.rid = x.name.1 ∧ m.streams = x.streams ∧ s.Has F (.request v m.attempts m.μ) first ∧ vs x.name.2 = some m.value ∧
      s.Has F (.values second vs) m.lock.view ∧ m.response.view = m.lock.view ∧
      m.lock.attempt = x.name.2 ∧ m.response.attempt = x.name.2 ∧
      s.Has F (.ciphertext (table.ctResponse m.pick.2)) m.response.ciphertexts ∧
      s.Has F (.ciphertext (E.value j table.toTable x.block x.k m.pick.2)) h ∧ ∃ halves, s.Has F (.lock h halves) m.lock.ciphertexts ∧
        ∀ n, s.Has F (.half (E.products table x.block x.k j m.pick.2 m.report m.value n).2) (halves n)
/-- The oracles of Top answer by g, and the hash by F. Other replies are free. -/
def Exact : (x : Op E) → x.Reply → Prop | .ora (.inl z), y => y = g z | .hash x, y => y = F.hash x | _, _ => True
/-- Each request of each run with such replies is allowed by the record. -/
def Follows {α : Type} : Prog (Op E) Op.Reply α → Record E → Prop
  | .ret _, _ => True
  | .draw _ k, s => ∀ b, Follows (k b) s
  | .ask x k, s => s.Allows F T N C g table x ∧ ∀ r, Exact F g x r → Follows (k r) (s.note g table x r)
def Obeys (B : Caller E) : Prop := ∀ g i, Follows F T N C g i.1 (B i) .start

/-! ## The hops -/
def Always (p : ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (_ : Finset Party), Adversary F T N → Prop) : Prop :=
  ∀ E F T N C A, T ≤ N → N ≤ 128 → #C < T → p E F T N C A
def Outer : Prop := Always fun _ F T N C A =>
  forge F T N C A ≤ advPrf F T N C A + advCollision F T N C A + 1 / 2 ^ 257 + (ideal F T N C false).chance A
def Mus : Prop := Always fun _ F T N C A => ∀ qH M : ℕ, Bounded F T N A qH M →
  (ideal F T N C false).chance A ≤ (ideal F T N C true).chance A + (qH + 2 ^ 13 * (M + 2)) ^ 2 / 2 ^ 512
def Mirrors : Prop := Always fun _ F T N C A =>
  (ideal F T N C true).chance A ≤ (Commit.real seals).chance ((shares F T C).run ((toSteps F T N C).run A))
def Ordered : Prop := Always fun _ F T N C A => Obeys F T N C ((toSteps F T N C).run A)
/-- For a caller with at most n oracle calls and M other requests. -/
def Seals : Prop := ∀ (E : Evaluator) (F : Primitives E) T C (B : Caller E) (n M : ℕ), (∀ i, Law.Calls Op.isOra (B i) n) →
  Sends Op.isOra B M → let k : ℝ := n + 9 * (M + 2) + 2 ^ 64
  (Commit.real seals).chance ((shares F T C).run B) ≤ (Commit.last seals).chance ((shares F T C).run B) +
    (k / 2 ^ 319 + k ^ 2 / 2 ^ 512 + 1 / 2 ^ 257)
def Waits : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (B : Caller E), Obeys F T N C B →
  (Commit.last seals).chance ((shares F T C).run B) ≤ (Up.Pad.real (pads C)).chance ((middle F T C).run B)
def Agrees : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (B : Caller E), #C < T → Obeys F T N C B →
  (Up.Pad.ideal (pads C)).chance ((middle F T C).run B) ≤
    (once (V := PrfCall.Ans) (fun c => c.2.dist) false).chance ((holders F T C).run ((toSums F C).run B))
def Drawn : Prop := ∀ (E : Evaluator) (F : Primitives E) T C B,
  (once (V := PrfCall.Ans) (fun c => c.2.dist) true).chance ((holders F T C).run B) ≤ (sums F T C).chance B
/-- The counts of calls that pass through the layers, and the bound on hints. -/
def Through : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary F T N) (qH M : ℕ), Bounded F T N A qH M →
  (∀ i, Law.Calls Op.isOra ((toSteps F T N C).run A i) (qH + 1792 * M)) ∧
  Sends Op.isOra ((toSteps F T N C).run A) (673 * M) ∧
  (∀ i, Law.Calls Signer.Call.isOra (tableless F T N C A i) (qH + 3584 * M + 5)) ∧
  (∀ i, Law.Calls Signer.Call.isOra (freshBlocks F T N C A i) (qH + 3584 * M + 5)) ∧
  ∀ i, Leaves Key.Hinted (freshBlocks F T N C A i)
end Graupel.Flat

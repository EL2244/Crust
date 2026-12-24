import MoulinHelped.Model.Game
/-! # Controls on the fast phase, the deposit and the tag test

Each control drops one rule and gives a fact on values that the rule prevents: one pad for two rounds, no separation
of the two gaps, no test of the own verdict, a deposit pad among dealers alone, MAC keys shared by two attempts, a
batch of 2 f parties, products formed after the challenge, no blinding value, and f + 1 corrupt parties. No control
runs the whole game. -/
open Moulin MoulinMajority MoulinMajority.Check MoulinHelped.MacField
noncomputable section
namespace MoulinHelped.Fast.Ablation
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Shared.Gauss (Chal conj)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

def opening (a : OnlineRun G) : Transcript G := ⟨a.transcript.task, a.transcript.past.drop a.log.length⟩
def paddedF (moves : Bool) (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) : X (Vals × State G) :=
  let d := a.transcript; let e := if moves then d else opening a
  if f.holds (s.last a) then do
    let v ← (s.fast.pads.lookup e).elim
      ((fun π j => padOver j (d.task.signers \ G.corrupt) (fun i => (π j i, π i j)) .online) <$> sample (unif (Table G))) pure
    pure (State.formed { s with fast.pads := (e, v) :: s.fast.pads } a f ((f.body (additiveShares d.task a.party a.own.2)).sum + v a.party + x))
  else pure (0, s)
def OnePad : Prop :=
  (∀ (G : Setup) (a : OnlineRun G) f x (s : State G), paddedF true a f x s = State.padded a f x s) ∧
  (∀ (G : Setup) (a : OnlineRun G) (f : Outgoing G OutputShares) x (s : State G) v, s.fast.pads.lookup (opening a) = some v →
    f.holds (s.last a) → paddedF false a f x s = pure (State.formed { s with fast.pads := (opening a, v) :: s.fast.pads } a f
      ((f.body (additiveShares a.transcript.task a.party a.own.2)).sum + v a.party + x))) ∧
  ∀ (G : Setup) (a : OnlineRun G) (r : Broadcast G) b, let a' : OnlineRun G := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, log := b :: a.log }
    opening a' = opening a ∧ a'.transcript ≠ a.transcript

def gateGapF (factor : Bool) (t : Task G) (c : Chal) (gv : Fp) (τ : ℕ) (o : OutputShares) : K := let cc := Shared.Gauss.times c (conj c)
  let α := (MacField.wide (o .macKeys)).1; let x (k : ℕ) : K := MacField.ofCoords fun a => (depositOf t τ o (377 * a + k)).1
  ∑ k ∈ range 256, (-12 * (256 : Fp)⁻¹ * slot (nth fun j => (c j : Fp)) 0 (255 - k)) • x k +
    ∑ k ∈ range 128, ((-12 * (if k = 0 then 1 else 2) * nth cc k : ℤ) : Fp) • (MacField.ofCoords fun a => (o .part (128 * a + k)).1) + x 256 -
    gv • α + (if factor then (AdjoinRoot.root _ : K) else 1) * (∑ j ∈ range 120 with Admitted t.row gv j, x (257 + j) - α)
def sigmaSum (factor : Bool) (α : K) (g gv a : Fp) : K :=
  α * ((g - gv) • 1 + (if factor then (AdjoinRoot.root _ : K) else 1) * ((a - 1) • 1))
def NoFactor : Prop := (∀ (G : Setup) (t : Task G) c gv τ o, gateGapF true t c gv τ o = testGap t c gv τ o) ∧
  (∀ α g gv a, α ≠ 0 → sigmaSum true α g gv a = 0 → gv = g ∧ a = 1) ∧ ∀ α g, sigmaSum false α g (g - 1) 0 = 0

inductive Which | all | none | last
def Which.tests : Which → List ℕ → ℕ → Prop
  | .all, _, _ => True | .none, _, _ => False | .last, l, τ => l.getLast? = some τ
def t34 (w : Which) (live : List ℕ) (n idx : ℕ) (y v : Vals) : Prop :=
  ∀ k, k < 8 * n * live.length ∧ k % n = idx → w.tests live (live.getD (k / (8 * n)) 0) → (y k).2 + (v k).2 = 0
def shortF (w : Which) (t : Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) : PostCommit G Unit := do
  let mu ← ask (.spend p.key p.A m); let image (τ : ℕ) := if τ ∈ ts then (p.image τ).getD 0 else 0
  let wp ← summed ts (0, 1536) (fun o τ => ofQ (imaged p.A τ o)) (.w p.A image)
  let pick ← ask (.offsets t.row p.A mu fun τ => (ts.idxOf? τ).map fun n => enc' 14 fun k => (wp (1536 * n + k)).2 + image τ k)
  let c (τ : ℕ) : Option Chal := (pick τ).map (·.c); let live := ts.filter (c · ≠ none); let n := #t.signers
  require (live ≠ [])
  let x ← summed live (1, 8) (fun o τ => ofP (fun _ => testShare t p.maskedKey ((c τ).getD 0) τ o) +
    ofQ fun k => (depositOf t τ o k - inner (o .macKeys) (skip (0, 1536 * ts.idxOf τ) wp) k - macOf t τ o k).2) (.testValue c)
  let gv (τ : ℕ) := (live.idxOf? τ).map fun n => (x n).1
  let own (k : ℕ) := k < 8 * n * live.length ∧ k % n = (t.signers.sort (· ≤ ·)).idxOf i
  let y ← summed live (4, 8 * n) (fun o τ => MacField.narrow (testGap t ((c τ).getD 0) ((gv τ).getD 0) τ o - (MacField.wide (macOf t τ o)).1, 0) +
    ofQ fun k => (depositOf t τ o (8 + k) + macTimes t τ o (MacField.element x (live.idxOf τ)) k).2) (.accept gv) own
  let _ ← summed live (1280, 0) (fun o τ => lifted ((c τ).getD 0) τ o + skip (1508, 0) (depositOf t τ o) +
    macTimes t τ o (MacField.element y (live.idxOf τ))) (.release gv) (holds := t34 w live n ((t.signers.sort (· ≤ ·)).idxOf i) y)
  .fail
def NoT34 : Prop := (∀ (G : Setup) (t : Task G) i p ts m, shortF .all t i p ts m = fastSigning t i p ts m) ∧
  ∀ w : Which, w ≠ .all → ∀ (live : List ℕ) (n idx : ℕ), 2 ≤ live.length → live.Nodup → idx < n →
    ∃ y v : Vals, t34 w live n idx y v ∧ ¬ t34 .all live n idx y v

def sideF (base : Bool) (t : Task G) (i : Party G) : Finset (Party G) :=
  if i ∈ t.receivers then t.receivers else if base then t.dealers.toFinset else t.holders
def helperPads (t : Task G) (s : Finset (Party G)) (T : Table G) : Vals :=
  ∑ i ∈ (s \ G.corrupt) \ t.signers, padOver i s (fun j => (T i j, T j i)) .online
def Known (t : Task G) (s : Finset (Party G)) : Prop := ∀ T T' : Table G,
  (∀ i j, i ∈ G.corrupt ∨ j ∈ G.corrupt → T i j = T' i j) → helperPads t s T = helperPads t s T'
def BaseOnly : Prop := (∀ (G : Setup) (t : Task G) i, sideF false t i = t.padSet i) ∧
  ∃ (G : Setup) (t : Task G), G.Ok ∧ t.Ok ∧ t.receivers = ∅ ∧ ((t.dealers.toFinset \ G.corrupt) \ t.signers).Nonempty ∧
    Disjoint (t.dealers.toFinset \ G.corrupt) t.signers ∧ ∀ i, Known t (sideF true t i) ∧ ¬ Known t (sideF false t i)

def guardOfF (shared : Bool) (t : Task G) (τ : ℕ) (o : OutputShares) : Vals := macOf t (if shared then 0 else τ) o
def sent (shared : Bool) (t : Task G) (c : Chal) (gv : Fp) (τ : ℕ) (o : OutputShares) : K :=
  testGap t c gv τ o - (MacField.wide (guardOfF shared t τ o)).1
def SharedGuards : Prop := (∀ (G : Setup) (t : Task G) τ o, guardOfF false t τ o = macOf t τ o) ∧
  ∀ (G : Setup) (t : Task G) c c' gv gv' τ τ' o, sent true t c gv τ o - sent true t c' gv' τ' o = testGap t c gv τ o - testGap t c' gv' τ' o

def leastF (few : Bool) (G : Setup) (ρ : ℕ) : ℕ := max (G.threshold ρ) (2 * G.f ρ + if few then 0 else 1)
def Free (G : Setup) (s : Finset (Party G)) (f : ℕ) (v : Party G → Vals) : Prop :=
  ∀ y : Vals, ∃ c : ℕ → Vals, c 0 = y ∧ ∀ j ∈ s \ G.corrupt, v j = curve f c (G.point j)
def FewSeats : Prop := leastF false = Setup.minBatch ∧ (∀ (G : Setup) ρ, G.threshold ρ ≤ 2 * G.f ρ → leastF true G ρ = 2 * G.f ρ) ∧
  (∀ (G : Setup) (s : Finset (Party G)) (f : ℕ) v, Set.InjOn G.point s → (∀ j, 1 ≤ G.point j ∧ G.point j ≤ 128) →
    #s ≤ 2 * f → f ≤ #(s ∩ G.corrupt) → Free G s f v) ∧
  ∀ (G : Setup) (s : Finset (Party G)) (f : ℕ), Set.InjOn G.point s → (∀ j, G.point j ≤ 128) → 2 * f + 1 ≤ #s →
    #(s ∩ G.corrupt) ≤ f → ∀ c c' : ℕ → Vals, (∀ j ∈ s \ G.corrupt, curve f c (G.point j) = curve f c' (G.point j)) → c 0 = c' 0

def tagTestF (late : Bool) (t : Task G) (i : Party G) (of n : ℕ) (x : OutputShares → Vals) (s : Vals) (more : Kp × MoulinMajority.Kq → OutputShares → Vals)
    (g1 : OutputShares → Vals) : PostCommit G Unit := do
  let list (k : ℕ) (y : OutputShares → Vals) : PostCommit G Vals := do
    pure ((← fitted t.testers (t.degree true) (← listing i t.testers t.testers y (.tag k of x s))) 0)
  let e (o : OutputShares) := element (o .tagTest)
  let r := MoulinMajority.wide (← list 2 fun o => MoulinMajority.narrow (e o n))
  let s ← if late then (·.1.sum) <$> exchange { body := fun o => { sum := g1 o } } else pure s
  let l := element (← list 3 fun o => cat (8, 16) (MoulinMajority.narrow (tagKey (x o) - e o 0))
    (cat (8, 16) (MoulinMajority.narrow (combineBy r (shareBlock (x o)) - e o 1)) (more r o)))
  let y := MoulinMajority.wide (← list 4 fun o => MoulinMajority.narrow (l 0 * (l 1 + e o 1) + l 1 * e o 0 + (e o 2 + element s 0) - combineBy r (tagAt (x o)) - e o 4))
  let z ← list 5 fun o => MoulinMajority.narrow (y * e o 3 + (e o 5 + element s 1))
  require (MoulinMajority.wide z = 0)
def tagGap (ε : Kp) (c : ℕ → Kp) (r : Kp) : Kp := ε + ∑ b ∈ range 369, r ^ (b + 1) * c b
def FormedAfter : Prop :=
  (∀ (G : Setup) (t : Task G) i of n x s more g1, tagTestF false t i of n x s more g1 = tagTest t i of n x s more) ∧
  (∀ (c : ℕ → Kp) (r : Kp), ∃ ε, tagGap ε c r = 0) ∧
  ∀ (ε : Kp) (c : ℕ → Kp), (∃ b < 369, c b ≠ 0) → #(univ.filter fun r => tagGap ε c r = 0) ≤ 369

def fitSumB (blind : Bool) (n : ℕ × ℕ) (r : Kp × MoulinMajority.Kq) (v : Vals) : Vals := MoulinMajority.narrow ((if blind then MoulinMajority.wide (skip n v) else 0) +
  (∑ k ∈ range n.1, (v k).1 • r.1 ^ (k + 1), ∑ k ∈ range n.2, (v k).2 • r.2 ^ (k + 1)))
def handingF (blind : Bool) (t : Task G) (i : Party G) (key : KeyInfo) (ρ no : ℕ) : PostCommit G Unit := do
  let n := (5912, 2608); let first := ((t.receivers.sort (· ≤ ·)).take (2 * G.f ρ + 1)).toFinset
  let x (o : OutputShares) := if i ∈ t.parties then cut n (weightIn t.parties i • o .key + o .pad)
    else cat n 0 (cut (16, 32) (weightIn first i • triples o + o .pad))
  let (d, _) ← exchange { body := fun o => { sum := x o } }
  require (i ∈ t.receivers)
  let held (o : OutputShares) := cut n (o .keyMask + d.sum)
  tagTest t i key.keyNo 7 held (skip n d.sum) fun r o => fitSumB blind (5960, 2704) r (cat n (o .keyMask) (o .tagTest))
  storing t.receivers { key with runNo := no, committee := ρ } held
def NoBlind : Prop := fitSumB true = fitSum ∧
  (∀ (G : Setup) (t : Task G) i key ρ no, handingF true t i key ρ no = resharing t i key ρ no) ∧
  (∀ n r (v δ : Vals), ∃ b : Kp × MoulinMajority.Kq, fitSum n r (v + cut n δ + cat n 0 (MoulinMajority.narrow b)) = fitSum n r v) ∧
  ∀ (n : ℕ × ℕ) (r : Kp × MoulinMajority.Kq) (v : Vals) (d : Fp), 0 < n.1 → r.1 ≠ 0 → d ≠ 0 →
    fitSumB false n r (v + ofP (Pi.single 0 d)) ≠ fitSumB false n r v

def okF (more : Bool) (G : Setup) : Prop := (∀ j, 1 ≤ G.point j ∧ G.point j ≤ 128) ∧ ∀ ρ, StrictMonoOn G.point (G.members ρ) ∧
  #(G.members ρ ∩ G.corrupt) ≤ G.f ρ + (if more then 1 else 0) ∧
  (G.members ρ = ∅ ∨ (1 ≤ G.f ρ ∧ G.f ρ < G.threshold ρ) ∧ G.minBatch ρ ≤ #(G.members ρ) ∧ G.params ρ = .c32)
def TooMany : Prop := okF false = Setup.Ok ∧ (∃ G : Setup, okF true G ∧ ¬ G.Ok) ∧
  (∀ (G : Setup) ρ, okF true G → G.f ρ + 1 ≤ #(G.members ρ ∩ G.corrupt) → ∀ c c' : ℕ → Vals,
    (∀ j ∈ G.members ρ ∩ G.corrupt, curve (G.f ρ) c (G.point j) = curve (G.f ρ) c' (G.point j)) → c 0 = c' 0) ∧
  ∀ (G : Setup) ρ, G.Ok → ∃ c : ℕ → Vals, c 0 ≠ 0 ∧ ∀ j ∈ G.members ρ ∩ G.corrupt, curve (G.f ρ) c (G.point j) = 0

def Controls : Prop := OnePad ∧ NoFactor ∧ NoT34 ∧ BaseOnly ∧ SharedGuards ∧ FewSeats ∧ FormedAfter ∧ NoBlind ∧ TooMany
end MoulinHelped.Fast.Ablation

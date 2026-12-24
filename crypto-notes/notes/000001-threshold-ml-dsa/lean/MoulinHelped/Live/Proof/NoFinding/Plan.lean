import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Live.Faithful
import MoulinHelped.Proof.Blame.Plan
import MoulinHelped.Proof.Findings.Plan
import MoulinHelped.Proof.PostPlan
import MoulinHelped.Proof.Simulation.ShapeDigest
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {α β γ : Type} (g : Oracles) (D : Driver G)

def Says (s : FaithfulState G) (v : View G) (w : Party G → Response G) (s' : FaithfulState G) : Prop := (w, s') ∈ (fixed g (s.step D v)).support
def WpF : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α → St (later G g) → FaithfulState G →
    (α → St (later G g) → FaithfulState G → Prop) → Prop
  | .ret a, z, s, Q => Q a z s
  | .draw p k, z, s, Q => ∀ b ∈ p.support, WpF (k b) z s Q
  | .ask (.inl x) k, z, s, Q => ∀ r ∈ (step Task.plan (strict G g) x z).support, WpF (k r.1) r.2 s Q
  | .ask (.inr x) k, z, s, Q => ∀ w s', Says g D s x.2 w s' → WpF (k (D.act w s'.T s.key s.pool (s'.sum x.2 w))) z s' Q
def GivesF (p : Coordinator G α) (m : CoordRuns G) (z : St (later G g)) (s : FaithfulState G) (Q : α → CoordRuns G → St (later G g) → FaithfulState G → Prop) : Prop :=
  WpF g D (p m) z s fun r => Q r.1 r.2
variable (t : Task G)
def Gathered (v : View G) (s : FaithfulState G) (y : CorruptReply G × (Party G → Response G) × (Party G → ℕ × ℕ)) (s' : FaithfulState G) : Prop :=
  ∃ w, Says g D s { v with said := fun j => if j ∈ t.parties \ G.corrupt then y.2.1 j else .quiet } w s' ∧
    y.1 = D.act w s'.T s.key s.pool (s'.sum { v with said := fun j => if j ∈ t.parties \ G.corrupt then y.2.1 j else .quiet } w) ∧
    ∀ j ∈ G.corrupt, y.2.1 j = w j

def Opens : Prop := t.Ok ∧ t.receivers = ∅
def views (h : RoundLog G) : List (View G) := h.rounds.map (·.2)
structure Follows (s₀ : FaithfulState G) (h : RoundLog G) (s : FaithfulState G) : Prop where
  same : s = { s₀ with T := s.T, views := if h.rounds = [] then none else some (views h).dropLast }
  plain : ∀ y ∈ h.rounds, y.2.said = (fun _ => .quiet) ∧ ∀ j, (y.2.priv j).spoiled = ∅
  sent : ∀ n y, h.rounds[n]? = some y → ∀ j ∈ t.parties ∩ G.corrupt, ∃ f k, s.stepsAfter ((views h).take n) j = .send f k ∧
    y.1 j = f.body (s.holds ((views h).take n) j)
  named : ∀ y ∈ h.rounds[0]?, ∀ j, ∀ i ∈ G.corrupt, (y.2.priv j).named i = some (s.T j i, s.T i j)
  bound : ∀ y ∈ h.rounds[1]?, (h.streams = fun j i => (s.T j i, s.T i j)) ∧ ∀ j ∈ G.corrupt, y.2.dither j = h.dither j
  drawn : ∀ y ∈ h.rounds[2]?, #y.2.broadcast.audited = t.audits ∧ y.2.broadcast.audited ⊆ range t.candidates
def shows (h : RoundLog G) (c : Party G → ℕ) (w : World G) (s : FaithfulState G) (j : Party G) : Response G :=
  if j ∈ G.corrupt then .disclosed (fun i => (s.T j i, s.T i j)) (h.dither j) else w.runs[c j]?.elim .quiet fun a => .disclosed (w.own a).streams a.own.2
def CleanRule : Prop := ∀ (G : Setup) (t : Task G) h c m (w : World G) (s₀ s : FaithfulState G), G.Ok → Fitting (G := G) Task.plan → Opens t →
  w.Sane Task.plan → s₀.t = t → Tied t h c m w → Follows t s₀ h s → 3 ≤ h.rounds.length → h.Clean t (shows h c w s)
def EarlyRule : Prop := ∀ (G : Setup) g (D : Driver G) (t : Task G) key i m z (s₀ : FaithfulState G), G.Ok → Fitting (G := G) Task.plan →
  Opens t → i ∈ t.holders → Reached g z → s₀.phase = .early i → s₀.t = t → s₀.views = none →
  GivesF g D (coordBeforeCommit t key (t.plan.party t i) {} {} 0) m z s₀ fun y m' z' s => match y with
    | .inl y => t.Batch → m'.missed ⊆ G.corrupt → y = {} ∧ ∃ T l, s = FaithfulState.batchOver { s₀ with T := T, views := l } (some {})
    | .inr (κ, h, c) => Tied t h c m' z'.1 ∧ (t.plan.party t i).after h.gots = .done κ ∧ Follows t s₀ h s

def LinedOn (o : Party G → OutputShares) : Prop := ∃ c : ℕ → OutputShares, ∀ j ∈ t.parties, ∀ x, x ≠ .pad → x ≠ .wideMask → o j x = curve t.f c (G.point j) x
theorem LinedOn.part {t : Task G} {o o' : Party G → OutputShares} (ho : LinedOn t o) (e : ∀ j ∈ t.parties, ∀ x ≠ Output.part, o' j x = o j x) :
    LinedOn t fun j => Function.update (o' j) .part 0 := by
  obtain ⟨c, hc⟩ := ho
  refine ⟨fun k => Function.update (c k) .part 0, fun j hj x h1 h2 => ?_⟩
  by_cases hx : x = .part
  · subst hx; simp [curve, Finset.sum_apply]
  · have := hc j hj x h1 h2
    simp only [curve, Finset.sum_apply, Pi.smul_apply, Function.update_of_ne hx, e j hj x hx] at this ⊢
    exact this
variable (i : Party G) (o : Party G → OutputShares)
def AlikeA (fin : β → (Party G → PostCommit G γ) → Prop) (keep : Bool) : PostCommit G β → (Party G → PostCommit G γ) → Option Vals → Prop
  | .ask x k, q, due => AlikeA fin keep (k (x.at g)) q due
  | .send s k, q, due => s.echo ⊆ t.parties ∧ ∃ (s' : Party G → Outgoing G OutputShares) (k' : Party G → Broadcast G → (Party G → Vals) → PostCommit G γ),
      (∀ j ∈ t.parties, (q j).run g = .send (s' j) (k' j) ∧ Shaped t s (s' j) j ((s' j).body (o j))) ∧
      ∀ b, (∀ j ∈ t.parties, b j = (s' j).body (o j)) → (∀ j ∈ t.parties, ∀ d ∈ due, shownAt s b j = codeword t.f d (G.point j)) ∧
      (tested t s b).isSome ∧ ∀ a f, tested t s b = some f → s.echo ≠ ∅ → let v := formReply t s.spread a b {}
        AlikeA fin keep (k v.broadcast (hubEntries s v i)) (fun j => k' j v.broadcast (hubEntries s v j)) (if keep ∧ s.spread then some (f 0) else none)
  | .done b, q, _ => fin b q
  | .fail, _, _ => True
def keyRest (j : Party G) (rid : Dig) (no of : ℕ) (r : Broadcast G) : PostCommit G Unit := afterReply { broadcast := r } j (keygenFinish t j rid no of)
def LoadAlike : Prop := ∀ (G : Setup) g (t : Task G) i o key word told, G.Ok → t.Ok → t.receivers = ∅ → LinedOn t o →
  AlikeA g t i o (fun p q => ∀ j ∈ t.parties, (q j).run g = .done (some p)) true (openMaskedKey t i key word told)
    (fun j => some <$> openMaskedKey t j key word told) none
def SignAlike : Prop := ∀ (G : Setup) g (t : Task G) i o p ts m, G.Ok → t.Ok → t.receivers = ∅ → LinedOn t (fun j => Function.update (o j) .part 0) →
  AlikeA g t i o (fun _ _ => False) true (signing t i p ts m) (fun j => (fun _ => (none : Option ReadyBatch)) <$> signing t j p ts m) none
def KeyAlike : Prop := ∀ (G : Setup) g (t : Task G) i o rid r (no of : Party G → ℕ), G.Ok → t.Ok → t.receivers = ∅ → LinedOn t o →
  AlikeA g t i o (fun _ q => ∃ rho T share u, ∀ j ∈ t.parties,
      q j = (fun _ => (none : Option ReadyBatch)) <$> storing t.parties ⟨no j, of j, t.committee, rho, T⟩ share ∧ share (o j) = curve t.f u (G.point j))
    false (keyTests t i rid r) (fun j => (fun _ => none) <$> keyRest t j rid (no j) (of j) r) none

def AtPass (p : ∀ (G : Setup) (g : Oracles) (t : Task G) (i : Party G) (h : RoundLog G) (c : Party G → ℕ) (κ : PrepResult G) (m : CoordRuns G),
    St (later G g) → FaithfulState G → Prop) : Prop :=
  ∀ G g t i h c κ m z s₀ s, G.Ok → Fitting (G := G) Task.plan → Opens t → i ∈ t.holders → Reached g z → s₀.t = t → Tied t h c m z.1 →
    (t.plan.party t i).after h.gots = .done κ → Follows t s₀ h s → p G g t i h c κ m z s
def LoadDoor : Prop := AtPass fun G g t i h c κ m z s => ∀ S key K u, t = .batch S key K →
  (∀ j ∈ t.parties ∩ G.corrupt, s.share j = curve t.f u (G.point j)) →
  let q (j : Party G) := some <$> openMaskedKey t.afterCommit j key (h.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word)) κ.revealed
  ∃ o d, d.task = t.afterCommit ∧ Door t.afterCommit g o d key u h.last (fun j => move (.reply (c j) h.last.broadcast (h.last.priv j))) true false c none True q m z t.parties ∧
    LinedOn t.afterCommit o ∧ (s.commit (views h) i).2 = q i ∧ ∀ j ∈ t.afterCommit.parties ∩ G.corrupt, s.commit (views h) j = (o j, q j)
def KeyDoor : Prop := AtPass fun G g t i h c _ m z s => ∀ ρ, t = .keygen ρ → let rid := h.rounds.head?.elim 0 (·.2.broadcast.sid)
  (s.commit (views h) i).2 = (fun _ => none) <$> keygenFinish t i rid 0 0 ∧ ∃ no of, ∃ d : Transcript G, d.task = t ∧
    Gives (strict G g) (gather t h.last false fun j => move (.reply (c j) h.last.broadcast (h.last.priv j))) m z fun y m' z' =>
      z'.2.2 = true ∨ ∃ o said, Heard t false y said m' ∧ LinedOn t o ∧
        (∀ j ∈ t.parties ∩ G.corrupt, s.commit (views h) j = (o j, (fun _ => none) <$> keygenFinish t j rid 0 0)) ∧ ∀ j ∈ t.parties \ G.corrupt,
          Blames t j (said j) ∨ Settled o d j (y.2.2 j).2 ((fun _ => none) <$> keygenFinish t j rid no of) (said j) m' z'.2.1
end MoulinHelped.Live

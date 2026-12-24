import MoulinHelped.Fallback.Proof.Same
import MoulinHelped.Witness.PhaseBesideCoordinator.Late
/-! Steps of the coordinator that keeps the rounds, along one run. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.Beside
open Classical Finset Function MoulinHelped MoulinHelped.Witness MoulinHelped.Witness.More Shared.Games Moulin.Proof Common Fallback
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk Under)
open MoulinHelped.Packed.CoordinatorWitness.Run (formed_lateView walk_afterH)
variable {G : Setup} {g : Oracles} {B : Cheaters G} {α β : Type}
abbrev Seen (G : Setup) (β : Type) := Finding G ⊕ Option β × (Party G → ℕ) × List (RoundSeen G)
def roundOf (b : Party G → Message G) (v : View G) (lists : Bool) (F : ℕ → Vals) : RoundSeen G := ⟨b, v, if lists then some F else none⟩
def push (r : RoundSeen G) (y : Seen G β) : Seen G β := y.map id fun q => (q.1, q.2.1, r :: q.2.2)
theorem goes_of_map {p : Coordinator G α} {f : α → β} {m m' s s' b} (h : Goes g B (f <$> p) m s b m' s') : ∃ a, f a = b ∧ Goes g B p m s a m' s' := by
  unfold Goes Under at h
  rw [StateT.run_map, map_eq_pure_bind, Moulin.Engine.Bridge.fserve_bind] at h
  obtain ⟨⟨⟨a, m₁⟩, s₁⟩, u, v⟩ := Moulin.Base.Four.Wit.Walk.Walk.split h
  cases v
  exact ⟨a, rfl, u⟩
theorem seen_fly {β : Type} (t : Task G) (i : Party G) {S : Finset (Party G)} {s : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G β}
    {v : View G} {x : Party G → Coordinator G (Response G)} {new opens : Bool} {c : Party G → ℕ} {due : Option Vals} {m m₁ m₂ : CoordRuns G}
    {σ σ₁ σ₂ : B.σ × GameState G} {a : CorruptReply G} {w : Party G → Response G} {at' : Party G → ℕ × ℕ} {y : Seen G β}
    (hg : More.Goes g B (gather t v opens x) m σ (a, w, at') m₁ σ₁) (hw : ∀ j ∈ t.parties, ∃ b, w j = .sent b)
    (hdue : ∀ j ∈ t.sortedParties, ∀ d ∈ due, (if s.spread ∨ s.echo = ∅ then (w j).body.toCoordinator else (w j).body.entry j) = codeword t.f d (G.point j))
    {f : ℕ → Vals} (hf : (if s.lists ∨ s.echo = ∅ then fit G.point t.parties t.f (fun j => if s.spread ∨ s.echo = ∅ then (w j).body.toCoordinator
      else (w j).body.entry j) else some 0) = some f) (he : s.echo ≠ ∅)
    (next : More.Goes g B (seenAfterCommit t i S (k (formReply t s.spread a (fun j => (w j).body) {}).broadcast (if s.spread then
        ((formReply t s.spread a (fun j => (w j).body) {}).priv i).received false else (formReply t s.spread a (fun j => (w j).body) {}).broadcast.list))
      (formReply t s.spread a (fun j => (w j).body) {})
      (fun j => move (.online (.next ((if new then fun j => (at' j).2 else c) j) (formReply t s.spread a (fun j => (w j).body) {}).broadcast
        ((formReply t s.spread a (fun j => (w j).body) {}).priv j)))) false false (if new then fun j => (at' j).2 else c)
      (if s.spread then f 0 else none)) m₁ σ₁ y m₂ σ₂) :
    More.Goes g B (seenAfterCommit t i S (.send s k) v x new opens c due) m σ
      (push (roundOf (fun j => (w j).body) (formReply t s.spread a (fun j => (w j).body) {}) s.lists f) y) m₂ σ₂ := by
  rw [seenAfterCommit]
  refine hg.bind ?_
  dsimp only
  refine Goes.neg (taken_sent t hw _ (fun _ => rfl) S) ?_
  have hn : (t.sortedParties.filter fun j => ∃ d ∈ due, (if s.spread ∨ s.echo = ∅ then (w j).body.toCoordinator else (w j).body.entry j) ≠
      codeword t.f d (G.point j)) = [] :=
    List.filter_eq_nil_iff.2 fun j hj => by simpa using fun d hd => hdue j hj d hd
  simp only [hn, ne_eq, not_true_eq_false, if_false]
  rw [hf]
  simp only [he, if_false]
  exact next.bind (More.Goes.pure _ _ _)
variable (t : Task G) (i : Party G) {S : Finset (Party G)} {v : View G} {x : Party G → Coordinator G (Response G)} {new opens : Bool} {c : Party G → ℕ}
  {due : Option Vals} {m m₁ : CoordRuns G} {σ σ₁ : B.σ × GameState G} {Φ : Seen G β → B.σ × GameState G → Prop}
theorem seen_served (p : PostCommit G β) (h : Can g B (seenAfterCommit t i S (servedW g p).2 v x new opens c due) m σ Φ) :
    Can g B (seenAfterCommit t i S p v x new opens c due) m σ Φ := by
  induction p with
  | ask z k ih =>
    rw [seenAfterCommit]
    exact Can.bind ⟨_, _, _, goes_oracles (walk_of (by rw [fixed_serve]; exact (PMF.mem_support_pure_iff _ _).2 rfl)) _ _, ih (z.at g) h⟩
  | _ => exact h
variable {φ : β → Option ReadyBatch} {p : PostCommit G β} {q : Party G → PostCommit G (Option ReadyBatch)} {own : Party G → OutputShares} {a : CorruptReply G} {w : Party G → Response G}
  {at' : Party G → ℕ × ℕ} {f : Party G → Outgoing G OutputShares} {k : Party G → Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)}
theorem seen_step (hC : G.corrupt = ∅) (hp : φ <$> (servedW g p).2 = q i) (hq : ∀ j, q j = .send (f j) (k j))
    (hw : ∀ j, w j = .sent ((f j).body (own j))) (sp : (f i).spread = true ↔ lateSpread univ q) (he : (f i).echo ≠ ∅)
    (hg : Goes g B (gather t v opens x) m σ (a, w, at') m₁ σ₁) {pts : Party G → Vals}
    (hpts : ∀ j, pts j = if (f i).spread then ((f j).body (own j)).toCoordinator else ((f j).body (own j)).entry j)
    (hdue : ∀ d ∈ due, ∀ j, pts j = codeword t.f d (G.point j)) {F : ℕ → Vals}
    (hf : (if (f i).lists then fit G.point t.parties t.f pts else some 0) = some F)
    (next : ∀ (p' : PostCommit G β) (v' : View G), v'.broadcast = (lateView t univ own q).broadcast → (∀ j, v'.priv j = (lateView t univ own q).priv j) →
      φ <$> (servedW g p').2 = (servedW g (k i (lateView t univ own q).broadcast (lateGot t univ own q i))).2 →
      Can g B (seenAfterCommit t i S p' v' (fun j => move (.online (.next ((if new then fun j => (at' j).2 else c) j) v'.broadcast (v'.priv j)))) false false
        (if new then fun j => (at' j).2 else c) (if (f i).spread then F 0 else none)) m₁ σ₁
        fun y σ => Φ (push (roundOf (fun j => (f j).body (own j)) v' (f i).lists F) y) σ) :
    Can g B (seenAfterCommit t i S p v x new opens c due) m σ Φ := by
  refine seen_served t i p ?_
  obtain ⟨k', e, hk⟩ := map_fly (hp.trans (hq i))
  have hv := formed_lateView hC t univ own q w (fun j _ => ⟨_, _, hq j, hw j⟩) (fun j h => (h (mem_univ j)).elim) a
    (sp := (f i).spread) (by rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact sp)
  have hp' (j) : (if (f i).spread ∨ (f i).echo = ∅ then (w j).body.toCoordinator else (w j).body.entry j) = pts j := by
    simp only [hpts, hw, he, or_false, Response.body]
  obtain ⟨y, m₂, σ₂, go, fin⟩ := next (k' (lateView t univ own q).broadcast (lateGot t univ own q i)) _ hv.1 hv.2 (by rw [hk, served_map])
  have hb : (fun j => (w j).body) = fun j => (f j).body (own j) := funext fun j => by rw [hw j]; rfl
  rw [← hb] at fin
  refine ⟨_, m₂, σ₂, e ▸ seen_fly t i hg (fun j _ => ⟨_, hw j⟩) (fun j _ d hd => (hp' j).trans (hdue d hd j)) (f := F)
    (by rw [funext hp', ← hf]; simp only [he, or_false]) he ?_, fin⟩
  rw [← got_eq t univ own sp i, ← hv.1, ← hv.2 i] at go
  exact go
theorem seen_end (hp : φ <$> (servedW g p).2 = q i) (hq : ∀ j, q j = .send (f j) (k j)) (hw : ∀ j, w j = .sent ((f j).body (own j)))
    (he : (f i).echo = ∅) (hg : Goes g B (gather t v opens x) m σ (a, w, at') m₁ σ₁) {F : ℕ → Vals}
    (hf : fit G.point t.parties t.f (fun j => ((f j).body (own j)).toCoordinator) = some F) (fin : Φ (.inr (none, c, [⟨fun j => (f j).body (own j), v, some F⟩])) σ₁) :
    Can g B (seenAfterCommit t i S p v x false opens c none) m σ Φ := by
  refine seen_served t i p ?_
  obtain ⟨k', e, -⟩ := map_fly (hp.trans (hq i))
  refine ⟨_, m₁, σ₁, ?_, fin⟩
  rw [e, seenAfterCommit]
  refine hg.bind ?_
  dsimp only
  refine Goes.neg (taken_sent t (fun j _ => ⟨_, hw j⟩) _ (fun _ => rfl) S) ?_
  simp only [he, or_true, if_true, hw, Response.body, hf]
  rw [if_neg (by simp)]
  exact Goes.pure _ _ _
theorem five_lists (g : Oracles) (t : Task G) (i : Party G) (p : ReadyBatch) (ts m mu) (γ0 γ1 γ2 γ3 : Broadcast G × (Party G → Vals)) {c1 c2 c3}
    (h1 : fit G.point t.parties t.f γ1.2 = some c1) (h2 : fit G.point t.parties t.f γ2.2 = some c2) (hlive : liveW g t p ts mu c2 ≠ [])
    (h3 : fit G.point t.parties t.f γ3.2 = some c3) :
    ∃ f k, (walkLogW g (waveQ t i p ts m mu) [γ0, γ1, γ2, γ3]).2 = .send f k ∧ f.lists = decide (i ∈ t.parties) := by
  have hc := hlive
  unfold liveW pickW wOf at hc
  simp only [walkLogW, servedW, waveQ, signing, openBatched, listing, openChecked, exchange, fitted, ask,
    PartySteps.bind_eq, PartySteps.bind, Functor.map, Function.comp_apply, h1, h2, h3, Option.elim, waveLate_pure, require, if_pos hc]
  exact ⟨_, _, rfl, rfl⟩
end MoulinHelped.Witness.Beside

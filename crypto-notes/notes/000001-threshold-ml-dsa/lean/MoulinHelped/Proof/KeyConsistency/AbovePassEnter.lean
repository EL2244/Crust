import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Model.Steps
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

def State.bump (δ : ℕ → Party G → OutputShares) (s : State G) : State G :=
  { s with runs := s.runs.map fun a => { a with own := (a.own.1, a.own.2 + δ a.own.1 a.party) } }
def OmOnly (δ : ℕ → Party G → OutputShares) : Prop := ∀ no j x, x ≠ Output.seedCoin → δ no j x = 0

theorem OmOnly.eq {δ : ℕ → Party G → OutputShares} (h : OmOnly δ) (no : ℕ) (j : Party G) : δ no j = Pi.single .seedCoin (δ no j .seedCoin) := by
  funext x; by_cases hx : x = .seedCoin
  · subst hx; simp
  · rw [h no j x hx, Pi.single_eq_of_ne hx]

theorem settle_fly_bump {δ : ℕ → Party G → OutputShares} (hδ : OmOnly δ) (c : ℕ) (f : Outgoing G OutputShares)
    (k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)) (hf : ∀ o v, f.body (o + Pi.single .seedCoin v) = f.body o)
    (s : State G) : State.settle realHooks c (.send f k) (s.bump δ) = (fun r => (r.1, r.2.bump δ)) <$> State.settle realHooks c (.send f k) s := by
  have hb : ∀ no j o, f.body (o + δ no j) = f.body o := fun no j o => by rw [hδ.eq no j, hf]
  rcases h : s.runs[c]? with _ | a
  · simp [State.settle, State.bump, h, List.getElem?_map]
  · simp [State.settle, State.bump, h, List.getElem?_map, realHooks, hb, Run.send]

theorem settle_bump_of {δ : ℕ → Party G → OutputShares} (hδ : OmOnly δ) (c : ℕ) (p : PostCommit G (Option ReadyBatch))
    (hp : ∃ f k, p = .send f k ∧ ∀ o v, f.body (o + Pi.single .seedCoin v) = f.body o) (s : State G) :
    State.settle realHooks c p (s.bump δ) = (fun r => (r.1, r.2.bump δ)) <$> State.settle realHooks c p s := by
  obtain ⟨f, k, rfl, hf⟩ := hp
  exact settle_fly_bump hδ c f k hf s

theorem keying_fly (t : Task G) (i : Party G) (rid : Dig) (no of : ℕ) : ∃ f k,
    ((fun _ => none) <$> keygenFinish t i rid no of : PostCommit G (Option ReadyBatch)) = .send f k ∧ f.echo = ∅ ∧
      ∀ o v, f.body (o + Pi.single .seedCoin v) = f.body o := ⟨_, _, rfl, rfl, fun o v => by
    have hm : movedValues (o + Pi.single Output.seedCoin v) = movedValues o := by funext k; simp [movedValues]
    have ht : tagRelations (o + Pi.single Output.seedCoin v) = tagRelations o := by simp [tagRelations, keyWithMasks, triples]
    simp [hm, ht]⟩
theorem loading_fly (t : Task G) (i : Party G) (key : KeyInfo) (word : Vals) (told : ℕ → Option (ℕ → Moulin.Fp)) : ∃ f k,
    (some <$> openMaskedKey t i key word told : PostCommit G (Option ReadyBatch)) = .send f k ∧
      ∀ o v, f.body (o + Pi.single .seedCoin v) = f.body o := ⟨_, _, rfl, fun o v => by simp⟩
theorem handing_fly (t : Task G) (i : Party G) (key : KeyInfo) (ρ no : ℕ) : ∃ f k,
    ((fun _ => none) <$> resharing t i key ρ no : PostCommit G (Option ReadyBatch)) = .send f k ∧ f.echo = ∅ ∧
      ∀ o v, f.body (o + Pi.single .seedCoin v) = f.body o := ⟨_, _, rfl, rfl, fun o v => by
    have ht : triples (o + Pi.single Output.seedCoin v) = triples o := by simp [triples]
    simp [ht]⟩

theorem bump_push (δ : ℕ → Party G → OutputShares) (s : State G) (j : Party G) (d : Transcript G) (no : ℕ) (o : OutputShares) :
    (⟨(s.bump δ).runs ++ [⟨j, d, (no, o + δ no j), [], none, none⟩], (s.bump δ).tags, (s.bump δ).stored,
      (s.bump δ).reports, (s.bump δ).sessions, (s.bump δ).attemptsSpent, (s.bump δ).fast⟩ : State G) =
    State.bump δ ⟨s.runs ++ [⟨j, d, (no, o), [], none, none⟩], s.tags, s.stored, s.reports, s.sessions, s.attemptsSpent, s.fast⟩ := by
  simp [State.bump]

theorem enter_bump {δ : ℕ → Party G → OutputShares} (hδ : OmOnly δ) (e : Entry G) (s : State G)
    (hz : ∀ S key ρ, e.transcript.task = .reshare S key ρ → δ e.runNo e.party = 0) :
    State.enter realHooks { e with out := e.out + δ e.runNo e.party } (s.bump δ) =
      (fun r => (r.1, r.2.bump δ)) <$> State.enter realHooks e s := by
  have len : (s.bump δ).runs.length = s.runs.length := by simp [State.bump]
  have sh : (s.bump δ).share = s.share := rfl
  rcases ht : e.transcript.task with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
  · simp only [State.enter, ht, len, bind_map_left]
    rw [_root_.map_bind]
    congr 1; funext w
    rw [add_right_comm e.out (δ e.runNo e.party) (Pi.single Output.wideMask w)]
    exact (congrArg _ (bump_push δ s e.party e.transcript e.runNo _)).trans (settle_bump_of hδ _ _ (let ⟨f, k, e, _, b⟩ := keying_fly (G := G) ..; ⟨f, k, e, b⟩) _)
  · simp only [State.enter, ht, len, pure_bind, sh]
    have hup : update (e.out + δ e.runNo e.party) Output.key (cut (2944, 1280) ((s.share (Task.batch S key K) e.party).getD 0)) =
        update e.out Output.key (cut (2944, 1280) ((s.share (Task.batch S key K) e.party).getD 0)) + δ e.runNo e.party := by
      funext y
      by_cases hy : y = .key
      · subst hy; simp [hδ e.runNo e.party .key (by intro h; cases h)]
      · simp [hy]
    rw [hup]
    exact (congrArg _ (bump_push δ s e.party e.transcript e.runNo _)).trans (settle_bump_of hδ _ _ (loading_fly ..) _)
  · simp only [State.enter, ht, hz S key ρ ht, add_zero, len, pure_bind, sh]
    have h0 := hz S key ρ ht
    refine (congrArg _ ?_).trans (settle_bump_of hδ _ _ (let ⟨f, k, e, _, b⟩ := handing_fly (G := G) ..; ⟨f, k, e, b⟩) _)
    simp [State.bump, h0]

theorem settle_fly_tags (c : ℕ) (f : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)) (s : State G) :
    ∃ y : Response G × State G, State.settle realHooks c (.send f k) s = pure y ∧
      (y.2.tags = s.tags ∨ ∃ a ∈ s.runs[c]?, y.2.tags = (a.party, a.transcript, (f.body a.own.2).entry) :: s.tags ∧ a.party ∈ f.echo) := by
  rcases h : s.runs[c]? with _ | a
  · exact ⟨(.quiet, s), by simp [State.settle, h], .inl rfl⟩
  · refine ⟨_, by simp [State.settle, h, realHooks]; rfl, ?_⟩
    by_cases he : a.party ∈ f.echo
    · exact .inr ⟨a, rfl, by simp [Run.send, he], he⟩
    · exact .inl (by simp [Run.send, he])

theorem leaves_fixed' (g : Oracles) {β : Type} {P : β → Prop} {p : X β} (h : Leaves P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) a hb
  | ask z k ih => intro a ha; exact ih _ (h _) a ha

theorem settle_fly_leaves (c : ℕ) (f : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)) (S : State G)
    (P : Response G × State G → Prop) (h : ∀ y : Response G × State G, (y.2.tags = S.tags ∨ ∃ a ∈ S.runs[c]?,
      y.2.tags = (a.party, a.transcript, (f.body a.own.2).entry) :: S.tags ∧ a.party ∈ f.echo) → P y) :
    Leaves P (State.settle realHooks c (.send f k) S) := by
  obtain ⟨y, hy, t⟩ := settle_fly_tags c f k S
  rw [hy]; exact h y t

theorem enter_leaves (e : Entry G) (s : State G) : Leaves (fun r : Response G × State G => r.2.tags = s.tags ∨
    (e.transcript.task matches .batch .. ∧ ∃ τ, r.2.tags = τ :: s.tags ∧ τ.2.1 = e.transcript)) (State.enter realHooks e s) := by
  rcases ht : e.transcript.task with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
  · simp only [State.enter, ht]
    obtain ⟨f, k, ep, echo, -⟩ := keying_fly (G := G) (.keygen ρ) e.party (e.transcript.reply 1).sid e.runNo e.keyNo
    refine leaves_bind (P := fun x => x.2 = .send f k) (leaves_map _ fun w => ep) fun x hx => ?_
    rw [hx]
    obtain ⟨y, hy, tags⟩ := settle_fly_tags (G := G) s.runs.length f k
      { s with runs := s.runs ++ [⟨e.party, e.transcript, (e.runNo, x.1), [], none, none⟩] }
    rw [hy]
    rcases tags with t | ⟨a, -, -, ha⟩
    · exact .inl t
    · simp [echo] at ha
  · simp only [State.enter, ht, pure_bind]
    obtain ⟨f, k, ep, -⟩ := loading_fly (G := G) (.batch S key K) e.party key (e.transcript.reply 4).word e.revealed
    rw [ep]
    obtain ⟨y, hy, tags⟩ := settle_fly_tags (G := G) s.runs.length f k
      { s with runs := s.runs ++ [⟨e.party, e.transcript, (e.runNo, update e.out .key (cut (2944, 1280) ((s.share (.batch S key K) e.party).getD 0))),
        [], none, none⟩] }
    rw [hy]
    rcases tags with t | ⟨a, ha, t, -⟩
    · exact .inl t
    · simp at ha
      exact .inr ⟨by simp, _, t, by rw [← ha]⟩
  · simp only [State.enter, ht, pure_bind]
    obtain ⟨f, k, ep, echo, -⟩ := handing_fly (G := G) (.reshare S key ρ) e.party key ρ e.runNo
    rw [ep]
    refine settle_fly_leaves _ _ _ _ _ fun y tags => ?_
    rcases tags with t | ⟨a, -, -, ha⟩
    · exact .inl t
    · simp [echo] at ha
end MoulinHelped

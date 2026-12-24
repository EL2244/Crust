import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinHelped.Proof.PostPut
import MoulinHelped.Witness.Runs.WaveEnds
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares)

def walkLogW {β : Type} : PostCommit G β → List (Broadcast G × (Party G → Vals)) → List Ask × PostCommit G β
  | p, [] => servedW g p
  | p, (r, l) :: γ => match (servedW g p).2 with
    | .send _ k => walkLogW (k r l) γ
    | q => ([], q)

def heardAtW (q₀ : Party G → PostCommit G (Option ReadyBatch)) (m : ℕ) (j : Party G) : Broadcast G × (Party G → Vals) :=
  ((lateView t S own (lqW g t S own q₀ m)).broadcast, lateGot t S own (lqW g t S own q₀ m) j)

theorem walkLogW_append {β : Type} : ∀ (p : PostCommit G β) (γ : List (Broadcast G × (Party G → Vals))) (r : Broadcast G)
    (l : Party G → Vals), walkLogW g p (γ ++ [(r, l)]) = match (walkLogW g p γ).2 with
      | .send _ k => servedW g (k r l)
      | q => ([], q)
  | p, [], r, l => by simp only [walkLogW, List.nil_append]
  | p, (r', l') :: γ, r, l => by
    simp only [walkLogW, List.cons_append]
    split
    · exact walkLogW_append _ γ r l
    · rename_i h; simp

theorem lateAtW_walk (q₀ : Party G → PostCommit G (Option ReadyBatch)) (j : Party G) : ∀ n,
    lateAtW g t S own q₀ n j = walkLogW g (q₀ j) ((List.range n).map fun m => heardAtW g t S own q₀ m j)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, walkLogW_append, ← lateAtW_walk q₀ j n]
    simp only [lateAtW, heardAtW]
    cases (lateAtW g t S own q₀ n j).2 <;> rfl

def WaveAt (g : Oracles) (own : Party (trio 1) → ℕ × OutputShares) (p : Party (trio 1) → ReadyBatch) (D₀ : Transcript (trio 1)) : Prop :=
  ∃ (ts : List ℕ) (m : Bytes), ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ 3 * ts.length ≤ 32 ∧ (∀ j, ∀ τ ∈ ts, (p j).image τ ≠ none) ∧
    ∀ n ≤ 5, ∀ j, lqW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ ts m) n j ≠ .fail

theorem waveLate_pure {O Q : Type} {R : Q → Type} {α : Type} (a : α) : (pure a : PartySteps G O Q R α) = .done a := rfl

theorem wave_one_fly (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m mu : Bytes) (γ0 : Broadcast G × (Party G → Vals)) :
    ∃ f k, (walkLogW g (waveQ t i p ts m mu) [γ0]).2 = .send f k ∧ f.spread = true := by
  simp only [walkLogW, servedW, waveQ, signing, openBatched, exchange, ask, PartySteps.bind_eq, PartySteps.bind, Functor.map,
    waveLate_pure]
  exact ⟨_, _, rfl, rfl⟩

def wOf (ts : List ℕ) (c : ℕ → Vals) : Vals := cut (0, 1536 * ts.length) fun k => c (k % (t.f + 1)) (k / (t.f + 1))
def pickW (p : ReadyBatch) (ts : List ℕ) (mu : Bytes) (c : ℕ → Vals) : ℕ → Option Pick :=
  (Ask.offsets t.row p.A mu fun τ => (ts.idxOf? τ).map fun n => enc' 14 fun k =>
    (wOf t ts c (1536 * n + k)).2 + (if τ ∈ ts then (p.image τ).getD 0 else 0) k).at g
def liveW (p : ReadyBatch) (ts : List ℕ) (mu : Bytes) (c : ℕ → Vals) : List ℕ :=
  ts.filter fun τ => (pickW g t p ts mu c τ).map (·.c) ≠ none
def takenW (p : ReadyBatch) (ts : List ℕ) (mu : Bytes) (c : ℕ → Vals) (c4 : ℕ → Vals) : List ℕ :=
  (liveW g t p ts mu c).filter fun τ => (c4 0 ((liveW g t p ts mu c).idxOf τ)).1 = 1

theorem wave_walk_two (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m mu : Bytes) (γ0 γ1 : Broadcast G × (Party G → Vals))
    {c1 : ℕ → Vals} (h1 : fit G.point t.parties t.f γ1.2 = some c1) :
    ∃ f k, (walkLogW g (waveQ t i p ts m mu) [γ0, γ1]).2 = .send f k := by
  simp only [walkLogW, servedW, waveQ, signing, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
    PartySteps.bind, Functor.map, h1, Option.elim, waveLate_pure]
  exact ⟨_, _, rfl⟩

theorem wave_walk_three (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m mu : Bytes) (γ0 γ1 γ2 : Broadcast G × (Party G → Vals))
    {c1 c2 : ℕ → Vals} (h1 : fit G.point t.parties t.f γ1.2 = some c1) (h2 : fit G.point t.parties t.f γ2.2 = some c2)
    (hlive : liveW g t p ts mu c2 ≠ []) :
    ∃ f k, (walkLogW g (waveQ t i p ts m mu) [γ0, γ1, γ2]).2 = .send f k := by
  have hc := hlive
  unfold liveW pickW wOf at hc
  simp only [walkLogW, servedW, waveQ, signing, openBatched, listing, openChecked, exchange, fitted, ask,
    PartySteps.bind_eq, PartySteps.bind, Functor.map, Function.comp_apply, h1, h2, Option.elim, waveLate_pure, require, if_pos hc]
  exact ⟨_, _, rfl⟩

theorem wave_walk_four (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m mu : Bytes) (γ0 γ1 γ2 γ3 : Broadcast G × (Party G → Vals))
    {c1 c2 c3 : ℕ → Vals} (h1 : fit G.point t.parties t.f γ1.2 = some c1) (h2 : fit G.point t.parties t.f γ2.2 = some c2)
    (hlive : liveW g t p ts mu c2 ≠ []) (h3 : fit G.point t.parties t.f γ3.2 = some c3) :
    ∃ f k, (walkLogW g (waveQ t i p ts m mu) [γ0, γ1, γ2, γ3]).2 = .send f k := by
  have hc := hlive
  unfold liveW pickW wOf at hc
  simp only [walkLogW, servedW, waveQ, signing, openBatched, listing, openChecked, exchange, fitted, ask,
    PartySteps.bind_eq, PartySteps.bind, Functor.map, Function.comp_apply, h1, h2, h3, Option.elim, waveLate_pure, require,
    if_pos hc]
  exact ⟨_, _, rfl⟩

theorem wave_walk_five (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m mu : Bytes) (γ0 γ1 γ2 γ3 γ4 : Broadcast G × (Party G → Vals))
    {c1 c2 c3 c4 : ℕ → Vals} (h1 : fit G.point t.parties t.f γ1.2 = some c1) (h2 : fit G.point t.parties t.f γ2.2 = some c2)
    (hlive : liveW g t p ts mu c2 ≠ []) (h3 : fit G.point t.parties t.f γ3.2 = some c3)
    (h4 : fit G.point t.parties t.f γ4.2 = some c4) (htaken : takenW g t p ts mu c2 c4 ≠ []) :
    ∃ f k, (walkLogW g (waveQ t i p ts m mu) [γ0, γ1, γ2, γ3, γ4]).2 = .send f k := by
  have hc := hlive
  unfold liveW pickW wOf at hc
  have hd := htaken
  unfold takenW liveW pickW wOf at hd
  simp only [walkLogW, servedW, waveQ, signing, openBatched, listing, openChecked, exchange, fitted, ask,
    PartySteps.bind_eq, PartySteps.bind, Functor.map, Function.comp_apply, h1, h2, h3, h4, Option.elim, waveLate_pure, require,
    if_pos hc, if_pos hd]
  exact ⟨_, _, rfl⟩

def WaveGo (g : Oracles) (own : Party (trio 1) → ℕ × OutputShares) (p : Party (trio 1) → ReadyBatch) (D₀ : Transcript (trio 1)) (ts : List ℕ)
    (m : Bytes) (j : Party (trio 1)) : Prop :=
  ∃ c1 c2 c3 c4 : ℕ → Vals,
    fit (trio 1).point D₀.task.parties D₀.task.f (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ ts m) 1 j).2 = some c1 ∧
    fit (trio 1).point D₀.task.parties D₀.task.f (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ ts m) 2 j).2 = some c2 ∧
    liveW g D₀.task (p j) ts (muAt g (p j) m) c2 ≠ [] ∧
    fit (trio 1).point D₀.task.parties D₀.task.f (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ ts m) 3 j).2 = some c3 ∧
    fit (trio 1).point D₀.task.parties D₀.task.f (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ ts m) 4 j).2 = some c4 ∧
    takenW g D₀.task (p j) ts (muAt g (p j) m) c2 c4 ≠ []

theorem wave_nofail_of (g : Oracles) (own : Party (trio 1) → ℕ × OutputShares) (p : Party (trio 1) → ReadyBatch) (D₀ : Transcript (trio 1))
    (ts : List ℕ) (m : Bytes) (hgo : ∀ j, WaveGo g own p D₀ ts m j) :
    ∀ n ≤ 5, ∀ j, lqW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ ts m) n j ≠ .fail := by
  intro n hn j
  obtain ⟨c1, c2, c3, c4, h1, h2, hl, h3, h4, ht⟩ := hgo j
  show (lateAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ ts m) n j).2 ≠ .fail
  rw [lateAtW_walk]
  interval_cases n
  · obtain ⟨f, k, hf, -, -⟩ := waveQ₀_fly g p D₀ ts m j
    intro h
    simp only [List.range_zero, List.map_nil, walkLogW] at h
    rw [hf] at h; cases h
  · obtain ⟨f, k, hf, -⟩ := wave_one_fly g D₀.task j (p j) ts m (muAt g (p j) m)
      (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ ts m) 0 j)
    intro h; have := hf.symm.trans h; cases this
  · obtain ⟨f, k, hf⟩ := wave_walk_two g D₀.task j (p j) ts m (muAt g (p j) m)
      (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ ts m) 0 j) _ h1
    intro h; have := hf.symm.trans h; cases this
  · obtain ⟨f, k, hf⟩ := wave_walk_three g D₀.task j (p j) ts m (muAt g (p j) m)
      (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ ts m) 0 j) _ _ h1 h2 hl
    intro h; have := hf.symm.trans h; cases this
  · obtain ⟨f, k, hf⟩ := wave_walk_four g D₀.task j (p j) ts m (muAt g (p j) m)
      (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ ts m) 0 j) _ _ _ h1 h2 hl h3
    intro h; have := hf.symm.trans h; cases this
  · obtain ⟨f, k, hf⟩ := wave_walk_five g D₀.task j (p j) ts m (muAt g (p j) m)
      (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ ts m) 0 j) _ _ _ _ h1 h2 hl h3 h4 ht
    intro h; have := hf.symm.trans h; cases this

end MoulinHelped.Witness

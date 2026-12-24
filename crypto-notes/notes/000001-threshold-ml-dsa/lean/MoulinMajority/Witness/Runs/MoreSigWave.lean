import MoulinMajority.Witness.Runs.BatchNfRun
import MoulinMajority.Witness.Runs.HandNfZ
import MoulinMajority.Witness.Runs.MoreSigWaves
import MoulinMajority.Witness.Runs.MoreSpec
import MoulinMajority.Witness.Runs.RestWavePick
import MoulinMajority.Witness.Runs.SignsTie
import MoulinMajority.Witness.Runs.WaveCalm2
import MoulinMajority.Witness.Runs.WaveSign
noncomputable section
namespace MoulinMajority.Witness.More
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (t : Task G)

section walks
variable (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m mu : Bytes) (γ0 γ1 γ2 γ3 γ4 : Broadcast G × (Party G → Vals))
  {c1 c2 c3 c4 : ℕ → Vals}

theorem wave_two_step : ∃ f k, (walkLogW g (waveQ t i p ts m mu) [γ0]).2 = .send f k ∧ f.step = .w p.A (p.on ts) ∧
    ∀ o, (f.body o).toCoordinator = cut (0, 1536 * ts.length) (signW p.A ts o) := by
  simp only [walkLogW, servedW, waveQ, signing, openBatched, exchange, ask, PartySteps.bind_eq, PartySteps.bind, Functor.map,
    waveLate_pure]
  exact ⟨_, _, rfl, rfl, fun _ => rfl⟩

theorem wave_sends_six (h1 : fit G.point t.parties t.f γ1.2 = some c1) (h2 : fit G.point t.parties t.f γ2.2 = some c2)
    (hlive : liveW g t p ts mu c2 ≠ []) (h3 : fit G.point t.parties t.f γ3.2 = some c3)
    (h4 : fit G.point t.parties t.f γ4.2 = some c4) (htaken : takenW g t p ts mu c2 c4 ≠ []) :
    ∃ f k, (walkLogW g (waveQ t i p ts m mu) [γ0, γ1, γ2, γ3, γ4]).2 = .send f k ∧ ∀ o, (f.body o).toCoordinator =
      ofQ (byAttempt (takenW g t p ts mu c2 c4) 1280 fun τ => Moulin.Engine.nth (signZ (chalW g t p ts mu c2) o τ)) := by
  have hc := hlive
  unfold liveW pickW wOf at hc
  have hd := htaken
  unfold takenW liveW pickW wOf at hd
  simp only [walkLogW, servedW, waveQ, signing, openBatched, listing, openChecked, exchange, fitted, ask,
    PartySteps.bind_eq, PartySteps.bind, Functor.map, Function.comp_apply, h1, h2, h3, h4, Option.elim, waveLate_pure, require,
    if_pos hc, if_pos hd]
  exact ⟨_, _, rfl, fun _ => rfl⟩
end walks

theorem ofQ_byTry_zero {l : List ℕ} {n : ℕ} {x : ℕ → ℕ → Fq} (h : ∀ τ ∈ l, x τ = 0) : ofQ (byAttempt l n x) = 0 := by
  funext k
  refine Prod.ext rfl ?_
  show byAttempt l n x k = 0
  unfold byAttempt
  cases e : l[k / n]? with
  | none => rfl
  | some τ => rw [Option.elim_some, h τ (List.mem_of_getElem? e)]; rfl

theorem signW_zero {o : OutputShares} (h : ∀ k, (o (.nonce 0) k).2 = 0) : signW 0 [0] o = 0 := by
  refine ofQ_byTry_zero fun τ hτ => ?_
  obtain rfl := List.mem_singleton.1 hτ
  have e : imageOf 0 (fun k => (o (.nonce 0) k).2) = 0 := by
    rw [imageOf, Chain.app_zero, zero_add]; funext k; exact h _
  rw [e, nth_zero']

theorem signZ_zero {c : ℕ → Option Shared.Gauss.Chal} (hc : c 0 = some 0) {o : OutputShares} (h : ∀ k, (o (.nonce 0) k).2 = 0) :
    signZ c o 0 = 0 := by
  funext k
  simp only [signZ, hc, Option.getD_some, h, Chain.scale_left, Pi.zero_apply, add_zero]

variable (S : Finset (Party G)) (own : Party G → OutputShares) (no : Party G → ℕ) (D₀ : Transcript G) (q₀ : Party G → PostCommit G (Option ReadyBatch))

theorem lrunW_second (j : Party G) {f : Outgoing G OutputShares} {k} (hf : lqW g t S own q₀ 1 j = .send f k) : ∀ n,
    (∀ m ≤ n + 1, ∃ f k, lqW g t S own q₀ m j = .send f k) →
    (lrunW g t S own no D₀ q₀ (n + 1) j).log.reverse[1]? = some (f, f.body (own j))
  | 0, h => by
    obtain ⟨f₀, k₀, h₀⟩ := h 0 (by omega)
    simp [lrunW, hf, h₀, settleRun]
  | n + 1, h => by
    obtain ⟨f', k', h'⟩ := h (n + 2) le_rfl
    have ih := lrunW_second j hf n fun m hm => h m (by omega)
    have hl := lrunW_log g t S own no D₀ q₀ j (n + 1) fun m hm => h m (by omega)
    rw [lrunW, h']
    simp only [settleRun, List.reverse_cons]
    rw [List.getElem?_append_left (by rw [List.length_reverse, hl]; omega), ih]

theorem wave_waved (hH : ∀ y, g (Ora.h y) = Chain.full) (own : Party (trio 1) → ℕ × OutputShares) (p : Party (trio 1) → ReadyBatch)
    (D₀ : Transcript (trio 1)) (m : Bytes) (hold : D₀.task.parties = univ) (hA : ∀ j, (p j).A = 0) {img : ℕ → Vec 6 Fq}
    (himg : ∀ j, (p j).on [0] = img) (hnx : ∀ j k, ((own j).2 (.nonce 0) k).2 = 0) (hgo : ∀ j, WaveGo g own p D₀ [0] m j)
    (w : World (trio 1)) (s : State (trio 1)) (b : Bool) (base : ℕ)
    (hruns : ∀ j : Party (trio 1), ∃ a, a.party = j ∧ a.transcript = D₀ ∧ a.own = own j ∧
      s.runs[base + j.val]? = some (waveRun a (p j) [0] m (muAt g (p j) m)))
    (htags : ∀ j : Party (trio 1), (j, waveDg D₀ [0] m, (0 : Party (trio 1) → Vals)) ∈ s.tags) :
    ∃ xs s', PathN g (w, (s, b)) xs (w, (s', b)) ∧ KeepsW s s' ∧
      ∀ j, Waved s' (waveDg D₀ [0] m) 0 img (fun _ => 0) (fun _ => 0) j := by
  have hnf := wave_nofail_of g own p D₀ [0] m hgo
  have hq : ∀ j, EveryL (Calm1L D₀.task) AnyAsk (waveQ₀ g p D₀ [0] m j) := fun j => (waveQ_facts D₀.task j (p j) [0] m _).1
  have hk : ∀ j, Kinds (waveKinds D₀.task) (waveQ₀ g p D₀ [0] m j) := fun j => (waveQ_facts D₀.task j (p j) [0] m _).2
  have hlen : (waveKinds D₀.task).length = 6 := rfl
  have hfly : ∀ n ≤ 5, ∀ j, ∃ f k, lqW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) n j = .send f k :=
    fun n hn j => fly_of_nofailW D₀.task g _ _ _ hq hk univ (by rw [hlen]; omega) j (hnf n hn j)
  have hcalm := lcalm_ofW D₀.task g (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 5 hq
    (fun n hn j _ => by rw [hold]; exact hfly n hn.le j)
    (fun n _ i _ j _ _ _ _ _ hi hj => align_ofW D₀.task g _ _ _ hq hk _ n i j hi hj)
  rw [hold] at hcalm
  have hlq0 : ∀ j, lqW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 0 j = waveQ₀ g p D₀ [0] m j ∧
      (lateAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 0 j).1 = [] := by
    intro j
    obtain ⟨f, k, hf, -, -⟩ := waveQ₀_fly g p D₀ [0] m j
    simp only [lqW, lateAtW, hf]; exact ⟨rfl, rfl⟩
  have h0 : LHalfW g D₀.task univ (fun j => (own j).2) (fun j => (own j).1) (waveDg D₀ [0] m) (waveQ₀ g p D₀ [0] m)
      (fun j => base + j.val) 0 ∅ s := by
    refine ⟨fun j _ => ?_, fun i _ m' hm f k hf hie => ?_, fun i _ m' hm key sh h => ?_, fun i _ m' hm key h => ?_⟩
    · obtain ⟨a, h1, h2, h3, h4⟩ := hruns j
      simp only [notMem_empty, if_false]
      rw [h4]
      congr 1
      simp only [waveRun, lrunW, (hlq0 j).1, waveQ₀, h1, h2, h3, waveDg]
    · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      obtain ⟨f', k', hf', -, hen⟩ := waveQ₀_fly g p D₀ [0] m i
      rw [(hlq0 i).1, hf'] at hf; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hf
      have : (f'.body (own i).2).entry = 0 := hen _
      rw [this]; exact htags i
    · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      rw [(hlq0 i).2] at h; simp at h
    · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      rw [(hlq0 i).2] at h; simp at h
  obtain ⟨xs, s', hp, hs', hkeep⟩ := late_roundsN' g D₀.task univ (fun j => (own j).2) (fun j => (own j).1) (waveDg D₀ [0] m)
    (waveQ₀ g p D₀ [0] m) rfl (fun j => base + j.val) (fun i _ j _ h => Fin.ext (by simpa using h)) hcalm w b 5 0 s le_rfl h0
  refine ⟨xs, s', hp, hkeep, fun j => ?_⟩
  have hr := hs'.runs j (mem_univ _)
  simp only [notMem_empty, if_false, zero_add] at hr
  obtain ⟨hseat, -, hdg⟩ := lrunW_seat g D₀.task univ (fun j => (own j).2) (fun j => (own j).1) (waveDg D₀ [0] m)
    (waveQ₀ g p D₀ [0] m) 5 j
  obtain ⟨c1, c2, c3, c4, h1, h2, hl, h3, h4, ht⟩ := hgo j
  obtain ⟨f₁, k₁, e₁, hstep, hb₁⟩ := wave_two_step g D₀.task j (p j) [0] m (muAt g (p j) m)
    (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 0 j)
  obtain ⟨f₅, k₅, e₅, hb₅⟩ := wave_sends_six g D₀.task j (p j) [0] m (muAt g (p j) m)
    (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 0 j) _ _ _ _ h1 h2 hl h3 h4 ht
  have q₁ := (lqW_walk g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 1 j).trans e₁
  have q₅ := (lqW_walk g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 5 j).trans e₅
  refine ⟨_, List.mem_of_getElem? hr, hseat, by rw [hdg, DlW_t], by rw [hdg]; exact DlW_suffix g _ _ _ _ _ 5,
    lrunW_log g D₀.task univ _ _ _ _ j 5 fun n hn => hfly n hn j,
    ⟨_, lrunW_second g D₀.task univ _ _ _ _ j q₁ 4 fun n hn => hfly n hn j, by rw [hstep, hA, himg], ?_⟩,
    _, (lrunW_fly g D₀.task univ _ _ _ _ q₅).2, ?_⟩
  · rw [curve_zero_vals, hb₁, hA, signW_zero (hnx j)]
    funext k; simp [cut]
  · rw [curve_zero_vals, hb₅]
    refine ofQ_byTry_zero fun τ hτ => ?_
    unfold takenW at hτ
    rw [liveW_zero D₀.task hH] at hτ
    obtain rfl := List.mem_singleton.1 (List.mem_of_mem_filter hτ)
    rw [signZ_zero (chalW_zero D₀.task hH _ _ _) (hnx j), nth_zero']
end MoulinMajority.Witness.More

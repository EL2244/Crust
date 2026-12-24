import MoulinMajority.Witness.Runs.Load
import MoulinMajority.Witness.Runs.ReadyAll
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}
variable (t : Task G) (g : Oracles) (own : Party G → OutputShares) (q₀ : Party G → PostCommit G (Option ReadyBatch))

theorem lcalm_ofQ (M : ℕ) (hq : ∀ j, EveryL (Calm1L t) Served (q₀ j))
    (hfly : ∀ n < M, ∀ j ∈ t.parties, ∃ f k, lq g t t.parties own q₀ n j = .send f k)
    (halign : ∀ n < M, ∀ i ∈ t.parties, ∀ j ∈ t.parties, ∀ fi ki fj kj, lq g t t.parties own q₀ n i = .send fi ki →
      lq g t t.parties own q₀ n j = .send fj kj → fi.echo = fj.echo ∧ fi.spread = fj.spread) :
    LCalm g t t.parties own q₀ M := by
  have hc1 : ∀ n j f k, lq g t t.parties own q₀ n j = .send f k → Calm1L t f := by
    intro n j f k h
    have := (lateAt_everyQ t g t.parties own q₀ hq n j).1
    rw [h] at this; exact this.1
  have hiff : ∀ n < M, ∀ j ∈ t.parties, ∀ f k, lq g t t.parties own q₀ n j = .send f k →
      (f.spread = true ↔ lateSpread t.parties (lq g t t.parties own q₀ n)) := by
    intro n hn j hj f k h
    refine ⟨fun hs => ⟨j, hj, f, k, h, hs⟩, fun ⟨j', hj', m, k', h', hs'⟩ => ?_⟩
    rw [← (halign n hn j' hj' j hj m k' f k h' h).2]; exact hs'
  refine ⟨fun n hn j hj => ?_, fun n hn i hi j hj fi ki fj kj h1 h2 => (halign n hn i hi j hj fi ki fj kj h1 h2).1,
    fun n hn i hi f k hf j hj => ?_, fun n _ j _ x k => (lateAt_everyQ t g t.parties own q₀ hq n j).2 x k⟩
  · obtain ⟨f, k, h⟩ := hfly n hn j hj
    exact ⟨f, k, h, (hc1 n j f k h).1, hiff n hn j hj f k h⟩
  · have hC1 := hc1 n i f k hf
    by_cases hsp : lateSpread t.parties (lq g t t.parties own q₀ n)
    · have hs : f.spread = true := (hiff n hn i hi f k hf).2 hsp
      rw [hC1.2.1 hs (own i) j hj]
      simp only [lateGot, if_pos hsp, lateView, honest, formReply, hf]
      simp [hsp]
    · have hs : f.spread = false := by
        cases h : f.spread
        · rfl
        · exact absurd ((hiff n hn i hi f k hf).1 h) hsp
      rw [hC1.2.2 hs (own i) j i]
      simp only [lateGot, if_neg hsp, lateView, honest, formReply, hf]
      simp [hsp, hi]

theorem align_ofQ (ks : List (Finset (Party G) × Bool)) (hq : ∀ j, EveryL (Calm1L t) Served (q₀ j))
    (hk : ∀ j, Kinds ks (q₀ j)) (S : Finset (Party G)) (n : ℕ) (i j : Party G) {fi fj : Outgoing G OutputShares}
    {ki kj : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)}
    (hi : lq g t S own q₀ n i = .send fi ki) (hj : lq g t S own q₀ n j = .send fj kj) :
    fi.echo = fj.echo ∧ fi.spread = fj.spread := by
  have h1 := kinds_lqQ t g S own q₀ ks hq hk n i
  have h2 := kinds_lqQ t g S own q₀ ks hq hk n j
  rw [hi] at h1; rw [hj] at h2
  obtain ⟨e, s, ks₁, hks, he, hs, -⟩ := h1
  obtain ⟨e', s', ks₂, hks', he', hs', -⟩ := h2
  rw [hks] at hks'
  obtain ⟨⟨rfl, rfl⟩, -⟩ := List.cons.inj hks'
  exact ⟨he.trans he'.symm, hs.trans hs'.symm⟩

theorem fly_of_nofailQ (ks : List (Finset (Party G) × Bool)) (hq : ∀ j, EveryL (Calm1L t) Served (q₀ j))
    (hk : ∀ j, Kinds ks (q₀ j)) (S : Finset (Party G)) {n : ℕ} (hn : n < ks.length) (j : Party G)
    (hf : lq g t S own q₀ n j ≠ .fail) : ∃ f k, lq g t S own q₀ n j = .send f k := by
  have hK := kinds_lqQ t g S own q₀ ks hq hk n j
  have hna := (lateAt_everyQ t g S own q₀ hq n j).2
  cases h : lq g t S own q₀ n j with
  | send f k => exact ⟨f, k, rfl⟩
  | done b =>
    rw [h] at hK
    have : (ks.drop n).length = 0 := by rw [show ks.drop n = [] from hK]; rfl
    simp at this; omega
  | fail => exact absurd h hf
  | ask x k => exact absurd h (hna x k)

theorem done_of_nofailQ (ks : List (Finset (Party G) × Bool)) (hq : ∀ j, EveryL (Calm1L t) Served (q₀ j))
    (hk : ∀ j, Kinds ks (q₀ j)) (hd : ∀ j, Dones (fun b => ∃ p, b = some p) (q₀ j)) (S : Finset (Party G)) (j : Party G)
    (hf : lq g t S own q₀ ks.length j ≠ .fail) : ∃ p, lq g t S own q₀ ks.length j = .done (some p) := by
  have hK := kinds_lqQ t g S own q₀ ks hq hk ks.length j
  have hna := (lateAt_everyQ t g S own q₀ hq ks.length j).2
  have hD := dones_lq t g S own q₀ hd ks.length j
  rw [List.drop_length] at hK
  cases h : lq g t S own q₀ ks.length j with
  | send f k => rw [h] at hK; obtain ⟨_, _, _, h', -⟩ := hK; cases h'
  | done b => rw [h] at hD; obtain ⟨p, rfl⟩ := hD; exact ⟨p, rfl⟩
  | fail => exact absurd h hf
  | ask x k => exact absurd h (hna x k)

theorem batch_late_of {g : Oracles} {key : KeyInfo} {T : Table (trio 1)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 1)} {N : ℕ}
    {κ : Party (trio 1) → PrepResult (trio 1)} {P : List (SessionId (trio 1) × (Party (trio 1) → OutputShares))} {s₀ : State (trio 1)}
    (hnf : ∀ n ≤ 2, ∀ j, lq g (tb key) univ (keepB T δ r univ key 4 P (N - 1) κ s₀)
      (fun j => batchQ (tb key) key (D (tb key) T δ r N) (κ j).revealed j) n j ≠ .fail) :
    BatchLate g key T δ r N κ P s₀ 2 := by
  have hold : (tb key).parties = univ := rfl
  have hq : ∀ j, EveryL (Calm1L (tb key)) Served (batchQ (tb key) key (D (tb key) T δ r N) (κ j).revealed j) :=
    fun j => EveryL.map _ (everyL_loading _ j _ _ _)
  have hk : ∀ j, Kinds [((tb key).parties, true), ((tb key).parties, false)] (batchQ (tb key) key (D (tb key) T δ r N) (κ j).revealed j) :=
    fun j => Kinds.map _ (kinds_loading _ j _ _ _)
  have hd : ∀ j, Dones (fun b => ∃ p, b = some p) (batchQ (tb key) key (D (tb key) T δ r N) (κ j).revealed j) :=
    fun j => Dones.map some (fun a => ⟨a, rfl⟩) _
  refine ⟨?_, fun j => done_of_nofailQ (tb key) g _ _ _ hq hk hd univ j (hnf 2 le_rfl j)⟩
  have hc := lcalm_ofQ (tb key) g (keepB T δ r univ key 4 P (N - 1) κ s₀)
    (fun j => batchQ (tb key) key (D (tb key) T δ r N) (κ j).revealed j) 2 hq
    (fun n hn j _ => fly_of_nofailQ (tb key) g _ _ _ hq hk _ (by simpa using hn) j (hnf n hn.le j))
    (fun n _ i _ j _ _ _ _ _ hi hj => align_ofQ (tb key) g _ _ _ hq hk _ n i j hi hj)
  rw [hold] at hc
  exact hc
end MoulinMajority.Witness

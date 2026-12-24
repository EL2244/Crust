import MoulinHelped.Witness.Runs.LateMove
import MoulinHelped.Witness.Runs.WaveHalf
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (no : Party G → ℕ)
  (D₀ : Transcript G) (q₀ : Party G → PostCommit G (Option ReadyBatch))

theorem late_takeW (hC : G.corrupt = ∅) {N n : ℕ} (hn : n < N) (hcalm : LCalmW g t S own q₀ N) (d : Party G → ℕ)
    {D' : Finset (Party G)} {s : State G} (hs : LHalfW g t S own no D₀ q₀ d n D' s) {j : Party G} (hj : j ∈ S)
    {f : Outgoing G OutputShares} {k : Broadcast G → (Party G → MoulinMajority.Vals) → PostCommit G (Option ReadyBatch)} (hf : lqW g t S own q₀ n j = .send f k) :
    (lrunW g t S own no D₀ q₀ n j).take s.tags (fun _ => False) (lateView t S own (lqW g t S own q₀ n)).broadcast
      ((lateView t S own (lqW g t S own q₀ n)).priv j) =
      some (.inr (k (lateView t S own (lqW g t S own q₀ n)).broadcast (lateGot t S own (lqW g t S own q₀ n) j))) := by
  obtain ⟨f', k', hf', hsub, hspr⟩ := hcalm.fly n hn j hj
  rw [hf] at hf'; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hf'
  obtain ⟨hwait, hhead⟩ := lrunW_fly g t S own no D₀ q₀ hf
  obtain ⟨hseat, -, hdg⟩ := lrunW_seat g t S own no D₀ q₀ n j
  rw [← got_eq t S own hspr j]
  refine take_ok' _ _ _ _ _ hwait hhead (fun _ => ?_) (lateView_bad t S own hC _ j) fun i hi _ => ⟨id, ?_⟩
  · rw [hseat, got_eq t S own hspr j, hcalm.entry n hn j hj f k hf j hj]
  · have hiS : i ∈ S := hsub (mem_of_mem_erase hi)
    obtain ⟨fi, ki, hfi, -, -⟩ := hcalm.fly n hn i hiS
    have hie : i ∈ fi.echo := by rw [hcalm.echo n hn i hiS j hj fi ki f k hfi hf]; exact mem_of_mem_erase hi
    refine ⟨_, hs.tags i hiS n (by split_ifs <;> omega) fi ki hfi hie, rfl, hdg.symm, ?_⟩
    dsimp only
    rw [hseat, hcalm.entry n hn i hiS fi ki hfi j hj, got_eq t S own hspr j]

theorem lhalfW_of (d : Party G → ℕ) {n : ℕ} {D' : Finset (Party G)} {s s' : State G} (hs : LHalfW g t S own no D₀ q₀ d n D' s)
    {j : Party G} (hjD : j ∉ D') (hrun : s'.runs[d j]? = some (lrunW g t S own no D₀ q₀ (n + 1) j))
    (hother : ∀ i ∈ S, i ≠ j → s'.runs[d i]? = s.runs[d i]?) (htags : ∀ x ∈ s.tags, x ∈ s'.tags)
    (htagj : ∀ f k, lqW g t S own q₀ (n + 1) j = .send f k → j ∈ f.echo → (j, DlW g t S own D₀ q₀ (n + 1), (f.body (own j)).entry) ∈ s'.tags)
    (hrecs : ∀ x ∈ s.stored, x ∈ s'.stored) (hrecj : ∀ key sh, Ask.store key sh ∈ (lateAtW g t S own q₀ (n + 1) j).1 → (j, key, sh (own j)) ∈ s'.stored)
    (hreps : ∀ x ∈ s.reports, x ∈ s'.reports) (hrepj : ∀ key, Ask.report key ∈ (lateAtW g t S own q₀ (n + 1) j).1 → (j, key) ∈ s'.reports) :
    LHalfW g t S own no D₀ q₀ d n (insert j D') s' := by
  have stage : ∀ i ∈ S, ∀ m, m ≤ (if i ∈ insert j D' then n + 1 else n) → (i = j ∧ m = n + 1) ∨ m ≤ (if i ∈ D' then n + 1 else n) := by
    intro i _ m hm
    by_cases hij : i = j
    · subst hij
      by_cases hm' : m = n + 1
      · exact .inl ⟨rfl, hm'⟩
      · right; rw [if_neg hjD]; rw [if_pos (mem_insert_self _ _)] at hm; omega
    · right; simpa [mem_insert, hij] using hm
  refine ⟨fun i hi => ?_, fun i hi m hm f k hf hie => ?_, fun i hi m hm key sh hmem => ?_, fun i hi m hm key hmem => ?_⟩
  · by_cases hij : i = j
    · subst hij; simpa using hrun
    · rw [hother i hi hij, hs.runs i hi]; simp [hij]
  · rcases stage i hi m hm with ⟨rfl, rfl⟩ | h
    · exact htagj f k hf hie
    · exact htags _ (hs.tags i hi m h f k hf hie)
  · rcases stage i hi m hm with ⟨rfl, rfl⟩ | h
    · exact hrecj key sh hmem
    · exact hrecs _ (hs.recs i hi m h key sh hmem)
  · rcases stage i hi m hm with ⟨rfl, rfl⟩ | h
    · exact hrepj key hmem
    · exact hreps _ (hs.reports i hi m h key hmem)

theorem late_halfW (hC : G.corrupt = ∅) (d : Party G → ℕ) (hdi : Set.InjOn d S) {N n : ℕ} (hn : n < N) (hcalm : LCalmW g t S own q₀ N)
    {D' : Finset (Party G)} {s : State G} (hs : LHalfW g t S own no D₀ q₀ d n D' s) {j : Party G} (hj : j ∈ S) (hjD : j ∉ D') :
    ∃ said s', fixed g (State.answer realHooks (.next (d j) (lateView t S own (lqW g t S own q₀ n)).broadcast
      ((lateView t S own (lqW g t S own q₀ n)).priv j)) s) = PMF.pure (said, s') ∧ LHalfW g t S own no D₀ q₀ d n (insert j D') s' ∧
      (∀ x ∈ s.tags, x ∈ s'.tags) ∧ (∀ x ∈ s.sessions, x ∈ s'.sessions) ∧ (∀ x ∈ s.stored, x ∈ s'.stored) ∧
      (∀ x ∈ s.reports, x ∈ s'.reports) := by
  have hc := hs.runs j hj; rw [if_neg hjD] at hc
  obtain ⟨f, k, hf, -, -⟩ := hcalm.fly n hn j hj
  have htake := late_takeW g t S own no D₀ q₀ hC hn hcalm d hs hj hf
  rw [late_oneW g s (d j) _ hc _ _ htake]
  have hla : lateAtW g t S own q₀ (n + 1) j = servedW g (k (lateView t S own (lqW g t S own q₀ n)).broadcast
      (lateGot t S own (lqW g t S own q₀ n) j)) := by
    show (match (lateAtW g t S own q₀ n j).2 with
      | .send _ k => servedW g (k (lateView t S own fun i => (lateAtW g t S own q₀ n i).2).broadcast
          (lateGot t S own (fun i => (lateAtW g t S own q₀ n i).2) j))
      | p => ([], p)) = _
    rw [show (lateAtW g t S own q₀ n j).2 = .send f k from hf]; rfl
  rw [← hla]
  have hlt : d j < s.runs.length := by rcases List.getElem?_eq_some_iff.1 hc with ⟨h, -⟩; exact h
  obtain ⟨hseat, -, hdg⟩ := lrunW_seat g t S own no D₀ q₀ n j
  have hown := lrunW_own g t S own no D₀ q₀ (show lqW g t S own q₀ n j = .send f k from hf)
  have hrec : lateHeard (lrunW g t S own no D₀ q₀ n j) (lateView t S own (lqW g t S own q₀ n)).broadcast =
      { lrunW g t S own no D₀ q₀ n j with wait := none, transcript := DlW g t S own D₀ q₀ (n + 1) } := by
    simp only [lateHeard, hdg, DlW_t]; rfl
  have hl1 : lrunW g t S own no D₀ q₀ (n + 1) j = settleRun (lateHeard (lrunW g t S own no D₀ q₀ n j)
      (lateView t S own (lqW g t S own q₀ n)).broadcast) (lateAtW g t S own q₀ (n + 1) j).2 := by rw [hrec]; rfl
  have hs' := (lateHeard (lrunW g t S own no D₀ q₀ n j) (lateView t S own (lqW g t S own q₀ n)).broadcast).party
  have hsa : (lateHeard (lrunW g t S own no D₀ q₀ n j) (lateView t S own (lqW g t S own q₀ n)).broadcast).party = j ∧
      (lateHeard (lrunW g t S own no D₀ q₀ n j) (lateView t S own (lqW g t S own q₀ n)).broadcast).own = (no j, own j) := ⟨hseat, hown⟩
  obtain ⟨hr₂, ht₂⟩ := loggedW_runs g { s with runs := s.runs.set (d j) (lateHeard (lrunW g t S own no D₀ q₀ n j)
    (lateView t S own (lqW g t S own q₀ n)).broadcast) } (lateHeard (lrunW g t S own no D₀ q₀ n j) (lateView t S own (lqW g t S own q₀ n)).broadcast)
    (lateAtW g t S own q₀ (n + 1) j).1
  obtain ⟨hrecs₂, hrecj₂, hreps₂, hrepj₂, hwav₂⟩ := loggedW_recs g (lateHeard (lrunW g t S own no D₀ q₀ n j) (lateView t S own
    (lqW g t S own q₀ n)).broadcast) (lateAtW g t S own q₀ (n + 1) j).1 { s with runs := s.runs.set (d j) (lateHeard
    (lrunW g t S own no D₀ q₀ n j) (lateView t S own (lqW g t S own q₀ n)).broadcast) }
  rw [hsa.1, hsa.2] at hrecj₂; rw [hsa.1] at hrepj₂
  replace hrecj₂ : ∀ key sh, Ask.store key sh ∈ (lateAtW g t S own q₀ (n + 1) j).1 → (j, key, sh (own j)) ∈ _ :=
    fun key sh h => hrecj₂ key sh h
  have hne : ∀ i ∈ S, i ≠ j → d j ≠ d i := fun i hi hij h => hij (hdi hi hj h.symm)
  cases hq : (lateAtW g t S own q₀ (n + 1) j).2 with
  | send f' k' =>
    rw [late_fly g _ (d j) (lateHeard (lrunW g t S own no D₀ q₀ n j) (lateView t S own (lqW g t S own q₀ n)).broadcast)
      (by rw [hr₂]; simp [List.getElem?_set_self hlt]) f' k']
    refine ⟨_, _, rfl, lhalfW_of g t S own no D₀ q₀ d hs hjD ?_ ?_ ?_ ?_ hrecs₂ hrecj₂ hreps₂ hrepj₂,
      fun x hx => by simp only [Run.send, ht₂]; split_ifs <;> simp [hx], fun x hx => hwav₂ x hx, fun x hx => hrecs₂ x hx,
      fun x hx => hreps₂ x hx⟩
    · rw [hl1, hq]; simp only [hr₂, List.set_set, List.getElem?_set_self (by simpa using hlt)]; rfl
    · intro i hi hij; simp only [hr₂, List.set_set, List.getElem?_set_ne (hne i hi hij)]
    · intro x hx; simp only [Run.send, ht₂]; split_ifs <;> simp [hx]
    · intro f k hf hie
      have : lqW g t S own q₀ (n + 1) j = .send f' k' := hq
      rw [this] at hf; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hf
      simp only [Run.send, hsa.1, hsa.2, if_pos hie, ht₂]
      rw [hrec]; exact List.mem_cons_self
  | done b =>
    rw [late_done]
    refine ⟨_, _, rfl, lhalfW_of g t S own no D₀ q₀ d hs hjD ?_ ?_ (by simpa [ht₂] using fun x hx => hx) (fun f k hf => ?_)
      hrecs₂ hrecj₂ hreps₂ hrepj₂, fun x hx => by simpa [ht₂] using hx, fun x hx => hwav₂ x hx, fun x hx => hrecs₂ x hx,
      fun x hx => hreps₂ x hx⟩
    · rw [hl1, hq]; simp only [hr₂, List.getElem?_modify, List.getElem?_set_self (by simpa using hlt), if_true, Option.map_some]; rfl
    · intro i hi hij; simp only [hr₂, List.getElem?_modify, List.getElem?_set_ne (hne i hi hij), if_neg (hne i hi hij)]
      rw [hs.runs i hi]; simp
    · have : lqW g t S own q₀ (n + 1) j = .done b := hq
      rw [this] at hf; cases hf
  | fail =>
    refine ⟨_, _, rfl, lhalfW_of g t S own no D₀ q₀ d hs hjD ?_ ?_ (by simpa [ht₂] using fun x hx => hx) (fun f k hf => ?_)
      hrecs₂ hrecj₂ hreps₂ hrepj₂, fun x hx => by simpa [ht₂] using hx, fun x hx => hwav₂ x hx, fun x hx => hrecs₂ x hx,
      fun x hx => hreps₂ x hx⟩
    · rw [hl1, hq]; simp only [hr₂, List.getElem?_set_self (by simpa using hlt)]; rfl
    · intro i hi hij; simp only [hr₂, List.getElem?_set_ne (hne i hi hij)]
    · have : lqW g t S own q₀ (n + 1) j = .fail := hq
      rw [this] at hf; cases hf
  | ask x k => exact absurd hq (hcalm.noask (n + 1) hn j hj x k)
end MoulinHelped.Witness

import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.PostPut
import MoulinMajority.Witness.Runs.CorruptLate
import MoulinMajority.Witness.Runs.LateRounds
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (no : Party G → ℕ)
  (D₀ : Transcript G) (q₀ : Party G → PostCommit G (Option ReadyBatch))

structure LCalmX (N : ℕ) : Prop where
  fly : ∀ n < N, ∀ j ∈ S, ∃ f k, lq g t S own q₀ n j = .send f k ∧ f.echo ⊆ S ∪ G.corrupt ∧
    (f.spread = true ↔ lateSpread S (lq g t S own q₀ n))
  echo : ∀ n < N, ∀ i ∈ S, ∀ j ∈ S, ∀ fi ki fj kj, lq g t S own q₀ n i = .send fi ki → lq g t S own q₀ n j = .send fj kj →
    fi.echo = fj.echo
  entry : ∀ n < N, ∀ i ∈ S, ∀ f k, lq g t S own q₀ n i = .send f k → ∀ j ∈ S,
    (f.body (own i)).entry j = lateGot t S own (lq g t S own q₀ n) j i
  noask : ∀ n ≤ N, ∀ j ∈ S, ∀ x k, lq g t S own q₀ n j ≠ .ask x k

theorem late_takeX {N n : ℕ} (hn : n < N) (hcalm : LCalmX g t S own q₀ N) (d : Party G → ℕ)
    {D' : Finset (Party G)} {s : State G} (hs : LHalf g t S own no D₀ q₀ d n D' s) {j : Party G} (hj : j ∈ S)
    {f : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)} (hf : lq g t S own q₀ n j = .send f k) :
    (lrun g t S own no D₀ q₀ n j).take s.tags (fun _ => False) (lateView t S own (lq g t S own q₀ n)).broadcast
      ((lateView t S own (lq g t S own q₀ n)).priv j) =
      some (.inr (k (lateView t S own (lq g t S own q₀ n)).broadcast (lateGot t S own (lq g t S own q₀ n) j))) := by
  obtain ⟨f', k', hf', hsub, hspr⟩ := hcalm.fly n hn j hj
  rw [hf] at hf'; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hf'
  obtain ⟨hwait, hhead⟩ := lrun_fly g t S own no D₀ q₀ hf
  obtain ⟨hseat, -, hdg⟩ := lrun_seat g t S own no D₀ q₀ n j
  rw [← got_eq t S own hspr j]
  refine take_ok' _ _ _ _ _ hwait hhead (fun _ => ?_) (by simp [lateView, honest, formReply]) fun i hi hiC => ⟨id, ?_⟩
  · rw [hseat, got_eq t S own hspr j, hcalm.entry n hn j hj f k hf j hj]
  · have hiS : i ∈ S := (mem_union.1 (hsub (mem_of_mem_erase hi))).resolve_right hiC
    obtain ⟨fi, ki, hfi, -, -⟩ := hcalm.fly n hn i hiS
    have hie : i ∈ fi.echo := by rw [hcalm.echo n hn i hiS j hj fi ki f k hfi hf]; exact mem_of_mem_erase hi
    refine ⟨_, hs.tags i hiS n (by split_ifs <;> omega) fi ki hfi hie, rfl, hdg.symm, ?_⟩
    dsimp only
    rw [hseat, hcalm.entry n hn i hiS fi ki hfi j hj, got_eq t S own hspr j]

theorem late_halfX (d : Party G → ℕ) (hdi : Set.InjOn d S) {N n : ℕ} (hn : n < N) (hcalm : LCalmX g t S own q₀ N)
    {D' : Finset (Party G)} {s : State G} (hs : LHalf g t S own no D₀ q₀ d n D' s) {j : Party G} (hj : j ∈ S) (hjD : j ∉ D') :
    ∃ said s', fixed g (State.answer realHooks (.next (d j) (lateView t S own (lq g t S own q₀ n)).broadcast
      ((lateView t S own (lq g t S own q₀ n)).priv j)) s) = PMF.pure (said, s') ∧ LHalf g t S own no D₀ q₀ d n (insert j D') s' := by
  have hc := hs.runs j hj; rw [if_neg hjD] at hc
  obtain ⟨f, k, hf, -, -⟩ := hcalm.fly n hn j hj
  have htake := late_takeX g t S own no D₀ q₀ hn hcalm d hs hj hf
  rw [late_one g s (d j) _ hc _ _ htake]
  have hla : lateAt g t S own q₀ (n + 1) j = servedLog g (k (lateView t S own (lq g t S own q₀ n)).broadcast
      (lateGot t S own (lq g t S own q₀ n) j)) := by
    show (match (lateAt g t S own q₀ n j).2 with
      | .send _ k => servedLog g (k (lateView t S own fun i => (lateAt g t S own q₀ n i).2).broadcast
          (lateGot t S own (fun i => (lateAt g t S own q₀ n i).2) j))
      | p => ([], p)) = _
    rw [show (lateAt g t S own q₀ n j).2 = .send f k from hf]; rfl
  rw [← hla]
  have hlt : d j < s.runs.length := by rcases List.getElem?_eq_some_iff.1 hc with ⟨h, -⟩; exact h
  obtain ⟨hseat, hown, hdg⟩ := lrun_seat g t S own no D₀ q₀ n j
  have hrec : lateHeard (lrun g t S own no D₀ q₀ n j) (lateView t S own (lq g t S own q₀ n)).broadcast =
      { lrun g t S own no D₀ q₀ n j with wait := none, transcript := Dl g t S own D₀ q₀ (n + 1) } := by
    simp only [lateHeard, hdg, Dl_t]; rfl
  have hl1 : lrun g t S own no D₀ q₀ (n + 1) j = settleRun (lateHeard (lrun g t S own no D₀ q₀ n j)
      (lateView t S own (lq g t S own q₀ n)).broadcast) (lateAt g t S own q₀ (n + 1) j).2 := by rw [hrec]; rfl
  have hs' := (lateHeard (lrun g t S own no D₀ q₀ n j) (lateView t S own (lq g t S own q₀ n)).broadcast).party
  have hsa : (lateHeard (lrun g t S own no D₀ q₀ n j) (lateView t S own (lq g t S own q₀ n)).broadcast).party = j ∧
      (lateHeard (lrun g t S own no D₀ q₀ n j) (lateView t S own (lq g t S own q₀ n)).broadcast).own = (no j, own j) := ⟨hseat, hown⟩
  obtain ⟨hr₂, ht₂⟩ := logged_runs { s with runs := s.runs.set (d j) (lateHeard (lrun g t S own no D₀ q₀ n j)
    (lateView t S own (lq g t S own q₀ n)).broadcast) } (lateHeard (lrun g t S own no D₀ q₀ n j) (lateView t S own (lq g t S own q₀ n)).broadcast)
    (lateAt g t S own q₀ (n + 1) j).1
  obtain ⟨hrecs₂, hrecj₂, hreps₂, hrepj₂⟩ := logged_recs (lateHeard (lrun g t S own no D₀ q₀ n j) (lateView t S own
    (lq g t S own q₀ n)).broadcast) (lateAt g t S own q₀ (n + 1) j).1 { s with runs := s.runs.set (d j) (lateHeard
    (lrun g t S own no D₀ q₀ n j) (lateView t S own (lq g t S own q₀ n)).broadcast) }
  rw [hsa.1, hsa.2] at hrecj₂; rw [hsa.1] at hrepj₂
  replace hrecj₂ : ∀ key sh, Ask.store key sh ∈ (lateAt g t S own q₀ (n + 1) j).1 → (j, key, sh (own j)) ∈ _ :=
    fun key sh h => hrecj₂ key sh h
  have hne : ∀ i ∈ S, i ≠ j → d j ≠ d i := fun i hi hij h => hij (hdi hi hj h.symm)
  cases hq : (lateAt g t S own q₀ (n + 1) j).2 with
  | send f' k' =>
    rw [late_fly g _ (d j) (lateHeard (lrun g t S own no D₀ q₀ n j) (lateView t S own (lq g t S own q₀ n)).broadcast)
      (by rw [hr₂]; simp [List.getElem?_set_self hlt]) f' k']
    refine ⟨_, _, rfl, lhalf_ofC g t S own no D₀ q₀ d hs hjD ?_ ?_ ?_ ?_ hrecs₂ hrecj₂ hreps₂ hrepj₂⟩
    · rw [hl1, hq]; simp only [hr₂, List.set_set, List.getElem?_set_self (by simpa using hlt)]; rfl
    · intro i hi hij; simp only [hr₂, List.set_set, List.getElem?_set_ne (hne i hi hij)]
    · intro x hx; simp only [Run.send, ht₂]; split_ifs <;> simp [hx]
    · intro f k hf hie
      have : lq g t S own q₀ (n + 1) j = .send f' k' := hq
      rw [this] at hf; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hf
      simp only [Run.send, hsa.1, hsa.2, if_pos hie, ht₂]
      rw [hrec]; exact List.mem_cons_self
  | done b =>
    rw [late_done]
    refine ⟨_, _, rfl, lhalf_ofC g t S own no D₀ q₀ d hs hjD ?_ ?_ (by simpa [ht₂] using fun x hx => hx) (fun f k hf => ?_)
      hrecs₂ hrecj₂ hreps₂ hrepj₂⟩
    · rw [hl1, hq]; simp only [hr₂, List.getElem?_modify, List.getElem?_set_self (by simpa using hlt), if_true, Option.map_some]; rfl
    · intro i hi hij; simp only [hr₂, List.getElem?_modify, List.getElem?_set_ne (hne i hi hij), if_neg (hne i hi hij)]
      rw [hs.runs i hi]; simp
    · have : lq g t S own q₀ (n + 1) j = .done b := hq
      rw [this] at hf; cases hf
  | fail =>
    refine ⟨_, _, rfl, lhalf_ofC g t S own no D₀ q₀ d hs hjD ?_ ?_ (by simpa [ht₂] using fun x hx => hx) (fun f k hf => ?_)
      hrecs₂ hrecj₂ hreps₂ hrepj₂⟩
    · rw [hl1, hq]; simp only [hr₂, List.getElem?_set_self (by simpa using hlt)]; rfl
    · intro i hi hij; simp only [hr₂, List.getElem?_set_ne (hne i hi hij)]
    · have : lq g t S own q₀ (n + 1) j = .fail := hq
      rw [this] at hf; cases hf
  | ask x k => exact absurd hq (hcalm.noask (n + 1) hn j hj x k)

theorem late_listX (d : Party G → ℕ) (hdi : Set.InjOn d S) {N n : ℕ} (hn : n < N) (hcalm : LCalmX g t S own q₀ N)
    (w : World G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (s : State G), l.Nodup →
    (∀ j ∈ l, j ∈ S ∧ j ∉ D') → LHalf g t S own no D₀ q₀ d n D' s →
    ∃ xs s', Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ LHalf g t S own no D₀ q₀ d n (D' ∪ l.toFinset) s'
  | [], D', s, _, _, hs => ⟨[], s, .nil _, by simpa using hs⟩
  | j :: l, D', s, hnd, hl, hs => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨said, s₁, hfix, hs₁⟩ := late_halfX g t S own no D₀ q₀ d hdi hn hcalm hs hj hjD
    have hp₁ := Path.single g (after_mem g w s b _ _ s₁ hfix)
    obtain ⟨xs, s', hp, hs'⟩ := late_listX d hdi hn hcalm w b l (insert j D') s₁ (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hs₁
    refine ⟨_ ++ xs, s', Path.append g hp₁ hp, ?_⟩
    have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
    rw [e]; exact hs'

theorem late_roundsX (d : Party G → ℕ) (hdi : Set.InjOn d S) {N : ℕ} (hcalm : LCalmX g t S own q₀ N) (w : World G) (b : Bool) :
    ∀ (k n : ℕ) (s : State G), n + k ≤ N → LHalf g t S own no D₀ q₀ d n ∅ s →
    ∃ xs s', Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ LHalf g t S own no D₀ q₀ d (n + k) ∅ s'
  | 0, n, s, _, hs => ⟨[], s, .nil _, hs⟩
  | k + 1, n, s, hk, hs => by
    obtain ⟨xs₁, s₁, hp₁, hs₁⟩ := late_listX g t S own no D₀ q₀ d hdi (n := n) (by omega) hcalm w b
      (S.sort (· ≤ ·)) ∅ s (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hs
    have hs₁' := LHalf.nextC g t S own no D₀ q₀ (by simpa using hs₁)
    obtain ⟨xs, s', hp, hs'⟩ := late_roundsX d hdi hcalm w b k (n + 1) s₁ (by omega) hs₁'
    exact ⟨_ ++ xs, s', Path.append g hp₁ hp, by rwa [show n + (k + 1) = n + 1 + k by omega]⟩
end MoulinMajority.Witness

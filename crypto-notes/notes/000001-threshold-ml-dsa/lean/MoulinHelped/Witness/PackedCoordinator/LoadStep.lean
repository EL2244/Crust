import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Proof.PostPut
import MoulinHelped.Witness.Runs.LateMove
import MoulinHelped.Witness.Runs.ReadyAll
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (no : Party G → ℕ)
  (D₀ : Transcript G) (q₀ : Party G → PostCommit G (Option ReadyBatch))

theorem late_halfA (hC : G.corrupt = ∅) (d : Party G → ℕ) (hdi : Set.InjOn d S) {N n : ℕ} (hn : n < N) (hcalm : LCalm g t S own q₀ N)
    (hK : S ⊆ D₀.task.signers) {D' : Finset (Party G)} {s : State G} (hs : LHalf g t S own no D₀ q₀ d n D' s) {j : Party G} (hj : j ∈ S)
    (hjD : j ∉ D') :
    ∃ said s', fixed g (State.answer realHooks (.next (d j) (lateView t S own (lq g t S own q₀ n)).broadcast
      ((lateView t S own (lq g t S own q₀ n)).priv j)) s) = PMF.pure (said, s') ∧ LHalf g t S own no D₀ q₀ d n (insert j D') s' ∧
      (∀ f k, lq g t S own q₀ (n + 1) j = .send f k → said = .sent (f.body (own j))) ∧
      (∀ b, lq g t S own q₀ (n + 1) j = .done b → said = .quiet) ∧ (∀ x ∈ s.reports, x ∈ s'.reports) := by
  have hc := hs.runs j hj; rw [if_neg hjD] at hc
  obtain ⟨f, k, hf, -, -⟩ := hcalm.fly n hn j hj
  have htake := late_take g t S own no D₀ q₀ hC hn hcalm d hs hj hf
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
  obtain ⟨hseat, -, hdg⟩ := lrun_seat g t S own no D₀ q₀ n j
  have hown := lrun_own g t S own no D₀ q₀ hf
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
    refine ⟨_, _, rfl, lhalf_of g t S own no D₀ q₀ d hs hjD ?_ ?_ ?_ ?_ hrecs₂ hrecj₂ hreps₂ hrepj₂, ?_, ?_, hreps₂⟩
    · rw [hl1, hq]; simp only [hr₂, List.set_set, List.getElem?_set_self (by simpa using hlt)]; rfl
    · intro i hi hij; simp only [hr₂, List.set_set, List.getElem?_set_ne (hne i hi hij)]
    · intro x hx; simp only [Run.send, ht₂]; split_ifs <;> simp [hx]
    · intro f k hf hie
      have : lq g t S own q₀ (n + 1) j = .send f' k' := hq
      rw [this] at hf; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hf
      simp only [Run.send, hsa.1, hsa.2, if_pos hie, ht₂]
      rw [hrec]; exact List.mem_cons_self
    · intro f k hf
      have : lq g t S own q₀ (n + 1) j = .send f' k' := hq
      rw [this] at hf; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hf
      simp [hsa.2]
    · intro b hb
      have : lq g t S own q₀ (n + 1) j = .send f' k' := hq
      simp [this] at hb
  | done b =>
    rw [late_done]
    refine ⟨_, _, rfl, lhalf_of g t S own no D₀ q₀ d hs hjD ?_ ?_ (by simp [ht₂]) (fun f k hf => ?_)
      hrecs₂ hrecj₂ hreps₂ hrepj₂, ?_, ?_, hreps₂⟩
    · rw [hl1, hq]; simp only [hr₂, List.getElem?_modify, List.getElem?_set_self (by simpa using hlt), if_true]; rfl
    · intro i hi hij; simp only [hr₂, List.getElem?_modify, List.getElem?_set_ne (hne i hi hij), if_neg (hne i hi hij)]
      rw [hs.runs i hi]; simp
    · have : lq g t S own q₀ (n + 1) j = .done b := hq
      rw [this] at hf; cases hf
    · intro f k hf
      have : lq g t S own q₀ (n + 1) j = .done b := hq
      simp [this] at hf
    · intro b' _
      have hkj : j ∈ (lateHeard (lrun g t S own no D₀ q₀ n j) (lateView t S own (lq g t S own q₀ n)).broadcast).transcript.task.signers := by
        simp only [lateHeard, hdg, Dl_t]; exact hK hj
      simp only [hr₂, List.getElem?_set_self (by simpa using hlt), Option.elim_some, OnlineRun.deposit]
      rw [if_neg]; rintro ⟨-, h⟩; exact h (by rw [hsa.1]; exact hkj)
  | fail =>
    refine ⟨_, _, rfl, lhalf_of g t S own no D₀ q₀ d hs hjD ?_ ?_ (by simp [ht₂]) (fun f k hf => ?_)
      hrecs₂ hrecj₂ hreps₂ hrepj₂, ?_, ?_, hreps₂⟩
    · rw [hl1, hq]; simp only [hr₂, List.getElem?_set_self (by simpa using hlt)]; rfl
    · intro i hi hij; simp only [hr₂, List.getElem?_set_ne (hne i hi hij)]
    · have : lq g t S own q₀ (n + 1) j = .fail := hq
      rw [this] at hf; cases hf
    · intro f k hf
      have : lq g t S own q₀ (n + 1) j = .fail := hq
      simp [this] at hf
    · intro b hb
      have : lq g t S own q₀ (n + 1) j = .fail := hq
      simp [this] at hb
  | ask x k => exact absurd hq (hcalm.noask (n + 1) hn j hj x k)
end MoulinHelped.Witness

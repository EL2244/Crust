import MoulinHelped.Proof.Fast.AlgTerms
import MoulinHelped.Witness.Fast.DuoPathLoad
import MoulinHelped.Witness.Runs.Find2LateX
open MoulinMajority MoulinMajority.Check MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness (lq lateAt lateGot lateView lateSpread batchQ batchQ_shape lrun Dl LHalf LCalmX lateHeard)
variable {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (key : KeyInfo) (D₀ : Transcript G)
  (told : ℕ → Option (ℕ → Moulin.Fp))

theorem term_update_part (i : Party G) (p : ReadyBatch) (o : OutputShares) (v : Vals) : depositShare t i p (update o .part v) = depositShare t i p o := by
  have h : SameOn (update o .part v) o := by
    refine ⟨update_of_ne (by intro h; cases h) _ _, update_of_ne (by intro h; cases h) _ _, fun τ => ⟨?_, ?_, ?_⟩⟩ <;>
      exact update_of_ne (by intro h; cases h) _ _
  simp only [depositShare, deposited_congr p h, update_of_ne (show Output.pad ≠ Output.part by intro h; cases h)]

theorem load_doneC (hG : G.Ok) (ht : t.Ok) (hcard : t.f + 1 ≤ #t.parties) (hS : ∃ j ∈ S, True) {A : ℕ → Vals}
    (hA : ∀ j ∈ t.parties, own j .key - own j .keyMask = curve t.f A (G.point j)) (j : Party G) :
    ∃ p, lq g t S own (fun j => batchQ t key D₀ told j) 2 j = .done (some p) ∧ p.key = key ∧
      ∀ τ, (p.image τ).isSome = (told τ).isSome := by
  have hone := load_oneC g t S own key D₀ told hS hA
  choose c k hc hL h1 hk using hone
  have hinj : Set.InjOn G.point (t.parties : Set (Party G)) := (point_injOn hG t.committee).mono ht.1
  have hle : ∀ a ∈ t.parties, G.point a ≤ 128 := fun a _ => (point_le hG a).2
  have hnsp : ¬ lateSpread S (lq g t S own (fun j => batchQ t key D₀ told j) 1) := by
    rintro ⟨i, -, m, k', hm, hs⟩
    rw [h1 i] at hm; obtain ⟨rfl, -⟩ := PartySteps.send.inj hm; exact absurd hs (by simp [Witness.listSent])
  have hc0 : ∀ i, c i 0 = codeword t.f (cut (2816, 0) (A 0)) (G.point i) := fun i =>
    spread_own hinj hle (hc i) (K := t.parties) subset_rfl hcard (2816, 0) A (G.point i) (fun j' hj' => hL i j' hj')
  have hL2c : ∀ i ∈ t.parties, lateGot t S own (lq g t S own (fun j => batchQ t key D₀ told j) 1) j i =
      curve t.f (fun m => cat (ceilDiv 2816 (t.f + 1), ceilDiv 0 (t.f + 1))
        (groups t.f (cut (2816, 0) (A 0)) m) ((fun _ => (0 : Vals)) m)) (G.point i) := by
    intro i hi
    have e : lateGot t S own (lq g t S own (fun j => batchQ t key D₀ told j) 1) j i =
        cat (ceilDiv 2816 (t.f + 1), ceilDiv 0 (t.f + 1))
          (codeword t.f (cut (2816, 0) (A 0)) (G.point i)) 0 := by
      simp only [lateGot, if_neg hnsp, lateView, honest, formReply, decide_eq_false hnsp, h1 i, Witness.listSent]
      simp [hc0 i, hi]
    rw [e, ← cat_curve, ← symbols_eq, curve_zero_vals]
  obtain ⟨c₂, hc₂⟩ := fit_of_curve hL2c
  rw [lq_succ_of_fly g _ _ _ _ (h1 j), hk j, fitted_some hc₂]
  exact ⟨_, rfl, rfl, fun τ => Option.isSome_map⟩

section Last
variable (no : Party G → ℕ) (q₀ : Party G → PostCommit G (Option ReadyBatch))

theorem said_lastX (d : Party G → ℕ) {N n : ℕ} (hn : n < N) (hcalm : LCalmX g t S own q₀ N) {D' : Finset (Party G)}
    {s : State G} (hs : LHalf g t S own no D₀ q₀ d n D' s) {j : Party G} (hj : j ∈ S) (hjD : j ∉ D') {b : Option ReadyBatch}
    (hq : lq g t S own q₀ (n + 1) j = .done b) :
    ∃ s', fixed g (State.answer realHooks (.next (d j) (lateView t S own (lq g t S own q₀ n)).broadcast
      ((lateView t S own (lq g t S own q₀ n)).priv j)) s) =
      PMF.pure ((lateHeard (lrun g t S own no D₀ q₀ n j) (lateView t S own (lq g t S own q₀ n)).broadcast).deposit b, s') := by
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
  rw [← hla, show (lateAt g t S own q₀ (n + 1) j).2 = .done b from hq, late_done]
  have hlt : d j < s.runs.length := by rcases List.getElem?_eq_some_iff.1 hc with ⟨h, -⟩; exact h
  obtain ⟨hr₂, -⟩ := logged_runs { s with runs := s.runs.set (d j) (lateHeard (lrun g t S own no D₀ q₀ n j)
    (lateView t S own (lq g t S own q₀ n)).broadcast) } (lateHeard (lrun g t S own no D₀ q₀ n j) (lateView t S own (lq g t S own q₀ n)).broadcast)
    (lateAt g t S own q₀ (n + 1) j).1
  rw [hr₂]
  simp only [List.getElem?_set_self hlt, Option.elim_some]
  exact ⟨_, rfl⟩
end Last
end MoulinHelped.Fast.Witness

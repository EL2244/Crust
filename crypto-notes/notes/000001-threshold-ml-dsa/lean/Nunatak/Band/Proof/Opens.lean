import Nunatak.Band.Proof.Outputs
import Nunatak.Band.Proof.Reduces
/-! # Words open wherever a salt is shown

The run against the real parties agrees with the run against the ideal ones until a false opening passes its check or a
hidden string is met. The ideal run has the law of the lazy run followed by a redraw of open attempts, in which no signer has
a challenge yet. Along the lazy run the invariant of the coupling holds: an honest signer's challenge, offsets, band and
verdict are those of the true values, and these are the values at which the dealer's words open. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta Challenge)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {M : Mac}

section
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair)

theorem both_self {α : Type} (f : Signer → α) (i : Signer) : both i (f i) (f i.rev) = f := by
  funext k; fin_cases i <;> fin_cases k <;> rfl

theorem wordsOpen_of_unseen (piece : Party → ModPair) (j : ℕ) {t : AttemptRec M} (h : ∀ i, t.seen i = none) :
    WordsOpen (PW H E) c a s piece j t := fun k ch ζ π _ e => by rw [h] at e; cases e

/-- In a settled attempt of the lazy parties the words open. -/
theorem wordsOpen_of_inv (piece : Party → ModPair) (j : ℕ) {t : AttemptRec M} {msg : Bytes}
    (hS : SetInv H E c a s piece t msg) : WordsOpen (PW H E) c a s piece j t := by
  intro k ch ζ π hc hse
  have hk := honest_rev hc
  obtain ⟨rfl, rfl⟩ : ch = trueCh H E a s t msg ∧ ζ = t.trueOffsets := by
    have := hS.seen _ hk (by rw [hse]; simp)
    rw [hse] at this
    exact Prod.mk.inj (Option.some.inj this)
  refine ⟨_, (dealer_eq H E c a s piece (r := ⟨k, j, (t.own k.rev).2, (trueCh H E a s t msg).2.1, π⟩) hc rfl
    (hS.hmsg _ hk)).trans (by rw [openedAt, if_pos rfl]; rfl), fun h0 hb hv hf => ?_⟩
  subst h0
  obtain ⟨f, htop, hf', hpass⟩ := hS.badVerdict 1 true hk hc hv
  obtain ⟨h, htop', hπ, -⟩ := hS.badBand 1 π hk hc hb
  obtain rfl : h = trueTop H E a s piece t msg (1 : Signer).rev := Option.some.inj (htop'.symm.trans htop)
  rw [both_self] at hπ
  obtain rfl : π = trueBand H E a s piece t msg := hπ
  obtain rfl : f = trueFine H E a s piece t msg (1 : Signer).rev := Option.some.inj (hf'.symm.trans hf)
  rw [both_self] at hpass
  have hP : TruePass H E a s piece t msg := of_decide_eq_true hpass.symm
  exact if_pos ⟨rfl, rfl, hP⟩

/-- Along a run of the ideal parties the words open in every attempt. -/
theorem ideal_opens (hs : s ∈ Stock.key.support) (named : Party → ModPair) {α : Type}
    (p : Prog (Empty ⊕ Ask M) (PReply M) α) :
    mean (lawWith (hostIX H E c a s (piecesOf s c named)) p (⟨fun _ => none, [], []⟩, ⟨[], false, [], []⟩))
      (fun r => ind (∃ j, ∃ t ∈ r.2.1.attempts[j]?, ¬ WordsOpen (PW H E) c a s (piecesOf s c named) j t)) ≤ 0 := by
  rw [hide_defer H E c a s _ (aKernel a.2 c) (aKernel_hide a.2 c) (a_prepInv H E c a s _) p _ rfl, mean_bind]
  have hc := Coupled.run (Inv := fun _ u v => CInv H E c a s (piecesOf s c named) u v) (c := fun _ => 0) (κ := 1)
    (δ := 0) le_rfl (fun x u v n _ hi => by simpa using stepCouples H E c a s hs named x u v hi) (spent_zero' p)
    (cinv_start H E c a s (piecesOf s c named))
  refine le_trans (hc _ (fun _ => 0) (fun r => mean_le_one _ fun _ => ind_le_one _) fun r r' hr => ?_) (by simp [mean_const])
  obtain ⟨-, -, hi⟩ := hr
  rw [mean_map]
  refine mean_le _ fun v hv => (ind_neg ?_).le
  simp only [redraw, PMF.mem_support_map_iff] at hv
  obtain ⟨fs, hfs, rfl⟩ := hv
  rintro ⟨j, t1, ht1, hn⟩
  rw [Option.mem_def, mapAt_get] at ht1
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 ht1
  have hlt : j < fs.length := by
    have := (mem_listDraw hfs).length_eq
    have := (List.getElem?_eq_some_iff.1 ht).1
    simp_all
  have e : fnOf fs j = fs[j] := by simp [fnOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  rw [e] at hn
  rcases kernel_mem c (aKernel_hide a.2 c) hfs j hlt t ht with e' | ⟨ho, h, e'⟩
  · rw [e'] at hn
    obtain ⟨t', -, hr⟩ := sim_some H E c a s named hi ht
    by_cases hset : Settled c t
    · obtain ⟨msg, -, hS, -⟩ := hr.settled hset
      exact hn (wordsOpen_of_inv H E c a s _ j hS)
    · exact hn (wordsOpen_of_unseen H E c a s _ j (hr.unsettled hset).2.1.2)
  · rw [e'] at hn
    exact hn (wordsOpen_of_unseen H E c a s _ j ho.2)

/-- The bound for one key and one outcome of the forger's first stage. -/
theorem opens_core (hs : s ∈ Stock.key.support) (named : Party → ModPair) (N n : ℕ) {α : Type}
    (p : Prog (Empty ⊕ Ask M) (PReply M) α) (hN : p.Calls (Sum.elim (fun _ => false) Ask.isRequest) N)
    (hn : p.Calls (Sum.elim (fun _ => false) Ask.isQuery) n) :
    mean (lawWith (hostR H E c a s (piecesOf s c named)) p ⟨fun _ => none, [], []⟩)
      (fun r => ind (∃ j, ∃ t ∈ r.2.attempts[j]?, ¬ WordsOpen (PW H E) c a s (piecesOf s c named) j t)) ≤
      N * (M.blocks / Fintype.card M.F) + n / 2 ^ 384 := by
  have e0 := mean_hostR_eq H E c a s (piecesOf s c named) p (⟨fun _ => none, [], []⟩, ⟨[], false, [], []⟩)
    (fun r => ind (∃ j, ∃ t ∈ r.2.attempts[j]?, ¬ WordsOpen (PW H E) c a s (piecesOf s c named) j t))
  have e1 := mean_hostX_le H E c a s (piecesOf s c named) p
    (F := fun r => ind (∃ j, ∃ t ∈ r.2.1.attempts[j]?, ¬ WordsOpen (PW H E) c a s (piecesOf s c named) j t))
    fun r => ind_le_one _
  have hbad : mean (lawWith (hostIX H E c a s (piecesOf s c named)) p (⟨fun _ => none, [], []⟩, ⟨[], false, [], []⟩))
      (fun r => ind (Bad r.2)) ≤ N * (M.blocks / Fintype.card M.F) + n * δG := by
    calc _ ≤ mean (lawWith (hostIX H E c a s (piecesOf s c named)) p (⟨fun _ => none, [], []⟩, ⟨[], false, [], []⟩))
            (fun r => ind (∃ q ∈ r.2.2.records, q.Passes r.2.1) + ind (Met r.2)) := mean_mono _ fun r _ => ind_or_le _ _
      _ = _ + _ := mean_add _ _ _
      _ ≤ _ := add_le_add (mac_le H E c a s (piecesOf s c named) _ N hN) (met_le H E c a s (piecesOf s c named) _ n hn)
  have hδ : (n : ℝ≥0∞) * δG = n / 2 ^ 384 := by rw [div_eq_mul_inv]
  calc _ = _ := e0
    _ ≤ _ := e1
    _ ≤ 0 + (N * (M.blocks / Fintype.card M.F) + n * δG) := add_le_add (ideal_opens H E c a s hs named p) hbad
    _ = _ := by rw [zero_add, hδ]
end

/-- **Words open wherever a salt is shown.** -/
theorem opens : Opens := by
  intro H E M c N n B hB
  dsimp only
  show (lawW H E _ True).toReal ≤ M.loss N n
  refine le_trans (ENNReal.toReal_mono (loss_ne_top M N n) ?_) (le_of_eq (loss_toReal M N n))
  rw [lawW_bind, bind_true]
  refine (mean_mono _ fun a _ => ?_).trans (le_of_eq (mean_const _ _))
  rw [lawW_sample_bind, bind_true]
  refine (mean_mono _ fun s hs => ?_).trans (le_of_eq (mean_const _ _))
  rw [lawW_bind, bind_true]
  refine (mean_mono _ fun y _ => ?_).trans (le_of_eq (mean_const _ _))
  obtain ⟨named, x⟩ := y
  dsimp only
  rw [lawW_bind, bind_true]
  refine le_trans (le_of_eq ?_) (opens_core H E c a s hs named N n (answered (B.rest x)) (answered_calls (hB x).1)
    (answered_calls (hB x).2))
  rw [← Outs.mean_real H E c a s (piecesOf s c named) (B.rest x)]
  refine mean_congr _ fun r _ => ?_
  obtain ⟨out, st⟩ := r
  exact Outs.lawW_pure_true H E _
end Nunatak.Band.Protocol

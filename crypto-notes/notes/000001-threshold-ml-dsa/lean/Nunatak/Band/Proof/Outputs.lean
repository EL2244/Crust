import Nunatak.Band.Proof.Outputs.Run
import Nunatak.Band.Proof.Protocol.CoupleBase
/-! # An honest first signer outputs only a signature logged on its message

The game's run with the dealer is the run of the network whose keys and words the reduction draws, against the parties
alone. That run against the real parties agrees with the run against the ideal ones until a false opening passes its check
or a hidden string is met. Along a run of the ideal parties every output is good, so the chance of a
bad output is at most the chance of those two events, which is the loss of the protocol layer. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta Challenge)
open LowerBounds.Exact (fixedHash law)
open scoped BigOperators ENNReal

namespace Outs
variable {M : Mac}

theorem lawW_pure_true (H : Bytes → Out) (E : Rho → Mat) (P : Prop) : lawW H E (pure P) True = ind P := by
  rw [lawW_pure, ← mean_ind_true, mean_pure]

/-- A network with its outputs kept makes as many marked calls as the network. -/
theorem calls_recorded {W : World} {α : Type} {o : W.Q ⊕ Ask M → Bool} {m : ℕ}
    {q : Prog (W.Q ⊕ Ask M) (Two W.R Ask.Full) α} (hq : q.Calls o m) : (recorded q).Calls o m := by
  unfold recorded
  have h := Prog.Calls.serve (k := 1) (o' := o)
    (h := fun x l => (fun y => (y, outputOf x y ++ l)) <$> call (R := Two W.R Ask.Full) x)
    (fun x _ => ((Prog.Calls.call x).map).mono (by simp)) hq []
  rw [one_mul] at h
  exact h.map

/-- The game's run with the dealer, read at the parties' state, is the run of the network whose keys and words are drawn. -/
theorem mean_real (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
    {α : Type} (q : Prog ((PW H E).Q ⊕ Ask M) (Two (PW H E).R Ask.Full) α) (Φ : α × State M → ℝ≥0∞) :
    mean (lawW H E (q.serve (withDealer (PW H E) c a s piece) (⟨fun _ => none, [], []⟩, fun _ => none)))
        (fun r => Φ (r.1, r.2.1)) =
      mean (lawWith (hostR H E c a s piece) (answered q) ⟨fun _ => none, [], []⟩) Φ := by
  refine (mean_map _ (fun r : α × State M × (DealerPoint → Option Word) => (r.1, r.2.1)) Φ).symm.trans ?_
  rw [← lawW_map, ← real_answered H E c a s piece q, lawW_serve]
  rfl

/-- **The bound for one key and one outcome of the forger's first stage.** -/
theorem core (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair)
    (hs : s ∈ Stock.key.support) (named : Party → ModPair) (N n : ℕ)
    (p : Prog ((PW H E).Q ⊕ Ask M) (Two (PW H E).R Ask.Full) (Bytes × Sig))
    (hN : p.Calls (Sum.elim (fun _ => false) Ask.isRequest) N) (hn : p.Calls (Sum.elim (fun _ => false) Ask.isQuery) n) :
    mean (lawWith (hostR H E c a s (piecesOf s c named)) (answered (recorded p)) ⟨fun _ => none, [], []⟩)
      (fun r => ind (∃ o ∈ r.1, ¬ Good H a s r.2 o)) ≤ N * (M.blocks / Fintype.card M.F) + n / 2 ^ 384 := by
  have h1 := (Stock.key_short hs).1
  have h2 := (Stock.key_short hs).2
  have hsum : ∑ p, piecesOf s c named p = (modq s.1, modq s.2) := sum_piecesOf c s named
  have hN' := answered_calls (calls_recorded (W := PW H E) hN)
  have hn' := answered_calls (calls_recorded (W := PW H E) hn)
  have e0 := mean_hostR_eq H E c a s (piecesOf s c named) (answered (recorded p))
    (⟨fun _ => none, [], []⟩, ⟨[], false, [], []⟩) (fun r => ind (∃ o ∈ r.1, ¬ Good H a s r.2 o))
  have e1 := mean_hostX_le H E c a s (piecesOf s c named) (answered (recorded p))
    (F := fun r => ind (∃ o ∈ r.1, ¬ Good H a s r.2.1 o)) fun r => ind_le_one _
  have z : mean (lawWith (hostIX H E c a s (piecesOf s c named)) (answered (recorded p))
      (⟨fun _ => none, [], []⟩, ⟨[], false, [], []⟩)) (fun r => ind (∃ o ∈ r.1, ¬ Good H a s r.2.1 o)) ≤ 0 := by
    refine (mean_mono _ fun r hr => ?_).trans (le_of_eq (mean_const _ 0))
    have hr2 := (congrArg (fun P => r ∈ (lawWith (hostIX H E c a s (piecesOf s c named)) P
      (⟨fun _ => none, [], []⟩, ⟨[], false, [], []⟩)).support) (answered_recorded H E p)).mp hr
    obtain ⟨r', hr', rfl⟩ := mem_lawWith_map.1 hr2
    have hg := run_good H E c a s (piecesOf s c named) h1 h2 hsum p ([], fun _ => none)
      (⟨fun _ => none, [], []⟩, ⟨[], false, [], []⟩) (fun j t h => by simp at h) (fun o h => by simp at h) r' hr'
    have hng : ¬ ∃ o ∈ r'.1.2.1, ¬ Good H a s r'.2.1 o := fun ⟨o, ho, hb⟩ => hb (hg o ho)
    exact (ind_neg hng).le
  have hbad : mean (lawWith (hostIX H E c a s (piecesOf s c named)) (answered (recorded p))
      (⟨fun _ => none, [], []⟩, ⟨[], false, [], []⟩)) (fun r => ind (Bad r.2)) ≤
      N * (M.blocks / Fintype.card M.F) + n * δG := by
    calc _ ≤ mean (lawWith (hostIX H E c a s (piecesOf s c named)) (answered (recorded p))
            (⟨fun _ => none, [], []⟩, ⟨[], false, [], []⟩)) (fun r =>
            ind (∃ q ∈ r.2.2.records, q.Passes r.2.1) + ind (Met r.2)) :=
          mean_mono _ fun r _ => ind_or_le _ _
      _ = _ + _ := mean_add _ _ _
      _ ≤ _ := add_le_add (mac_le H E c a s (piecesOf s c named) _ N hN') (met_le H E c a s (piecesOf s c named) _ n hn')
  have hδ : (n : ℝ≥0∞) * δG = n / 2 ^ 384 := by rw [div_eq_mul_inv]
  calc _ = _ := e0
    _ ≤ _ := e1
    _ ≤ 0 + (N * (M.blocks / Fintype.card M.F) + n * δG) := add_le_add z hbad
    _ = _ := by rw [zero_add, hδ]
end Outs

/-- **`E₁` outputs only a signature logged on its message.** -/
theorem outputs : Outputs := by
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
  refine le_trans (le_of_eq ?_) (Outs.core H E c a s hs named N n (B.rest x) (hB x).1 (hB x).2)
  rw [← Outs.mean_real H E c a s (piecesOf s c named) (recorded (B.rest x))]
  refine mean_congr _ fun r _ => ?_
  obtain ⟨outs, st⟩ := r
  exact Outs.lawW_pure_true H E _
end Nunatak.Band.Protocol

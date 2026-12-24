import Nunatak.Band.Proof.Outputs.Step2
import Nunatak.Band.Proof.Outputs.Step3
import Nunatak.Band.Proof.Outputs.Step4
import Nunatak.Band.Proof.Outputs.Step5
import Nunatak.Band.Proof.Protocol.Answered
/-! # Over a whole run of the ideal parties, every output of the first signer is good

The network's outputs are kept, and the dealer's keys and words are drawn by the reduction, which passes each ask on to the
parties once. A request to the dealer leaves the parties' state and the kept outputs as they were. -/
noncomputable section
namespace Nunatak.Band.Protocol.Outs
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta Challenge)
open LowerBounds.Exact (fixedHash law)

variable {M : Mac}

/-- A program that makes no call leaves the host's state as it was. -/
theorem lawWith_nocalls {Q σ α : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {p : Prog Q R α}
    (hp : p.Calls (fun _ => true) 0) (s : σ) : ∀ r ∈ (lawWith h p s).support, r.2 = s := by
  induction p with
  | ret a =>
    intro r hr
    simp only [lawWith, PMF.support_pure, Set.mem_singleton_iff] at hr
    rw [hr]
  | draw q k ih =>
    intro r hr
    simp only [lawWith] at hr
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b (hp b) r hb
  | ask x k ih => exact absurd hp.1 (by simp)

section Run
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

theorem outputOf_inr (x : Ask M) (y : Ask.Reply x) (v : Option Values) :
    outputOf (W := PW H E) (.inr x) (y, v) = outA x y := by
  cases x <;> try rfl
  cases y <;> rfl

/-- The network's host that keeps its outputs and draws the dealer's keys and words, on the list of outputs and the values
drawn so far. -/
def keepHost (x : (PW H E).Q ⊕ Ask M) (w : List (ℕ × Sig) × (RequestPoint → Option Word)) :
    Prog ((PW H E).Q ⊕ Ask M) (Two (PW H E).R Ask.Reply)
      (Two (PW H E).R Ask.Full x × (List (ℕ × Sig) × (RequestPoint → Option Word))) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$>
    ((fun y => (y, outputOf x y ++ w.1)) <$> call (R := Two (PW H E).R Ask.Full) x).serve answers w.2

/-- The network with its outputs kept and its keys and words drawn is one network over the steps. -/
theorem answered_recorded {α : Type} (q : Prog ((PW H E).Q ⊕ Ask M) (Two (PW H E).R Ask.Full) α) :
    answered (recorded q) = (fun r => r.2.1) <$> q.serve (keepHost H E) ([], fun _ => none) := by
  unfold answered recorded
  rw [serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
  rfl

/-- Each step of the ideal parties keeps the invariant, and what it outputs is good. -/
theorem step_post (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (hsum : ∑ p, piece p = (modq s.1, modq s.2)) (x : Ask M)
    (st : State M) (hI : InvS H c a s piece st) :
    Leaves (Post H E c a s piece st x) (partiesI (PW H E) c a s piece (.inr x) st) := by
  cases x with
  | offsets p => exact offsets_post H E c a s piece p st hI
  | prepare roles X u own keys tags => exact prepare_post H E c a s piece roles X u own keys tags st hI
  | step1 j i msg => exact step1_post H E c a s piece j i msg st hI
  | step2 j i m => exact step2_post H E c a s piece j i m st hI
  | step3 j i m => exact step3_post H E c a s piece j i m st hI
  | step4 j i m => exact step4_post H E c a s piece j i m st hI
  | step5 j m => exact step5_post H E c a s piece h1 h2 hsum j m st hI
  | request r =>
    exact leaves_imp (partiesI_request (PW H E) c a s piece r st) fun y hy =>
      ⟨by rw [hy]; exact hI, by rw [hy]; exact Grows.refl st, fun o ho => by simp [outA] at ho⟩

/-- One ask of the network, under the ideal parties: the invariant holds after it, and every kept output is good. -/
theorem keep_step (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (hsum : ∑ p, piece p = (modq s.1, modq s.2))
    (x : (PW H E).Q ⊕ Ask M) (w : List (ℕ × Sig) × (RequestPoint → Option Word))
    (u : State M × Extra M) (hI : InvS H c a s piece u.1) (hl : ∀ o ∈ w.1, Good H a s u.1 o) :
    ∀ y ∈ (lawWith (hostIX H E c a s piece) (keepHost H E x w) u).support,
      InvS H c a s piece y.2.1 ∧ ∀ o ∈ y.1.2.1, Good H a s y.2.1 o := by
  intro y hy
  simp only [keepHost, serve_map, serve_call, Functor.map_map] at hy
  obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
  rcases x with e | x
  · exact e.elim
  simp only [answers] at hz
  obtain ⟨z', hz', hz⟩ := mem_lawWith_seq.1 hz
  obtain ⟨z'', hz'', hzz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz'
  have e' : z' = z'' := by simp only [lawWith, PMF.support_pure, Set.mem_singleton_iff] at hzz; exact hzz
  subst e'
  obtain ⟨d, hd, hz⟩ := mem_lawWith_seq.1 hz
  have hs := lawWith_nocalls (h := hostIX H E c a s piece) (calls_drawn _ _ 0) _ d hd
  obtain rfl := mem_lawWith_pure.1 hz
  obtain ⟨v, hv, rfl⟩ := mem_map_law hz''
  have hp := leaves_law (step_post H E c a s piece h1 h2 hsum x u.1 hI) v hv
  rw [hs]
  refine ⟨hp.inv, fun o ho => ?_⟩
  rcases List.mem_append.1 ho with ho | ho
  · exact hp.outs o (by rwa [outputOf_inr] at ho)
  · exact good_of_grows hp.grows (hl o ho)

/-- **Every output is good.** Along a run of the ideal parties with the record, served to a network whose outputs are kept
and whose keys and words are drawn, each kept output is logged as a signature on the message of its attempt and verifies. -/
theorem run_good (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (hsum : ∑ p, piece p = (modq s.1, modq s.2)) {α : Type}
    (q : Prog ((PW H E).Q ⊕ Ask M) (Two (PW H E).R Ask.Full) α) :
    ∀ (w : List (ℕ × Sig) × (RequestPoint → Option Word)) (u : State M × Extra M),
      InvS H c a s piece u.1 → (∀ o ∈ w.1, Good H a s u.1 o) →
      ∀ r ∈ (lawWith (hostIX H E c a s piece) (q.serve (keepHost H E) w) u).support,
        ∀ o ∈ r.1.2.1, Good H a s r.2.1 o := by
  induction q with
  | ret b =>
    intro w u hI hl r hr
    simp only [Prog.serve, lawWith, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact hl
  | draw p k ih =>
    intro w u hI hl r hr
    simp only [Prog.serve, lawWith] at hr
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b w u hI hl r hb
  | ask x k ih =>
    intro w u hI hl r hr
    simp only [Prog.serve] at hr
    obtain ⟨y, hy, hr'⟩ := mem_lawWith_seq.1 hr
    obtain ⟨hI', hl'⟩ := keep_step H E c a s piece h1 h2 hsum x w u hI hl y hy
    exact ih y.1.1 y.1.2 y.2 hI' hl' r hr'
end Run
end Nunatak.Band.Protocol.Outs

import Common.Threshold.Refused.Statement.Deaf
import Common.Threshold.Statement.Mldsa
/-! # Robustness and blame when commands to reshare count for nothing

The goals stalled and unexplained of Threshold/Abort count a session only under a key that is protected at level 0. So one
command to one honest member, to move the key to a committee that is not borne, ends both goals for each session under
this key that is not yet over, also if the scheme ignores the command. Here they are read on the log in which each command
to reshare names a void committee (Statement/Deaf). The goal framed does not read the protection of the key and has no
such loss.

On that log a session under a moved holding never counts. So the goals are stricter only for schemes that move no key. On
logs it is enough that no run begun on a command to reshare notes a key, and the claim on chances asks that no step notes
one. A session still counts only if its committee bears its corrupt parties, and a command on which a clean signer notes
an erasure still ends its sessions.

A claim of the forms Robust and Blames bounds each adversary, so it also bounds the adversary behind the swap, and the
error stays as it is. These forms have no counts, so they give no useful error for a signer that may give up, as ML-DSA-65
does. Claims with counts carry over by SwapExact and SwapCounts, as for the votes below. The limits of Threshold/Abort and
of Statement/Votes, GiveUp and Mldsa stand. At 814 passes the term q 0.98^L is about q 2^-23.7, which is empty from
q = 2^24. The cost of the forger for votes needs SwapCounts beside VotesToEufCost. The positive goal delivered and public
blame are not restated. Refused/Rounds has the goals of Threshold/Rounds. -/
noncomputable section
namespace Common.Threshold.Refused.Aborts
open Classical Finset Function Common Common.Threshold.Witness

/-- **The relay keeps the condition of the swap, and the claims carry over** with the same error. -/
def OnRelay : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (M : Model S) (W : Wire S), M.Deaf →
  (M.over W).Deaf ∧ ∀ (E : Env O RO) C B ε,
    (M.Robust W E C B ε → ∀ A, (M.over W).adv E C ((M.over W).stalled W B).voided A ≤ ε) ∧
    (M.Blames W E C B ε → ∀ A, (M.over W).adv E C ((M.over W).unexplained W B).voided A ≤ ε)
/-- No step notes a key, as in a scheme whose keys come from the set-up alone. -/
def Keyless {τ : Types} {O : Type} {RO : O → Type} (S : Scheme τ O RO) : Prop :=
  ∀ i run x c s, Leaves (fun y => ∀ k, .key k ∉ y.1.2) (S.step i run x c s)
/-- **What counts on that log.** If no committee bears T corrupt parties, a session is live exactly if it is an honest
coordinator's run on a ready request under the holding in which the key was born, and the model bears that committee. A
live session stays live if no run begun on a command to reshare noted a key. For a scheme that notes no key, each adversary wins the two goals on that log at least as often as the goals as they stand. -/
def Stricter : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (M : Model S) (W : Wire S),
  ((∀ c B, M.tolerates c B → #B < c.T) → ∀ w blame p r, M.Live w.voided blame p r ↔
    ¬ w.Corrupt p.i ∧ w.Started p.i p.run (.coordinate r) ∧ w.Ready blame r ∧ M.Fitting w r.share.com ∧
      (w.Born p.origin ∧ M.Fit w p.origin) ∧ r.share = p.origin) ∧
  (∀ w blame p r, (∀ i run h new aux k, w.Started i run (.reshare h new aux) → ¬ w.Noted i run (.key k)) →
    M.Live w blame p r → M.Live w.voided blame p r) ∧
  (Keyless S → ∀ (E : Env O RO) C B A, M.adv E C (M.stalled W B) A ≤ M.adv E C (M.stalled W B).voided A ∧
    M.adv E C (M.unexplained W B) A ≤ M.adv E C (M.unexplained W B).voided A)
/-- **What is gained**, on logs. One command to a member, to move the key to a committee that is not borne, with no note,
ends each live session under this key in the game as it stands. If no committee bears T corrupt parties, each command to
reshare with no note keeps a session live on the log with voided commands. -/
def Gains : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (M : Model S) (w : Log S) blame p r i run h new
  aux o, let w' := w.add (.step i run (.inl (.reshare h new aux)) o [])
  (h = p.origin → S.card w.pub i ∈ h.com.parties → ¬ M.Fit w' ⟨h.key, new⟩ → ¬ M.Live w' blame p r) ∧
  ((∀ c B, M.tolerates c B → #B < c.T) → M.Live w.voided blame p r → M.Live w'.voided blame p r)
/-- **The votes meet the goals on that log.** They note no key under the honest policy. The bounds are those of VotesExplain,
VotesMeet, VotesMeetExcept and VotesMeetRandom, with their premises and counts. -/
def Votes : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) (code : Ballot N → Bytes) (C : Finset (Fin N)),
  DetVerifier Γ → let M := voteModel (Γ := Γ) code fair; let W := voteWire (Γ := Γ) code fair
  Keyless (votes (Γ := Γ) code fair) ∧ (FixedAndRandom fun E => ∀ A, M.adv E C (M.unexplained W 1).voided A = 0) ∧
  (∀ g, Signs Γ g → ∀ A, M.adv (.fixed g) C (M.stalled W 1).voided A = 0) ∧
  ∀ (G : Γ.PK × Γ.SK → Prop) (ε δ : ℝ) (q : ℕ), 0 ≤ δ →
    (∀ g, RareOutside Γ (.fixed g) G ε → SignsUnder Γ g G δ → ∀ A, (∀ x, (A x).Calls Move.isSign q) →
      M.adv (.fixed g) C (M.stalled W 1).voided A ≤ N * ε + q * δ) ∧
    ∀ [∀ x, Countable (R x)] (ν : (x : Q) → PMF (R x)) (s h c : ℕ), Costs Γ c → RareOutside Γ (.random ν) G ε →
      SignsUnderRandom Γ ν G (h + c * (N + s)) δ → ∀ A, Witness.Counted A q s h →
      M.adv (.random ν) C (M.stalled W 1).voided A ≤ N * ε + q * δ
/-- The rules of the votes meet the premises above, and the goals on that log can be won: with nobody corrupt, a coordinator
that hangs loses both with chance 1. -/
def Met : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) (code : Ballot N → Bytes),
  (∀ π : Policy N Γ, (voteRules code π).Deaf ∧ ∀ c B, (voteModel code π).tolerates c B → #B < c.T) ∧
  ∀ (g : (x : Q) → R x) (r : Request (VoteTypes N Γ)), DetVerifier Γ → Drivable ∅ r →
    let M := voteModel (Γ := Γ) code hanging; let W := voteWire (Γ := Γ) code hanging
    1 ≤ M.adv (.fixed g) ∅ (M.stalled W 1).voided (network code hanging ∅ r) ∧
      1 ≤ M.adv (.fixed g) ∅ (M.unexplained W 1).voided (network code hanging ∅ r)
/-- **The votes over ML-DSA-65**: the clauses of MldsaVotesMeet on stalls, aborts and forgery, on that log. -/
def MldsaVotes : Prop := ∀ (full : Bool) (L : ℕ),
  let Γ := World.rom.mldsa full Stock.key L 55; let E := World.rom.env
  ∀ (N : ℕ) (code : Ballot N → Bytes) (C : Finset (Fin N)),
    let M := voteModel (Γ := Γ) code fair; let W := voteWire (Γ := Γ) code fair
    (∀ q s h : ℕ, h + (2 * L + 4) * (N + s + 1) ≤ 2 ^ 80 → ∀ A, Witness.Counted A q s h →
      M.adv E C (M.stalled W 1).voided A ≤ N / 2 ^ 204 + q * 0.98 ^ L) ∧
    (∀ A, M.adv E C (M.unexplained W 1).voided A = 0) ∧
    (Injective code → ∀ A, M.adv E C (M.unanswered 1).voided A ≤
      ∑ j ∈ univ \ C, World.rom.euf65 full L (votesToEuf M C ((votes code fair).swap.run A) j))
end Common.Threshold.Refused.Aborts

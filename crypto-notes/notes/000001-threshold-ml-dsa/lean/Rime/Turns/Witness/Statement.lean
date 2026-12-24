import Rime.Turns.Statement
import Rime.Witness.Live.Spec
/-! # Rime in turns: witnesses and controls

No witness assembles a signature. Met is won by key generation and a guess at zero values of the hash, with no session. In the
toy worlds of Runs and Unapproved each approval key is 0, so a guess of the keys runs as well. Opens holds at each table. -/
noncomputable section
namespace Rime.Turns.Witness
open Classical Finset Function Shared.Games Common Rime.Live
open Rime.Masked (setting)
variable {ρ : Row} {W : World ρ.n} {T : ℕ} {form : Form} {quorum : Bool}
/-- Each row, each number l of corrupt parties up to f, each T from f + 1 to N, both forms and both wins. -/
def Each (P : ∀ (ρ : Row) (_ : World ρ.n) (_ : ℕ) (_ : Form) (_ : Bool), Prop) : Prop :=
  ∀ ρ ∈ allowed, ∀ l < ρ.t, ∀ T, ρ.t ≤ T → T ≤ ρ.n → ∀ form quorum, ∃ W : World ρ.n, #W.C = l ∧ Capped W ∧ P ρ W T form quorum
/-- **The premises are met** in toy worlds, by classical and quantum adversaries that win with positive probability, by a guess. -/
def Met : Prop := Each fun ρ W T form quorum => Bound.MetBy (signer ρ W T form quorum)
/-- **The bound has content.** At 2^128 calls, 2^93 messages, 2^94 offers, 2^68 commitments, 2^64 sessions, five runs and one run
of h, the right side of Numbers is at most 2^-120 for some adversary (idle in the proof). -/
def Idle : Prop := Each fun ρ W T form quorum => (W.qG = 1 ∧ W.qRun = 5 ∧ W.qOff = 2 ^ 94 ∧ W.qC = 2 ^ 68 ∧ W.qS = 2 ^ 64) ∧
  ∃ U i, Bound.Fit U i ∧ ∃ A : Adversary ρ W T form quorum, Calls A (2 ^ 128) ∧ Moves A (2 ^ 93) ∧ ∀ strong,
    let ε := unit ρ (2 ^ 128) (2 ^ 93)
    (6 + W.qRun / 2 ^ 15) * ε + ∑ l, namedRndAdv W.identity (identityForger A l) + ∑ r ∈ range W.qG, runTerms U i r strong A ε ≤ 1 / 2 ^ 120
/-- A session in the play l: each honest approver sends keys, and each honest worker commits, reveals and answers attempt m.
The openings in the Sign request are the replies to Reveal, with gates after the xor with the hash of the approvers' keys.
The claim reads membership in the play and no order, and gid, μ and ssid of the gate are free. -/
def Session (l : Play (Call.Reply (T := signer ρ W T form quorum))) : Prop :=
  ∃ (S : Signers ρ T) (Wk : Workers ρ W), ∃ cms sum ctx M m gid mu ssid sd, ∃ ak : Fin ρ.n → Fin ρ.n → Key,
    (∀ p ∈ S.1 \ Wk.1, p ∉ W.C → ∃ s k, (recovered l)[s]? = some p ∧ ⟨.request s k (.approve Wk ctx M), some (ak p)⟩ ∈ l) ∧
    ∀ j ∈ Wk.1, j ∉ W.C → ∃ s k u salt y o, (recovered l)[s]? = some j ∧ (∃ r, ⟨.request s k (.commit u salt), some r⟩ ∈ l) ∧
      ⟨.request s k (.reveal u S Wk cms sum ctx M), some y⟩ ∈ l ∧ ⟨.request s k (.sign u sd (ak · j)), some o⟩ ∈ l ∧ (o m).isSome ∧
      if form = .gates then y ≠ sd j ∧ ∃ gate, sd j = xor y gate ∧ ⟨.ora (.s (.gate ⟨gid, mu, ssid, j, S, Wk, (ak · j)⟩)), gate⟩ ∈ l
      else sd j = y
/-- **A session runs to responses.** In toy worlds (on zero values in the proof) key generation and such a session have positive
probability. -/
def Runs : Prop := Each fun ρ W T form quorum => ∀ c, ∃ l, Plays (game (signer ρ W T form quorum) c) l ∧ Keyed l ∧ Session l

abbrev Answers (ρ : Row) (W : World ρ.n) (T : ℕ) := (x : Ask (setting ρ W) (Point ρ W T)) → x.Reply Point.Ans
/-- **Approvals open the gate.** Let v answer the calls of worker i, and v' p those of approver p, with the same hashes and
with one function under the key that p and i share. If Reveal replies y and each p replied ak p to Approve on the same pair,
then with gates y xor the hash of these keys opens the digest cm_i, and with tags these keys pass the test of Sign, which then
runs as Rime's. With tags y opens cm_i with no approval. -/
def Opens : Prop := ∀ (ρ : Row) (W : World ρ.n) T form g (a : Share (setting ρ W)) (v : Answers ρ W T) room u S Wk cms sum ctx M s y s' n,
  (some y, s', n) ∈ (fixed v (step form g a room (.reveal u S Wk cms sum ctx M) s)).support →
  ∃ k c, s'.base.other = some (k, some c) ∧ (form = .tags → (v (.h (.base (.commit g.gid a.i y)))).1 = cms a.i) ∧
    ∀ (a' : Fin ρ.n → Share (setting ρ W)) (v' : Fin ρ.n → Answers ρ W T) (ak : Fin ρ.n → Fin ρ.n → Key),
      (∀ p ∈ S.1 \ Wk.1, (a' p).i = p ∧ (∀ x, v' p (.h x) = v (.h x)) ∧ (∀ x, v' p (.f x) = v (.f x)) ∧
        (∀ z, v' p (.pair a.i z) = v (.pair p z)) ∧ ∃ room' t r, (some (ak p), r) ∈ (fixed (v' p) (step form g (a' p) room' (.approve Wk ctx M) t)).support) →
      (form = .gates → (v (.h (.base (.commit g.gid a.i (xor y (v (.h (.gate ⟨g.gid, c.mu, c.ssid, a.i, S, Wk, (ak · a.i)⟩)))))))).1 = cms a.i) ∧
      ∀ room' sd, fixed v (step form g a room' (.sign u sd (ak · a.i)) s') = fixed v (rime g a room' (.sign u sd) s')
/-- **A control.** Rime's own Sign answers with no approval, so that a run of f + 1 workers leaves fewer than T parties approved.
At one table and one state after Reveal, with the replies to Reveal as openings and one choice of wrong keys, it answers
attempt m, and the Sign of turns refuses in both forms. -/
def Unapproved : Prop := ∀ ρ ∈ allowed, ∀ T, ρ.t < T → T ≤ ρ.n → ∀ form, ∃ (W : World ρ.n) (g : _) (a : Share (setting ρ W)) (v : Answers ρ W T)
  (S : Signers ρ T) (Wk : Workers ρ W), ∃ room u cms sum ctx M s y s' n ak m, (∀ x, v (.h x) ∈ x.law.support) ∧
    (some y, s', n) ∈ (fixed v (step form g a room (.reveal u S Wk cms sum ctx M) s)).support ∧
    (∀ o ∈ (fixed v (step form g a room (.sign u (fun _ => y) ak) s')).support, o.1 = none) ∧
    ∃ y₀ s₀ n₀ z r, (some y₀, s₀, n₀) ∈ (fixed v (rime g a room (.reveal u Wk cms sum ctx M) s)).support ∧
      (some z, r) ∈ (fixed v (rime g a room (.sign u fun _ => y₀) s₀)).support ∧ (z m).isSome ∧
      ∀ l : List (Fin ρ.n × Note (setting ρ W)), (∀ x ∈ l, x.1 ∈ Wk.1) → ¬ Quorate T l (format ctx M)
def Claims : Prop := Met ∧ Idle ∧ Runs ∧ Opens ∧ Unapproved
end Rime.Turns.Witness

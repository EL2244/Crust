import RangeKeys.Statement.Claims
/-! # Range keys: one challenge for each nonce, and one message for each digest

A party gives its share of a response only for the challenge that it has charged at that index. Two challenges on one
nonce would give the key (`Witness.Leaks`). An echo names the digest `μ` of a message, so echoes are approvals of one message
unless two messages have one digest. -/
noncomputable section
namespace RangeKeys
open Common Classical Finset
variable {G : Setting}

/-- Two honest parties have charged different challenges at one index of one session. -/
def State.Twice (s : State G) : Prop := ∃ κ l l' v c c',
  (s.proc κ l).known v = some c ∧ (s.proc κ l').known v = some c' ∧ c ≠ c'
/-- The chance of this is at most that of two openings with one digest among the honest parties' tests, which the adversary
seeks with the gains `v`. Digests of decisions and tags are ideal, as in the game. -/
def OneChallenge : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ (𝒜 : Adversary G) (n : ℕ) (v : Gains),
  Sends Move.isHash 𝒜 n → v.Bounds Move.isHash 𝒜 →
  chance 𝒜 (·.s.Twice) ≤ v.collide 1 ((G.N + G.Λ) * (n + 2)) (1 / 2 ^ 512)
/-- Party `l` has the key vector `t` in session `κ`, and its application approved the request `r` at index `v`. -/
def State.Approved (s : State G) (κ : Fin G.U) (l : Party G) (v : ℕ) (r : Request G) (t : Vec 6 Fq) : Prop :=
  (s.proc κ l).req v = some r ∧ (s.proc κ l).t = some t
/-- Two approved requests, of any sessions and indexes, have one digest and differ in the message or the key. -/
def Ending.TwoMessages (e : Ending G) : Prop := ∃ κ l v r t κ' l' v' r' t', e.s.Approved κ l v r t ∧
  e.s.Approved κ' l' v' r' t' ∧ r.mu = r'.mu ∧ ¬ (r.msg = r'.msg ∧ (PK.of e.a t).encode = (PK.of e.a t').encode)
/-- A request is held, and fewer than `N - 2f` honest parties approved its message under its key at this index. -/
def Ending.FewApprovals (e : Ending G) : Prop := ∃ κ l π v r t, e.s.HoldsRequest κ l π v r ∧ (e.s.proc κ l).t = some t ∧
  #{j | j ∉ G.C ∧ ∃ r' t', e.s.Approved κ j v r' t' ∧ r'.msg = r.msg ∧ (PK.of e.a t').encode = (PK.of e.a t).encode} <
    G.N - 2 * G.f
/-- The chance of either is at most that of two inputs of `H` with the same first 64 bytes among the game's own calls. -/
def OneMessage : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ (𝒜 : Adversary G) (n : ℕ) (v : Gains),
  Sends Move.isHash 𝒜 n → v.Bounds Move.isHash 𝒜 →
  chance 𝒜 (fun e => e.TwoMessages ∨ e.FewApprovals) ≤ v.collide 1 ((G.N * w + 2) * (n + 2)) (1 / 2 ^ 512)
end RangeKeys

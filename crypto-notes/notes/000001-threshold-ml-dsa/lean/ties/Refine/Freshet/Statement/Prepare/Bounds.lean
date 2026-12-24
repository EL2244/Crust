import Refine.Freshet.Statement.Prepare.Relay
/-! # The claims on the game from Hello on -/
noncomputable section
namespace Refine.Freshet.Whole
open Common _root_.Freshet
section
variable [Lock] {Y : Setting}
def Move.isPoint : Move Y → Bool | .point _ | .parcel .. => true | _ => false
def Move.isSent : Move Y → Bool | .ask .. | .sign .. => true | _ => false
def Move.isGuess : Move Y → Bool | .guess _ => true | _ => false
/-- At most q calls of the tables, n requests and u guesses. -/
def Counted (A : Adversary Y) (q n u : ℕ) : Prop := ∀ i, (A i).Calls Move.isPoint q ∧ (A i).Calls Move.isSent n ∧ (A i).Calls Move.isGuess u
/-- The reduction's calls of oracles, and its other moves. -/
def hashes (Y : Setting) (q n : ℕ) : ℕ := 2 * q + (Y.K * (Y.s.f + 1) + Y.s.n + 6) * n
def moves (Y : Setting) (n : ℕ) : ℕ := (Y.s.n + 2 * Y.K + 2) * n + 1
/-- Forged identity keys, and marks that meet: two digests of messages, plans or tables or two message representatives that are equal, or one of all zeros or all ones,
among all calls of the run. These hold the calls of the model's game, about 2^28.7 for each request at 25 parties with one key of 1,024 views and 2^37.5 with 16 keys, in
the crate's shape with 48 spare nonce lots and 15 spare lots a key (computed). -/
def loss (E : Fin Y.G.D ↪ Party Y) (A : Adversary Y) (q n : ℕ) : ℝ :=
  ∑ i, Y.scheme.euf World.rom.env (toForger E A i) + ((hashes Y q n + moves Y n * (Y.G.perMove + 4) : ℕ) + 1) ^ 2 / 2 ^ 512
/-- A guess meets one of the Λ salts of the link that it names or the seed of a dealing, or two salts of a link are equal. -/
def guessed (Y : Setting) (n u : ℕ) : ℝ := (u + n * Y.s.n * Y.lots) * Y.lots / 2 ^ 256 + u * (Y.U * Y.s.n + n) / 2 ^ 512
end

/-- **A win on the code is a forgery in the model**, short of the loss, of lucky guesses and of runs in which a link fails. The model's
vouches are tokens that anyone can forge, so the bound has content only with the next part, that the reduction forges none. The reductions keep counts of calls. -/
def Carried : Prop := ∀ [Lock] (Y : Setting) E (A : Adversary Y) (q n u : ℕ), Y.Ok → Counted A q n u → Y.G.Fit ∧
  chance A (·.1) ≤ .ofReal (Dealing.chance (toModel E A) Dealing.Ending.Forged + loss E A q n + guessed Y n u) + chance A (¬ ·.2) ∧
  Dealing.forged (toModel E A) = 0 ∧
  (∀ i, (toModel E A i).Calls Dealing.Move.isHash (hashes Y q n) ∧ (toModel E A i).Calls (fun x => !Dealing.Move.isHash x) (moves Y n)) ∧
  ∀ i pk, (toForger E A i pk).Calls (·.isLeft) 0 ∧ (toForger E A i pk).Calls (·.isRight) n
/-- **The code is unforgeable from Hello on**, up to failed links, forged identity keys, lucky guesses, the loss of the dealing, the core's bound for each key of
each session, and the loss of the locks, once for the one list and on tables numbered by session. The core's bound pays ML-DSA-65's own MLWE (with exact
draws of continuous Gaussians) and SelfTargetMSIS (with two calls of H) once for the key and again for each of its L nonces. It takes ShortLived's premises on
the widths (Fit) and a nonce's image near uniform. -/
def Secure : Prop := ∀ [Lock] (Y : Setting) E (A : Adversary Y) (q n u : ℕ), Y.Ok → Counted A q n u →
  ∀ (W : ShortLived.Widths) (eS μ e δ : ℝ) (o₀ : Y.G.views.S.Off), Y.G.views.S.Fit W eS μ → 0 ≤ e → Core.ImageNear Y.G.views.S e δ → 0 ≤ δ →
  let qh := hashes Y q n; let qm := moves Y n
  chance A (·.1) ≤ chance A (¬ ·.2) + .ofReal (loss E A q n + guessed Y n u + Dealing.lossDeal Y.G (qh + qm * Y.G.perMove) +
    ∑ j ∈ Finset.range (Y.U * Y.K), Dealing.perKey W eS μ e δ o₀ (Y.G.coreCalls 0 qh qm) (Views.toCore j (Dealing.toViews (toModel E A))) +
    Views.lockLoss Y.G.views (Views.gCalls Y.G.views (qh + (Y.K + 2) * qm) qm))
/-- **The same with one term of MLWE for each key**, under the premise of the core's second bound on the image of a nonce. -/
def SecureLate : Prop := ∀ [Lock] (Y : Setting) E (A : Adversary Y) (q n u : ℕ), Y.Ok → Counted A q n u →
  ∀ (W : ShortLived.Widths) (eS μ e δ : ℝ), Y.G.views.S.Fit W eS μ → 0 ≤ e → Core.Late.RawNear W e δ → 0 ≤ δ →
  let qh := hashes Y q n; let qm := moves Y n
  chance A (·.1) ≤ chance A (¬ ·.2) + .ofReal (loss E A q n + guessed Y n u + Dealing.lossDeal Y.G (qh + qm * Y.G.perMove) +
    ∑ j ∈ Finset.range (Y.U * Y.K), Dealing.perKeyLate W eS e δ (Y.G.coreCalls 0 qh qm) (Views.toCore j (Dealing.toViews (toModel E A))) +
    Views.lockLoss Y.G.views (Views.gCalls Y.G.views (qh + (Y.K + 2) * qm) qm))

end Refine.Freshet.Whole

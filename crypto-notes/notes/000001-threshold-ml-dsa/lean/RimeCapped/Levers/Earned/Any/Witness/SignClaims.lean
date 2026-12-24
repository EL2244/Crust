import RimeCapped.Levers.Earned.Any.Witness.Claims
import RimeCapped.Levers.Earned.Plain.Statement
/-! # Witness: an honest run with earned responses and levers signs, for any signer set

The caller is that of RimeCapped/Levers/Witness/Any/Crew, which plays the coordinator and the corrupt signers. A relay sends its moves to the holders with credits. -/
noncomputable section
namespace RimeCapped.Levers.Earned.AnySet.Wit
open Classical Finset Function Common Levers.Row
open RimeEarned (Price Answer)
open RimeCapped.Wit (nothing)
open Levers.Any (Party Signers Keyed Released)
open Any.Wit (Lead Plan crewed reveals session dealt others blank)
variable {G : Sharing} {α : Type} (pr : Price) (D : Any.Draws G)

/-- The number of the state that a move names. -/
def handle : Any.Move G → ℕ
  | .open h .. | .refine h .. | .reveal h .. | .sign h .. | .respond h _ | .expire h => h | _ => 0
/-- The one response of a reply, if it holds one. -/
def single {β : Type} : Answer β → Option β | .sent [z] => some z | _ => none
/-- Each move goes out as one request, to the party that owns the state. The list o holds the owners, and i₀ is named where no state is. -/
def relay (i₀ : Party G) : (m : Any.Move G) → List (Party G) → Prog (Request G Unit) (Request.Reply D) (m.Reply D × List (Party G))
  | .commit i, o => (fun r => (r, if r.isSome then o ++ [i] else o)) <$> call (R := Request.Reply D) (.base (i, ()) (.commit i))
  | .respond h j, o => (fun r => (single r, o)) <$> call (R := Request.Reply D) (.respond (o.getD h i₀, ()) h [j])
  | m, o => (·, o) <$> call (R := Request.Reply D) (.base (o.getD (handle m) i₀, ()) m)
def relayed (i₀ : Party G) (𝒜 : Any.Adversary D) : Attacker D Unit := fun y => Prod.fst <$> (𝒜 y).serve (relay D i₀) []
/-- The plan of the session that follows n others. -/
def next (P : Plan G) (n : ℕ) : Plan G := { P with first := n * #P.S.honest }
/-- n sessions run up to Reveal and earn credit. -/
def warm (P : Plan G) (msg : Bytes) : ℕ → Lead D Unit
  | 0 => pure ()
  | n + 1 => do warm P msg n; let _ ← crewed D (next P n) (reveals D (next P n) msg).run; pure ()
/-- The whole run: the true key, n sessions that earn, and one that signs. -/
def honest (n : ℕ) (gid : Dig) (F : Bytes) (S : Signers G) (msg : Bytes) : Any.Adversary D := fun x => do
  let P : Plan G := ⟨x.1, x.2.1, ← dealt D (others x) gid, gid, F, S, 0⟩
  warm D P msg n
  (·.1.getD nothing) <$> crewed D (next P n) (session D (next P n) 55 msg).run
/-- The chance that all checks pass and the verifier with at most 55 hints accepts the result on msg at a released input, after approvals of msg alone, with one response and
n + 1 opened sessions at each honest signer, and no copy. -/
def signs (i₀ : Party G) (n : ℕ) (gid : Dig) (F : Bytes) (S : Signers G) (msg : Bytes) : ℝ :=
  Pr <| aside (V' := Two (Any.Cell.Ans D) Keyed.Ans) (fun | .inl c => c.law D | .inr c => c.law) <| show Any.Code D Prop from do
    let a ← sample (unif (Rho × Mat)); let key ← sample D.key; let checks ← sample D.checks
    let (o, s, p) ← (relayed D i₀ (honest D n gid F S msg) (a, key.shown, checks)).serve (party pr D a key) start
    s.key.elim (pure False) fun t => forged (Any.Code.hash D) (.of a t) o fun _ input => key.Passes checks ∧ weight o.2.h ≤ 55 ∧ o.1 = msg ∧
      (msg ∈ s.approved ∧ ∀ m ∈ s.approved, m = msg) ∧ Released s.flags input ∧
      (∀ i ∈ S.honest, (s.books i).res = 1 ∧ (s.books i).att = (n + 1) * G.ρ.K) ∧ p.copies = 0
/-- **The honest run can sign at row 5,** on four opened sessions, for each corrupt set, signer set, score and list, and each Off that is short on the file at the key 0 and β = 0 (Witness/Offset). The path in the proof has the matrix 0,
which is not good, the key, the nonces and the masks 0 and a constant hash, so no rate follows. -/
def RowsSign : Prop := ∀ r ∈ rows, ∀ (t : Programs r) C F, (∀ e, size (t.off ((0, 0), 0) F e 0) < 524288 - 196) →
  ∃ D : Any.Draws (r.sharing (widest t) C), D.Near (r.choice (1 / 2 ^ 60) 0) ∧ ∀ i₀ gid S msg, 0 < signs r.price D i₀ 3 gid F S msg
/-- After an honest run that gave a signature on msg, the caller bets that the key is t = 0, and signs msg' with z = 0 and no hint. -/
def later (gid : Dig) (F : Bytes) (S : Signers G) (msg msg' : Bytes) : Any.Adversary D := fun x => do
  if (← honest D 3 gid F S msg x) = nothing then pure nothing else blank D x.1 msg'
/-- **The budgets are met with moves made, and the game can be won after them.** At row 5 this caller lies within all counts of Plain.Statement, and it wins on approvals with
positive chance, after approvals and responses on another message. -/
def RowsPinned : Prop := ∀ r ∈ rows, ∀ (t : Programs r) C F, (∀ e, size (t.off ((0, 0), 0) F e 0) < 524288 - 196) →
  ∃ D : Any.Draws (r.sharing (widest t) C), D.Near (r.choice (1 / 2 ^ 60) 0) ∧ ∀ i₀ gid S msg, ∀ msg' ≠ msg,
    let 𝒜 := relayed D i₀ (later D gid F S msg msg')
    (Counted D 𝒜 (2 ^ 30) (2 ^ 30) ∧ Sparing D 𝒜 (2 ^ 30) 0 ∧ r.K * 2 ^ 30 ≤ 2 ^ 44 ∧ Any.hashes (r.sharing (widest t) C) (2 ^ 30) (4 * 2 ^ 30) ≤ 2 ^ 128) ∧
      0 < plainChance r.price D .approval 𝒜
end RimeCapped.Levers.Earned.AnySet.Wit

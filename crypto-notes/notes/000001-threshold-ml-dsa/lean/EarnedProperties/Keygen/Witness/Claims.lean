import EarnedProperties.Keygen.Statement
import RimeEarned.Keygen.Witness.Claims
/-! # Witnesses for falls with key generation

No witness recovers, opens or signs under a generated key, and none shows that the factor is needed. -/
noncomputable section
namespace EarnedProperties.Seeds.Wit
open Classical Finset Function Common RimeCapped RimeCapped.Keygen RimeEarned RimeEarned.Wit

/-- At rows 16, 17 and 18 of specs/rime-capped-any.md, read for one set (three, three and five parties on grid pieces, Q_a = 2^44), all premises of WithKeys hold
together at the prices 4, 6 and 12 for R₀ up to 2^24, with the widest sound tests (formulas on reals), no copied credit, samplers given by tables that seldom run out and toy
primitives (a verifier that accepts all, F = 0), and two terms of the bound are small, as in RimeEarned.Keys.Wit.Met. The bound divides by the pass
rate, which is not shown, and no witness takes stock pieces. -/
def Met : Prop := ∀ x ∈ [(16, 4), (17, 6), (18, 12)], ∃ r ∈ Any.rows, r.number = x.1 ∧ r.Qa = 2 ^ 44 ∧
  let ρ := r.row (Any.Wit.widest r); let κ := r.choice (1 / 2 ^ 60) 0
  RimeCapped.Fit ρ κ ∧ Earned ρ (price x.2) 0 ∧
    (∃ (D : Draws ρ) (S : Samplers ρ) (W : World ρ.T), D.Near κ ∧ Premises S W D ∧ 2 ^ 24 ≤ W.qRun ∧
      .ofReal (1 - 1 / 2 ^ 98) ≤ (Option.isSome <$> D.piece) true ∧ 1 ≤ (Option.isSome <$> D.pair) true + .ofReal (1 / 2 ^ 100)) ∧
    Real.exp (loss ρ κ / κ.a) ≤ 4 ∧ overTerm ρ ≤ 1 / 2 ^ 124
/-- At the row of FreeFits, read for one set, where the other premises of NoCheck hold, samplers given by tables and toy primitives meet those on draws and on key generation for
R₀ up to 2^24, with a pass rate near 1. -/
def MetFree : Prop := ∀ C, let ρ := (free C).ρ
  ∃ (D : Draws (RimeEarned.above ρ (cut ρ 130))) (S : Samplers _) (W : World _), D.Near (freeChoice (rate ρ 130)) ∧ Premises S W D ∧ 2 ^ 24 ≤ W.qRun ∧ 1 - 1 / 2 ^ 98 ≤ D.passRate
/-- The caller starts a run at the party i and makes it fall. -/
def startThenFall {G : Setting} {T : Signer G} (i : Party G) : Prog (Move T) Move.Reply (Option (Message G) × Key × Seat T × List (Ora T)) := do
  let m ← call (Move.act i .start); pure (m, ← call (Move.corrupt i))
/-- **A fall inside key generation** shows the seed, the run in flight, which holds the entry that was sent, and a new call that holds the fresh bytes of this run. It holds in
each state with a description, on all draws and answers. -/
def Shows : Prop := ∀ (G : Setting) (T : Signer G) (s : State T) (i : Party G), s.description ≠ none →
  Leaves (fun r => r.1.2.1 = s.seed i ∧ (∃ sigma rs e, r.1.1 = some (.one e) ∧ r.1.2.2.1.runs.getLast? = some (some (.one sigma rs e))) ∧
    (∃ pid x l c, r.1.2.2.2 = l ++ Ora.h (.run (s.seed i) pid x) :: c :: s.calls i) ∧ i ∈ r.2.fallen) ((startThenFall i).serve answer s)
/-- A Commit of a signing process adds the call that holds its fresh bytes to the list that a fall shows. -/
def ShowsCommit : Prop := ∀ (ρ : Row) pr S W (D : Draws ρ) (s : State (Form pr S W D W)) i n g a (u : Bytes), (s.seats i).signers[n]? = some (g, a) →
  Leaves (fun r => ∃ x l, r.2.calls i = l ++ Ora.s (T := Form pr S W D W) (.token g.gid a.i x) :: s.calls i)
    (answer (.act i (.request n (Request.base u .commit : Request ρ Bytes))) s)
/-- **Control: places with keys of their own count.** Take an identity scheme whose verifier accepts each signature, and a set J of all parties or of all but one. A caller with one
move and no call of an oracle names a description with keys of its own at the places of J and guesses 48 bytes of a hash. It has a positive chance of each win of size e ≥ |J|, and
none below. So the game can be won at e = T - 1, and at e = T, where the claims say nothing. The caller makes no fall, run, Recover or request. Under this scheme the term for
identity keys is near 1 (not shown), so the bound says nothing at this control. -/
def Won : Prop := ∀ (ρ : Row) pr cp (S : Samplers ρ) (D : Draws ρ) (W : World ρ.T) R₀ (J : Finset (Fin ρ.T)), W.identity = Keygen.Wit.loose → #Jᶜ ≤ 1 →
  ∃ A : Attacker (Form pr S W D W), Bounded A 0 1 ∧ ∀ w e, (#J ≤ e → 0 < chance R₀ cp w ∅ e A) ∧ (e < #J → chance R₀ cp w ∅ e A = 0)
/-- **Control: a fall uses up e.** Under the same scheme, with at most 2^256 parties, a caller names the honest keys, makes j fall and guesses. It has a positive chance at each e ≥ 1 and none at
e = 0, where the same caller with no fall has a positive chance. -/
def Falls : Prop := ∀ (ρ : Row) pr cp (S : Samplers ρ) (D : Draws ρ) (W : World ρ.T) R₀ (j : Fin ρ.T), W.identity = Keygen.Wit.loose → ρ.T ≤ 2 ^ 256 →
  ∃ f, ∀ w, let A : Attacker (Form pr S W D W) := fun vk => .ask (.name ⟨[], vk⟩) fun _ => .ask (.corrupt j) fun _ => .ret f
    let B : Attacker (Form pr S W D W) := fun vk => .ask (.name ⟨[], vk⟩) fun _ => .ret f
    (∀ e, 1 ≤ e → 0 < chance R₀ cp w ∅ e A) ∧ chance R₀ cp w ∅ 0 A = 0 ∧ 0 < chance R₀ cp w ∅ 0 B
end EarnedProperties.Seeds.Wit

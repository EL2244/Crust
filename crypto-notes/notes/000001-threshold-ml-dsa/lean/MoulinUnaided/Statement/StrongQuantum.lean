import MoulinUnaided.Statement.ReleasedQuantum
import MoulinUnaided.Statement.Strong
/-! # Unaided Moulin: strong unforgeability against quantum adversaries

The model, the counts and the added terms are those of `Statement/Quantum`. The game is that of `Statement/Strong`, and the
solvers run the simulator of `Moulin.IdealSigner.Strong`. Each quantum program below is named. The ending at the stock signer is not
stated, and the advantage against MSIS stands inside the factor and the power. -/
noncomputable section
namespace MoulinUnaided.Strong.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum
open IdealSigner (Oracle)
open IdealSigner.Released (late lastUnwritten)
open IdealSigner.Strong (toLattices toForgery selected lastPair)
open MoulinUnaided.Quantum (Start calls searched added Sized)

abbrev Forger (Q : Caps) := _root_.Quantum.Attacker Start (Move (Released.scheme Q)) Move.Reply (Forgery τ × Sig)
variable (Q : Caps) (C : Finset ℕ) (𝒜 : Forger Q)

/-- The game of `forgery` as code around the adversary. -/
def game : Code Start (Move.Reply (S := Released.scheme Q)) (Forgery τ × Sig) Unit Oracle.Answer Prop where
  σ := Config (Released.scheme Q)
  first _ := (fun r => (((), fun i => if i ∈ C then some (r.2.1 i) else none), ⟨⟨(), C.toList.map .corrupt⟩, r.2.1, r.2.2⟩)) <$>
    (Released.scheme Q).setup
  host := (Released.model Q).answer
  last := (Released.model Q).strong (marking _) 4
/-- **The chance of the shadow is the chance by Born's rule.** -/
def Played : Prop := ∀ Q C, (∀ A, forgery Q C A = (Env.random Oracle.law).Pr ((game Q C).run A ())) ∧
  Law.Pointwise Move.isOracle (fun _ => true) 1 (game Q C).host ∧ Tabled (.random Oracle.law) (fun _ => true) ∧
  ∀ (𝒜 : Forger Q) q d h (T : Mixture (.random Oracle.law) fun _ => true), 𝒜.Caps Move.isOracle 1 q d h →
    forgery Q C 𝒜.shadow = (∫⁻ ω, ∑' s, (T.part ω).start s * ((𝒜.inside (game Q C)).tree ()).form (T.part ω).answer
      (value (T.part ω).answer) (fun r => if r.1 then 1 else 0) 𝒜.start s ∂T.μ).toReal

/-! ## The reduction -/
/-- The two steps to the ideal signer as one code. -/
def code : Code Start (Move.Reply (S := Released.scheme Q)) (Forgery τ × Sig) Unit IdealSigner.Call.Reply (IdealSigner.Output × Sig) where
  σ := Config (Released.shadow Q) × Core.Public × Core.Notes
  first _ := pure (((), fun i => if i ∈ C then some .init else none),
    ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, ⟨0, 0, fun _ => none, fun _ => none⟩), .init _⟩,
    .init, ⟨fun _ => ⟨0, 0, 0, 0, 0, default, 0⟩, 0, fun _ _ => ⟨0, 0, 0, 0, True⟩, []⟩)
  host x u := (fun r => (r.1.1, r.1.2, r.2)) <$> (Released.Quantum.coreHost Q x u.1).serve (Core.simulate Q) u.2
  last f u := pure (⟨some (f.1.msg, f.1.sig), u.2.2.guesses⟩, f.2)
/-- The quantum caller of the ideal signer. -/
def circuit (h M : ℕ) : _root_.Quantum.Attacker Unit IdealSigner.Call IdealSigner.Call.Reply (IdealSigner.Output × Sig) :=
  (𝒜.inside (code Q C)).trimmed IdealSigner.Call.isOracle (⟨none, []⟩, ⟨[], 0, fun _ => false⟩) (h + 462 * M)
/-- The adversary makes `q` quantum calls in `d` layers, `h` classical calls of the oracles and `M` other moves. -/
def Counts (q d h M : ℕ) : Prop := 𝒜.Caps Move.isOracle 1 q d h ∧ Sends Move.isOracle 𝒜.shadow M
/-- Each classical adversary is a quantum one with no quantum call. -/
def Covers : Prop := ∀ Q (A : Adversary (Released.scheme Q) (Forgery τ × Sig)) h M, (∀ i, Law.Calls Move.isOracle (A i) h) → Sends Move.isOracle A M →
  ∃ 𝒜 : Forger Q, 𝒜.shadow = A ∧ Counts Q 𝒜 0 0 h M
/-- **The reduction is a quantum program with the adversary's quantum calls and layers.** -/
def Lifted : Prop := ∀ Q C, (∀ A, reduction Q C A = (code Q C).run A) ∧
  Light Move.isOracle IdealSigner.Call.isOracle (code Q C).host 462 96 ∧
  ∀ 𝒜 q d h M, Counts Q 𝒜 q d h M → let B := circuit Q C 𝒜 h M
    Same (reduction Q C 𝒜.shadow ()) (B.shadow ()) ∧ B.Caps IdealSigner.Call.isOracle 1 q d (h + 462 * M) ∧
    Sends IdealSigner.Call.isOracle B.shadow (96 * M) ∧
    ∀ enc : (β : Type) → β → 𝒜.S.V, 𝒜.Usual Move.isOracle (fun x => enc x.Reply) q d h →
      B.Usual IdealSigner.Call.isOracle (fun y => enc y.Reply) q d (h + 462 * M)

/-! ## The solvers -/
section
open IdealSigner (Instance Output State Table)
variable {β : Type} (last : Output × Sig → Instance → State × Table → IdealSigner.Code β)
/-- The simulator for the strong form with the last step `last`, around the circuit. -/
def solver (h M : ℕ) := (circuit Q C 𝒜 h M).through (IdealSigner.Strong.reduction Q.signer last)
/-- The claim `MoulinUnaided.Quantum.Solves` for this simulator. -/
def Solves : Prop := ∀ Q C 𝒜 q d h M, Counts Q 𝒜 q d h M →
  let L := IdealSigner.Strong.reduction Q.signer last; let B := (circuit Q C 𝒜 h M).shadow; let P := solver Q C 𝒜 last h M
  let all := Sum.elim (fun _ => true) fun _ => true
  (∀ i, Same (L.run B i) (aside Oracle.law (P.shadow i))) ∧ P.Within all (Law.Plain all · 1) q d (calls h M) ∧
  (∀ i, (L.wrap (fun t => {y | t.2 y ≠ none}.encard ≤ (16 * Q.attempts : ℕ)) IdealSigner.reading (fun u => (u.1, u.2.1.2)) i).Counted
    IdealSigner.Call.isOracle (fun _ => true) B (64 * (96 * M + 2))) ∧
  ∀ enc : (β : Type) → β → 𝒜.S.V, Hop.Codes Move.isOracle (Move.Reply (S := Released.scheme Q)) enc →
    𝒜.Usual Move.isOracle (fun x => enc x.Reply) q d h → ∃ (G : Type) (_ : Fintype G) (_ : AddCommGroup G)
      (enc' : (β : Type) → β → 𝒜.S.V × G) (side : (z : Oracle) → z.Answer → 𝒜.S.V × G), ∀ b,
      ∃ P' ∈ Hop.circuits L (fun _ => true) (Hop.Widen.padded G (circuit Q C 𝒜 h M)) b (calls h M) 1
        (Hop.codes (fun _ => enc' Out) side), Hop.Algorithm Oracle.law (fun _ => true) enc' side q d (calls h M) (L.run B) P'
end
/-- **The five solvers are quantum programs with the adversary's quantum calls and layers.** The premise is the theorem
`Moulin.IdealSigner.Strong.solvers_cheap`. -/
def Solvers : Prop := IdealSigner.Strong.Cheap → Solves (selected IdealSigner.lastForgery) ∧ Solves (selected IdealSigner.lastKey) ∧
  Solves (selected lastUnwritten) ∧ Solves (selected IdealSigner.lastTarget) ∧ Solves lastPair

/-! ## The bound -/
/-- At most `2^60` attempts and `2^61` batches, an order up to `2^16`, and the adversary's counts. The added terms pass 1 near `2^170` calls in as many layers or `2^158` moves,
and the factor voids the bound from `2^45` resharings on. A search among the challenges voids it once depth times calls nears `2^225`, so from about `2^113` calls in as many layers. -/
def Inside (α : ℝ) (q d h M : ℕ) : Prop :=
  Q.names = 1 ∧ IdealSigner.Range Q.signer α ∧ Counts Q 𝒜 q d h M ∧ q + h + 558 * M ≤ 2 ^ 256
/-- **A quantum forger** gives quantum solvers for MLWE, SelfTargetMSIS and MSIS at the parameters of ML-DSA-65, and also a key-only
forger with `t` in full, a finder of the key or a solver for MSIS. -/
def Secure : Prop := ∀ Q C 𝒜 α q d h M, Inside Q 𝒜 α q d h M → let B := (circuit Q C 𝒜 h M).shadow
  forgery Q C 𝒜.shadow ≤ IdealSigner.bound Q.resharings Q.attempts α (late (toLattices Q.signer B)) + added Q q d h M ∧
  forgery Q C 𝒜.shadow ≤ IdealSigner.bound Q.resharings Q.attempts α
    (late (toForgery Q.signer B + searched q d h M)) + added Q q d h M
/-- **In numbers**, at `2^22` resharings, `2^55` batches, `2^60` attempts, `2^140` calls and `2^128` moves. The factor 1.02 of
`MoulinUnaided.Quantum.Figure` becomes 2.6. -/
def Figure : Prop := ∀ Q C 𝒜 q d h M, Sized Q q d h M → Counts Q 𝒜 q d h M → let B := (circuit Q C 𝒜 h M).shadow
  forgery Q C 𝒜.shadow ≤ 2.6 * (toForgery Q.signer B + 1 / 2 ^ 148) ^ (0.9978 : ℝ) + 1 / 2 ^ 71 ∧
  forgery Q C 𝒜.shadow ≤ 2.6 * (toLattices Q.signer B + 1 / 2 ^ 199) ^ (0.9978 : ℝ) + 1 / 2 ^ 71
/-- The two bounds, given those on the ideal signer. -/
def Composes : Prop := IdealSigner.Strong.Quantum → Secure ∧ (IdealSigner.Strong.Figure → Figure)
end MoulinUnaided.Strong.Quantum

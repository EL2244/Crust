import MoulinUnaided.Statement.Quantum
import MoulinUnaided.Statement.Released
/-! # Unaided Moulin with late approval, against quantum adversaries

The model, the counts and the added terms are those of `Statement/Quantum`. The game is that of `Statement/Released`, and the
solvers run the simulator of `Moulin.IdealSigner.Released`. Each quantum program below is named. The claims on the ideal signer
enter as premises of `Solvers` and `Composes`, and `MoulinUnaided/Released/Main` puts them in.

The solvers hold ExpandA and the weights as private random functions, so each problem is assumed hard for quantum solvers
with such functions. `Inside` admits `2^256` calls, but the added terms pass 1 near `2^170` calls (classical, or of free depth) or `2^158` moves. At `2^140` quantum
calls of free depth the solvers' advantages may themselves be near 1, so `2^-71` in `Figure` leads only where depth times calls
is below about `2^151` and the solvers' work is more than 72 bits below the price of the lattice problems. -/
noncomputable section
namespace MoulinUnaided.Released.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum
open IdealSigner (Oracle)
open IdealSigner.Released (late toLattices toForgery toStock)
open MoulinUnaided.Quantum (Start calls carry searched added Sized)

abbrev Forger (Q : Caps) := _root_.Quantum.Attacker Start (Move (scheme Q)) Move.Reply (Forgery τ)
variable (Q : Caps) (C : Finset ℕ) (𝒜 : Forger Q)

/-- The game of `forgery` as code around the adversary. -/
def game : Code Start (Move.Reply (S := scheme Q)) (Forgery τ) Unit Oracle.Answer Prop where
  σ := Config (scheme Q)
  first _ := (fun r => (((), fun i => if i ∈ C then some (r.2.1 i) else none), ⟨⟨(), C.toList.map .corrupt⟩, r.2.1, r.2.2⟩)) <$>
    (scheme Q).setup
  host := (model Q).answer
  last := (model Q).unreleased 4
/-- **The chance of the shadow is the chance by Born's rule.** -/
def Played : Prop := ∀ Q C, (∀ A, forgery Q C A = (Env.random Oracle.law).Pr ((game Q C).run A ())) ∧
  Law.Pointwise Move.isOracle (fun _ => true) 1 (game Q C).host ∧ Tabled (.random Oracle.law) (fun _ => true) ∧
  ∀ (𝒜 : Forger Q) q d h (T : Mixture (.random Oracle.law) fun _ => true), 𝒜.Caps Move.isOracle 1 q d h →
    forgery Q C 𝒜.shadow = (∫⁻ ω, ∑' s, (T.part ω).start s * ((𝒜.inside (game Q C)).tree ()).form (T.part ω).answer
      (value (T.part ω).answer) (fun r => if r.1 then 1 else 0) 𝒜.start s ∂T.μ).toReal

/-! ## The reduction -/
/-- The host that the step from the scheme to the core puts around the adversary. -/
def coreHost (x : Move (scheme Q)) (g : Config (shadow Q)) : Cored (x.Reply × Config (shadow Q)) :=
  (toShadow Q x).serve (capped (shadow Q) Q).answer g
/-- The two steps to the ideal signer as one code. -/
def code : Code Start (Move.Reply (S := scheme Q)) (Forgery τ) Unit IdealSigner.Call.Reply IdealSigner.Output where
  σ := Config (shadow Q) × Core.Public × Core.Notes
  first _ := pure (((), fun i => if i ∈ C then some .init else none),
    ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, ⟨0, 0, fun _ => none, fun _ => none⟩), .init _⟩,
    .init, ⟨fun _ => ⟨0, 0, 0, 0, 0, default, 0⟩, 0, fun _ _ => ⟨0, 0, 0, 0, True⟩, []⟩)
  host x u := (fun r => (r.1.1, r.1.2, r.2)) <$> (coreHost Q x u.1).serve (Core.simulate Q) u.2
  last f u := pure ⟨some (f.msg, f.sig), u.2.2.guesses⟩
/-- The quantum caller of the ideal signer. -/
def circuit (h M : ℕ) : _root_.Quantum.Attacker Unit IdealSigner.Call IdealSigner.Call.Reply IdealSigner.Output :=
  (𝒜.inside (code Q C)).trimmed IdealSigner.Call.isOracle ⟨none, []⟩ (h + 462 * M)
/-- The adversary makes `q` quantum calls in `d` layers, `h` classical calls of the oracles and `M` other moves. -/
def Counts (q d h M : ℕ) : Prop := 𝒜.Caps Move.isOracle 1 q d h ∧ Sends Move.isOracle 𝒜.shadow M
/-- Each classical adversary is a quantum one with no quantum call. -/
def Covers : Prop := ∀ Q (A : Adversary (scheme Q) (Forgery τ)) h M, (∀ i, Law.Calls Move.isOracle (A i) h) → Sends Move.isOracle A M →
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
variable {β : Type} (last : Output → Instance → State × Table → IdealSigner.Code β)
/-- The simulator for late approval with the last step `last`, around the circuit. -/
def solver (h M : ℕ) := (circuit Q C 𝒜 h M).through (IdealSigner.Released.reduction Q.signer last)
/-- The claim `MoulinUnaided.Quantum.Solves` for this simulator. A slot reads the instance and the table of written values alone. -/
def Solves : Prop := ∀ Q C 𝒜 q d h M, Counts Q 𝒜 q d h M →
  let L := IdealSigner.Released.reduction Q.signer last; let B := (circuit Q C 𝒜 h M).shadow; let P := solver Q C 𝒜 last h M
  let all := Sum.elim (fun _ => true) fun _ => true
  (∀ i, Same (L.run B i) (aside Oracle.law (P.shadow i))) ∧ P.Within all (Law.Plain all · 1) q d (calls h M) ∧
  (∀ i, (L.wrap (fun t => {y | t.2 y ≠ none}.encard ≤ (16 * Q.attempts : ℕ)) IdealSigner.reading (fun u => (u.1, u.2.1.2)) i).Counted
    IdealSigner.Call.isOracle (fun _ => true) B (64 * (96 * M + 2))) ∧
  (∀ u x, x.isOracle → L.host x u = (·, u) <$> IdealSigner.reading (u.1, u.2.1.2) x) ∧
  ∀ enc : (β : Type) → β → 𝒜.S.V, Hop.Codes Move.isOracle (Move.Reply (S := scheme Q)) enc →
    𝒜.Usual Move.isOracle (fun x => enc x.Reply) q d h → ∃ (G : Type) (_ : Fintype G) (_ : AddCommGroup G)
      (enc' : (β : Type) → β → 𝒜.S.V × G) (side : (z : Oracle) → z.Answer → 𝒜.S.V × G), ∀ b,
      ∃ P' ∈ Hop.circuits L (fun _ => true) (Hop.Widen.padded G (circuit Q C 𝒜 h M)) b (calls h M) 1
        (Hop.codes (fun _ => enc' Out) side), Hop.Algorithm Oracle.law (fun _ => true) enc' side q d (calls h M) (L.run B) P'
variable (pre : Bytes) (S : LowBits.Solver) (N : ℕ) (F : (Instance → World.rom.Prog β) → Instance → World.rom.Prog (Bytes × Sig))
/-- The forger against the stock signer has the distribution of the solver inside `carry`, with `N + w` more classical calls. -/
def Carries (w : ℕ) : Prop := ∀ Q C 𝒜 q d h M, Counts Q 𝒜 q d h M →
  let P := (solver Q C 𝒜 last h M).inside (carry pre S N F); let o := Sum.elim Sum.isLeft fun _ => true
  (∀ k, Same (LowBits.reduce .rom pre S N (LowBits.silent .rom (F ((IdealSigner.Released.reduction Q.signer last).run
    (circuit Q C 𝒜 h M).shadow))) k) (aside Oracle.law (P.shadow k))) ∧ P.Within o (Law.Plain o · 1) q d (N + calls h M + w)
end
/-- **The four solvers, and the two forgers against the stock signer, are quantum programs with the adversary's quantum calls
and layers.** -/
def Programs : Prop :=
  (Solves IdealSigner.lastForgery ∧ Solves IdealSigner.lastKey ∧ Solves IdealSigner.Released.lastUnwritten ∧
    Solves IdealSigner.lastTarget) ∧
  ∀ pre S N L, Carries IdealSigner.lastForgery pre S N id 0 ∧
    Carries IdealSigner.lastKey pre S N (KeyOnly.signWith .rom pre L) (2 * L + 2)
/-- The same, given cheap solvers for the ideal signer. -/
def Solvers : Prop := IdealSigner.Released.Cheap → Programs

/-! ## The bound -/
/-- At most `2^60` attempts and `2^61` batches, an order up to `2^16`, and the adversary's counts. -/
def Inside (α : ℝ) (q d h M : ℕ) : Prop :=
  Q.names = 1 ∧ IdealSigner.Range Q.signer α ∧ Counts Q 𝒜 q d h M ∧ q + h + 558 * M ≤ 2 ^ 256
/-- **A quantum forger** gives quantum solvers for MLWE and SelfTargetMSIS at the parameters of ML-DSA-65, and also a key-only
forger with `t` in full or a finder of the key. -/
def Secure : Prop := ∀ Q C 𝒜 α q d h M, Inside Q 𝒜 α q d h M → let B := (circuit Q C 𝒜 h M).shadow
  forgery Q C 𝒜.shadow ≤ IdealSigner.bound Q.resharings Q.attempts α (late (toLattices Q.signer B)) + added Q q d h M ∧
  forgery Q C 𝒜.shadow ≤ IdealSigner.bound Q.resharings Q.attempts α
    (late (toForgery Q.signer B + searched q d h M)) + added Q q d h M
/-- **The same, ending in EUF-CMA of the stock signer** with the stock public key. It says nothing below about `N = 2^38`, the
signatures that the forgers ask for. Their work to solve for `t₀` is not counted. -/
def AtStock : Prop := ∀ Q C 𝒜 α q d h M pre S N L, Inside Q 𝒜 α q d h M → 814 ≤ L → L ≤ 2 ^ 64 →
  forgery Q C 𝒜.shadow ≤ IdealSigner.bound Q.resharings Q.attempts α
    (late (toStock Q.signer (circuit Q C 𝒜 h M).shadow pre S N L + searched q d h M)) + added Q q d h M
/-- **In numbers**, at the sizes of `MoulinUnaided.Quantum.Figure`, whose factor 1.02 becomes 2.6. -/
def Figure : Prop := ∀ Q C 𝒜 q d h M, Sized Q q d h M → Counts Q 𝒜 q d h M → let B := (circuit Q C 𝒜 h M).shadow
  forgery Q C 𝒜.shadow ≤ 2.6 * (toForgery Q.signer B + 1 / 2 ^ 148) ^ (0.9978 : ℝ) + 1 / 2 ^ 71 ∧
  forgery Q C 𝒜.shadow ≤ 2.6 * (toLattices Q.signer B + 1 / 2 ^ 199) ^ (0.9978 : ℝ) + 1 / 2 ^ 71
/-- The three bounds, given those on the ideal signer. -/
def Composes : Prop := IdealSigner.Released.Quantum → Secure ∧ (IdealSigner.Released.AtStock → AtStock) ∧
  (IdealSigner.Released.Figure → Figure)
end MoulinUnaided.Released.Quantum

import MoulinUnaided.Statement.Composed
import Moulin.IdealSigner.Statement.Stock
/-! # Unaided Moulin over the board, against quantum adversaries

The adversary calls `H`, ExpandA and the hash of the weights in superposition. Its other moves are classical: the steps that
it starts at honest parties, and its calls of the preprocessing and the board. It makes `q` quantum calls in `d` layers, `h`
classical calls of the oracles and `M` other moves.

Each quantum program below is named. It has the adversary's own registers, first vector, operations, slots and layers, with
classical code between them (`Quantum.Attacker.inside`). The game and the steps to the ideal signer answer an oracle call by
the same call and keep their state, so they read no data in superposition. The solvers read their table of written values
at the called point, and they simulate two private oracles.

The claims on the ideal signer enter as premises of `Solvers` and `Composes`. `Moulin.IdealSigner.Main` proves them, and
`MoulinUnaided/Secure/Main` puts them in. Calls are counted, and gates, time and memory
are not. Corruption is static, there is one key generation (`ManyQuantum` has many), and a check names one value
(`Q.names = 1`). What is ideal and what is left out is listed in `Scheme`, `Prep` and `Moulin.IdealSigner.Statement`. The board is ideal,
so nothing here covers the hash commitments or the PRF of `Wire`.

`Inside` admits `2^256` calls, but the added terms are cubic in the calls and pass 1 at `2^170` calls (classical, or of free depth) or `2^158` moves (`AtStock.Board.Cubic`), so the
classical bounds of `Composed` and `AtStock/Board` reach further. By estimate a search among the challenges puts the solvers' advantage near 1 once layers times quantum calls near `2^225`. -/
noncomputable section
namespace MoulinUnaided.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum
open IdealSigner (Oracle)

/-- What the adversary gets at the start: the states of the corrupt parties. -/
abbrev Start := Unit × (ℕ → Option Machine)
abbrev Forger (Q : Caps) := _root_.Quantum.Attacker Start (Move (scheme Q)) Move.Reply (Forgery τ)
variable (Q : Caps) (C : Finset ℕ) (𝒜 : Forger Q)

/-! ## The game -/
/-- The game of `forgery` as code around the adversary. -/
def game : Code Start (Move.Reply (S := scheme Q)) (Forgery τ) Unit Oracle.Answer Prop where
  σ := Config (scheme Q)
  first _ := (fun r => (((), fun i => if i ∈ C then some (r.2.1 i) else none), ⟨⟨(), C.toList.map .corrupt⟩, r.2.1, r.2.2⟩)) <$>
    (scheme Q).setup
  host := (model Q).answer
  last := (model Q).unanswered 4
/-- **The chance of the shadow is the chance by Born's rule.** The game answers an oracle call by that one call. So on tables
that are drawn whole, `forgery` is the weight of the branches of the quantum run on which the adversary wins. -/
def Played : Prop := ∀ Q C, (∀ A, forgery Q C A = (Env.random Oracle.law).Pr ((game Q C).run A ())) ∧
  Law.Pointwise Move.isOracle (fun _ => true) 1 (game Q C).host ∧ Tabled (.random Oracle.law) (fun _ => true) ∧
  ∀ (𝒜 : Forger Q) q d h (T : Mixture (.random Oracle.law) fun _ => true), 𝒜.Caps Move.isOracle 1 q d h →
    forgery Q C 𝒜.shadow = (∫⁻ ω, ∑' s, (T.part ω).start s * ((𝒜.inside (game Q C)).tree ()).form (T.part ω).answer
      (value (T.part ω).answer) (fun r => if r.1 then 1 else 0) 𝒜.start s ∂T.μ).toReal

/-! ## The reduction -/
/-- The two steps to the ideal signer as one code: the host of the step to the core, served by the simulator. -/
def code : Code Start (Move.Reply (S := scheme Q)) (Forgery τ) Unit IdealSigner.Call.Reply IdealSigner.Output where
  σ := Config (shadow Q) × Core.Public × Core.Notes
  first _ := pure (((), fun i => if i ∈ C then some .init else none),
    ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, ⟨0, 0, fun _ => none, fun _ => none⟩), .init _⟩,
    .init, ⟨fun _ => ⟨0, 0, 0, 0, 0, default, 0⟩, 0, fun _ _ => ⟨0, 0, 0, 0, True⟩, []⟩)
  host x u := (fun r => (r.1.1, r.1.2, r.2)) <$> (coreHost Q x u.1).serve (Core.simulate Q) u.2
  last f u := pure ⟨some (f.msg, f.sig), u.2.2.guesses⟩
/-- The quantum caller of the ideal signer. It stops before a classical call past `h + 462 M`, which only branches of
weight 0 reach. -/
def circuit (h M : ℕ) : _root_.Quantum.Attacker Unit IdealSigner.Call IdealSigner.Call.Reply IdealSigner.Output :=
  (𝒜.inside (code Q C)).trimmed IdealSigner.Call.isOracle ⟨none, []⟩ (h + 462 * M)
/-- The adversary's counts. -/
def Counts (q d h M : ℕ) : Prop := 𝒜.Caps Move.isOracle 1 q d h ∧ Sends Move.isOracle 𝒜.shadow M
/-- Each classical adversary is a quantum one with no quantum call. -/
def Covers : Prop := ∀ Q (A : Adversary (scheme Q) (Forgery τ)) h M, (∀ i, Law.Calls Move.isOracle (A i) h) → Sends Move.isOracle A M →
  ∃ 𝒜 : Forger Q, 𝒜.shadow = A ∧ Counts Q 𝒜 0 0 h M
/-- **The reduction is a quantum program with the adversary's quantum calls and layers.** The code is the reduction's own, and
its host is light. The circuit has the reduction's distribution under every host. If each slot of the adversary adds a
fixed code of one answer, as in the usual model, so does each slot of the circuit. -/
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
/-- The simulator of the ideal signer with the last step `last`, around the circuit. Its private oracles stand beside `H`. -/
def solver (h M : ℕ) := (circuit Q C 𝒜 h M).through (IdealSigner.reduction Q.signer last)
/-- The classical calls of a solver: the adversary's, the reduction's, and 64 for each message to the ideal signer, for the first step of its simulator and for the last. -/
def calls (h M : ℕ) : ℕ := h + 462 * M + 64 * (96 * M + 2)
/-- The classical solver around the circuit has the distribution of `solver`, which has `q` slots in `d` layers. A slot makes at
most one call, after a look at the instance and at a table of at most 16 written values an attempt. If the adversary is of
the usual model, with answers coded by type, then one of the three `Hop.circuits` runs the solver in that model with the same counts. -/
def Solves : Prop := ∀ Q C 𝒜 q d h M, Counts Q 𝒜 q d h M →
  let L := IdealSigner.reduction Q.signer last; let B := (circuit Q C 𝒜 h M).shadow; let P := solver Q C 𝒜 last h M
  let all := Sum.elim (fun _ => true) fun _ => true
  (∀ i, Same (L.run B i) (aside Oracle.law (P.shadow i))) ∧ P.Within all (Law.Plain all · 1) q d (calls h M) ∧
  (∀ i, (L.wrap (fun t => {y | t.2 y ≠ none}.encard ≤ (16 * Q.attempts : ℕ)) IdealSigner.reading (fun u => (u.1, u.2.2)) i).Counted
    IdealSigner.Call.isOracle (fun _ => true) B (64 * (96 * M + 2))) ∧
  ∀ enc : (β : Type) → β → 𝒜.S.V, Hop.Codes Move.isOracle (Move.Reply (S := scheme Q)) enc →
    𝒜.Usual Move.isOracle (fun x => enc x.Reply) q d h → ∃ (G : Type) (_ : Fintype G) (_ : AddCommGroup G)
      (enc' : (β : Type) → β → 𝒜.S.V × G) (side : (z : Oracle) → z.Answer → 𝒜.S.V × G), ∀ b,
      ∃ P' ∈ Hop.circuits L (fun _ => true) (Hop.Widen.padded G (circuit Q C 𝒜 h M)) b (calls h M) 1
        (Hop.codes (fun _ => enc' Out) side), Hop.Algorithm Oracle.law (fun _ => true) enc' side q d (calls h M) (L.run B) P'
variable (pre : Bytes) (S : LowBits.Solver) (N : ℕ) (F : (Instance → World.rom.Prog β) → Instance → World.rom.Prog (Bytes × Sig))
/-- The code that carries a solver to the game of the stock signer. It asks for `N` signatures and solves for `t₀`, passes the
solver's calls on, and ends as `F` does on the solver's output. -/
def carry : Code Instance (Two (fun _ : Bytes => Out) Oracle.Answer) β Instance
    (Two (Two (fun _ : Bytes => Out) fun _ : Bytes => Option Sig) Oracle.Answer) (Bytes × Sig) where
  σ := Instance
  first k := (fun rows => let k' := (k.1, k.2 + modq (S.solve (List.ofFn rows).reduceOption)); (k', k')) <$>
    (each N fun _ => LowBits.probe .rom pre k).via fun y => .ask (.inl y) .ret
  host | .inl y, k => .ask (.inl (.inl y)) (.ret ⟨·, k⟩) | .inr z, k => .ask (.inr z) (.ret ⟨·, k⟩)
  last b k := (F (fun _ => pure b) k).via fun y => .ask (.inl (.inl y)) .ret
/-- The forger against the stock signer has the distribution of the solver inside `carry`, with `N + w` more classical calls. -/
def Carries (w : ℕ) : Prop := ∀ Q C 𝒜 q d h M, Counts Q 𝒜 q d h M →
  let P := (solver Q C 𝒜 last h M).inside (carry pre S N F); let o := Sum.elim Sum.isLeft fun _ => true
  (∀ k, Same (LowBits.reduce .rom pre S N (LowBits.silent .rom (F ((IdealSigner.reduction Q.signer last).run
    (circuit Q C 𝒜 h M).shadow))) k) (aside Oracle.law (P.shadow k))) ∧ P.Within o (Law.Plain o · 1) q d (N + calls h M + w)
end
/-- **The four solvers, and the two forgers against the stock signer, are quantum programs with the adversary's quantum calls
and layers.** -/
def Programs : Prop :=
  (Solves IdealSigner.lastForgery ∧ Solves IdealSigner.lastKey ∧ Solves IdealSigner.lastVerdict ∧ Solves IdealSigner.lastTarget) ∧
  ∀ pre S N L, Carries IdealSigner.lastForgery pre S N id 0 ∧
    Carries IdealSigner.lastKey pre S N (KeyOnly.signWith .rom pre L) (2 * L + 2)
/-- The same, given cheap solvers for the ideal signer. -/
def Solvers : Prop := IdealSigner.Cheap → Programs

/-! ## The bound -/
/-- The gains of the circuit in the games on oracles. -/
def gains (q d h M : ℕ) : Gains := .quantum q d (h + 462 * M)
/-- The chance of a message whose `μ` equals `H(pk)`. -/
def searched (q d h M : ℕ) : ℝ := (gains q d h M).search 1 (64 * (96 * M + 2)) (1 / 2 ^ 512)
/-- The chance that two messages have one `μ`, which is cubic in the calls, and `P^-3` for each check, load and attempt. -/
def added (q d h M : ℕ) : ℝ := (gains q d h M).collide 1 (64 * (96 * M + 2)) (1 / 2 ^ 512) + Q.checks
/-- At most `2^60` attempts and `2^61` batches, an order up to `2^16`, and the adversary's counts. -/
def Inside (α : ℝ) (q d h M : ℕ) : Prop :=
  Q.names = 1 ∧ IdealSigner.Range Q.signer α ∧ Counts Q 𝒜 q d h M ∧ q + h + 558 * M ≤ 2 ^ 256
/-- **A quantum forger against the scheme** gives quantum solvers for MLWE and SelfTargetMSIS at the parameters of ML-DSA-65,
and also a key-only forger against ML-DSA-65 with `t` in full or a finder of its key. -/
def Secure : Prop := ∀ Q C 𝒜 α q d h M, Inside Q 𝒜 α q d h M → let B := (circuit Q C 𝒜 h M).shadow
  forgery Q C 𝒜.shadow ≤ IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer B) + added Q q d h M ∧
  forgery Q C 𝒜.shadow ≤ IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toForgery Q.signer B + searched q d h M) + added Q q d h M
/-- **The same, ending in EUF-CMA of the stock signer** with the stock public key. It covers classical forgers (`Covers`) at the cubic term, and `AtStock.Board.Single` at a quadratic one. -/
def AtStock : Prop := ∀ Q C 𝒜 α q d h M pre S N L, Inside Q 𝒜 α q d h M → 814 ≤ L → L ≤ 2 ^ 64 →
  forgery Q C 𝒜.shadow ≤ IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toStock Q.signer (circuit Q C 𝒜 h M).shadow pre S N L + searched q d h M) + added Q q d h M
/-- At `2^22` resharings, `2^55` batches, `2^60` attempts, `2^140` calls and `2^128` moves. -/
def Sized (q d h M : ℕ) : Prop :=
  Q.names = 1 ∧ Q.resharings ≤ 2 ^ 22 ∧ Q.batches ≤ 2 ^ 55 ∧ Q.attempts ≤ 2 ^ 60 ∧ d ≤ q ∧ q + h ≤ 2 ^ 140 ∧ M ≤ 2 ^ 128
/-- **The added terms** stay below `2^-71`, nearly all of it for the checks. -/
def Small : Prop := ∀ (Q : Caps) q d h M, Sized Q q d h M → added Q q d h M ≤ 1 / 2 ^ 71 ∧ searched q d h M ≤ 1 / 2 ^ 228
/-- **In numbers**, at the order `2^12`. -/
def Figure : Prop := ∀ Q C 𝒜 q d h M, Sized Q q d h M → Counts Q 𝒜 q d h M → let B := (circuit Q C 𝒜 h M).shadow
  forgery Q C 𝒜.shadow ≤ 1.02 * (IdealSigner.toForgery Q.signer B + 1 / 2 ^ 148) ^ (0.9978 : ℝ) + 1 / 2 ^ 71 ∧
  forgery Q C 𝒜.shadow ≤ 1.02 * (IdealSigner.toLattices Q.signer B + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) + 1 / 2 ^ 71
/-- The three bounds, given those on the ideal signer. -/
def Composes : Prop := IdealSigner.Quantum → Secure ∧ (IdealSigner.AtStock → AtStock) ∧
  (IdealSigner.Figure → Figure)
end MoulinUnaided.Quantum

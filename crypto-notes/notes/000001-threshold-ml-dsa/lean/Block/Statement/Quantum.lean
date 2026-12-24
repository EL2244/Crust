import Block.Statement.Composed
import MoulinUnaided.Statement.Quantum
/-! # Blocks over the board, against quantum adversaries

The adversary calls `H`, ExpandA and the hash of the weights in superposition. Its other moves are classical: the steps that
it starts at honest parties, and its calls of the preprocessing, the coin and the board. It makes `q` quantum calls in `d` layers,
`h` classical calls of the oracles and `M` other moves.

Each quantum program below is named. It has the adversary's own registers, first vector, operations, slots and layers, with
classical code between them (`Quantum.Attacker.inside`). The game and the steps to the ideal signer answer an oracle call by
the same call and keep their state, so they read no data in superposition.

The solvers do more in superposition, and no claim here prices it. At each point where `H` is called they read a table of written values, which
holds up to 16 values for each attempt, so up to `2^64` at the caps. A scan of it costs its length at each call, unless memory can be
read in superposition. They also call two further random oracles of their own, one for ExpandA at other seeds and one for the weights.
The claims give these for free (`aside Oracle.law`), with no term for a PRF. Tables that are exact on `2q` points would cost about `q` steps a
call, which is `2^280` in all at `2^140` calls and `2^360` at `2^180`. The depth `d` counts layers of oracle calls, and not the depth of a scan.
`Quantum.Lift.Keyed` prices such oracles by a PRF and `Quantum.Borrow` reads them from `H`, and no
claim joins either to these solvers. `MoulinTracked.Signer.Cheap` states the solvers' calls around any caller of the ideal signer.

`Composes` holds for each kit and takes the bound on the kit's ideal signer as a premise. `Lines`, `LinesAtStock`, `ClassicalLines` and `Figure`
have no premise left. Calls are counted, and gates, time and memory are not. Corruption is static, there is one parameter set, and a
check names one value (`Q.names = 1`). There is one try of key generation: the resource refuses a second name also where the first try
made no key. An honest try fails with chance 0.04 in the specification, and the coordinator can force new tries. `ManyQuantum` covers
keys from later tries. What is ideal and what is left out is listed in `Scheme`, `Prep` and
`MoulinTracked.Signer.Statement`. The coin is the trusted draw of `Scheme`. The step to it from a toss by hash commitments (`Tossed`) is proved for
classical calls alone, so nothing here covers it, and nothing here covers real messages. -/
noncomputable section
namespace Block.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum
open IdealSigner (Oracle)
open MoulinUnaided (Light)
open MoulinUnaided.Quantum (carry)
open MoulinTracked.Signer (Kit Loss Holds bound toLattices toForgery toStock lines18)
variable [kit : Kit]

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
def Played : Prop := ∀ [Kit] Q C, (∀ A, forgery Q C A = (Env.random Oracle.law).Pr ((game Q C).run A ())) ∧
  Law.Pointwise Move.isOracle (fun _ => true) 1 (game Q C).host ∧ Tabled (.random Oracle.law) (fun _ => true) ∧
  ∀ (𝒜 : Forger Q) q d h (T : Mixture (.random Oracle.law) fun _ => true), 𝒜.Caps Move.isOracle 1 q d h →
    forgery Q C 𝒜.shadow = (∫⁻ ω, ∑' s, (T.part ω).start s * ((𝒜.inside (game Q C)).tree ()).form (T.part ω).answer
      (value (T.part ω).answer) (fun r => if r.1 then 1 else 0) 𝒜.start s ∂T.μ).toReal

/-! ## The reduction -/
/-- The two steps to the ideal signer as one code: the host of the step to the core, served by the simulator. -/
def code : Code Start (Move.Reply (S := scheme Q)) (Forgery τ) Unit MoulinTracked.Signer.Call.Reply IdealSigner.Output where
  σ := Config (shadow Q) × Core.Public × Core.Notes
  first _ := pure (((), fun i => if i ∈ C then some .init else none),
    ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, ⟨0, 0, fun _ => none, fun _ => none⟩), .init _⟩,
    .init, ⟨fun _ => ⟨0, 0, 0, 0, 0, default, 0⟩, 0, fun _ _ => ⟨0, 0, 0, 0, True⟩, []⟩)
  host x u := (fun r => (r.1.1, r.1.2, r.2)) <$> (coreHost Q x u.1).serve (Core.simulate Q) u.2
  last f u := pure ⟨some (f.msg, f.sig), u.2.2.guesses⟩
/-- The quantum caller of the ideal signer. It stops before a classical call past `h + 462 M`, which only branches of
weight 0 reach. -/
def circuit (h M : ℕ) : _root_.Quantum.Attacker Unit MoulinTracked.Signer.Call MoulinTracked.Signer.Call.Reply IdealSigner.Output :=
  (𝒜.inside (code Q C)).trimmed MoulinTracked.Signer.Call.isOracle ⟨none, []⟩ (h + 462 * M)
/-- The adversary's counts. -/
def Counts (q d h M : ℕ) : Prop := 𝒜.Caps Move.isOracle 1 q d h ∧ Sends Move.isOracle 𝒜.shadow M
/-- Each classical adversary is a quantum one with no quantum call. -/
def Covers : Prop := ∀ [Kit] Q (A : Adversary (scheme Q) (Forgery τ)) h M, (∀ i, Law.Calls Move.isOracle (A i) h) → Sends Move.isOracle A M →
  ∃ 𝒜 : Forger Q, 𝒜.shadow = A ∧ Counts Q 𝒜 0 0 h M
/-- **The reduction is a quantum program with the adversary's quantum calls and layers.** The code is the reduction's own, and
its host is light. The circuit has the reduction's distribution under every host. If each slot of the adversary adds a
fixed code of one answer, as in the usual model, so does each slot of the circuit. -/
def Lifted : Prop := ∀ [Kit] Q C, (∀ A, reduction Q C A = (code Q C).run A) ∧
  Light Move.isOracle MoulinTracked.Signer.Call.isOracle (code Q C).host 462 48 ∧
  ∀ 𝒜 q d h M, Counts Q 𝒜 q d h M → let B := circuit Q C 𝒜 h M
    Same (reduction Q C 𝒜.shadow ()) (B.shadow ()) ∧ B.Caps MoulinTracked.Signer.Call.isOracle 1 q d (h + 462 * M) ∧
    Sends MoulinTracked.Signer.Call.isOracle B.shadow (48 * M) ∧
    ∀ enc : (β : Type) → β → 𝒜.S.V, 𝒜.Usual Move.isOracle (fun x => enc x.Reply) q d h →
      B.Usual MoulinTracked.Signer.Call.isOracle (fun y => enc y.Reply) q d (h + 462 * M)

/-! ## The solvers -/
section
open IdealSigner (Instance Output Table)
variable {β : Type} (last : Output → Instance → MoulinTracked.Signer.State × Table → IdealSigner.Code β)
/-- The simulator of the ideal signer with the last step `last`, around the circuit. Its private oracles stand beside `H`. -/
def solver (h M : ℕ) := (circuit Q C 𝒜 h M).through (MoulinTracked.Signer.reduction Q.signer last)
/-- The classical calls of a solver: the adversary's, the reduction's, and 64 for each message to the ideal signer. -/
def calls (h M : ℕ) : ℕ := h + 462 * M + 64 * (48 * M + 2)
/-- The simulator answers an oracle call by `reading`, from the instance and its table, and keeps its state. The classical solver around
the circuit has the distribution of `solver`, which has `q` slots in `d` layers, beside its private oracles. A slot makes at most one call,
to `H` or to a private oracle, and the table holds at most 16 written values an attempt. If the adversary is of the usual model, then
one of the three `Hop.circuits` runs the solver in that model with the same counts. -/
def Solves : Prop := ∀ Q C 𝒜 q d h M, Counts Q 𝒜 q d h M →
  let L := MoulinTracked.Signer.reduction Q.signer last; let B := (circuit Q C 𝒜 h M).shadow; let P := solver Q C 𝒜 last h M
  let all := Sum.elim (fun _ => true) fun _ => true
  (∀ u x, x.isOracle → L.host x u = (·, u) <$> MoulinTracked.Signer.reading (u.1, u.2.2) x) ∧
  (∀ i, Same (L.run B i) (aside Oracle.law (P.shadow i))) ∧ P.Within all (Law.Plain all · 1) q d (calls h M) ∧
  (∀ i, (L.wrap (fun t => {y | t.2 y ≠ none}.encard ≤ (16 * Q.attempts : ℕ)) MoulinTracked.Signer.reading (fun u => (u.1, u.2.2)) i).Counted
    MoulinTracked.Signer.Call.isOracle (fun _ => true) B (64 * (48 * M + 2))) ∧
  ∀ enc : (β : Type) → β → 𝒜.S.V, Hop.Codes Move.isOracle (Move.Reply (S := scheme Q)) enc →
    𝒜.Usual Move.isOracle (fun x => enc x.Reply) q d h → ∃ (G : Type) (_ : Fintype G) (_ : AddCommGroup G)
      (enc' : (β : Type) → β → 𝒜.S.V × G) (side : (z : Oracle) → z.Answer → 𝒜.S.V × G), ∀ b,
      ∃ P' ∈ Hop.circuits L (fun _ => true) (Hop.Widen.padded G (circuit Q C 𝒜 h M)) b (calls h M) 1
        (Hop.codes (fun _ => enc' Out) side), Hop.Algorithm Oracle.law (fun _ => true) enc' side q d (calls h M) (L.run B) P'
variable (pre : Bytes) (S : LowBits.Solver) (N : ℕ) (F : (Instance → World.rom.Prog β) → Instance → World.rom.Prog (Bytes × Sig))
/-- The forger against the stock signer has the distribution of the solver inside `carry`, with `N + w` more classical calls. The code
`carry`, from `MoulinUnaided.Statement.Quantum`, asks for `N` signatures and solves for `t₀`, passes the solver's calls on, and ends as `F` does.
The count reads calls of oracles, and not the `N` requests to the signer. This claim has no form in the usual model. -/
def Carries (w : ℕ) : Prop := ∀ Q C 𝒜 q d h M, Counts Q 𝒜 q d h M →
  let P := (solver Q C 𝒜 last h M).inside (carry pre S N F); let o := Sum.elim Sum.isLeft fun _ => true
  (∀ k, Same (LowBits.reduce .rom pre S N (LowBits.silent .rom (F ((MoulinTracked.Signer.reduction Q.signer last).run
    (circuit Q C 𝒜 h M).shadow))) k) (aside Oracle.law (P.shadow k))) ∧ P.Within o (Law.Plain o · 1) q d (N + calls h M + w)
end
/-- **The four solvers, and the two forgers against the stock signer, are quantum programs with the adversary's quantum calls
and layers.** The second forger signs with the key that it found in up to `passes` passes, which are `2^17` in `toStock`. -/
def Programs : Prop := ∀ [Kit],
  (Solves MoulinTracked.Signer.lastForgery ∧ Solves MoulinTracked.Signer.lastKey ∧ Solves MoulinTracked.Signer.lastVerdict ∧ Solves MoulinTracked.Signer.lastTarget) ∧
  ∀ pre S N passes, Carries MoulinTracked.Signer.lastForgery pre S N id 0 ∧
    Carries MoulinTracked.Signer.lastKey pre S N (KeyOnly.signWith .rom pre passes) (2 * passes + 2)

/-! ## The bound -/
/-- The gains of the circuit in the games on oracles. -/
def gains (q d h M : ℕ) : Gains := .quantum q d (h + 462 * M)
/-- The chance of a message whose `μ` equals `H(pk)`. -/
def searched (q d h M : ℕ) : ℝ := (gains q d h M).search 1 (64 * (48 * M + 2)) (1 / 2 ^ 512)
/-- The chance that two messages have one `μ`, and `P^-3` for each value named in a check, each load and each attempt. The first term is cubic in the calls at free depth, and also
for a forger with classical calls alone (`Cubic`). It is cubic in the moves too, and passes 1 at `2^159` moves with no call. -/
def added (q d h M : ℕ) : ℝ := (gains q d h M).collide 1 (64 * (48 * M + 2)) (1 / 2 ^ 512) + Q.checks
/-- An order up to `2^16`, and the adversary's counts. The cap `2^256` is that of the ideal signer, and at free depth the claims say
nothing from `2^170` calls on (`Cubic`). A search among challenges (an estimate) voids a bound on forgery once depth times quantum calls near 2^225 for one key (2^113 calls at full depth). -/
def Inside (α : ℝ) (q d h M : ℕ) : Prop := Q.names = 1 ∧ 1 < α ∧ α ≤ 2 ^ 16 ∧ Counts Q 𝒜 q d h M ∧ q + h + 510 * M ≤ 2 ^ 256
/-- **A quantum forger against the scheme** gives quantum solvers for MLWE and SelfTargetMSIS at the parameters of ML-DSA-65,
and also a key-only forger against ML-DSA-65 with `t` in full or a finder of its key, at the loss `l` of the nonce's rejection theorem. -/
def Bounded (l : Loss) (α : ℝ) (q d h M : ℕ) : Prop := let B := (circuit Q C 𝒜 h M).shadow
  forgery Q C 𝒜.shadow ≤ bound l Q.resharings α (toLattices Q.signer B) + added Q q d h M ∧
  forgery Q C 𝒜.shadow ≤ bound l Q.resharings α (toForgery Q.signer B + searched q d h M) + added Q q d h M
/-- **The same, ending in EUF-CMA of the stock signer** with the stock public key and the loop bound `L`. Each of the two forgers asks for
`probes` signatures and runs a solver `S` of linear programs, which is a parameter here. The ending is void at `2^37` signatures. At `2^38` its
losses are below `2^-170` (`Probing`), and `S` gets six systems of `2^47` inequalities, whose time is not counted. -/
def Stocked (l : Loss) (α : ℝ) (q d h M : ℕ) : Prop := ∀ pre S probes L, 814 ≤ L → L ≤ 2 ^ 64 → forgery Q C 𝒜.shadow ≤
  bound l Q.resharings α (toStock Q.signer (circuit Q C 𝒜 h M).shadow pre S probes L + searched q d h M) + added Q q d h M
/-- **The losses of the step to the stock signer**, which `toStock` adds to the two advantages. -/
def Probing : Prop := 1 < LowBits.cone (2 ^ 37) ∧
  2 * (1 / 2 ^ 200 + LowBits.cone (2 ^ 38) + (2 ^ 38 : ℕ) / 2 ^ 512) + 1 / 2 ^ 171 ≤ 1 / 2 ^ 170
/-- **Any kit**, given a bound on its ideal signer under the caps `cap`. -/
def Composes : Prop := ∀ [Kit] cap (l : IdealSigner.Caps → Loss), Holds cap l → ∀ Q C 𝒜 α q d h M, cap Q.signer → Inside Q 𝒜 α q d h M →
  let l := l Q.signer; Bounded Q C 𝒜 l α q d h M ∧ (1 ≤ l.a → 0 ≤ l.c → 0 ≤ l.e → Stocked Q C 𝒜 l α q d h M)
/-- The drawn blocks hold at most `N` attempts in all, made or not, and at most `2^60` attempts are requested. -/
def Range (N : ℕ) : Prop := kit.m * Q.blocks ≤ N ∧ Q.attempts ≤ 2 ^ 60
def Secure (N : ℕ) (l : Loss) : Prop := ∀ Q C 𝒜 α q d h M, Range Q N → Inside Q 𝒜 α q d h M → Bounded Q C 𝒜 l α q d h M
def AtStock (N : ℕ) (l : Loss) : Prop := ∀ Q C 𝒜 α q d h M, Range Q N → Inside Q 𝒜 α q d h M → Stocked Q C 𝒜 l α q d h M
/-- **Blocks of 238 attempts on lines in 18 directions**, at the scales 5 and 20 and at the scales 6 and 24, each as the only set under the
key, and at both caps of `Composed`. -/
def Lines : Prop := (@Secure lines18 (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @Secure lines18 (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  @Secure wide18 (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @Secure wide18 (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
/-- **The same at the standard's game.** -/
def LinesAtStock : Prop := (@AtStock lines18 (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @AtStock lines18 (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  @AtStock wide18 (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @AtStock wide18 (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩

/-! ## In numbers -/
/-- At `2^22` resharings, blocks of 238 that hold `2^64` attempts and `2^60` requested attempts. At free depth there are `2^140` calls and `2^128`
moves. At the written cap of `2^180` calls there are `2^64` layers, `2^64` classical calls and `2^55` moves, which do not
reach the cap on requested attempts. -/
def Sized (q d h M : ℕ) : Prop := Q.names = 1 ∧ Q.resharings ≤ 2 ^ 22 ∧ 238 * Q.blocks ≤ 2 ^ 64 ∧ Q.attempts ≤ 2 ^ 60 ∧
  (d ≤ q ∧ q + h ≤ 2 ^ 140 ∧ M ≤ 2 ^ 128 ∨ q ≤ 2 ^ 180 ∧ d ≤ 2 ^ 64 ∧ h ≤ 2 ^ 64 ∧ M ≤ 2 ^ 55)
/-- **The added terms** stay below `2^-71`, nearly all of it for the checks, loads and attempts. They seldom lead. The solvers' advantage holds the generic search
over the `2^225` challenges, as for a stock key, and at free depth this passes `2^-71` near `2^76` calls (estimated, not proved here).
At bounded depth it passes `2^-71` near `q d = 2^152`, and it passes 1 before the corner `q d = 2^244` of the second row, where `Figure` says nothing. -/
def Small : Prop := ∀ (Q : Caps) q d h M, Sized Q q d h M → added Q q d h M ≤ 1 / 2 ^ 71 ∧ searched q d h M ≤ 1 / 2 ^ 228
/-- **A limit.** At free depth (`d = q`) the added terms are at least cubic in the calls, also with no quantum call (`q = 0`). They reach `2^-71`
at `2^146` calls and pass 1 at `2^170`. -/
def Cubic : Prop := ∀ (Q : Caps) (q h M : ℕ), 8 * (q + h : ℝ) ^ 3 / 2 ^ 512 ≤ added Q q q h M ∧
  (2 ^ 146 ≤ q + h → 1 / 2 ^ 71 ≤ added Q q q h M) ∧ (2 ^ 170 ≤ q + h → 1 < added Q q q h M)
/-- At these caps, blocks that hold `N` attempts and the order `2^12`: a factor `k`, a power `p`, the floor `1.05 * 2^-E` of the ideal signer and the
terms of `Small`, at each of the three endings. -/
def InNumbers (N : ℕ) (k p : ℝ) (E : ℕ) : Prop := ∀ Q C 𝒜 q d h M, kit.m * Q.blocks ≤ N → Sized Q q d h M → Counts Q 𝒜 q d h M →
  let B := (circuit Q C 𝒜 h M).shadow
  forgery Q C 𝒜.shadow ≤ k * (toForgery Q.signer B + 1 / 2 ^ 227) ^ p + 1.05 / 2 ^ E + added Q q d h M ∧
  forgery Q C 𝒜.shadow ≤ k * (toLattices Q.signer B + 1 / 2 ^ 4000) ^ p + 1.05 / 2 ^ E + added Q q d h M ∧
  ∀ pre S probes L, 814 ≤ L → L ≤ 2 ^ 64 →
    forgery Q C 𝒜.shadow ≤ k * (toStock Q.signer B pre S probes L + 1 / 2 ^ 227) ^ p + 1.05 / 2 ^ E + added Q q d h M
/-- **In numbers**, at both sets and both caps. -/
def Figure : Prop := (@InNumbers lines18 (2 ^ 60) 1.06 0.9991 130 ∧ @InNumbers lines18 (2 ^ 64) 1.24 0.9982 131) ∧
  @InNumbers wide18 (2 ^ 60) 1.09 0.999 128 ∧ @InNumbers wide18 (2 ^ 64) 1.37 0.9976 130

/-! ## Classical forgers at the standard's game -/
/-- `Stocked` covers a classical forger (`Covers`) at the cubic term alone. This is the same ending at the terms of `Composed`, which are
quadratic in the `n` calls and `M` moves and stay below `2^-71` at `2^180` of them. -/
def ClassicalAtStock (N : ℕ) (l : Loss) : Prop := ∀ Q C A α n M pre S probes L, Range Q N → Within Q A α n M → 814 ≤ L → L ≤ 2 ^ 64 →
  forgery Q C A ≤ bound l Q.resharings α (toStock Q.signer (reduction Q C A) pre S probes L + hashed n M / 2 ^ 512) + Q.extra n M
/-- **A classical forger gives classical forgers against the stock signer**, at both sets and both caps. -/
def ClassicalLines : Prop :=
  (@ClassicalAtStock lines18 (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @ClassicalAtStock lines18 (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  @ClassicalAtStock wide18 (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @ClassicalAtStock wide18 (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
end Block.Quantum

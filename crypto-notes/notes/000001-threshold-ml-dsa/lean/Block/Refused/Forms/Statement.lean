import Block.Statement.Composed
import Block.Statement.ManyKeys
import Block.Statement.Quantum
import Block.Statement.ManyQuantum
import Block.Statement.Tossed
import Block.Statement.Wire
import Block.Refused.Statement
/-! # Blocks: the further forms, for the win that commands to reshare do not void

The claims on figures, many keys, the stock signer, the tossed coin and real messages, for the win of
Block/Refused/Statement, in which a forgery counts under each key that an honest party generated, whatever
commands were given. Each definition is that of the file Statement/Composed, ManyKeys, Quantum, ManyQuantum, Tossed or
Wire with the same name, with the goal of Model.bearing in place of the goal of the model. The solver against the PRF
judges the run by the larger win, so its term is not the original one. All other solvers are the same.

The resource refuses each session on a committee with T corrupt parties or more, key generations and batches among them
(Prep.name, and Prep.nameUpTo for many keys, where this holds for each committee of each key). No real party can make this
test, since it reads the corrupt set. It stands for a premise on the deployment: no honest holder deals toward such a
committee, and no honest party runs another session on one, as with a list of fit committees that is fixed ahead
(Members.Ok in MoulinUnaided/Statement/Outputs). No claim derives the test from this premise. The resource also deals nothing to
corrupt receivers, which is sound only below T of them, so no run of these games is a true move to such a
committee. In the protocol a true
move to such a committee hands over the key, and this win counts the forgery, unless an honest new party ends the move
with the key. A holding of the line with T corrupt parties still excuses each message (Bearing). By reading, the same test
keeps the line fit, which no claim states. So this test alone bounds the corrupt parties here.

The steps that the proofs pass through are stated here and have no top.
These claims read the original win and have no twin here: the four forms Composes for any kit, Wire.ToSigner, OneKey and the
form on the engine. The counts of calls, the sizes of the added terms and the witnesses are not restated. No witness shows
that the game on real messages can be won, or that a new chance is strictly larger. -/
noncomputable section
section
namespace Block
open Common Common.Threshold Moulin
open MoulinTracked.Signer (Kit Loss Holds bound toLattices toForgery lines18)
variable [kit : Kit] (Q : Caps) (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ))
namespace Refused
/-- **A forger against the scheme** gives solvers for MLWE and SelfTargetMSIS at the parameters of ML-DSA-65, and also a
key-only forger against ML-DSA-65 with `t` in full or a finder of its key, at the loss `l` of the nonce's rejection theorem. The term
`hashed n M / 2^512` pays for a message whose `μ` equals `H(pk)`. -/
def Bounded (l : Loss) (α : ℝ) (n M : ℕ) : Prop :=
  forgery Q C A ≤ bound l Q.resharings α (toLattices Q.signer (reduction Q C A)) + Q.extra n M ∧
  forgery Q C A ≤ bound l Q.resharings α (toForgery Q.signer (reduction Q C A) + hashed n M / 2 ^ 512) + Q.extra n M
/-- At `2^22` resharings, `2^180` calls and moves and the order `2^12`: a factor `k`, a power `p`, the floor `1.05 * 2^-E` of the ideal signer and
the terms of `Small`. The bound of `proofs/block-sessions.md` charges share conversion less, so its figures are a little better. -/
def InNumbers (N : ℕ) (k p : ℝ) (E : ℕ) : Prop := ∀ Q C A n M, Q.resharings ≤ 2 ^ 22 → kit.m * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 →
  Within Q A 4096 n M → n + M ≤ 2 ^ 180 →
  forgery Q C A ≤ k * (toLattices Q.signer (reduction Q C A) + 1 / 2 ^ 4000) ^ p + 1.05 / 2 ^ E + Q.extra n M ∧
  forgery Q C A ≤ k * (toForgery Q.signer (reduction Q C A) + 1 / 2 ^ 300) ^ p + 1.05 / 2 ^ E + Q.extra n M
/-- **In numbers**, at both sets and both caps. -/
def Figure : Prop := (@InNumbers lines18 (2 ^ 60) 1.06 0.9991 130 ∧ @InNumbers lines18 (2 ^ 64) 1.24 0.9982 131) ∧
  @InNumbers wide18 (2 ^ 60) 1.09 0.999 128 ∧ @InNumbers wide18 (2 ^ 64) 1.37 0.9976 130
end Refused
end Block
end

section
namespace Block
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
open MoulinUnaided (Light)
open MoulinTracked.Signer (Kit Loss bound toLattices toForgery toStock lines18)
variable [kit : Kit]
namespace Refused
/-- The chance of a forgery under any of the keys, in the model and at the level of `forgery`. -/
def forgeryMany (G : ℕ) (Q : Caps) (C : Finset ℕ) (A : Adversary (many G Q) (Forgery τ)) : ℝ :=
  (capped _ Q).adv (.random Oracle.law) C ((capped _ Q).bearing.unanswered 4) A
end Refused
end Block
end

section
namespace Block
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
open MoulinUnaided (Light)
open MoulinTracked.Signer (Kit Loss bound toLattices toForgery toStock lines18)
variable [kit : Kit]
variable {G : ℕ} {Q : Caps} (g : ℕ)
namespace Refused
/-- **Many keys from one.** A forger against `G` tries of key generation wins no more often than the `G` reductions win together. -/
def ManyKeys : Prop := ∀ [Kit] G Q C (A : Adversary (many G Q) (Forgery τ)),
  forgeryMany G Q C A ≤ ∑ g ∈ range G, forgery Q C (atKey g C A)
end Refused
end Block
end

section
namespace Block
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
open MoulinUnaided (Light)
open MoulinTracked.Signer (Kit Loss bound toLattices toForgery toStock lines18)
variable [kit : Kit]
variable {G : ℕ} {Q : Caps} (g : ℕ)
variable (C : Finset ℕ) (A : Adversary (many G Q) (Forgery τ)) (n M : ℕ)
namespace Refused
/-- The three endings, for a bound `b` on each guess as a function of its solvers' advantage and a term `e` for all guesses together. The
term `hit` pays for a message whose `μ` equals `H(pk)`. The first ending is MLWE plus SelfTargetMSIS at the parameters of ML-DSA-65. The second is
key-only forgery against ML-DSA-65 with `t` in full, plus key recovery. The third is EUF-CMA of the stock signer with the stock public key
and the loop bound `L`, by two forgers that ask for `probes` signatures each and run a solver `S` of linear programs. It is void at `2^37`
signatures and loses under `2^-170` at `2^38` (`Probing` in `Quantum`). No claim here counts the calls or the time of this last step. -/
def Endings (b : ℝ → ℝ) (hit e : ℝ) : Prop := let B g := reduction Q C (atKey g C A)
  forgeryMany G Q C A ≤ ∑ g ∈ range G, b (toLattices Q.signer (B g)) + e ∧
  forgeryMany G Q C A ≤ ∑ g ∈ range G, b (toForgery Q.signer (B g) + hit) + e ∧
  ∀ pre S probes L, 814 ≤ L → L ≤ 2 ^ 64 → forgeryMany G Q C A ≤ ∑ g ∈ range G, b (toStock Q.signer (B g) pre S probes L + hit) + e
end Refused
end Block
end

section
namespace Block
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
open MoulinUnaided (Light)
open MoulinTracked.Signer (Kit Loss bound toLattices toForgery toStock lines18)
variable [kit : Kit]
variable {G : ℕ} {Q : Caps} (g : ℕ)
namespace Refused
/-- **A forger under any of `G` keys** gives solvers for each guess, at the loss `l` of the nonce's rejection theorem. -/
def ManySecure (N : ℕ) (l : Loss) : Prop := ∀ G Q C (A : Adversary (many G Q) (Forgery τ)) α n M, ManyWithin A n M N →
  1 < α → α ≤ 2 ^ 16 → n + 1059 * M ≤ 2 ^ 256 →
  Endings C A (bound l Q.resharings α) (hashed (n + 39 * M) (2 * M) / 2 ^ 512) (G * Q.extra (n + 39 * M) (2 * M))
/-- **Blocks of 238 attempts on lines in 18 directions**, at each of the two parameter sets as the only set of all keys, and at both caps. -/
def ManyLines : Prop :=
  (@ManySecure lines18 (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @ManySecure lines18 (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  @ManySecure wide18 (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @ManySecure wide18 (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
/-- At `2^22` resharings over all keys, `2^180` calls and moves and the order `2^12`: a factor `k` and a power `p` on each guess's advantage, and for
each guess the floor `1.05 * 2^-E` of the ideal signer and the `2^-71` of `ManySmall`. With all advantages 0, and at the stock ending about `2^38` signatures for each forger, this is
about `G/2^71`. -/
def ManyInNumbers (N : ℕ) (k p : ℝ) (E : ℕ) : Prop := ∀ G Q C (A : Adversary (many G Q) (Forgery τ)) n M, ManyWithin A n M N →
  Q.resharings ≤ 2 ^ 22 → n + 41 * M ≤ 2 ^ 180 →
  Endings C A (fun Y => k * (Y + 1 / 2 ^ 4000) ^ p) (1 / 2 ^ 300) (G * (1.05 / 2 ^ E + 1 / 2 ^ 71))
/-- **In numbers**, at both sets and both caps. -/
def ManyFigure : Prop := (@ManyInNumbers lines18 (2 ^ 60) 1.06 0.9991 130 ∧ @ManyInNumbers lines18 (2 ^ 64) 1.24 0.9982 131) ∧
  @ManyInNumbers wide18 (2 ^ 60) 1.09 0.999 128 ∧ @ManyInNumbers wide18 (2 ^ 64) 1.37 0.9976 130
end Refused
end Block
end

section
namespace Block.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum
open IdealSigner (Oracle)
open MoulinUnaided (Light)
open MoulinUnaided.Quantum (carry)
open MoulinTracked.Signer (Kit Loss Holds bound toLattices toForgery toStock lines18)
variable [kit : Kit]
variable (Q : Caps) (C : Finset ℕ) (𝒜 : Forger Q)
namespace Refused
/-- **A quantum forger against the scheme** gives quantum solvers for MLWE and SelfTargetMSIS at the parameters of ML-DSA-65,
and also a key-only forger against ML-DSA-65 with `t` in full or a finder of its key, at the loss `l` of the nonce's rejection theorem. -/
def Bounded (l : Loss) (α : ℝ) (q d h M : ℕ) : Prop := let B := (circuit Q C 𝒜 h M).shadow
  Refused.forgery Q C 𝒜.shadow ≤ bound l Q.resharings α (toLattices Q.signer B) + added Q q d h M ∧
  Refused.forgery Q C 𝒜.shadow ≤ bound l Q.resharings α (toForgery Q.signer B + searched q d h M) + added Q q d h M
/-- **The same, ending in EUF-CMA of the stock signer** with the stock public key and the loop bound `L`. Each of the two forgers asks for
`probes` signatures and runs a solver `S` of linear programs, which is a parameter here. The ending is void at `2^37` signatures. At `2^38` its
losses are below `2^-170` (`Probing`), and `S` gets six systems of `2^47` inequalities, whose time is not counted. -/
def Stocked (l : Loss) (α : ℝ) (q d h M : ℕ) : Prop := ∀ pre S probes L, 814 ≤ L → L ≤ 2 ^ 64 → Refused.forgery Q C 𝒜.shadow ≤
  bound l Q.resharings α (toStock Q.signer (circuit Q C 𝒜 h M).shadow pre S probes L + searched q d h M) + added Q q d h M
def AtStock (N : ℕ) (l : Loss) : Prop := ∀ Q C 𝒜 α q d h M, Range Q N → Inside Q 𝒜 α q d h M → Stocked Q C 𝒜 l α q d h M
/-- **The same at the standard's game.** -/
def LinesAtStock : Prop := (@AtStock lines18 (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @AtStock lines18 (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  @AtStock wide18 (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @AtStock wide18 (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
/-- At these caps, blocks that hold `N` attempts and the order `2^12`: a factor `k`, a power `p`, the floor `1.05 * 2^-E` of the ideal signer and the
terms of `Small`, at each of the three endings. -/
def InNumbers (N : ℕ) (k p : ℝ) (E : ℕ) : Prop := ∀ Q C 𝒜 q d h M, kit.m * Q.blocks ≤ N → Sized Q q d h M → Counts Q 𝒜 q d h M →
  let B := (circuit Q C 𝒜 h M).shadow
  Refused.forgery Q C 𝒜.shadow ≤ k * (toForgery Q.signer B + 1 / 2 ^ 227) ^ p + 1.05 / 2 ^ E + added Q q d h M ∧
  Refused.forgery Q C 𝒜.shadow ≤ k * (toLattices Q.signer B + 1 / 2 ^ 4000) ^ p + 1.05 / 2 ^ E + added Q q d h M ∧
  ∀ pre S probes L, 814 ≤ L → L ≤ 2 ^ 64 →
    Refused.forgery Q C 𝒜.shadow ≤ k * (toStock Q.signer B pre S probes L + 1 / 2 ^ 227) ^ p + 1.05 / 2 ^ E + added Q q d h M
/-- **In numbers**, at both sets and both caps. -/
def Figure : Prop := (@InNumbers lines18 (2 ^ 60) 1.06 0.9991 130 ∧ @InNumbers lines18 (2 ^ 64) 1.24 0.9982 131) ∧
  @InNumbers wide18 (2 ^ 60) 1.09 0.999 128 ∧ @InNumbers wide18 (2 ^ 64) 1.37 0.9976 130
/-- `Stocked` covers a classical forger (`Covers`) at the cubic term alone. This is the same ending at the terms of `Composed`, which are
quadratic in the `n` calls and `M` moves and stay below `2^-71` at `2^180` of them. -/
def ClassicalAtStock (N : ℕ) (l : Loss) : Prop := ∀ Q C A α n M pre S probes L, Range Q N → Within Q A α n M → 814 ≤ L → L ≤ 2 ^ 64 →
  Refused.forgery Q C A ≤ bound l Q.resharings α (toStock Q.signer (reduction Q C A) pre S probes L + hashed n M / 2 ^ 512) + Q.extra n M
/-- **A classical forger gives classical forgers against the stock signer**, at both sets and both caps. -/
def ClassicalLines : Prop :=
  (@ClassicalAtStock lines18 (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @ClassicalAtStock lines18 (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  @ClassicalAtStock wide18 (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @ClassicalAtStock wide18 (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
end Refused
end Block.Quantum
end

section
namespace Block.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum Finset
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Loss bound toLattices toForgery toStock lines18)
variable [kit : Kit]
variable {G : ℕ} {Q : Caps} (g : ℕ) (C : Finset ℕ) (𝒜 : ManyForger G Q)
namespace Refused
/-- The game of `forgeryMany` as code around the adversary. -/
def manyGame (G : ℕ) (Q : Caps) : Code Start (Move.Reply (S := many G Q)) (Forgery τ) Unit Oracle.Answer Prop :=
  ⟨Config (many G Q), fun _ => opening C <$> (many G Q).setup, (capped _ Q).answer, (capped _ Q).bearing.unanswered 4⟩
/-- **The chance of the shadow is the chance by Born's rule**, as for one key. -/
def ManyPlayed : Prop := ∀ [Kit] G Q C (𝒜 : ManyForger G Q) q d h (T : Mixture (.random Oracle.law) fun _ => true),
  𝒜.Caps Move.isOracle 1 q d h →
  Refused.forgeryMany G Q C 𝒜.shadow = (∫⁻ ω, ∑' s, (T.part ω).start s * ((𝒜.inside (manyGame C G Q)).tree ()).form (T.part ω).answer
    (value (T.part ω).answer) (fun r => if r.1 then 1 else 0) 𝒜.start s ∂T.μ).toReal
/-- **Many keys from one.** The forgers keep `q` and `d`, so the claims of `Quantum` apply to each of them, `Programs` and `Figure` among them. -/
def ManyKeys : Prop := ∀ [Kit] G Q C (𝒜 : ManyForger G Q) f q d h M, 𝒜.Caps Move.isOracle 1 q d h → Sends Move.isOracle 𝒜.shadow M →
  Refused.forgeryMany G Q C 𝒜.shadow ≤ ∑ g ∈ range G, Refused.forgery Q C (guessing g C 𝒜 f h M).shadow ∧
  ∀ g, Counts Q (guessing g C 𝒜 f h M) q d (h + 39 * M) (2 * M) ∧ ∀ enc : (β : Type) → β → 𝒜.S.V,
    𝒜.Usual Move.isOracle (fun x => enc x.Reply) q d h → (guessing g C 𝒜 f h M).Usual Move.isOracle (fun x => enc x.Reply) q d (h + 39 * M)
/-- **A quantum forger under any of `G` keys** gives quantum solvers for each guess, at the three endings of `Bounded` and `Stocked`. -/
def ManySecure (N : ℕ) (l : Loss) : Prop := ∀ G Q C (𝒜 : ManyForger G Q) f α q d h M, Range Q N → Q.names = 1 → 1 < α → α ≤ 2 ^ 16 →
  𝒜.Caps Move.isOracle 1 q d h → Sends Move.isOracle 𝒜.shadow M → q + h + 1059 * M ≤ 2 ^ 256 →
  let B g := (circuit Q C (guessing g C 𝒜 f h M) (h + 39 * M) (2 * M)).shadow; let hit := searched q d (h + 39 * M) (2 * M)
  let Ends (Y : ℕ → ℝ) := Refused.forgeryMany G Q C 𝒜.shadow ≤ ∑ g ∈ range G, bound l Q.resharings α (Y g) + G * added Q q d (h + 39 * M) (2 * M)
  Ends (fun g => toLattices Q.signer (B g)) ∧ Ends (fun g => toForgery Q.signer (B g) + hit) ∧
  ∀ pre S probes L, 814 ≤ L → L ≤ 2 ^ 64 → Ends fun g => toStock Q.signer (B g) pre S probes L + hit
/-- **Blocks of 238 attempts on lines in 18 directions**, at each of the two parameter sets as the only set of all keys, and at both caps. -/
def ManyLines : Prop :=
  (@ManySecure lines18 (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @ManySecure lines18 (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  @ManySecure wide18 (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @ManySecure wide18 (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
end Refused
end Block.Quantum
end

section
namespace Block.Tossed
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Loss bound toLattices toForgery lines18)
open MoulinUnaided.EngineWire
variable [kit : Kit]
variable (Q : Caps) (C : Finset ℕ)
namespace Refused
/-- The chance of a forgery, in the notion of `forgery`, with `G` as one more random oracle. -/
def tossedForgery (A : Adversary (tossed Q C) (Forgery τ)) : ℝ := let M := capped (tossed Q C) Q
  (wins (Tosses.host true) (.init _) (aside Oracle.law (M.game C (M.bearing.unanswered 4) A))).toReal
/-- **A forger on tossed coins gives one on trusted coins**, with no more calls and moves. -/
def ToTrusted : Prop := ∀ [Kit] Q C A q n M, Plays Q C A q n M → let B := toTrusted Q C A
  tossedForgery Q C A ≤ Refused.forgery Q C B + guesses q M ∧ (∀ w, Law.Calls Move.isOracle (B w) n) ∧ Sends Move.isOracle B M
/-- The claim of `Composed` on tossed coins. -/
def Secure (N : ℕ) (l : Loss) : Prop := ∀ Q C A α q n M, kit.m * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 → Q.names = 1 → 1 < α → α ≤ 2 ^ 16 →
  Plays Q C A q n M → n + 510 * M ≤ 2 ^ 256 → let B := reduction Q C (toTrusted Q C A)
  tossedForgery Q C A ≤ bound l Q.resharings α (toLattices Q.signer B) + Q.extra n M + guesses q M ∧
  tossedForgery Q C A ≤ bound l Q.resharings α (toForgery Q.signer B + hashed n M / 2 ^ 512) + Q.extra n M + guesses q M
/-- **Blocks of 238 attempts on lines with tossed public signs**, at each of the two sets. -/
def Lines : Prop := (@Secure lines18 (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @Secure lines18 (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  @Secure wide18 (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @Secure wide18 (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
/-- The figures of `Composed` on tossed coins. -/
def InNumbers (N : ℕ) (k p : ℝ) (E : ℕ) : Prop := ∀ Q C A q n M, Q.resharings ≤ 2 ^ 22 → kit.m * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 →
  Q.names = 1 → Plays Q C A q n M → n + M ≤ 2 ^ 180 → let B := reduction Q C (toTrusted Q C A)
  tossedForgery Q C A ≤ k * (toLattices Q.signer B + 1 / 2 ^ 4000) ^ p + 1.05 / 2 ^ E + Q.extra n M + guesses q M ∧
  tossedForgery Q C A ≤ k * (toForgery Q.signer B + 1 / 2 ^ 300) ^ p + 1.05 / 2 ^ E + Q.extra n M + guesses q M
/-- **In numbers.** -/
def Figure : Prop := (@InNumbers lines18 (2 ^ 60) 1.06 0.9991 130 ∧ @InNumbers lines18 (2 ^ 64) 1.24 0.9982 131) ∧
  @InNumbers wide18 (2 ^ 60) 1.09 0.999 128 ∧ @InNumbers wide18 (2 ^ 64) 1.37 0.9976 130
end Refused
end Block.Tossed
end

section
namespace Block.Wire
open Classical Common Common.Threshold Common.Channels Moulin
open MoulinUnaided (Octets Bits shareBits shareBits_injective)
open MoulinTracked.Signer (Kit Slot Loss Holds toLattices toForgery lines18)
variable [kit : Kit]
variable (f : Functions) (Q : Caps) (C : Finset ℕ) (A : Adversary (Real (protocol Q) (suite f)) (Forgery τ))
namespace Refused
/-- The chance of a forgery on real messages, in the notion of `forgery`. -/
def wireForgery : ℝ := (wired (model Q)).adv (.random IdealSigner.Oracle.law) C ((wired (model Q)).bearing.unanswered 4) A
/-- The real game with the streams of honest pairs left open, on which both solvers run. -/
def leftOpen := openGame (model Q) C (onLog ((model Q).bearing.unanswered 4) (fun _ => .init, (.empty, 0), .init _)) A
/-- Two inputs of the hash with one value, from two views with one digest. -/
def toHash : Prog IdealSigner.Oracle IdealSigner.Oracle.Answer ((Name ⊕ Octets 64 × Part) × (Name ⊕ Octets 64 × Part)) :=
  (fun p => parting f.hash (readView p.1).1 (readView p.2).1 (readView p.1).2 (readView p.2).2) <$>
    toCollision (τ := τ) (Γ := suite f) (leftOpen f Q C A) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])
/-- What real messages cost, at up to `2^72` steps and `2^180` calls of the hash of commitments. -/
def wireCost : ℝ := prfMany (.random IdealSigner.Oracle.law) f.prf (toPrf (τ := τ) (Γ := suite f) (leftOpen f Q C A)) +
  collision (.random IdealSigner.Oracle.law) (fun x => pure (f.hash x)) (toHash f Q C A) + 1 / 2 ^ 149
/-- The two bounds of `Composed`, for the forger over the board that makes `5 M` moves, plus what real messages cost. -/
def Bounded (l : Loss) (α : ℝ) (n M : ℕ) : Prop :=
  let B := reduction Q C (simulator 2 A); let extra := Q.extra n (5 * M) + wireCost f Q C A
  wireForgery f Q C A ≤ MoulinTracked.Signer.bound l Q.resharings α (toLattices Q.signer B) + extra ∧
  wireForgery f Q C A ≤ MoulinTracked.Signer.bound l Q.resharings α (toForgery Q.signer B + hashed n (5 * M) / 2 ^ 512) + extra
/-- The claim when the drawn blocks hold at most `N` attempts in all, made or not, and at most `2^60` attempts are requested. -/
def Secure (N : ℕ) (l : Loss) : Prop :=
  ∀ f Q C A α n M, kit.m * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 → Within f Q A α n M → Bounded f Q C A l α n M
/-- **A forger on real messages gives one over the board.** -/
def OnWire : Prop := ∀ [Kit] f Q C A, Capped f Q A → wireForgery f Q C A ≤ Refused.forgery Q C (simulator 2 A) + wireCost f Q C A
/-- **Blocks of 238 attempts on lines, on real messages**, at each of the two sets as the only set under the key. -/
def Lines : Prop := (@Secure lines18 (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @Secure lines18 (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  @Secure wide18 (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @Secure wide18 (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
end Refused
end Block.Wire
end

namespace Block.Refused
open MoulinTracked.Signer (Kit)
/-- The chances under many keys, on real messages and with the tossed coin are at least those of the games as they stand. -/
def FormsLarger : Prop := ∀ [Kit], (∀ G Q C A, Block.forgeryMany G Q C A ≤ forgeryMany G Q C A) ∧
  (∀ f Q C A, Wire.wireForgery f Q C A ≤ Wire.Refused.wireForgery f Q C A) ∧
  ∀ Q C A, Tossed.tossedForgery Q C A ≤ Tossed.Refused.tossedForgery Q C A
end Block.Refused


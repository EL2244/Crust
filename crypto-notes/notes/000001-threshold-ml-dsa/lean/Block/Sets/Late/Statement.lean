import Block.Late.Statement.Scheme
import Block.Sets.Statement.Quantum
/-! # Late approval at all key sets, over ideal preprocessing, a trusted coin and ideal channels

This is a form of Lemma J5 of `proofs/block-sessions.md` under late approval, joined with the late form of Theorem A′, at the key sets 4, 5 and 6. There are random oracles,
one key generation and static corruption. The parties' programs, the resources and the reduction are those of `Block.Sets`, whose headers list what is
ideal, built in and left out. Only the note of release moves, as in `Block.Late.Statement.Scheme`: a party notes it in the step that sends round 4, with the
commitment hash of its pick as the mark. A message counts as signed only if each honest signer of one request sent round 4 for one and the same commitment
hash. A forgery counts under each key that an honest party generated, whatever commands to reshare were given, on the premise on fit committees in the
header of `Block.Refused.Statement`.

*Limits.* No program has a gate for consent: the step that sends round 4 stands for it. Rounds 1 to 3 show `W`, so the pick and its challenge, then `v` and a masked
check value, and no response and no verdict. Round 4 counts also after a rejection or false replies. Attempts that nobody approves count toward the cap of `2^60`,
which only the game keeps and the coordinator alone can spend. A second signature on a signed message is no forgery. The ideal board shows a sum only once each honest signer has sent
under one view (`Withheld`, the board's own rule), which gives "each honest signer" and "one commitment hash". So the step on the pads that hide an incomplete
round 4 stands in section 8 of `proofs/moulin-unaided.md` alone, and no witness has two honest signers. That each early win is a late win is not stated. At key
set 4 the claims have content for a cheap rule
alone. Both endings stop short of the standard's own game.

*Loss, range and floor.* The reduction ends at the late game of `BlockSigner`. Late approval multiplies the solvers' advantage by `1.0001/(1 - p_max)`, at most
1.62, 1.36 and 1.15 bits at the three key sets, and adds `2^-198` (`Form.price`). The added terms, at most `2^-71` at the caps of the two figures, are the floor, so the factor shows only for advantages above about `2^-73`.
At the cap on classical calls `Y` leads (`Block/Range`), and at prices in core-SVP the figure passes 1 near `2^179` calls (estimated). At the larger quantum sizes `Y` itself is not small, as `Block.Quantum.Small` says, and at the corner of
either case of `Sized` the figure says nothing (estimated, not proved). The premises also admit sizes at which the bounds pass 1: `2^245` moves in `Secure`, about `2^45`
resharings, and in `QuantumSecure` `2^159` moves with no call, `2^170` classical calls at any depth, `2^170` calls at free depth or `2^223` in `2^64` layers. A search among challenges (an estimate) voids a bound on forgery once depth times quantum calls near 2^225 for one key (2^113 calls at full depth), or classical calls near 2^226. The caps of
two sets add, so `2^52` blocks at key set 4 are `2^51` for each set if the caps are equal, and in the rows at `2^64` the blocks hold over 14 times the attempts that
may be requested. -/
noncomputable section
namespace Block.Sets.Late
open Common Common.Threshold Moulin Classical Function _root_.Quantum
open IdealSigner (Oracle)
open MoulinUnaided (Light)
open MoulinTracked.Signer (Loss bound lines18)
open BlockSigner (Form lateGame toLattices toForgery)
open Block.Late (renote releases notes Book fourth)
open Block.Quantum (Start searched added calls Sized)
attribute [local instance] lines18
variable [U : Rules]

/-! ## The scheme, the core and the reduction -/
abbrev scheme (Q : Caps) : Scheme τ Oracle Oracle.Answer := renote (Sets.scheme Q) notes
def model (Q : Caps) : Model (scheme Q) := capped _ Q
/-- The chance of a forgery on a message that is not released, at the highest level. -/
def forgery (Q : Caps) (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ)) : ℝ :=
  (model Q).adv (.random Oracle.law) C ((model Q).bearing.unreleased 4) A
/-- The core's answers, with the book of opened and answered messages beside its state. -/
def answer (Q : Caps) (x : Core.Call) (σ : (Core.Public × Core.Secrets) × Book) :
    Prog Oracle Oracle.Answer (x.Reply × (Core.Public × Core.Secrets) × Book) :=
  (fun y => (y.1, y.2, σ.2.note x y.1)) <$> Core.answer Q x σ.1
/-- The game against the core, in which the answered messages stand in place of the signed ones. -/
def core (Q : Caps) : Game Unit Core.Call.Reply (Bytes × Sig) :=
  Game.on Oracle.law ((fun s => ((), (.init, ⟨s, default, default, 0⟩), ⟨fun _ => none, []⟩)) <$> sample Stock.key) (answer Q)
    fun o σ => Core.wins o { σ.1.1 with signed := σ.2.answered }
/-- The scheme on zero values, with the same notes. -/
abbrev shadow (Q : Caps) : Scheme τ Core.Call Core.Call.Reply := renote (Sets.shadow Q) notes
def toShadow (Q : Caps) : (x : Move (scheme Q)) → Prog (Move (shadow Q)) Move.Reply x.Reply
  | .oracle z => call (Move.oracle (S := shadow Q) (.oracle z))
  | .step i n x => call (Move.step (S := shadow Q) i n x)
  | .corrupt i => call (Move.corrupt (S := shadow Q) i)
  | .ideal c x => call (Move.ideal (S := shadow Q) c (.inl x))
section
variable (Q : Caps) (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ))
/-- The caller of the core that the reduction makes of `A`. -/
def toCore : Core.Adversary := fun _ =>
  (fun r => (r.1.msg, r.1.sig)) <$> (capped (shadow Q) Q).play C fun x => (A x).via (toShadow Q)
/-- The caller of the ideal signer. -/
def reduction : BlockSigner.Adversary := Core.simulator Q (toCore Q C A)
end

/-! ## The claims -/
/-- **The note is exact.** A step notes a release only as `releases` says. Such a step calls ExpandA, sends its message of round 4, closes the run and does nothing else, and no other step
sends such a message. -/
def Exact : Prop := ∀ [Rules] i n x (m : Machine), (∀ l y, .release y ∈ notes n x m l ↔ releases n x m = some y) ∧
  (∀ y, releases n x m = some y → ∃ sid a msg p σ v W b, x = .inr (.sum σ) ∧ m.runs n = some (.online sid a msg (some p) [.v v, .W W]) ∧
    m.loaded sid = some b ∧ y = p.ct ∧ ∃ val : Mat → Val, step i n m x = ora (.expandA b.hold.key.1) >>= fun A =>
      act (.send (Place.at ⟨sid, b.task, some (a, msg), [.sum σ, .v v, .W W, .loaded b.D b.dw]⟩) (val A)) >>= fun _ => (m.set n none).quiet) ∧
  (releases n x m = none → (step i n m x).Calls fourth 0)
/-- The board shows no sum while an honest party of the place has not sent. -/
def Withheld : Prop := ∀ (B : Channels.Board rounds) bad a, ∀ j ∈ Channels.honest bad a.2, B.sent a j = none → (B.look bad (.sum a)).1 = none
/-- **The scheme shows no more than the core.** -/
def ToCore : Prop := ∀ [Rules] Q C A, Q.names = 1 → forgery Q C A ≤ (core Q).chance (toCore Q C A)
/-- **The core shows no more than the ideal signer**, but for `P^-3` for each value named in a check, each load and each attempt. -/
def Simulated : Prop := ∀ [U : Rules] Q A, Q.blocks = (signer Q).blocks U.D →
  (core Q).chance A ≤ (lateGame U.D U.R (signer Q) .message).chance (Core.simulator Q A) + Q.checks
/-- **A forger against the scheme wins the late game of the ideal signer.** -/
def Online : Prop := ∀ [U : Rules] Q C A, Fits Q →
  forgery Q C A ≤ (lateGame U.D U.R (signer Q) .message).chance (reduction Q C A) + Q.checks
/-- **The reduction** makes `n + 462 M` calls of the oracles and `48 M` other calls around an adversary with `n` and `M`. -/
def Counted : Prop := ∀ [Rules] Q C A n M, (∀ i, Law.Calls Move.isOracle (A i) n) → Sends Move.isOracle A M →
  (∀ i, Law.Calls BlockSigner.Call.isOracle (reduction Q C A i) (n + 462 * M)) ∧ Sends BlockSigner.Call.isOracle (reduction Q C A) (48 * M)
/-- The claim for classical adversaries, when the caps on coins allow at most `N` attempts in all and at most `2^60` attempts are requested. -/
def Secure (N : ℕ) (l : Loss) : Prop := ∀ Q C A α n M, Fits Q → 238 * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 → 1 < α → α ≤ 2 ^ 16 →
  (∀ i, Law.Calls Move.isOracle (A i) n) → Sends Move.isOracle A M → n + 510 * M ≤ 2 ^ 256 → let B := reduction Q C A
  forgery Q C A ≤ bound l Q.resharings α (Form.late.price U.D (toLattices .late U.D U.R (signer Q) B)) + Q.extra n M ∧
  forgery Q C A ≤ bound l Q.resharings α (Form.late.price U.D (toForgery .late U.D U.R (signer Q) B + hashed n M / 2 ^ 512)) + Q.extra n M
/-- The four maps, for `2^52` and `2^56` blocks. -/
def Rows (S : ℕ → Loss → Prop) : Prop :=
  (U.D ≠ .six → S (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ S (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  (U.D = .six → S (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ S (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩)
/-- **A classical forger on a message that is not released** gives solvers for MLWE and SelfTargetMSIS, and a key-only forger with `t` in full or a finder of the key. -/
def Maps : Prop := ∀ [Rules], Rows Secure
/-- At `2^22` resharings, `2^180` calls and moves and the order `2^12`: a factor `k`, a power `p`, the term `1.05 * 2^-E` of the ideal signer and the added terms. -/
def InNumbers (N : ℕ) (k p : ℝ) (E : ℕ) : Prop := ∀ Q C A n M, Fits Q → Q.resharings ≤ 2 ^ 22 → 238 * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 →
  (∀ i, Law.Calls Move.isOracle (A i) n) → Sends Move.isOracle A M → n + M ≤ 2 ^ 180 → let B := reduction Q C A
  ∀ Y ∈ [toLattices .late U.D U.R (signer Q) B, toForgery .late U.D U.R (signer Q) B],
    0 ≤ Y + 1 / 2 ^ 198 ∧ forgery Q C A ≤ k * (Y + 1 / 2 ^ 198) ^ p + 1.05 / 2 ^ E + Q.extra n M
/-- The factors are those of `Block.Sets.Figure` times 3.068, 2.552 and 2.208. -/
def Figures (S : ℕ → ℝ → ℝ → ℕ → Prop) : Prop := (U.D = .four → S (2 ^ 60) 3.26 0.9991 130 ∧ S (2 ^ 64) 3.81 0.9982 131) ∧
  (U.D = .five → S (2 ^ 60) 2.71 0.9991 130 ∧ S (2 ^ 64) 3.17 0.9982 131) ∧ (U.D = .six → S (2 ^ 60) 2.41 0.999 128 ∧ S (2 ^ 64) 3.03 0.9976 130)
/-- **In numbers.** -/
def Figure : Prop := ∀ [Rules], Figures InNumbers

/-! ## Calls in superposition
The model of calls, the added terms and what the solvers read in superposition with no price are those of `Block.Sets.Statement.Quantum`. -/
abbrev Forger (Q : Caps) := _root_.Quantum.Attacker Start (Move (scheme Q)) Move.Reply (Forgery τ)
variable (Q : Caps) (C : Finset ℕ) (𝒜 : Forger Q)
/-- The game of `forgery` as code around the adversary. -/
def game : Code Start (Move.Reply (S := scheme Q)) (Forgery τ) Unit Oracle.Answer Prop where
  σ := Config (scheme Q)
  first _ := (fun r => (((), fun i => if i ∈ C then some (r.2.1 i) else none), ⟨⟨(), C.toList.map .corrupt⟩, r.2.1, r.2.2⟩)) <$>
    (scheme Q).setup
  host := (model Q).answer
  last := (model Q).bearing.unreleased 4
/-- **The chance of the shadow is the chance by Born's rule.** -/
def Played : Prop := ∀ [Rules] Q C, (∀ A, forgery Q C A = (Env.random Oracle.law).Pr ((game Q C).run A ())) ∧
  Law.Pointwise Move.isOracle (fun _ => true) 1 (game Q C).host ∧ Tabled (.random Oracle.law) (fun _ => true) ∧
  ∀ (𝒜 : Forger Q) q d h (T : Mixture (.random Oracle.law) fun _ => true), 𝒜.Caps Move.isOracle 1 q d h →
    forgery Q C 𝒜.shadow = (∫⁻ ω, ∑' s, (T.part ω).start s * ((𝒜.inside (game Q C)).tree ()).form (T.part ω).answer
      (value (T.part ω).answer) (fun r => if r.1 then 1 else 0) 𝒜.start s ∂T.μ).toReal
/-- The host that the step from the scheme to the core puts around the adversary. -/
def coreHost (x : Move (scheme Q)) (g : Config (shadow Q)) : Cored (x.Reply × Config (shadow Q)) :=
  (toShadow Q x).serve (capped (shadow Q) Q).answer g
/-- The two steps to the ideal signer as one code. -/
def code : Code Start (Move.Reply (S := scheme Q)) (Forgery τ) Unit BlockSigner.Call.Reply IdealSigner.Output where
  σ := Config (shadow Q) × Core.Public × Core.Notes
  first _ := pure (((), fun i => if i ∈ C then some .init else none),
    ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, ⟨0, 0, fun _ => none, fun _ => none⟩), .init _⟩,
    .init, ⟨fun _ => ⟨0, 0, 0, 0, 0, default, 0⟩, 0, fun _ _ => ⟨0, 0, 0, 0, True⟩, []⟩)
  host x u := (fun r => (r.1.1, r.1.2, r.2)) <$> (coreHost Q x u.1).serve (Core.simulate Q) u.2
  last f u := pure ⟨some (f.msg, f.sig), u.2.2.guesses⟩
/-- The quantum caller of the ideal signer. It stops before a classical call past `h + 462 M`, which only branches of weight 0 reach. -/
def circuit (h M : ℕ) : _root_.Quantum.Attacker Unit BlockSigner.Call BlockSigner.Call.Reply IdealSigner.Output :=
  (𝒜.inside (code Q C)).trimmed BlockSigner.Call.isOracle ⟨none, []⟩ (h + 462 * M)
/-- The adversary makes `q` quantum calls in `d` layers, `h` classical calls and `M` other moves. -/
def Counts (q d h M : ℕ) : Prop := 𝒜.Caps Move.isOracle 1 q d h ∧ Sends Move.isOracle 𝒜.shadow M
/-- Each classical adversary is a quantum one with no quantum call. -/
def Covers : Prop := ∀ [Rules] Q (A : Adversary (scheme Q) (Forgery τ)) h M, (∀ i, Law.Calls Move.isOracle (A i) h) → Sends Move.isOracle A M →
  ∃ 𝒜 : Forger Q, 𝒜.shadow = A ∧ Counts Q 𝒜 0 0 h M
/-- **The reduction is a quantum program with the adversary's quantum calls and layers.** -/
def Lifted : Prop := ∀ [Rules] Q C, (∀ A, reduction Q C A = (code Q C).run A) ∧
  Light Move.isOracle BlockSigner.Call.isOracle (code Q C).host 462 48 ∧
  ∀ 𝒜 q d h M, Counts Q 𝒜 q d h M → let B := circuit Q C 𝒜 h M
    Same (reduction Q C 𝒜.shadow ()) (B.shadow ()) ∧ B.Caps BlockSigner.Call.isOracle 1 q d (h + 462 * M) ∧
    Sends BlockSigner.Call.isOracle B.shadow (48 * M) ∧
    ∀ enc : (β : Type) → β → 𝒜.S.V, 𝒜.Usual Move.isOracle (fun x => enc x.Reply) q d h →
      B.Usual BlockSigner.Call.isOracle (fun y => enc y.Reply) q d (h + 462 * M)
/-- The claim `Block.Sets.Quantum.Solves` for the late solver with the last step `last`. -/
def Solves {β : Type} (last : BlockSigner.Last β) : Prop := ∀ Q C 𝒜 q d h M, Counts Q 𝒜 q d h M →
  let L := BlockSigner.lateReduction U.D U.R (signer Q) last; let B := (circuit Q C 𝒜 h M).shadow; let P := (circuit Q C 𝒜 h M).through L
  let all := Sum.elim (fun _ => true) fun _ => true
  (∀ u x, x.isOracle → L.host x u = (·, u) <$> BlockSigner.reading (u.1, u.2.1.2) x) ∧
  (∀ i, Same (BlockSigner.Form.solver .late U.D U.R (signer Q) B last i) (aside Oracle.law (P.shadow i))) ∧
  P.Within all (Law.Plain all · 1) q d (calls h M) ∧
  (∀ i, (L.wrap (fun t => {y | t.2 y ≠ none}.encard ≤ (16 * Q.attempts : ℕ)) BlockSigner.reading (fun u => (u.1, u.2.1.2)) i).Counted
    BlockSigner.Call.isOracle (fun _ => true) B (64 * (48 * M + 2))) ∧
  ∀ enc : (β : Type) → β → 𝒜.S.V, Hop.Codes Move.isOracle (Move.Reply (S := scheme Q)) enc →
    𝒜.Usual Move.isOracle (fun x => enc x.Reply) q d h → ∃ (G : Type) (_ : Fintype G) (_ : AddCommGroup G)
      (enc' : (β : Type) → β → 𝒜.S.V × G) (side : (z : Oracle) → z.Answer → 𝒜.S.V × G), ∀ b,
      ∃ P' ∈ Hop.circuits L (fun _ => true) (Hop.Widen.padded G (circuit Q C 𝒜 h M)) b (calls h M) 1
        (Hop.codes (fun _ => enc' Out) side), Hop.Algorithm Oracle.law (fun _ => true) enc' side q d (calls h M) (L.run B) P'
/-- **The four solvers are quantum programs.** -/
def Programs : Prop := ∀ [Rules], Solves BlockSigner.lastForgery ∧ Solves BlockSigner.lastKey ∧ Solves BlockSigner.lastUnwritten ∧ Solves BlockSigner.lastTarget
/-- The claim for quantum adversaries. -/
def QuantumSecure (N : ℕ) (l : Loss) : Prop := ∀ Q C 𝒜 α q d h M, Fits Q → 238 * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 → 1 < α → α ≤ 2 ^ 16 →
  Counts Q 𝒜 q d h M → q + h + 510 * M ≤ 2 ^ 256 → let B := (circuit Q C 𝒜 h M).shadow
  forgery Q C 𝒜.shadow ≤ bound l Q.resharings α (Form.late.price U.D (toLattices .late U.D U.R (signer Q) B)) + added Q q d h M ∧
  forgery Q C 𝒜.shadow ≤ bound l Q.resharings α (Form.late.price U.D (toForgery .late U.D U.R (signer Q) B + searched q d h M)) + added Q q d h M
/-- **A quantum forger on a message that is not released** gives quantum solvers at the same four maps. -/
def QuantumMaps : Prop := ∀ [Rules], Rows QuantumSecure
/-- At the sizes `Sized`, where the added terms stay below `2^-71` by `Block.Quantum.Small`, and the order `2^12`. -/
def QuantumInNumbers (N : ℕ) (k p : ℝ) (E : ℕ) : Prop := ∀ Q C 𝒜 q d h M, Fits Q → 238 * Q.blocks ≤ N → Sized Q q d h M → Counts Q 𝒜 q d h M →
  let B := (circuit Q C 𝒜 h M).shadow
  ∀ Y ∈ [toLattices .late U.D U.R (signer Q) B, toForgery .late U.D U.R (signer Q) B],
    0 ≤ Y + 1 / 2 ^ 198 ∧ forgery Q C 𝒜.shadow ≤ k * (Y + 1 / 2 ^ 198) ^ p + 1.05 / 2 ^ E + added Q q d h M
/-- **In numbers**, with the factors and powers of `Figure`. -/
def QuantumFigure : Prop := ∀ [Rules], Figures QuantumInNumbers
end Block.Sets.Late

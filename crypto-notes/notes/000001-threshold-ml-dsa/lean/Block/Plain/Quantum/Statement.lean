import Block.Plain.Statement
import Block.Refused.Forms.Statement
/-! # Blocks on the lattice engine, against quantum adversaries

The adversary of `Block/Joined` now calls `H`, ExpandA and the hash of the weights in superposition. Its other moves are classical: all moves in
the engine, the steps that it starts and its looks at the board. It makes `q` quantum calls in `d` layers, `h` classical calls of the oracles and
`M` other moves. The win is that of `Block/Plain`. The steps for which the specified engine calls a hash (digests, tosses, matrices, coins
and pads) are ideal in the model, the toss of the public signs among them, so the engine's half calls no oracle and its terms do not grow with `q`.

Each quantum program below is named: it has the adversary's own registers, operations and layers, with classical code between them. The
solvers for the engine's LWE problems hold the three oracles as private random functions, and no term pays for that, as in
`MoulinUnaided/Statement/JoinedQuantum`, which gives the price. `Block/Statement/Quantum` has the remarks on the solvers for ML-DSA-65's problems.
Calls are counted, and gates, time and memory are not. What is ideal and what is left out is as in `Joined`. At free depth the added terms pass 1
near `2^170` calls, so the classical bound reaches further. -/
noncomputable section
namespace Block.Plain.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum Block.Joined
open MoulinBlock.Engine (Crs World forCk forRk forUk forSk)
open MoulinTracked.Signer (Loss bound toLattices toForgery toStock)
open IdealSigner (Oracle)
open Block.Quantum (circuit added searched Sized)
section
variable [Params] (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ)

/-- The states of the corrupt parties and the reference string. -/
abbrev Start := (face Q Z C R).I × Crs (Z.setup C R)
abbrev Forger := _root_.Quantum.Attacker (Start Q Z C R) (Play Q Z C R) MoulinBlock.Engine.Move.Reply (Forgery τ)
abbrev Around (J : Type) {G : Type} (RG : G → Type) (β : Type) :=
  Code (Start Q Z C R) (MoulinBlock.Engine.Move.Reply (F := face Q Z C R)) (Forgery τ) J RG β
variable {Q Z C R} in
/-- The code `c` behind the rules around the engine. -/
def ruled {J G β : Type} {RG : G → Type} (c : Around Q Z C R J RG β) : Around Q Z C R J RG β where
  σ := ℕ × c.σ
  first j := (fun y => (y.1, 0, y.2)) <$> c.first j
  host x u := (fun r => (r.1.1, r.1.2, r.2)) <$> (admit Q x u.1).serve c.host u.2
  last f u := c.last f u.2
/-- The real game as code around the adversary. -/
def game : Around Q Z C R Unit Oracle.Answer Prop := ruled
  { σ := Crs (Z.setup C R) × World (Z.setup C R) × (after Q Z C R).σ
    first _ := do let s ← Engine.draws MoulinBlock.Engine.crs; let y ← (after Q Z C R).init; pure ((y.1, s), s, ⟨[], [], [], []⟩, y.2)
    host x t := (fun r => (r.1.1, t.1, r.1.2, r.2)) <$> (ofCoins (MoulinBlock.Engine.answer (rules n) t.1
      (MoulinBlock.Engine.real (rules n) t.1) x t.2.1)).serve (after Q Z C R).around t.2.2
    last f t := early _ f t.2.2.1.1 }
variable {Q Z C R} in
/-- The simulator's steps, with its calls of the ideal game. It has no oracle of its own. -/
def calling {β : Type} (p : Prog ((face Q Z C R).Q ⊕ Empty) (Two (face Q Z C R).R Nothing) β) : Prog (face Q Z C R).Q (face Q Z C R).R β :=
  p.via fun | .inl x => call x | .inr e => e.elim
/-- The reduction to the scheme as one code: the engine's simulator with the coin, served by the translator. -/
def code : Around Q Z C R Block.Quantum.Start (Move.Reply (S := scheme Q)) (Forgery τ) := ruled
  { σ := (tossing Q (Z := Z) (C := C) (R := R) n).σ × Lives × MoulinBlock.Engine.Tossed (Z.setup C R) × Prep
    first i := (fun r => (r.1.1, r.1.2, r.2)) <$> (calling ((tossing Q n).first i)).serve (translator Q Z C R) (fun _ _ => False, [], .empty)
    host x u := (fun r => (r.1.1, r.1.2, r.2)) <$> (calling ((tossing Q n).host x u.1)).serve (translator Q Z C R) u.2
    last f _ := pure f }
variable {Q Z C R} (𝒜 : Forger Q Z C R)
/-- The quantum forger against the scheme. It stops before a classical call past `h`, which only branches of weight 0 reach. -/
def lifted (h : ℕ) : Block.Quantum.Forger Q :=
  (𝒜.inside (code Q Z C R n)).trimmed Move.isOracle ⟨⟨default, 0, ∅, 0⟩, [], [], 0, fun _ => false⟩ h
/-- The adversary's counts. -/
def Counts (q d h M : ℕ) : Prop := 𝒜.Caps (isOracle Q) 1 q d h ∧ Sends (isOracle Q) 𝒜.shadow M
/-- The layer `L` around the adversary under the rules is a quantum program with the adversary's quantum calls and layers. It adds 39
classical calls for a step of a party and 5 to verify. -/
def Runs {ι : Type} (L : Layer (Start Q Z C R) (MoulinBlock.Engine.Move.Reply (F := face Q Z C R)) (Forgery τ) ι Nothing Bool) (q d h M : ℕ) : Prop :=
  let P := 𝒜.inside (ruled ⟨L.σ, L.first, L.host, L.last⟩)
  (∀ i, Same (L.run (admitted 𝒜.shadow) i) (aside L.ν (P.shadow i))) ∧ P.Within (fun _ => true) (Law.Plain (fun _ => true) · 1) q d (h + 39 * M + 5)
end

/-- **The chance of the shadow is the chance by Born's rule**, on tables that are drawn whole. -/
def Played : Prop := ∀ [Params] Q Z C R n, (∀ A, joined Q n A = (Env.random Oracle.law).Pr ((game Q Z C R n).run A ())) ∧
  Law.Pointwise (isOracle Q) (fun _ => true) 1 (game Q Z C R n).host ∧
  ∀ (𝒜 : Forger Q Z C R) q d h (T : Mixture (.random Oracle.law) fun _ => true), 𝒜.Caps (isOracle Q) 1 q d h →
    joined Q n 𝒜.shadow = (∫⁻ ω, ∑' s, (T.part ω).start s * ((𝒜.inside (game Q Z C R n)).tree ()).form (T.part ω).answer
      (value (T.part ω).answer) (fun r => if r.1 then 1 else 0) 𝒜.start s ∂T.μ).toReal
/-- Each classical adversary is a quantum one with no quantum call. -/
def Covers : Prop := ∀ [Params] Q Z C R (A : Joined.Attacker Q Z C R) h M, (∀ i, Law.Calls (isOracle Q) (A i) h) → Sends (isOracle Q) A M →
  ∃ 𝒜 : Forger Q Z C R, 𝒜.shadow = A ∧ Counts 𝒜 0 0 h M
/-- **The reduction to the scheme is a quantum program with the adversary's counts**, so `Block.Quantum.Programs` names the solvers around it. If each
slot of the adversary adds a fixed code of one answer, as in the usual model, so does each slot of this program. -/
def Lifted : Prop := ∀ [Params] Q Z C R n, (∀ A, Joined.reduce Q n A = (code Q Z C R n).run A) ∧ ∀ (𝒜 : Forger Q Z C R) q d h M, Counts 𝒜 q d h M →
  (∀ i, Same (Joined.reduce Q n 𝒜.shadow i) ((lifted n 𝒜 h).shadow i)) ∧ Block.Quantum.Counts Q (lifted n 𝒜 h) q d h M ∧
  ∀ enc : (β : Type) → β → 𝒜.S.V, 𝒜.Usual (isOracle Q) (fun x => enc x.Reply) q d h →
    (lifted n 𝒜 h).Usual Move.isOracle (fun y r => enc (Option y.Reply) (some r)) q d h
/-- **So is each solver in the engine's terms.** The claim counts calls alone. -/
def Solvers : Prop := ∀ [Params] Q Z C R n (𝒜 : Forger Q Z C R) q d h M, Counts 𝒜 q d h M → let K := Joined.Refused.drawn Q false Z C R
  (∀ r, Runs 𝒜 (K.forTrapdoor (rules n) r) q d h M) ∧ ∀ i back, Runs 𝒜 (K.solving (rules n) i back forCk) q d h M ∧
    (∀ j, Runs 𝒜 (K.solving (rules n) i back (forRk j)) q d h M) ∧ Runs 𝒜 (K.solving (rules n) i back forUk) q d h M ∧
    Runs 𝒜 (K.solving (rules n) i back forSk) q d h M
/-- The claim when the blocks that open toss 1 hold at most `N` attempts, at the three endings. -/
def Secure [Params] (N : ℕ) (l : Loss) : Prop := ∀ Q Z C R n (𝒜 : Forger Q Z C R) α q d h M, Z.Ok C → 238 * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 →
  Q.names = 1 → 1 < α → α ≤ 2 ^ 16 → Counts 𝒜 q d h M → q + h + 510 * M ≤ 2 ^ 256 → let B := (circuit Q C (lifted n 𝒜 h) h M).shadow
  let within (Y : ℝ) := joined Q n 𝒜.shadow ≤ Joined.Refused.total Q n 𝒜.shadow (bound l Q.resharings α Y + added Q q d h M)
  within (toLattices Q.signer B) ∧ within (toForgery Q.signer B + searched q d h M) ∧
    ∀ pre S probes L, 814 ≤ L → L ≤ 2 ^ 64 → within (toStock Q.signer B pre S probes L + searched q d h M)
/-- **A quantum forger on the engine** gives quantum solvers for the engine's LWE problems, and for MLWE and SelfTargetMSIS, or a key-only forger
against ML-DSA-65 with `t` in full or a finder of its key, or forgers against the stock signer. -/
def Lines : Prop := (@Secure .small (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @Secure .small (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  @Secure .large (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @Secure .large (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
/-- The bound of `Plain.Whole`, at the counts of `Block.Quantum.Sized`. As `Block.Quantum.Small` remarks, `Y` holds the generic search over challenges, so the
bound says nothing at the largest counts. By that estimate the search is near `2^-31` at `2^128` quantum calls in `2^64` layers. -/
def Whole [Params] (κ e : ℝ) : Prop := ∀ Q Z C R n (𝒜 : Forger Q Z C R) q d h M (r m : ℝ), Z.Ok C → Z.n ≤ 2 ^ 29 → n ≤ 2 ^ 64 → Q.blocks ≤ 2 ^ 52 →
  Sized Q q d h M → Counts 𝒜 q d h M → 0 ≤ r → 0 ≤ m → Sizes.Hard (Joined.Refused.drawn Q false Z C R) (rules n) (admitted 𝒜.shadow) r m →
  let B := (circuit Q C (lifted n 𝒜 h) h M).shadow
  ∀ Y ∈ [toLattices Q.signer B + 1 / 2 ^ 4000, toForgery Q.signer B + 1 / 2 ^ 227],
    joined Q n 𝒜.shadow ≤ κ * Y ^ e + 6.01 * 2 ^ 64 * r + 1.002 * 2 ^ 94 * m + 1.05 / 2 ^ 66
/-- **In numbers**, at both parameter sets. -/
def Priced : Prop := @Whole .small 1.062 0.9991 ∧ @Whole .large 1.092 0.999
end Block.Plain.Quantum

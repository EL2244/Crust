import Block.Statement.Quantum
import Block.Sets.Statement
/-! # Blocks at all key sets, against quantum adversaries

The four maps of `Block.Sets.Statement` for an adversary that calls `H`, ExpandA and the hash of the weights in superposition, with `q` quantum calls in
`d` layers, `h` classical calls and `M` other moves, which are classical. The model of calls, the added terms with their sizes and limits (`Small`, `Cubic`)
and what the solvers read in superposition with no price are those of `Block.Statement.Quantum`.
The coin is trusted, so the step from a toss under quantum calls is not here. -/
noncomputable section
namespace Block.Sets.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum
open IdealSigner (Oracle)
open MoulinUnaided (Light)
open MoulinTracked.Signer (Loss bound lines18)
open BlockSigner (toLattices toForgery)
open Block.Quantum (Start searched added calls)
attribute [local instance] lines18
variable [U : Rules]

abbrev Forger (Q : Caps) := _root_.Quantum.Attacker Start (Move (scheme Q)) Move.Reply (Forgery τ)
variable (Q : Caps) (C : Finset ℕ) (𝒜 : Forger Q)

/-! ## The game -/
/-- The game of `forgery` as code around the adversary. -/
def game : Code Start (Move.Reply (S := scheme Q)) (Forgery τ) Unit Oracle.Answer Prop where
  σ := Config (scheme Q)
  first _ := (fun r => (((), fun i => if i ∈ C then some (r.2.1 i) else none), ⟨⟨(), C.toList.map .corrupt⟩, r.2.1, r.2.2⟩)) <$>
    (scheme Q).setup
  host := (model Q).answer
  last := (model Q).bearing.unanswered 4
/-- **The chance of the shadow is the chance by Born's rule.** The game answers an oracle call by that one call. So on tables
that are drawn whole, `forgery` is the weight of the branches of the quantum run on which the adversary wins. -/
def Played : Prop := ∀ [Rules] Q C, (∀ A, forgery Q C A = (Env.random Oracle.law).Pr ((game Q C).run A ())) ∧
  Law.Pointwise Move.isOracle (fun _ => true) 1 (game Q C).host ∧ Tabled (.random Oracle.law) (fun _ => true) ∧
  ∀ (𝒜 : Forger Q) q d h (T : Mixture (.random Oracle.law) fun _ => true), 𝒜.Caps Move.isOracle 1 q d h →
    forgery Q C 𝒜.shadow = (∫⁻ ω, ∑' s, (T.part ω).start s * ((𝒜.inside (game Q C)).tree ()).form (T.part ω).answer
      (value (T.part ω).answer) (fun r => if r.1 then 1 else 0) 𝒜.start s ∂T.μ).toReal

/-! ## The reduction -/
/-- The host that the step from the scheme to the core puts around the adversary. -/
def coreHost (x : Move (scheme Q)) (g : Config (shadow Q)) : Cored (x.Reply × Config (shadow Q)) :=
  (toShadow Q x).serve (capped (shadow Q) Q).answer g
/-- The two steps to the ideal signer as one code: the host of the step to the core, served by the simulator. -/
def code : Code Start (Move.Reply (S := scheme Q)) (Forgery τ) Unit BlockSigner.Call.Reply IdealSigner.Output where
  σ := Config (shadow Q) × Core.Public × Core.Notes
  first _ := pure (((), fun i => if i ∈ C then some .init else none),
    ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, ⟨0, 0, fun _ => none, fun _ => none⟩), .init _⟩,
    .init, ⟨fun _ => ⟨0, 0, 0, 0, 0, default, 0⟩, 0, fun _ _ => ⟨0, 0, 0, 0, True⟩, []⟩)
  host x u := (fun r => (r.1.1, r.1.2, r.2)) <$> (coreHost Q x u.1).serve (Core.simulate Q) u.2
  last f u := pure ⟨some (f.msg, f.sig), u.2.2.guesses⟩
/-- The quantum caller of the ideal signer. It stops before a classical call past `h + 462 M`, which only branches of
weight 0 reach. -/
def circuit (h M : ℕ) : _root_.Quantum.Attacker Unit BlockSigner.Call BlockSigner.Call.Reply IdealSigner.Output :=
  (𝒜.inside (code Q C)).trimmed BlockSigner.Call.isOracle ⟨none, []⟩ (h + 462 * M)
/-- The adversary's counts. -/
def Counts (q d h M : ℕ) : Prop := 𝒜.Caps Move.isOracle 1 q d h ∧ Sends Move.isOracle 𝒜.shadow M
/-- **The reduction is a quantum program with the adversary's quantum calls and layers.** The code is the reduction's own, and
its host is light. The circuit has the reduction's distribution under every host. If each slot of the adversary adds a
fixed code of one answer, as in the usual model, so does each slot of the circuit. -/
def Lifted : Prop := ∀ [Rules] Q C, (∀ A, reduction Q C A = (code Q C).run A) ∧
  Light Move.isOracle BlockSigner.Call.isOracle (code Q C).host 462 48 ∧
  ∀ 𝒜 q d h M, Counts Q 𝒜 q d h M → let B := circuit Q C 𝒜 h M
    Same (reduction Q C 𝒜.shadow ()) (B.shadow ()) ∧ B.Caps BlockSigner.Call.isOracle 1 q d (h + 462 * M) ∧
    Sends BlockSigner.Call.isOracle B.shadow (48 * M) ∧
    ∀ enc : (β : Type) → β → 𝒜.S.V, 𝒜.Usual Move.isOracle (fun x => enc x.Reply) q d h →
      B.Usual BlockSigner.Call.isOracle (fun y => enc y.Reply) q d (h + 462 * M)

/-! ## The solvers -/
section
open IdealSigner (Instance Output Table)
variable {β : Type} (last : BlockSigner.Last β)
/-- The solver of the ideal signer for blocks, as a named quantum program around the circuit. -/
def solver (h M : ℕ) :=
  (circuit Q C 𝒜 h M).through (BlockSigner.reduction U.D U.R (signer Q) last)
/-- The claim `Solves` of `Block.Statement.Quantum`: the classical solver around the circuit has the distribution of `solver`, which has `q` slots in `d`
layers beside its private oracles, also in the usual model. -/
def Solves : Prop := ∀ Q C 𝒜 q d h M, Counts Q 𝒜 q d h M →
  let L := BlockSigner.reduction U.D U.R (signer Q) last; let B := (circuit Q C 𝒜 h M).shadow; let P := solver Q C 𝒜 last h M
  let all := Sum.elim (fun _ => true) fun _ => true
  (∀ u x, x.isOracle → L.host x u = (·, u) <$> BlockSigner.reading (u.1, u.2.2) x) ∧
  (∀ i, Same (BlockSigner.Form.solver .signing U.D U.R (signer Q) B last i) (aside Oracle.law (P.shadow i))) ∧
  P.Within all (Law.Plain all · 1) q d (calls h M) ∧
  (∀ i, (L.wrap (fun t => {y | t.2 y ≠ none}.encard ≤ (16 * Q.attempts : ℕ)) BlockSigner.reading (fun u => (u.1, u.2.2)) i).Counted
    BlockSigner.Call.isOracle (fun _ => true) B (64 * (48 * M + 2))) ∧
  ∀ enc : (β : Type) → β → 𝒜.S.V, Hop.Codes Move.isOracle (Move.Reply (S := scheme Q)) enc →
    𝒜.Usual Move.isOracle (fun x => enc x.Reply) q d h → ∃ (G : Type) (_ : Fintype G) (_ : AddCommGroup G)
      (enc' : (β : Type) → β → 𝒜.S.V × G) (side : (z : Oracle) → z.Answer → 𝒜.S.V × G), ∀ b,
      ∃ P' ∈ Hop.circuits L (fun _ => true) (Hop.Widen.padded G (circuit Q C 𝒜 h M)) b (calls h M) 1
        (Hop.codes (fun _ => enc' Out) side), Hop.Algorithm Oracle.law (fun _ => true) enc' side q d (calls h M) (L.run B) P'
end
/-- **The four solvers are quantum programs with the adversary's quantum calls and layers.** -/
def Programs : Prop := ∀ [Rules],
  Solves BlockSigner.lastForgery ∧ Solves BlockSigner.lastKey ∧ Solves BlockSigner.lastVerdict ∧ Solves BlockSigner.lastTarget

/-! ## The bound -/
/-- The claim when the caps on coins allow at most `N` attempts in all and at most `2^60` attempts are requested. At free depth it says nothing from
`2^170` calls on. A search among challenges (an estimate) voids a bound on forgery once depth times quantum calls near 2^225 for one key (2^113 calls at full depth). -/
def Secure (N : ℕ) (l : Loss) : Prop := ∀ Q C 𝒜 α q d h M, Fits Q → 238 * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 → 1 < α → α ≤ 2 ^ 16 →
  Counts Q 𝒜 q d h M → q + h + 510 * M ≤ 2 ^ 256 → let B := (circuit Q C 𝒜 h M).shadow
  forgery Q C 𝒜.shadow ≤ bound l Q.resharings α (toLattices .signing U.D U.R (signer Q) B) + added Q q d h M ∧
  forgery Q C 𝒜.shadow ≤ bound l Q.resharings α (toForgery .signing U.D U.R (signer Q) B + searched q d h M) + added Q q d h M
/-- **The four maps**, for `2^52` and `2^56` blocks. -/
def Maps : Prop := ∀ [U : Rules],
  (U.D ≠ .six → Secure (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ Secure (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  (U.D = .six → Secure (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ Secure (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩)
end Block.Sets.Quantum

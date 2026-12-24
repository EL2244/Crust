import Block.Statement.ManyKeys
import Block.Statement.Quantum
/-! # Blocks with many key generations, against quantum adversaries

The adversary is that of `Quantum`, against the scheme of `ManyKeys`. Each guess of the try gives a named quantum forger against the scheme
with one key, with the same quantum calls and layers. So the claims of `Quantum` reach a key that is made at a later try, at a sum of `G`
terms. The limits of both files hold here: caps count over all keys, each term pays for the resharings of all keys, the coin is trusted,
the added terms are cubic at free depth, and the solvers' private oracles and tables are not priced. -/
noncomputable section
namespace Block.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum Finset
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Loss bound toLattices toForgery toStock lines18)
variable [kit : Kit]

abbrev ManyForger (G : ℕ) (Q : Caps) := _root_.Quantum.Attacker Start (Move (many G Q)) Move.Reply (Forgery τ)
variable {G : ℕ} {Q : Caps} (g : ℕ) (C : Finset ℕ) (𝒜 : ManyForger G Q)
/-- What a game with many keys hands the adversary at the start, and its first state. -/
def opening (r : Unit × (ℕ → Machine) × (many G Q).Shared) : Start × Config (many G Q) :=
  (((), fun i => if i ∈ C then some (r.2.1 i) else none), ⟨⟨(), C.toList.map .corrupt⟩, r.2.1, r.2.2⟩)
/-- The game of `forgeryMany` as code around the adversary. -/
def manyGame (G : ℕ) (Q : Caps) : Code Start (Move.Reply (S := many G Q)) (Forgery τ) Unit Oracle.Answer Prop :=
  ⟨Config (many G Q), fun _ => opening C <$> (many G Q).setup, (capped _ Q).answer, (capped _ Q).unanswered 4⟩
/-- **The chance of the shadow is the chance by Born's rule**, as for one key. -/
def ManyPlayed : Prop := ∀ [Kit] G Q C (𝒜 : ManyForger G Q) q d h (T : Mixture (.random Oracle.law) fun _ => true),
  𝒜.Caps Move.isOracle 1 q d h →
  forgeryMany G Q C 𝒜.shadow = (∫⁻ ω, ∑' s, (T.part ω).start s * ((𝒜.inside (manyGame C G Q)).tree ()).form (T.part ω).answer
    (value (T.part ω).answer) (fun r => if r.1 then 1 else 0) 𝒜.start s ∂T.μ).toReal
/-- The reduction `atKey` as code. -/
def keyCode (G : ℕ) (Q : Caps) : Code Start (Move.Reply (S := many G Q)) (Forgery τ) Start (Move.Reply (S := scheme Q)) (Forgery τ) :=
  ⟨Config (many G Q), fun _ => opening C <$> (many G Q).setup.via fun z => pass (.oracle z), keyHost g, fun f _ => pure f⟩
/-- The quantum forger against one key. It stops with `f` before a classical call past `h + 39 M`, which only branches of weight 0 reach. -/
def guessing (f : Forgery τ) (h M : ℕ) : Forger Q := (𝒜.inside (keyCode g C G Q)).trimmed Move.isOracle f (h + 39 * M)
/-- **Many keys from one.** The forgers keep `q` and `d`, so the claims of `Quantum` apply to each of them, `Programs` and `Figure` among them. -/
def ManyKeys : Prop := ∀ [Kit] G Q C (𝒜 : ManyForger G Q) f q d h M, 𝒜.Caps Move.isOracle 1 q d h → Sends Move.isOracle 𝒜.shadow M →
  forgeryMany G Q C 𝒜.shadow ≤ ∑ g ∈ range G, forgery Q C (guessing g C 𝒜 f h M).shadow ∧
  ∀ g, Counts Q (guessing g C 𝒜 f h M) q d (h + 39 * M) (2 * M) ∧ ∀ enc : (β : Type) → β → 𝒜.S.V,
    𝒜.Usual Move.isOracle (fun x => enc x.Reply) q d h → (guessing g C 𝒜 f h M).Usual Move.isOracle (fun x => enc x.Reply) q d (h + 39 * M)
/-- **A quantum forger under any of `G` keys** gives quantum solvers for each guess, at the three endings of `Bounded` and `Stocked`. -/
def ManySecure (N : ℕ) (l : Loss) : Prop := ∀ G Q C (𝒜 : ManyForger G Q) f α q d h M, Range Q N → Q.names = 1 → 1 < α → α ≤ 2 ^ 16 →
  𝒜.Caps Move.isOracle 1 q d h → Sends Move.isOracle 𝒜.shadow M → q + h + 1059 * M ≤ 2 ^ 256 →
  let B g := (circuit Q C (guessing g C 𝒜 f h M) (h + 39 * M) (2 * M)).shadow; let hit := searched q d (h + 39 * M) (2 * M)
  let Ends (Y : ℕ → ℝ) := forgeryMany G Q C 𝒜.shadow ≤ ∑ g ∈ range G, bound l Q.resharings α (Y g) + G * added Q q d (h + 39 * M) (2 * M)
  Ends (fun g => toLattices Q.signer (B g)) ∧ Ends (fun g => toForgery Q.signer (B g) + hit) ∧
  ∀ pre S probes L, 814 ≤ L → L ≤ 2 ^ 64 → Ends fun g => toStock Q.signer (B g) pre S probes L + hit
/-- **Blocks of 238 attempts on lines in 18 directions**, at each of the two parameter sets as the only set of all keys, and at both caps. -/
def ManyLines : Prop :=
  (@ManySecure lines18 (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @ManySecure lines18 (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  @ManySecure wide18 (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @ManySecure wide18 (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
end Block.Quantum

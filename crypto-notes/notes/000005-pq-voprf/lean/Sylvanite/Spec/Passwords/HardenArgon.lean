import Sylvanite.Spec.Passwords.RaidClaims
/-!
Argon2id as a random oracle for classical adversaries. The honest parties and the adversary share it,
and a game counts the adversary's calls of Argon2id where it counted hash queries.
-/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model

/-- Costs, salt and input. -/
abbrev Arg := Stretch × Bytes × Bytes
abbrev ArgTable := Log Arg fun _ => Bytes

variable {K St SK G α : Type} {RG : G → Type}

/-- A random function into `digestBytes` bytes. -/
noncomputable def argon (a : Arg) (t : ArgTable) : Hon K St SK (Bytes × ArgTable) :=
  Comp.coin (ro (fun _ => bytes num(digestBytes)) a t)

noncomputable def withArgon : ∀ q : Call K St SK, ArgTable → Hon K St SK (q.Ans × ArgTable)
  | .hard c salt y, t => argon (c, salt, y) t
  | q, t => (·, t) <$> Comp.ask q

/-- Each call counts one, whatever its costs and salt. Hash queries count nothing, and `hard` of `play` is not used. -/
noncomputable def Game.stretched (g : Game G RG α) : Game (G ⊕ Arg) (SumR RG fun _ => Bytes) α where
  σ K St SK := g.σ K St SK × ArgTable
  init := g.init.sim withArgon []
  step
    | .inl q, s => (fun o => (o.1.1, o.1.2, o.2)) <$> (g.step q s.1).sim withArgon s.2
    | .inr a, s => (fun o => (o.1, g.tick 1 s.1, o.2)) <$> argon a s.2
  tick _ s := s
  judge a s := g.judge a s.1

/-- Calls of Argon2id are bounded on their own. -/
def Weights.stretched (w : Weights G) : Weights (G ⊕ Arg) :=
  { w with
    key := Sum.elim w.key fun _ => 0, theft := Sum.elim w.theft fun _ => 0
    own := Sum.elim w.own fun _ => 0, call := Sum.elim w.call fun _ => 0 }

namespace Raid
variable [Channel]
variable {Leak : Type} {M : Model Bytes H} (Γ : Played M Leak) (shape : Bytes → Option Shape)
  (o : Oprf M Leak) (work : Budget → ℕ) (μ : (g T : ℕ) → ℝ≥0∞) (δ : (calls T : ℕ) → ℝ≥0∞)

/-- At most `m` calls of Argon2id in all. -/
def Stretching (A : Adv M Leak (G ⊕ Arg) (SumR RG fun _ => Bytes) α) (m : ℕ) : Prop :=
  Calls A (Sum.elim (Sum.elim (fun _ => 0) fun _ => 1) fun _ => 0) m

/-- Once an exposed key is corrupt, each offline guess costs a call of Argon2id. -/
structure Stretched : Prop where
  guessing : ∀ rates g p A b m T, Stretching A m →
    o.Covers Op.weights.stretched b T A →
    let G := (guessing shape rates true g p).stretched
    Γ G A true ≤ p + μ (g + 1) (work { b with hash := b.hash + m }) + o.at' Op.weights.stretched b T G A +
      δ b.calls (work { b with hash := b.hash + m })
  sealed : ∀ rates g p A b m T, Stretching A m →
    o.Covers Op.weights.stretched b T A →
    let G b := (sealed shape rates true g p b).stretched
    adv (Γ (G false) A) (Γ (G true) A) ≤ p + μ g (work { b with hash := b.hash + m }) +
      o.at' Op.weights.stretched b T (G false) A +
      o.at' Op.weights.stretched b T (G true) A + δ b.calls (work { b with hash := b.hash + m })
  forging : ∀ rates g p A b m T, Stretching A m →
    o.Covers Op.weights.stretched b T A →
    let G := (forging shape rates true g p).stretched
    Γ G A true ≤ p + μ g (work { b with hash := b.hash + m }) + o.at' Op.weights.stretched b T G A +
      δ b.calls (work { b with hash := b.hash + m })
end Raid

end Sylvanite.Pw

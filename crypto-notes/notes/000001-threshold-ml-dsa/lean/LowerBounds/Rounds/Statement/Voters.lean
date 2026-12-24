import LowerBounds.Rounds.Statement.Network
/-! # Votes of one message: `f + 1` voters hash the point

A quorum of `2f + 1` voters forms a certificate. The coordinator is a public assembler that holds no secret: it passes
the request on and builds the certificate, so that any coalition can run it. The voters of the quorum, the leader among
them, are all other hosts. The claims hold for any number of hosts and any coordinator, and this reading gives them
their meaning. For each set `C` of `f` voters, the omitted query applies to the forgers that hold `C` and run
the assembler. So a certificate lands at a point that at most `f` voters query only with the summed chance of these
forgers, and otherwise at most one set of `f` voters holds none of those that query the point. The sum has
$\binom{2f+1}{f}$ terms, so the bound with a share of `f` corrupt voters (`FewCorrupt65`) is the form that scales. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

/-- **`f + 1` voters hash (Proposition 13).** The chance that a session signs at a point that meets `E` and that at most
`f` voters query in useful steps is at most the sum, over the sets `C` of `f` voters, of the chances of the omitted-query
forgers that hold `C` and the assembler. The claim holds for any number of voters. It has content when `f` is below that
number, and when security against `f` voters covers a forger that also runs the assembler. -/
def Voters : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z : Type) [Fintype Ω] [Nonempty Ω] [Fintype W] [Fintype Y] [Nonempty Y]
    (N : Network n Ω Key St Msg M W Y C Z) (D q f : ℕ) (E : Ω → W → Prop) (μ : M),
    let S := univ.erase N.coord
    f ≤ S.card → (∀ ω R, ((N.session μ (N.Useful D) (N.init ω) D).tr R).length ≤ q) →
    pr (fun x : Ω × (W → Y) => ∃ w, (N.fmt (N.key x.1)).Lands x.2
        ((N.session μ (fun _ _ => True) (N.init x.1) D).run x.2) w ∧ E x.1 w ∧
        #{g ∈ S | (w, g) ∈ (N.session μ (N.Useful D) (N.init x.1) D).tr x.2} ≤ f) ≤
      ∑ C ∈ S.powersetCard f, N.omitted D (fun h => h ∈ S ∧ h ∉ C) q μ

/-- **At most one set escapes.** If at least `f + 1` of `2f + 1` voters query the point, at most one set of `f` voters holds
none of them. -/
def OneEscapes : Prop :=
  ∀ (α : Type) [DecidableEq α] (S H : Finset α) (f : ℕ), S.card = 2 * f + 1 → f + 1 ≤ (S ∩ H).card →
    #{C ∈ S.powersetCard f | Disjoint C H} ≤ 1

end LowerBounds.Rounds

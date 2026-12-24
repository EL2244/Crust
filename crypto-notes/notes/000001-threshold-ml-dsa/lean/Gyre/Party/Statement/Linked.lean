import Gyre.Party.Statement.Wide
/-! # The game on bytes with link seeds as the code derives them

In `Gyre.Party.Statement.Game` the link seeds are drawn. Here each honest party derives its link seed when it links, as
`Identity::link_seed` does: from its key for coins, the digest of its identity key, the purpose and 64 fresh bytes, under a label of its
own. That label is one more random function, which the adversary may call classically. A party links once, so its fresh bytes are drawn at the start.

The fresh bytes are uniform, secret and used once, and the bound rests on them alone: the hedge by the key for coins against weak fresh
bytes is not modelled. `Q'` counts the calls of the new label, `p.N` the parties and `N` the attempts. `Derives` holds for any machine and
joins with each bound on `Party.game`; `Gyre.Party.Statement.WideMore` states the join with FIPS 204 on the specification's machine. -/
noncomputable section
namespace Gyre.Party.Linked
open Common Classical Finset
open Gyre.Engine (Setup)

abbrev Reply := Two Move.Reply fun _ : Input => Seed
abbrev Adversary := List Bytes → Prog (Move ⊕ Input) Reply (Bytes × Bytes × Sig)
variable (p : Setup) (κ : Fixed) (g : Table) (M : Machine) (ids : Fin p.N → Seed)
/-- The link seed of party `j + 1` for a purpose. -/
def seedOf (t : Input → Seed) (fresh : Fin p.N → Seed) (j : Fin p.N) (purpose : Bytes) : Seed :=
  let me := identity p κ ids (j.val + 1) []
  let b := me.coins ++ (oracles κ g).digest 10 me.vk ++ purpose ++ List.ofFn (fresh j)
  if h : b.length < 2 ^ 64 then t ⟨b, h⟩ else 0
/-- The link seeds after a move: a party that links now takes `w`. -/
def linking (w : Fin p.N → Bytes → Seed) (linked : List ℕ) (links : Fin p.N → Seed) : Move → Fin p.N → Seed
  | .link i u => fun j => if i = j.val + 1 ∧ (j ∉ p.C ∧ i ∉ linked) ∧ u.length < 2 ^ 62 then w j u else links j
  | _ => links
def answer (t : Input → Seed) (w : Fin p.N → Bytes → Seed) :
    (x : Move ⊕ Input) → State M × (Fin p.N → Seed) → Prog Empty (fun _ => Unit) (Reply x × State M × (Fin p.N → Seed))
  | .inl x, s => let links := linking p w s.1.linked s.2 x; (fun y => (y.1, y.2, links)) <$> Party.answer p κ g M ids links x s.1
  | .inr x, s => pure (t x, s)
/-- The rule for winning is that of the game with drawn link seeds. -/
def game (machine : Table → Machine) (H : Bytes → Out) (E : Rho → Mat) (NG N : ℕ) (𝒜 : Adversary) : ℝ := Env.closed.Pr do
  let g ← sample (unif Table); let ids ← sample (unif (Fin p.N → Seed))
  let fresh ← sample (unif (Fin p.N → Seed)); let t ← sample (unif (Input → Seed))
  let ((name, m, σ), s, _) ← (𝒜 ((upTo p.N).map fun i => if Honest p i then (identity p κ ids i []).vk else [])).serve
    (answer p κ g (machine g) ids t (seedOf p κ g ids t fresh)) (⟨[], none, [], [], []⟩, 0)
  let some h := s.disk.find? fun x => ((machine g).sharing x.2).name = name | pure False
  let k := (machine g).sharing h.2
  pure ((← accepts (fun x => pure (H x)) 55 (.of (k.rho, E k.rho) k.t) m σ) ∧
    #p.C + #{j : Fin p.N | (j.val + 1, (k.rho, k.t), m) ∈ s.approved} < p.T ∧ s.born.length ≤ NG ∧ (s.opened.map (·.2.2.2)).sum ≤ N)
/-- The adversary with the new label as a private random function. -/
def plain (𝒜 : Adversary) : Party.Adversary := fun keys => aside (fun _ => unif Seed) (𝒜 keys)
/-- On any machine, derived link seeds are drawn ones, unless one of `Q'` calls of the label guesses fresh bytes or two parties draw the same. -/
def Derives : Prop := ∀ (p : Setup) κ machine H E NG N (𝒜 : Adversary) (Q' : ℕ), (∀ k, (𝒜 k).Calls Sum.isRight Q') →
  game p κ machine H E NG N 𝒜 ≤ Party.game p κ machine H E NG N (plain 𝒜) + (p.N * Q' + p.N ^ 2) / 2 ^ 512
/-- The bounds on bytes, for short and for wide masks, with derived link seeds. -/
def Unforgeable : Prop := ∀ (p : Setup) κ H E Ends enc₀ (𝒜 : Adversary) (NG N Q Q' a F G L : ℕ), (∀ k, (𝒜 k).Calls Sum.isRight Q') →
  (Bridge.Premises p κ enc₀ (plain 𝒜) Q a F G L → game p κ (fun g => machine (oracles κ g) H E Ends false) H E NG N 𝒜 ≤
    Bridge.bound p κ H E Ends enc₀ (plain 𝒜) NG N Q a F G L + (p.N * Q' + p.N ^ 2) / 2 ^ 512) ∧
  (Bridge.WidePremises p κ enc₀ (plain 𝒜) Q a F G L → game p κ (fun g => machine (oracles κ g) H E Ends true) H E NG N 𝒜 ≤
    Bridge.wideBound p κ H E Ends enc₀ (plain 𝒜) NG N Q a F G L + (p.N * Q' + p.N ^ 2) / 2 ^ 512)
end Gyre.Party.Linked

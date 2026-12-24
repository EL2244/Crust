import RangeKeys.Proof.Reaches
/-! # The attack on a vouch with no hold, as a program

The coordinator counts the `f` corrupt dealers and one honest dealer `K i₀`. It has all other honest parties echo a plan and open the
key. Then it gives `K i₀` another plan, whose sum is the sum of the pads, so that this party's key is 0, and asks for its vouch. The
program draws nothing and reads only replies. -/
noncomputable section
namespace RangeKeys.Witness
open Common ShortLived Progress Classical Finset Function
variable {G : Setting} (κ : Fin G.U) (d₀ : Deal G) (K S : Fin G.D ↪ Party G) (i₀ : Fin G.D) (σ₀ : G.Γ.Sig)

def laxDeal (own : Party G → Dig × Cover G) (cm : Lot G → Dig) : Deal G :=
  { d₀ with counted := univ.map K, cm := fun j => if j ∈ G.C then fun _ => (own j).1 else cm }
/-- The plan of the other parties. -/
def laxPlan (d : Deal G) (sum : Vec 6 Fq) : Plan G := ⟨d, G.f, K, K, sum⟩
/-- The plan for `K i₀`, which lists the passing dealers in the other order, so that the two plans always differ. -/
def latePlan (d : Deal G) (sum : Vec 6 Fq) : Plan G := ⟨d, G.f, Fin.revPerm.toEmbedding.trans K, K, sum⟩
def turns (d : Deal G) : List (Turn G) :=
  (G.Cᶜ.toList ×ˢ d.counted.toList).map (Progress.taking d) ++ G.Cᶜ.toList.map (fun l => ⟨l, .echoDeal d, ()⟩) ++
    (G.Cᶜ.erase (K i₀)).toList.map fun l => ⟨l, .echoPlan (laxPlan K d 0), ()⟩
def askG (e : Label G) (op : Op) : Player G (Dig × Cover G) := call (Move.commit e op)
def askH (x : Bytes) : Player G Out := call (Move.hash x)
/-- It asks for the vouch and its signature, and signs under the key 0. With no signature it puts `σ₀` in the card. -/
def laxEnd (a : Rho × Mat) (op : Op) : Player G (Forgery G) := do
  let _ ← ask κ (K i₀) (.vouch (fun n => if n = i₀ then op else 0) [])
  let pk := PK.of a 0
  let σ ← each 1 fun _ => call (Move.sign (K i₀) (G.str pk []))
  let mu ← digest askH pk []
  let t ← askH (mu ++ w1Encode 0)
  pure ⟨pk, [], K, fun _ => (σ 0).getD σ₀, [], [⟨take 48 t, 0, 0⟩]⟩
def laxAttack : Adversary G := fun i => do
  let r ← ask κ (K i₀) .deal
  let own ← each G.N fun j => askG (κ, j, d₀.key j) 0
  let d := laxDeal d₀ K own fun b => r.elim 0 fun r => (r.1 b).1
  asks κ (turns K i₀ d)
  let o ← each G.D fun n => ask κ (S n) .openKey
  let op := atZero S fun l => if h : ∃ n, S n = l then (o h.choose).getD 0 i₀ else 0
  let pad ← askG (κ, K i₀, d₀.key (K i₀)) op
  let _ ← ask κ (K i₀) (.echoPlan (latePlan K d (∑ n, if n = i₀ then pad.2 else (own (K n)).2).1))
  laxEnd κ K i₀ σ₀ i.1 op
/-- The choices of the attack: `K` holds the corrupt parties and one honest one, and `S` holds other honest parties. -/
def Placed : Prop := d₀.Ok ∧ (∀ n, K n ∉ G.C ↔ n = i₀) ∧ ∀ n, S n ∈ G.Cᶜ.erase (K i₀)
/-- **The hold before a vouch is needed.** With `f ≥ 1` corrupt parties and identity keys that always sign, such choices exist. The
program wins the game without the hold for sure. It never wins the game with the hold, if `σ₀` passes under no key. It calls the
hashes `N + 4` times. -/
def GuardNeeded : Prop := ∀ (G : Setting) E w, G.Fit E w → 1 ≤ G.f → #G.C = G.f → ∀ (κ : Fin G.U) (d₀ : Deal G), d₀.Ok →
  (∃ K S i₀, Placed d₀ K S i₀) ∧ ∀ K S i₀ σ₀, Placed d₀ K S i₀ → let 𝒜 := laxAttack κ d₀ K S i₀ σ₀
    (∀ i, (𝒜 i).Calls Move.isHash (G.N + 4)) ∧
    ((∀ g : Oracles G, SignsWell g) → lazy Point.law (Ending.Forged <$> laxGame 𝒜) (fun _ => none) True = 1) ∧
    ((∀ (g : Oracles G) k m, Gives g ((G.Γ.verify k m σ₀).via hash) False) → chance 𝒜 Ending.Forged = 0)
end RangeKeys.Witness

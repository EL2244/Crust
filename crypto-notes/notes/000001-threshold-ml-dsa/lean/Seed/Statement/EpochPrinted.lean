import Seed.Statement.EpochReal
import Seed.Statement.KeyLayout
/-! # The epoch over the real layers, on the list of the specification

Seed.Statement.EpochReal takes any list for step 9, with its linear part, its constant, a solver and a cover as
parameters. Here the keyed views are numbered, and these four maps are those that Seed.Statement.KeyLayout writes out
for the specification's list in the order of the code (the premise Laid at printed). The game, the reductions and the
bounds stay those of the first file. So the reductions run the written solver, which takes s = 0 and e = t and searches
for no secret, and on true values the list holds the keys' vectors t and the offsets and nothing else. The clause on
roots now speaks of keys. A root that becomes final beside at most f corrupt or left-out parties is the root of the true
squares, the true digits and this list, up to the bound for roots, which pays the phase's terms twice and the session's
four times. On such a world the event is that of the general clause, so the bound for hashed seeds in
Seed.Statement.EpochSeeded covers it too.

Limits. Checks, orders, places of extraction, the session's layout, decoders, the root, the expansion of the matrix, the
schemes and the digests of signed posts stay parameters, which parties and reductions run at no counted cost. So the
bounds have content only where these are cheap. The root is any function of squares, digits and list, and no clause
binds a leaf to it. So the clause names the keys only for a root that binds its list. The list is padded with zero
columns. No theorem here removes them, and Theorem 1 of proofs/varve-padding.md carries the claim to the list at its own width, at added terms. The tie's
KeyEpoch shows that the code's maps for the phase meet the
premise, but the game on the code's rounds is not shown to be the game of such a world. The other limits of the first
file hold here too, and adversaries are classical. -/
noncomputable section
namespace Seed.EpochReal.World
open Classical Common Seed.Keys Seed.Phase
variable (v : World) (n : ℕ)

/-- The fixed part of a keys phase for n keyed views, in the columns of their squares. -/
abbrev NumberedCore := KeyCore (Real.kinds Zp v.Bs v.EK v.Ct v.f) v.K v.G' (KeyCols n v.f) v.I v.Root (Fin n) v.k' v.f
variable {v n} (b : v.NumberedCore n) (row : Fin n → v.V)
  (digest : Zp × Ctx (Real.τ b v.Dg) × Body Zp (Real.τ b v.Dg) → v.Dp)
/-- The world v with this phase, the views on the rows row, and digest for the phase's posts. -/
abbrev numbered : World :=
  { v with R := Fin n, Col' := KeyCols n v.f, fR := inferInstance, fCol2 := inferInstance
           keys := ⟨b, printedSquares n v.f, v.keys.kem⟩, row := row, digest := digest }

variable (a : KeyV (Fin n) → Zp) (τ : Fin n × Fin 205 → Zp)
/-- The key that the values a give the view u, as the sender takes it, and its offset under the tails τ. -/
def trueEntry (u : Fin n) : Option (Timelock.Ek × (Fin 205 → Zp)) := (secret (valsOf a u).1).map fun x =>
  ((v.keys.kem.keyOf (rho (valsOf a u).2) x).1, fun g => pack (x 0) g - τ (u, g))
/-- For each view whose values give a key, in increasing order: the transform of t, then the offset. -/
def trueList : List Zp := (List.finRange n).flatMap fun u => (trueEntry (v := v) a τ u).toList.flatMap fun z =>
  (List.finRange 4).flatMap (fun i => List.ofFn (ntt (z.1.2 i))) ++ List.ofFn z.2
/-- t is the root of the true squares, the true digits and this list, from which a reader gets each key's t and
offset. -/
def Lists (t : v.Root) : Prop :=
  let y := Function.extend (printedSquares n v.f) (fun q => a (q.1, .inl q.2) ^ 2) 0
  t = b.base.root y (fun l => a (l.1, .inr l.2)) (cut (trueList (v := v) a τ)) ∧
    ∀ u, ∀ z ∈ trueEntry (v := v) a τ u, (printed n v.f).get y (cut (trueList (v := v) a τ)) u = (z.1.2, z.2)
/-- A root became final beside at most f corrupt or left-out parties, and it does not list the keys of the batch that
went on, under the values at 0 of the tails that the session left. -/
def Unlisted (σ : KeysOpen.State v.Lb (numbered b row digest).keys v.Dg) : Prop :=
  ∃ θ ∈ σ.named, ∃ t, (t, true) ∈ σ.keys.fixed ∧ ¬ ∃ a, σ.keys.secret = some (some a) ∧ Lists b a (θ.1.2.1 0) t
/-- On the written maps, the claim of Seed.Statement.EpochReal holds, a false root is an unlisted one, and the bound for
roots covers it. Laid gives the parts of Ok on the list, the solver and the cover (Seed.Phase.LayoutClaim). -/
def PrintedClaim : Prop := Laid (printed n v.f) v.keys.kem b → let w := numbered b row digest
  w.Claim ∧ (∀ d σ, KeysOpen.FalseKeys w.kem d σ ↔ Unlisted b row digest σ) ∧
  ∀ N B B' L ε η η' γ c, w.Ok N B B' L ε η η' γ → ∀ (𝒜 : w.Adversary) k, Tallied some 𝒜 k →
    play true 𝒜 (fun _ _ σ => Unlisted b row digest σ.2) ≤ (bounds c N γ 𝒜 B B' L η η' k).root
end Seed.EpochReal.World

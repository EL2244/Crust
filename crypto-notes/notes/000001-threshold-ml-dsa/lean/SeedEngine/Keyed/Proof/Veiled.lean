import SeedEngine.Keyed.Proof.Base
/-! The run with the reads under the seed of the set of the proof and under honest pairs as calls for values. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {K : G.Keying} {α : Type} (X : G.Profile) (S : Finset G.Sets) (F : K.Fn) (g : K.Streams)

variable (G) in
/-- Programs that call the hash and ask for values under labels, in the way of a program. -/
abbrev Valued := Prog (G.Hash ⊕ G.Program × G.Use) (Two (Hash.Ans G) fun y => Use.Ans G y.2)

def routeV (k : K.Named) : (c : G.Ask) → Valued G (Ask.Ans G c)
  | .inl z => call (R := Two (Hash.Ans G) fun y : G.Program × G.Use => Use.Ans G y.2) (.inl z)
  | .inr (_, P, u) =>
    if u.key ∈ hiddenKeys {G.plus} then call (R := Two (Hash.Ans G) fun y : G.Program × G.Use => Use.Ans G y.2) (.inr (P, u))
    else pure (K.read P u (if u.key ∈ hiddenKeys S then g (.inl u) else k.at F (.inl u)))

def openedV : (c : KCall K) → G.Real × Option K.Named → Valued G (KCall.Ans K c × G.Real × Option K.Named)
  | .run (.fix _), s => pure ((), s)
  | .run c, s => (fun o => (o.1, o.2, s.2)) <$> (asks X c s.1).via (routeV S F g (s.2.getD (Classical.arbitrary _)))
  | .fix k, s => pure ((), { s.1 with known := some fun _ => s.1.hid }, some (s.2.getD k))
  | .read a x, s => pure (if a ∈ hiddenKeys S then some (g (.inr (a, x))) else none, s)

def veiled (A : K.Holder α) : Valued G α := Prod.fst <$> A.serve (openedV X S F g) (.first (Classical.arbitrary _), none)

end SeedEngine.Keyed.Proof

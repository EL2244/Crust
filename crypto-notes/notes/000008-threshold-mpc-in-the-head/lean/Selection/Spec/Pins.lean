import Selection.Spec.Composition
import Selection.Spec.Toy
/-! # The random oracles and the budgets do what their names say -/
namespace Selection
open Faest Scheme Protocol
open Faest.Prog hiding pure bind

abbrev Point (S : Scheme) := (Fin S.d × Bits) ⊕ (Bits × Bits × Fin S.c)

def hashAt {S : Scheme} : Point S → Prog S.All Bits
  | .inl (j, x) => .query (.g j x) fun (y : BitVec S.γ) => pure (toBits y)
  | .inr (ι, μ, ctr) => .query (.last ι μ ctr) fun (y : BitVec S.h) => pure (toBits y)

/-- Three draws, where equal points get equal values. -/
def threeValues {T : Sig} {α β : Type} [DecidableEq α] (draw : α → Prog T β) (a b c : α) : Prog T (List β) := do
  let u ← draw a
  let v ← if b = a then pure u else draw b
  let w ← if c = b then pure v else if c = a then pure u else draw c
  pure [u, v, w]

/-- Among three calls of the hash functions, equal points get equal values and other points independent uniform ones.
Fixed functions answer by their values and leave the coins alone. -/
def RandomOracles : Prop := ∀ (S : Scheme) (n : Nat),
  (∀ a b c : Point S, (do pure (← (mapList hashAt [a, b, c]).simulate S.lazy {}).1) =
    threeValues (fun x => do pure (← x.elim (fun _ => toBits <$> bits S.γ) fun _ => toBits <$> bits S.h)) a b c) ∧
  (∀ a b c, (do pure (← (mapList (β := BitVec n) (fun m => ask (S := S.MsgSig n) (.digest m)) [a, b, c]).simulate
    (S.lazyDigest n) []).1) = threeValues (fun _ => bits n) a b c) ∧
  ∀ F, (∀ q k, S.probWith F (.query q k) = S.probWith F (k (F q))) ∧
    ∀ p : Prog Sig.empty Bool, S.probWith F (p.lift (S := Sig.empty) fun q => nomatch q) = p.prob

/-- Make the listed calls. -/
def script {T : Sig} {α : Type} (calls : List T.Q) (out : α) : Prog T α := calls.foldr (fun q k => .query q fun _ => k) (pure out)

def counts {G : Protocol} (p : G.S.Query → Bool) (count : (Protocol.Call G → Bool) → Nat) : Budget :=
  ⟨count (Call.isFn p), count Call.isSign, count Call.isPresign, count Call.isRound1, count Call.isRound2⟩

/-- Every list of calls meets the budget of its counts. -/
def ScriptsFit : Prop :=
  (∀ (S : Scheme) calls out, S.Bounded (fun _ => script calls out) (calls.countP PreQ.isHash) (calls.countP PreQ.isPre)) ∧
  ∀ G : Protocol, (∀ p calls out, Bounded p (fun _ => script calls out) (counts (G := G) p calls.countP)) ∧
    ∀ B calls out, BoxBounded (G := G) (B := B) (fun _ _ => script calls out) (calls.countP BoxCall.isCheck)
      (counts Query.isHash fun r => calls.countP (BoxCall.leadsTo r))

/-- Costs hold for a protocol in which each algorithm makes calls. -/
def CostsCanHold : Prop := ∀ lam h k d γ n t (point : Fin n → GF lam) corrupt bits,
  let call {α : Type} (a : α) : Prog (Toy.O lam h) α := .query (.mk 0 0) fun _ => pure a
  let S := { Toy.scheme lam h k d γ with enc := fun pub a _ _ z => call (pub, a, z.headD 0) }
  Costs.Hold ⟨1, 1, 1, 1, d + 1, 1, d + 2⟩ 
    { S, n, t, point, corrupt, keyBits := bits, mu := call, digest _ _ := call zeros, eqPK := instDecidableEqPUnit }
    fun _ => true

end Selection

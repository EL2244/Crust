import LedgerRules.GroundSigSet
import LedgerRules.SigBytesLayout
/-! Set text, set id, word layout of a signature. -/
namespace WordSigSet
open TowerField Leaf CompiledCircuits
open ChainSigSet (le)
/-- u = v, d, a, k, z, h0, ..; id = BLAKE3(the domain string in 16 bytes, ctx, (v, 15, d, a, k, layers, heights) in 22 bytes, (z, 24, 39, 13, 4, 1) in 10, the d bases); ctx is the chain id -/
def Set.of (c : Cf) (ctx : Dg) (u : List Nat) : Set := let v := u.getD 0 0; let d := u.getD 1 0; let pad := fun n (l : List Nat) => (l ++ List.replicate n 0).take n
  let t := pad 16 ("pq-sig192".toList.map Char.toNat) ++ ctx.l.flatMap (fun x => (List.range 8).map fun i => x.toNat / 256 ^ i % 256) ++ pad 22 ([v, 15] ++ (u.drop 1).take 3 ++ (u.length - 5) :: u.drop 5) ++
    pad 10 [u.getD 4 0, 24, 39, 13, 4, 1] ++ (List.range d).map (base v d)
  let n := (t.length - 1) / 64
  ⟨⟨d, u.getD 2 0, u.getD 3 0, u.drop 5, (List.range (n + 1)).foldl (fun k j => let b := (t.drop (64 * j)).take 64; let w := fun i => ChainSigSet.le ((b.drop (8 * i)).take 8)
    cmpC c b.length ((if j = 0 then 1 else 0) + if j = n then 10 else 0) k ⟨w 0, w 1, w 2, w 3⟩ ⟨w 4, w 5, w 6, w 7⟩) ⟨0xBB67AE856A09E667, 0xA54FF53A3C6EF372, 0x9B05688C510E527F, 0x5BE0CD191F83D9AB⟩⟩, v, u.getD 4 0⟩
def std : List Nat := [77, 84, 8, 26, 11, 5, 5, 6, 5, 5, 6, 5, 5, 6, 5, 5, 6]
def parse (S : Set) (g : Array K) : Option (Sig K) :=
  let v : StateM Nat K := modifyGet fun i => (g.getD i 0, i + 1)
  let p : StateM Nat (L K) := do pure (← v, ← v, ← v)
  let t := fun {γ : Type} (n : Nat) (x : StateM Nat γ) => (List.range n).mapM fun _ => x
  let r : Sig K × Nat := (do pure ⟨⟨← v, ← v, ← v, ← v⟩, ⟨← v, ← v, ← v, ← v⟩, ← t S.k do pure (← p, ← t S.a p), ← S.hs.reverse.mapM fun h => do pure ⟨← v, ← t S.v p, ← t h p⟩⟩ : StateM Nat _).run 0
  if r.2 = g.size then some r.1 else none
end WordSigSet

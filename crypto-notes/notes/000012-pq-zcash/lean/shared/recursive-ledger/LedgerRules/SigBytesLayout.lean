import LedgerRules.SigBytesVerifier
/-! Set text, set id, byte layout of a signature. -/
namespace ChainSigSet
open TowerField Leaf CompiledCircuits
def le (b : List Nat) : K := n64 (b.foldr (fun x n => x + 256 * n) 0)
/-- v = d, a, k, h0, ..; id = BLAKE3("pq-sig128" in 16 bytes, ctx, (64, 15, d, a, k, layers, heights) in 22 bytes, the d bases); ctx is the chain id -/
def Set.of (c : Cf) (ctx : Dg) (v : List Nat) : Set := let d := v.getD 0 0; let pad := fun n (l : List Nat) => (l ++ List.replicate n 0).take n
  let t := pad 16 ("pq-sig128".toList.map Char.toNat) ++ ctx.l.flatMap (fun x => (List.range 8).map fun i => x.toNat / 256 ^ i % 256) ++ pad 22 ([64, 15] ++ v.take 3 ++ (v.length - 3) :: v.drop 3) ++ (List.range d).map (base d)
  let n := (t.length - 1) / 64
  ⟨d, v.getD 1 0, v.getD 2 0, v.drop 3, (List.range (n + 1)).foldl (fun k j => let b := (t.drop (64 * j)).take 64; let w := fun i => le ((b.drop (8 * i)).take 8)
    cmpC c b.length ((if j = 0 then 1 else 0) + if j = n then 10 else 0) k ⟨w 0, w 1, w 2, w 3⟩ ⟨w 4, w 5, w 6, w 7⟩) ⟨0xBB67AE856A09E667, 0xA54FF53A3C6EF372, 0x9B05688C510E527F, 0x5BE0CD191F83D9AB⟩⟩
def std : List Nat := [71, 8, 23, 4, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5]
def parse (S : Set) (g : Array K) : Option (Sig K) :=
  let v : StateM Nat K := modifyGet fun i => (g.getD i 0, i + 1)
  let p : StateM Nat (L K) := do pure (← v, ← v)
  let t := fun {γ : Type} (n : Nat) (x : StateM Nat γ) => (List.range n).mapM fun _ => x
  let r : Sig K × Nat := (do pure ⟨⟨← v, ← v, ← v, ← v⟩, ⟨← v, ← v, ← v, ← v⟩, ← t S.k do pure (← p, ← t S.a p), ← S.hs.reverse.mapM fun h => do pure ⟨← v, ← t 64 p, ← t h p⟩⟩ : StateM Nat _).run 0
  if r.2 = g.size then some r.1 else none
end ChainSigSet

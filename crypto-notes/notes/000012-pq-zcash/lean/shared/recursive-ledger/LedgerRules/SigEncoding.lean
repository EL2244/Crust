import LedgerRules.SigSetCircuit
/-! Set text, set id, byte layout of a signature. -/
namespace ByteSigSet
open TowerField Leaf CompiledCircuits
def le (b : List Nat) : K := n64 (b.foldr (fun x n => x + 256 * n) 0)
/-- "d,a,k,g,h0,.."; id = first 16 bytes of BLAKE3(the domain string, 63 = chains a layer, 15 = width of the window of chain ends, d, a, k, g, layers, heights) -/
def Set.of (c : Cf) (v : List Nat) : Set :=
  let t := "pq-signer".toList.map Char.toNat ++ [63, 15] ++ v.take 4 ++ (v.length - 4) :: v.drop 4; let w := fun i => le ((t.drop (8 * i)).take 8)
  let y := cmpC c t.length 11 ⟨0xBB67AE856A09E667, 0xA54FF53A3C6EF372, 0x9B05688C510E527F, 0x5BE0CD191F83D9AB⟩ ⟨w 0, w 1, w 2, w 3⟩ ⟨w 4, w 5, w 6, w 7⟩
  ⟨v.getD 0 0, v.getD 1 0, v.getD 2 0, v.getD 3 0, v.drop 4, y.a, y.b⟩
def std : List Nat := [74, 8, 23, 0, 4, 8, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5]
def parse (S : Set) (g : Array K) : Option (Sig K Bool) :=
  let v : StateM Nat K := modifyGet fun i => (g.getD i 0, i + 1)
  let p : StateM Nat (L K) := do pure (← v, ← v)
  let t := fun {γ : Type} (n : Nat) (x : StateM Nat γ) => (List.range n).mapM fun _ => x
  let r : Sig K Bool × Nat := (do pure ⟨(bitsOf (← v)).take (S.hs.headD 0), ⟨← v, ← v, ← v, ← v⟩, ← v, ← t S.k do pure (← p, ← t S.a p), ← S.hs.reverse.mapM fun h => do pure ⟨← v, ← t 63 p, ← t h p⟩⟩ : StateM Nat _).run 0
  if r.2 = g.size ∧ (g.getD 0 0).toNat < 2 ^ S.hs.headD 0 then some r.1 else none
end ByteSigSet

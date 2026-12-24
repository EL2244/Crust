import Refine.SeedEngine.Proof.Draw.Base
/-! # What the draw needs of the calls on numbers and on strings of eight bytes -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

/-- The lists hold the wires of the regions in T, which lie in the stream u, and nothing for the others. -/
def Wires (P : Plan) (u : Use) (T : ℕ → Prop) (wires : List (alloc.vec.Vec Usize)) : Prop := wires.length = P.regions.val.length ∧
  ∀ r < P.regions.val.length, (T r → (region P r).stream = u ∧ nats (wires[r]!).val = wiresOf P r) ∧ (¬ T r → (wires[r]!).val = [])
/-- The sums of a short region modulo P after t sets, with c products since the last reduction, and the weights of all sets. -/
class PrimeSums where
  sums : Region → ℕ → ℕ → draw.short.Sums → Prop
  weights : List U64 → Prop
structure WideCalls [X : Ext] [Q : PrimeSums] (aes : Cipher) (P : Plan) (k : keys.Keys) (u : Use) (rid : Bytes)
    (streams : List (Array U8 64#usize)) : Prop where
  weights : ∀ G ∈ P.regions.val, G.unit = .Prime → (do let p ← draw.numbers.Primes.new k; draw.numbers.Primes.all p k.sets.deref)
    ⦃ v => v.val.length = k.sets.val.length ∧ Q.weights v.val ⦄
  room : ∀ G ∈ P.regions.val, G.unit = .Prime → draw.short.room k G ⦃ s => (s.own = true ↔ Owns G.family k.me.val) ∧ Q.sums G 0 0 s ⦄
  skip : ∀ G t c s, Q.sums G t c s → ¬ InFamily G.family (setAt k t) → Q.sums G (t + 1) (c + 1) s
  add : ∀ G ∈ P.regions.val, G.unit = .Prime → ∀ t c s (words : Slice U64) primes (key : Array U8 64#usize) (a : Usize), Q.sums G t c s →
    InFamily G.family (setAt k t) → c < 2 ^ 14 → t < k.sets.val.length → Q.weights primes → words.val.length = G.len.val →
    (∀ w < G.len.val, (words.val[w]!).val = wordAt (longTape aes k.terms.long (keyAt streams t)) (2 * G.start.val + w)) →
    bytes key.val = keyAt streams t → a.val = 4 * G.start.val → draw.short.add_primes s words primes[t]! k key a ⦃ s' words' =>
      s'.own = s.own ∧ Q.sums G (t + 1) (c + 1) s' ∧ words'.val.length = words.val.length ⦄
  lower : ∀ G ∈ P.regions.val, G.unit = .Prime → ∀ t c s, Q.sums G t c s → draw.short.lower G s ⦃ s' => s'.own = s.own ∧ Q.sums G t 0 s' ⦄
  finish : ∀ r < P.regions.val.length, (region P r).unit = .Prime → (region P r).stream = u → 0 < (region P r).len.val →
    ∀ (wires : Slice Usize) (sum : draw.short.Sums) c s x, nats wires.val = wiresOf P r →
    (sum.own = true ↔ Owns (region P r).family k.me.val) → Q.sums (region P r) k.sets.val.length c sum → Stands P s x →
    draw.short.finish_primes P (region P r).len wires sum s ⦃ s' => Stands P s' (drawnOn aes P k rid (· = r) x) ⦄
  numbers : ∀ r : Usize, r.val < P.regions.val.length → WideRegion P r.val → (region P r.val).copy = none →
    ∀ (keys : Slice (Array U8 64#usize)) (wires : Slice (alloc.vec.Vec Usize)) T reader s x, keys.val = streams → Wires P u T wires.val →
    T r.val → Reads reader k.terms.long → Stands P s x → draw.numbers.draw k P (r, wires) keys reader s ⦃ reader' s' =>
      Reads reader' k.terms.long ∧ Stands P s' (drawnOn aes P k rid (fun j => T j ∧ (j = r.val ∨ (region P j).copy = some r)) x) ⦄

end Refine.SeedEngine.Batch.Proof.Draw

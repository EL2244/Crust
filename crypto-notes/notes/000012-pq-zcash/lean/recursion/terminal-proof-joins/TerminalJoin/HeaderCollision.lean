import LedgerRules.RecursiveBytes
import RecursiveGate.HeaderHash
import RecursiveNode.PinnedKinds
/-! The two events that the theorems for merging proofs except: two headers collide under keyed BLAKE3, or an assignment holds the simulation trapdoor. The events Lost and LostHeader of the shared files imply these once the headers have lengths at which the circuits compute keyed BLAKE3 (Sized) and all circuits carry the same trapdoor constants (Pin). -/
set_option autoImplicit false
namespace CompiledCircuits.FrameRows
open Leaf TowerField
/-- a length n and 64-bit words, of which the first n count -/
abbrev Header := Nat × (Nat → K)
def words (a : Header) : List K := (List.range a.1).map a.2
def Sized (n : Nat) : Prop := (10 ≤ n ∧ n ≤ 16) ∨ (128 < n ∧ n ≤ 256)
/-- keyed BLAKE3 of 64-bit words in little-endian order -/
def keyed (k : Dg) (m : List K) : Dg := (RecursiveGate.xof realC k m 0).1
def Collide (k : Dg) (l : List Header) : Prop := ∃ a ∈ l, ∃ b ∈ l, words a ≠ words b ∧ keyed k (words a) = keyed k (words b)
theorem words_getD (a : Header) : ∀ i < a.1, (words a).getD i 0 = a.2 i := fun i l => by simp [words, l]
theorem kh_keyed {k} {a : Header} (s : 128 < a.1 ∧ a.1 ≤ 256) : kh (fV realC) 0 a.1 a.2 k = keyed k (words a) := by
  have n : (words a).length = a.1 := by simp [words]
  rw [keyed, RecursiveGate.xof_kh _ _ _ (n ▸ s), n]; exact LedgerRules.RecursiveRows.kh_congr fun i l => (words_getD a i l).symm
theorem kx_keyed {k} {a : Header} (s : Sized a.1) : kx (fV realC) 0 a.1 a.2 k = keyed k (words a) := by
  obtain s | s := s; swap
  · rw [kx, if_neg (by omega)]; exact kh_keyed s
  have n : (words a).length = a.1 := by simp [words]
  have q : ∀ o, q4 0 a.1 a.2 o = dg (words a) o := fun o => by
    rw [← RecursiveGate.q4_dg, n]; simp only [q4]; congr 1 <;> exact ite_congr rfl (fun l => (words_getD a _ l).symm) fun _ => rfl
  have l : (a.1 - 1) / 8 = 1 := by omega
  rw [kx, if_pos s.2, keyed, RecursiveGate.xof, RecursiveGate.top, n, show (a.1 + 127) / 128 = 1 by omega]
  simp only [RecursiveGate.tr, RecursiveGate.chn, RecursiveGate.bk, RecursiveGate.lfk, RecursiveGate.lo, RecursiveGate.lfK, fV, q, n, l, Nat.reducePow, Nat.reduceLeDiff, Nat.le_refl, if_true]
  generalize realC = c; simp [Leaf.n64, RecursiveGate.chn, RecursiveGate.bk, RecursiveGate.lfk, RecursiveGate.lo, RecursiveGate.lfK, n, l]
theorem words_ne {a b : Header} {i} (u : i < a.1) (v : i < b.1) (w : a.2 i ≠ b.2 i) : words a ≠ words b := fun e => w (by rw [← words_getD a i u, ← words_getD b i v, e])
variable {ka kt t0 t1 : Dg}
theorem Lost.real {n m l} (p : ∀ x ∈ l, Pin kt t0 t1 x) (s : 128 < n ∧ n ≤ 256) (h : Lost n ka m l) : Collide ka ((m :: heads l).map (n, ·)) ∨ ∃ x ∈ l, Pre kt t0 t1 x :=
  (lost_pin p (by omega) h).imp_left fun ⟨a, u, b, v, e, _, j, w⟩ => ⟨(n, a), List.mem_map_of_mem u, (n, b), List.mem_map_of_mem v, words_ne j j w, by rw [← kh_keyed (a := (n, a)) s, ← kh_keyed (a := (n, b)) s]; exact e⟩
theorem LostHeader.real {m l} (p : ∀ x ∈ l, Pin kt t0 t1 x.1) (s : ∀ a ∈ m :: heads2 l, Sized a.1) (h : LostHeader ka m l) : Collide ka (m :: heads2 l) ∨ ∃ x ∈ l, Pre kt t0 t1 x.1 :=
  (lost2_pin p (fun a u => by have := s a u; unfold Sized at this; omega) h).imp_left fun ⟨a, u, b, v, e, _, i, j, w⟩ => ⟨a, u, b, v, words_ne i j w, by rw [← kx_keyed (s a u), ← kx_keyed (s b v)]; exact e⟩
/-- Sized is needed: headers of six words with other roots meet LostHeader's first case with the same words -/
theorem sized_needed (k : Dg) : let a : Header := (6, fun _ => 0); let b : Header := (6, fun i => if i = 6 then 1 else 0)
    kx (fV realC) 0 a.1 a.2 k = kx (fV realC) 0 b.1 b.2 k ∧ d4 a.2 6 ≠ d4 b.2 6 ∧ ¬ Collide k [a, b] := by
  refine ⟨rfl, by decide, ?_⟩
  rintro ⟨a, u, b, v, w, -⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at u v
  obtain rfl | rfl := u <;> obtain rfl | rfl := v <;> exact w (by decide)
/-- Pin is needed: every assignment meets Hit for the constants that it computes itself -/
theorem pin_needed (x : Ob) : let y := realC 0 (n64 (33 + 2 ^ 32 * 27)) (d4 (x.σ 0) 308) x.1.g.kt ⟨255, 0, 0, 0⟩
    Ob.Hit ({ x.1 with g := { x.1.g with t0 := y.1, t1 := y.2 } }, x.2) := rfl
/-! The keyed vectors of BLAKE3's test suite for 128 and 2,048 bytes: the key is "whats the Elvish word for friend", and byte i is i mod 251. -/
def vectorKey : Dg := ⟨0x6874207374616877, 0x687369766c452065, 0x6f662064726f7720, 0x646e656972662072⟩
def vectorWords (n : Nat) : List K := (List.range n).map fun i => .ofNat 64 ((List.range 8).foldr (fun j s => 256 * s + (8 * i + j) % 251) 0)
theorem vector128 : keyed vectorKey (vectorWords 16) = ⟨0x6772457755e14fb0, 0xbe937d943c6f3bff, 0x7986014b3a7e1e58, 0xec28a6f686af5e12⟩ := by decide +kernel
theorem vector2048 : keyed vectorKey (vectorWords 256) = ⟨0x91e7a02efaf19c87, 0xb6057a616310cb26, 0x7c750d6d690b9dad, 0xd19da9609f4353f0⟩ := by decide +kernel
#print axioms Lost.real
#print axioms LostHeader.real
#print axioms vector2048
end CompiledCircuits.FrameRows

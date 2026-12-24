import Proof.Twin.DsaApi
import Proof.Dsa.Streams
/-! # The layouts of precomputed keys -/
namespace PQ.Dsa
open Spec Spec.Dsa Math.Dsa
variable [π : Perm]

variable (T : Target) (P : Params)

def entrySpans : List Span := (List.range P.k).flatMap fun r => (List.range P.l).map fun s =>
  (128 + rowBytes P * r + 1024 * s, 128 + rowBytes P * r + 1024 * s + 1024)
def spans (start step size n : Nat) : List Span := (List.range n).map fun j => (start + step * j, start + step * j + size)
def signerSpans : List Span := (32, 128) :: entrySpans P ++ spans (128 + rowBytes P * P.k) 832 T.windowSize (P.l + P.k) ++
  spans (128 + rowBytes P * P.k + 832 * (P.l + P.k)) 1600 1536 P.k
def verifierSpans : List Span := (64, 128) :: entrySpans P ++ spans (128 + rowBytes P * P.k) 1600 1024 P.k

def Entries (ρ : Bytes) (i : List Bytes) : Prop := ∀ r < P.k, ∀ s < P.l, Entry ρ r s i[1 + P.l * r + s]!

/-- The strings are those of the key precomputed from sk. -/
def Signer (sk : Bytes) (i : List Bytes) : Prop :=
  sk.length = skBytes P ∧ i[0]! = part sk 32 96 ∧ Entries P (part sk 0 32) i ∧ InRange P sk ∧
  (∀ n < P.l + P.k, i[1 + P.l * P.k + n]! = bytesAt (T.window P.η (shortOf P sk n)) 0 T.windowSize) ∧
  ∀ r < P.k, i[1 + P.l * P.k + (P.l + P.k) + r]! =
    bytesAt (T.tail (bitUnpack (part sk (128 + sBytes P.η * (P.l + P.k) + 416 * r) 416) 4095 4096)) 0 1536

def Verifier (pk : Bytes) (i : List Bytes) : Prop :=
  pk.length = pkBytes P ∧ i[0]! = H pk 64 ∧ Entries P (part pk 0 32) i ∧
  ∀ r < P.k, T.T1 i[1 + P.l * P.k + r]! (simpleBitUnpack (part pk (32 + 320 * r) 320) t1Max)

def keys : Keys := ⟨signerSpans T, verifierSpans, Signer T, Verifier T, fun P => by
  simp [signerSpans, verifierSpans, entrySpans, spans, signerCount, verifierCount, List.length_flatMap, Nat.mul_comm P.k]; omega, fun P s hs => by
  simp only [signerSpans, verifierSpans, entrySpans, spans, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map] at hs
  rcases hs with (((rfl | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | (rfl | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩ <;> dsimp only <;> omega⟩

omit π in
theorem keys_sized : (keys T).Sized := fun _ _ _ => ⟨(·.1), (·.1)⟩

variable {π}

theorem take_at {i : List Bytes} {n j : Nat} (h : j < n) : (i.take n)[j]! = i[j]! := by simp [h]

theorem entries_take {ρ i n} (h : 1 + P.l * P.k ≤ n) : Entries P ρ (i.take n) ↔ Entries P ρ i :=
  forall₂_congr fun r hr => forall₂_congr fun s hs => by
    have := Nat.mul_le_mul_left P.l (show r + 1 ≤ P.k from hr)
    rw [take_at (by rw [Nat.mul_succ] at this; omega)]

theorem signs_eq : (keys T).Signs P = Signer T P := funext fun _ => funext fun i => propext <| by
  unfold Keys.Signs signerCount
  exact and_congr_right' (and_congr (by rw [take_at (by omega)]) (and_congr (entries_take P (by omega)) (and_congr_right'
    (and_congr (forall₂_congr fun _ _ => by rw [take_at (by omega)]) (forall₂_congr fun _ _ => by rw [take_at (by omega)])))))

theorem verifies_eq : (keys T).Verifies P = Verifier T P := funext fun _ => funext fun i => propext <|
  and_congr_right' (and_congr (by rw [take_at (by unfold verifierCount; omega)]) (and_congr (entries_take P (by unfold verifierCount; omega))
    (forall₂_congr fun _ _ => by rw [take_at (by unfold verifierCount; omega)])))

theorem firsts_enough {kind msg n} : (firsts kind msg n).length = 256 ↔ 256 ≤ (found kind (take (stream kind msg) n)).length := by
  rw [firsts, length_fill, List.length_nil]; omega

theorem FullA.firsts {P ρ} (h : FullA P ρ) {r s} (hr : r < P.k) (hs : s < P.l) :
    (firsts 0 (ρ ++ integerToBytes s 1 ++ integerToBytes r 1) 1008).length = 256 := by
  rw [firsts_enough, found, stream, ite_eq_left rfl, ite_eq_left rfl]; exact h r hr s hs

theorem FullS.firsts {P ρ} (v : Valid P) (h : FullS P ρ) {n} (hn : n < P.l + P.k) : (firsts P.η (ρ ++ integerToBytes n 2) 544).length = 256 := by
  have z : P.η ≠ 0 := by rcases v with rfl | rfl | rfl <;> decide
  rw [firsts_enough, found, stream, ite_eq_right z, ite_eq_right z]; exact h n hn

theorem fullC_iff {P c} : FullC P c ↔ (Math.Dsa.challenge P.τ (take (shake256 c) 272)).isSome := by
  unfold FullC Math.Dsa.challenge; split <;> simp [*]

end PQ.Dsa

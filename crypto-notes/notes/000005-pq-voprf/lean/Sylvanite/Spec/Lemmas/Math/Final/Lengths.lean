import Sylvanite.Spec.Final.Lazy
import Sylvanite.Spec.Math.Protocol.WireTheorems
import Sylvanite.Spec.Lemmas.Math.Nizk.WireLink
import Sylvanite.Spec.Lemmas.Math.Protocol.Observe
/-!
Length bounds for NIZK encodings (messages, opened columns, Merkle siblings), exact lengths of packed field vectors
and framed byte strings, and random-oracle prover outputs as fixed-oracle runs.
-/
namespace Sylvanite
open Params Hash

namespace Nizk
variable {St Wit Coins Msg Part Leaf X : Type}

/-- Bounds, in words, on a message, the opened columns and a leaf, and in bytes on a statement. -/
structure Codec.Sizes (c : Codec St Msg Leaf Part) (l m p lf s : ℕ) : Prop where
  msg : ∀ i a ws, c.msg i a = some ws → ws.length ≤ m
  parts : ∀ ps : List Part, ps.length = l → (c.encParts ps).length ≤ p
  leaf : ∀ v, (c.leaf v).length ≤ lf
  st : ∀ a b, c.st a = some b → b.length ≤ s

namespace Codec
variable {c : Codec St Msg Leaf Part} {l m p lf s : ℕ}

theorem Sizes.encMsgs (h : c.Sizes l m p lf s) (i ms) : (c.encMsgs i ms).length ≤ ms.length * m := by
  induction ms generalizing i with
  | nil => simp [Codec.encMsgs]
  | cons a ms ih =>
    have := ih (i + 1)
    have : ((c.msg i a).getD []).length ≤ m := by
      cases e : c.msg i a
      · simp
      · exact h.msg _ _ _ e
    simp only [Codec.encMsgs, List.length_append, List.length_cons]
    rw [Nat.succ_mul]; omega

theorem Sizes.words (h : c.Sizes l m p lf s) (ok : c.Ok l) {π} (w : c.Wf l π) :
    (c.words π).length ≤ num(digestWords + 1) + c.n * m + p + num(digestWords) * π.sibs.length := by
  have h1 := h.encMsgs 0 π.msgs
  have h2 := h.parts _ w.parts
  rw [w.len] at h1
  have h3 : (π.sibs.flatMap List.ofFn).length = num(digestWords) * π.sibs.length := by
    simp [List.length_flatMap, mul_comm]
  rw [ok.words_eq w, encProof]
  simp only [List.length_append, List.length_cons, List.length_ofFn, h3]
  omega

end Codec

theorem Iop.sibs_of_prove {P : Iop St Wit Coins Msg Part Leaf X} {l}
    (hl : ∀ x S, P.pos x = some S → S.length = l) (O : Oracle Id St Msg Leaf Digest X) {st w k π}
    (e : (P.prove O st w k).run = some π) : π.sibs.length ≤ l * P.logN := by
  simp only [Iop.prove, Id.run_bind] at e
  split at e
  · cases e
  simp only [Id.run_bind] at e
  split at e
  · cases e
  split at e
  · cases e
  rename_i S hS
  obtain rfl := Option.some.inj e
  exact hl _ S hS ▸ Merkle.length_siblings ..

/-- The oracle that a typed function gives. -/
def fnOracle (H : ∀ q, Ans St Msg Leaf Digest X q) : Oracle Id St Msg Leaf Digest X :=
  ⟨fun q => H (.inl q), fun q => H (.inr q)⟩

theorem prove_of_mem {P : Iop St Wit Coins Msg Part Leaf X} {H st w k o}
    (h : o ∈ ((P.prove romOracle st w k).eval H).support) :
    (P.prove (fnOracle H) st w k).run = o := by
  have r : Oracle.Rel (simEval H) romOracle (fnOracle H) := ⟨fun _ => rfl, fun _ => rfl⟩
  rw [show (P.prove romOracle st w k).eval H = _ from r.prove P st w k] at h
  exact ((PMF.mem_support_pure_iff _ _).1 h).symm

variable {q : ℕ}

theorem len_packF (bits) (v : List (ZMod q)) :
    (packF bits v).length = packedWords bits v.length := by
  simp [packF, words, pack, digitsN]

theorem len_encZ {J₀ J₁ zb₀ zb₁} {z : Fin (J₀ + J₁) → ZMod q} {ws} (e : encZ zb₀ zb₁ z = some ws) :
    ws.length = packedWords zb₀ J₀ + packedWords zb₁ J₁ := by
  simp only [encZ, Option.ite_none_right_eq_some, Option.some.injEq] at e
  obtain ⟨-, rfl⟩ := e
  simp [packZ, words, pack, digitsN]

theorem len_encParts (bits) {ι n} (ix : ι ≃ Fin n) (ps : List (ι → ZMod q)) :
    (encParts bits ix ps).length = packedWords bits (ps.length * n) := by
  simp [encParts, len_packF, List.length_flatMap]

end Nizk

namespace Consts
open Nizk Final Suite Seeding
theorem len_frame (t : Word) (fs : List (List Byte)) :
    (frame t fs).length = 8 + (fs.map fun f => 8 + f.length).sum := by
  simp [frame, List.length_flatMap, Fips202.length_bytesOfLane]

end Consts

end Sylvanite

import Rime.Counted.Proof.Flat
import Rime.Counted.Witness.Proof.Code
open Cost Rime.Encoding
noncomputable section
set_option synthInstance.maxSize 2000
set_option maxRecDepth 20000
namespace Rime.Counted
open Classical Finset Function Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog)
open Cost.Data (code)
variable {ρ : Row} {W₀ : World ρ.n} {k : Kit}

theorem tail {α : Type} [_root_.Cost.Data α] [Faithful α] {n : ℕ} {a b : α} (e : code (n, a) = code (n, b)) : a = b := code_inj (pair.inj e).2
instance : Faithful (Entry (Gs W₀ k)) := ⟨fun a b e => by
  cases a <;> cases b <;> first | (cases (pair.inj e).1; done) | (cases tail e; rfl)⟩
instance : Faithful (DrawName (Gs W₀ k)) := ⟨fun a b e => by
  cases a <;> cases b <;> first | (cases (pair.inj e).1; done) | rfl | (cases tail e; rfl)⟩
instance : Faithful (Deal (Gs W₀ k)) := ⟨fun a b e => by
  cases a <;> cases b <;> first | (cases (pair.inj e).1; done) | rfl | (cases tail e; rfl)⟩
instance : Faithful (Point (Gs W₀ k)) := ⟨fun a b e => by
  cases a <;> cases b <;> first | (cases (pair.inj e).1; done) | (cases tail e; rfl)⟩
instance {W : World ρ.n} : Faithful (Masked.Point ρ W) := ⟨fun a b e => by
  cases a <;> cases b <;> first | (cases (pair.inj e).1; done) | (cases tail e; rfl) | skip
  have h := tail e
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, h, rfl⟩ := h
  rw [members_inj _ h]⟩
instance : Faithful (Ora (Ts W₀ k)) := ⟨fun a b e => by
  cases a <;> cases b <;> first | (cases (pair.inj e).1; done) | (cases tail e; rfl)⟩
instance : Faithful SeedUse := ⟨fun a b e => by
  cases a <;> cases b <;> first | (cases (pair.inj e).1; done) | rfl | (cases tail e; rfl)⟩
instance : Faithful (Cell (Gs W₀ k)) := ⟨fun a b e => by
  cases a <;> cases b <;> first | (cases (pair.inj e).1; done) | rfl | (cases tail e; rfl)⟩
def keyOf {x : Caps} : Cell x.G → ℕ × Dig × ℕ × Bytes
  | .coinDig pid => (2, pid, 0, []) | .rho V c => (3, V, 0, flat (List.ofFn c)) | .dealt m pid j l => (4, pid, 8 * m + j, flat l)
  | .pieceKey m sid => (5, sid, m, []) | .toss c d => (6, 0, 0, flat (List.ofFn c) ++ digs (List.ofFn d))
  | .pad V j d => (7, V, j, d.bytes) | .image V j => (8, V, j, []) | _ => (0, 0, 0, [])
theorem cellAt_eq (x : Caps) (c : Cell x.G) : (Shown c ∧ cellAt x c = .long (code (keyOf c)) ∧ 2 ≤ (keyOf c).1) ∨
    (¬ Shown c ∧ ∃ n, cellAt x c = .bits (code (0, c)) n) := by
  cases c with
  | seed i u => cases u <;> exact .inr ⟨nofun, _, rfl⟩
  | _ => first | exact .inr ⟨nofun, _, rfl⟩ | exact .inl ⟨rfl, rfl, by simp only [keyOf]; omega⟩
theorem parties_le {ρ : Row} (h : ρ ∈ Rime.rows) : ρ.n ≤ 5 := (by decide : ∀ ρ ∈ Rime.rows, ρ.n ≤ 5) _ h
theorem keyOf_inj (x : Caps) (h : x.ρ ∈ Rime.rows) {a b : Cell x.G} (ha : Shown a) (hb : Shown b) (e : keyOf a = keyOf b) : a = b := by
  have := parties_le h
  cases a <;> cases ha <;> cases b <;> cases hb <;> simp only [keyOf, Prod.mk.injEq, true_and, and_true] at e <;>
    first | (exact absurd e.1 (by decide)) | skip
  · rw [e]
  · rw [e.1, List.ofFn_injective (flatKeys_inj e.2)]
  · rename_i m _ j _ m' _ j' _
    have := j.isLt; have := j'.isLt
    obtain rfl : j = j' := Fin.ext (by have := e.2.1; simp only at *; omega)
    obtain rfl : m = m' := by have := e.2.1; omega
    rw [e.1, flatKeys_inj e.2.2]
  · rw [e.1, e.2]
  · obtain ⟨u, v⟩ := List.append_inj e (by simp only [flat, flat_len _ 32 bytes_length, List.length_ofFn])
    rw [List.ofFn_injective (flatKeys_inj u), List.ofFn_injective (digs_inj v)]
  · rw [e.1, Fin.ext e.2.1, bytes_inj.1 e.2.2]
  · rw [e.1, Fin.ext e.2]
theorem cellAt_inj (x : Caps) (h : x.ρ ∈ Rime.rows) : Injective (cellAt x) := fun a b e => by
  rcases cellAt_eq x a with ⟨p, q, -⟩ | ⟨p, n, q⟩ <;> rcases cellAt_eq x b with ⟨p', q', -⟩ | ⟨p', n', q'⟩ <;> rw [q, q'] at e
  · exact keyOf_inj x h p p' (code_inj (Piece.long.inj e))
  · cases e
  · cases e
  · exact tail (Piece.bits.inj e).1
end Rime.Counted

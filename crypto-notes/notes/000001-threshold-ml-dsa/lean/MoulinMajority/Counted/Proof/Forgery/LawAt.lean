import MoulinMajority.Counted.Proof.Forgery.Flat
import MoulinMajority.Counted.Proof.Programs.LawAt
import MoulinMajority.Proof.ByteApart
open Cost
noncomputable section
namespace MoulinMajority.Counted.Forgery.Laws
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open MoulinMajority.Counted.Programs.At (bytes_inj left_inj right_inj hAt_inj law_bytes)
open Moulin.Proof.Box (X)
variable {G : Setup} (k : Kit G) {α : Type}

theorem spot_inj {t t' n n' : ℕ} {a w y a' w' y' : Val} :
    spot t a w y n = spot t' a' w' y' n' ↔ t = t' ∧ a = a' ∧ w = w' ∧ y = y' ∧ n = n' := by simp [spot, and_assoc]
theorem bits_inj {p p' : Part} : p.bits = p'.bits ↔ p = p' := by cases p <;> cases p' <;> simp [Part.bits]
theorem pieceAt_inj : Injective pieceAt := by
  rintro (_ | _ | ⟨rid, ω, l⟩) (_ | _ | ⟨rid', ω', l'⟩) h <;> simp only [pieceAt] at h
  · simpa [bytes_inj] using h
  · simp at h
  · simp [spot] at h
  · simp at h
  · rw [Inj.out (α := Fin 32 → Fin 256) (Prod.mk.inj h).2]
  · simp [spot] at h
  · simp [spot] at h
  · simp [spot] at h
  · obtain ⟨-, -, -, e, -⟩ := spot_inj.1 h
    have := Byte.tie_apart (rid, ω, l) (rid', ω', l') (bytes_inj.1 e)
    cases this; rfl
theorem funSpot_inj : Injective funSpot := by
  rintro ⟨_ | _ | _, j⟩ ⟨_ | _ | _, j'⟩ h <;> simp_all [funSpot, spot_inj, bytes_inj, bits_inj]
theorem tag_spot {t n a w y} : At.tag (spot t a w y n) = t := rfl
theorem tag_piece (z) : At.tag (pieceAt z) ∈ [1, 2, 9] := by cases z <;> simp [pieceAt, At.tag, spot, Val.fst, Val.nat]
theorem tag_fun (z) : At.tag (funSpot z) ∈ [3, 4, 5] := by rcases z with ⟨_ | _ | _, j⟩ <;> simp [funSpot, tag_spot]
theorem tag_even (z) : 3 ≤ At.tag (evenSpot z) ∧ At.tag (evenSpot z) ≤ 8 := by
  rcases z with ⟨f | x, j⟩
  · have := tag_fun (f, j); simp only [evenSpot]; simp at this; omega
  · have := x.1.isLt; simp only [evenSpot, tag_spot]; omega
theorem evenSpot_inj : Injective evenSpot := by
  rintro ⟨f | ⟨a, b, c, d⟩, j⟩ ⟨f' | ⟨a', b', c', d'⟩, j'⟩ h
  · cases funSpot_inj h; rfl
  · have := tag_fun (f, j); have e := congrArg At.tag h; simp only [evenSpot, tag_spot] at e; simp at this; omega
  · have := tag_fun (f', j'); have e := congrArg At.tag h; simp only [evenSpot, tag_spot] at e; simp at this; omega
  · simp_all [evenSpot, spot_inj, bytes_inj, bits_inj, Fin.ext_iff]
theorem kemAt_inj : Injective kemAt := left_inj ((right_inj pieceAt_inj).sumElim funSpot_inj (by
  rintro ((e | e) | z) y h
  exacts [e.elim, e.elim, by
    have := tag_piece z; have := tag_fun y; have := congrArg At.tag h; simp_all; omega]))
theorem upAt_inj : Injective upAt := (left_inj (left_inj (right_inj evenSpot_inj))).sumElim pieceAt_inj (by
  rintro ((((e | e) | z) | e) | e) y h
  exacts [e.elim, e.elim, by
    have a := tag_piece y; have := tag_even z; have e : At.tag (evenSpot z) = At.tag (pieceAt y) := congrArg At.tag h; simp at a; omega,
    e.elim, e.elim])
theorem keyAt_inj : Injective keyAt := upAt_inj.sumElim hAt_inj (by
  rintro (((((e | e) | z) | e) | e) | z) y h
  exacts [e.elim, e.elim, by have := tag_even z; have e : At.tag (evenSpot z) = 0 := congrArg At.tag h; omega, e.elim, e.elim, by
    have a := tag_piece z; have e : At.tag (pieceAt z) = 0 := congrArg At.tag h; simp at a; omega])
theorem sisAt_inj : Injective sisAt := left_inj upAt_inj

theorem law_at (E : Library) [Flips E] {n b : ℕ} (e : b = 8 * n) {_ : Fintype (Fin n → Fin 256)} [Nonempty (Fin n → Fin 256)]
    (key : Val) : (E.law 1 (pair key (num b))).map (bytesOf (n := n)) = unif (Fin n → Fin 256) := e ▸ law_bytes E n key
theorem part_law (E : Library) [Flips E] (key : Val) : ∀ p : Part, (E.law 1 (pair key (num p.bits))).map (partOf p) = p.law
  | .hash => law_at E rfl key | .low => law_at E rfl key | .high => law_at E (by simp only [Part.bits]; omega) key
variable (E : Library) (β π M : ℕ) [L : Lends E G k β π]
include L
theorem piece_law : ∀ z, (E.law (pieceAt z).1 (pieceAt z).2).map (pieceOf z) = z.law
  | .h _ => At.out_law k E β π _
  | .tie .. => part_law E _ .low
  | .a rho => At.ora_law k E β π (.a rho)
theorem fun_law (z) : (E.law (funSpot z).1 (funSpot z).2).map (partOf z.2) = z.2.law := by
  rcases z with ⟨_ | _ | _, p⟩ <;> exact part_law E _ p
theorem even_law (z) : (E.law (evenSpot z).1 (evenSpot z).2).map (partOf z.2) = z.2.law := by
  rcases z with ⟨f | x, p⟩
  exacts [fun_law k E β π (f, p), part_law E _ p]
theorem kemAt_law (last : α → State G → X Bool) (z : KemZ) :
    (E.law (kemAt z).1 (kemAt z).2).map (kemOf z) = (kemFlat k M last).ν z := by
  rcases z with (((e | e) | z) | z) | e
  exacts [e.elim, e.elim, piece_law k E β π z, fun_law k E β π z, e.elim]
theorem keyAt_law (κ : ℕ) (z : UpZ ⊕ Bytes) :
    (E.law (keyAt z).1 (keyAt z).2).map (keyRead z) = (keyFlat k M κ).ν z := by
  rcases z with (((((e | e) | z) | e) | e) | z) | y
  exacts [e.elim, e.elim, even_law k E β π z, e.elim, e.elim, piece_law k E β π z, At.out_law k E β π _]
theorem sisAt_law (κ : ℕ) (z : UpZ ⊕ Empty) :
    (E.law (sisAt z).1 (sisAt z).2).map (sisOf z) = (sisFlat k M κ).ν z := by
  rcases z with (((((e | e) | z) | e) | e) | z) | e
  exacts [e.elim, e.elim, even_law k E β π z, e.elim, e.elim, piece_law k E β π z, e.elim]
end MoulinMajority.Counted.Forgery.Laws

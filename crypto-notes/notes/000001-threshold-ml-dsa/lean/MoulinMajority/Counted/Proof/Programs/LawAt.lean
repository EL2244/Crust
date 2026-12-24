import Cost.Proof.JoinLaw
import MoulinMajority.Counted.Proof.Programs.LawFlat
open Cost
noncomputable section
namespace MoulinMajority.Counted.Programs.At
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Proof.Box (X)
variable {G : Setup} (k : Kit G)

theorem bytes_inj {x y : Bytes} : code x = code y ↔ x = y := Inj.out.eq_iff
def tag (p : ℕ × Val) : ℕ := if p.1 = 2 then 9 else p.2.fst.fst.nat
theorem hAt_inj : Injective hAt := fun _ _ h => by simpa [hAt, bytes_inj] using h
variable {A : Type} {f : A → ℕ × Val}
theorem left_inj (h : Injective f) : Injective (Sum.elim f Empty.elim) := h.sumElim (fun e => e.elim) fun _ e => e.elim
theorem right_inj (h : Injective f) : Injective (Sum.elim (Sum.elim Empty.elim Empty.elim : Empty ⊕ Empty → _) f) :=
  Injective.sumElim (by rintro (e | e) <;> exact e.elim) h (by rintro (e | e) <;> exact e.elim)

theorem law_bytes (E : Library) [Flips E] (n : ℕ) {_ : Fintype (Fin n → Fin 256)} {_ : Nonempty (Fin n → Fin 256)} (key : Val) :
    (E.law 1 (pair key (num (8 * n)))).map (fun w (i : Fin n) => Fin.ofNat 256 (w.nat / 256 ^ i.val)) = unif (Fin n → Fin 256) := by
  rw [← law_bits (E := E) (k := 8 * n) (d := bytesOf n) key]
  congr 1
  funext w i
  exact Fin.ext (by simp [pow8])
variable (E : Library) (β π M : ℕ) [L : Lends E G k β π]
include L
theorem block_law (key : Val) : (E.law 1 (pair key (num 512))).map blockOf = unif Block := law_bytes E 64 key
theorem out_law (key : Val) : (E.law 1 (pair key (num 2048))).map outOf = unif Out := law_bytes E 256 key
theorem ora_law : ∀ z, (E.law (oraAt z).1 (oraAt z).2).map (oraOf z) = z.law
  | .h _ => out_law k E β π _
  | .tie .. => block_law k E β π _
  | .a rho => by
    change (E.law 2 _).map decode = unif Mat
    rw [(L.mat _).1, PMF.map_comp, show (decode ∘ code : Mat → Mat) = id from funext decode_code, PMF.map_id]
end MoulinMajority.Counted.Programs.At

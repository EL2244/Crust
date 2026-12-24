import Refine.PingoHelped.Proof.Honest.Base
import Refine.PingoHelped.Proof.Desk.BlocksCovers
/-! # Covers cancel at the coordinator -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo Refine.Pingo.Witness
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
variable {Γ : Family}

open Bk (each sdStep liftStep coverStep revealed_eq)
namespace Ho
theorem xor_val (x y : Fin 256) : (x ^^^ y).val = x.val ^^^ y.val := Fin.xor_val_of_two_pow (w := 8) x y
theorem xor_two (a b : Fin 256) : (a ^^^ b) ^^^ b = a := Fin.ext (by simp only [xor_val, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])
theorem xor_swap (a b c : Fin 256) : (a ^^^ b) ^^^ c = (a ^^^ c) ^^^ b := by
  refine Fin.ext ?_
  rw [xor_val, xor_val, xor_val, xor_val, Nat.xor_assoc, Nat.xor_assoc, Nat.xor_comm b.val]
theorem covered_length (ct i p g) {x : Bytes} (h : x.length = 48) : (covered ct i p g x).length = 48 := by simp [covered, h, Mldsa.read]
theorem covered_two (ct i p g) {x : Bytes} (h : x.length = 48) : covered ct i p g (covered ct i p g x) = x :=
  List.ext_getElem (by rw [covered_length _ _ _ _ (covered_length _ _ _ _ h), h]) fun n _ _ => by simp only [covered, List.getElem_zipWith, xor_two]
theorem covered_swap (ct i p g i' g' x) : covered ct i p g (covered ct i' p g' x) = covered ct i' p g' (covered ct i p g x) :=
  List.ext_getElem (by simp only [covered, List.length_zipWith, Mldsa.read, List.length_ofFn]) fun n _ _ => by
    simp only [covered, List.getElem_zipWith]; exact xor_swap ..
variable {ι : Type} (ct : Bytes) (p : ℕ) (n : ι → ℕ) (g : ι → Bytes)
def covers (l : List ι) (x : Bytes) : Bytes := l.foldl (fun x i => covered ct (n i) p (g i) x) x
theorem covers_cons (i : ι) (l x) : covers ct p n g (i :: l) x = covers ct p n g l (covered ct (n i) p (g i) x) := List.foldl_cons ..
theorem covers_length (l : List ι) {x : Bytes} (h : x.length = 48) : (covers ct p n g l x).length = 48 := by
  induction l generalizing x with
  | nil => exact h
  | cons i l ih => rw [covers_cons]; exact ih (covered_length _ _ _ _ h)
theorem covers_swap (l : List ι) (i x) : covered ct (n i) p (g i) (covers ct p n g l x) = covers ct p n g l (covered ct (n i) p (g i) x) := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih => rw [covers_cons, covers_cons, ih, covered_swap]
theorem covers_two (l : List ι) {x : Bytes} (h : x.length = 48) : covers ct p n g l (covers ct p n g l x) = x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [covers_cons, covers_cons, covers_swap, covered_two _ _ _ _ h, ih]

theorem each_append {τ : Type} (l l' : List ι) (f : ι → Q τ Unit) : each (l ++ l') f = each l f >>= fun _ => each l' f := by
  induction l with
  | nil => simp [each]
  | cons a l ih => simp [each, ih]
theorem read_all (l : List ℕ) (m : ℕ → Bytes) (h : ∀ i ∈ l, (m i).length = 48) (s : Asked) :
    (each l fun i => sdStep (m i)).run.run s = (.ok (), { s with sds := s.sds ++ l.map m }) := by
  induction l generalizing s with
  | nil => rw [each, Q.run_pure]; simp
  | cons i l ih =>
    have hi := h i (by simp)
    rw [each, sdStep, bind_assoc, Q.must_bind, if_pos hi.ge, bind_assoc, Q.modify_bind, Q.must_bind, if_pos hi, ih fun j hj => h j (by simp [hj]),
      List.take_of_length_le hi.le]
    simp
theorem same_idx (l : List Bytes) : (l.mapIdx fun _ x => x) = l := List.ext_getElem (by simp) fun _ _ _ => by simp
theorem lift_all (K : Signer Γ) (i : ℕ) (r : Bytes) (k : ℕ) (h : 32 * k ≤ r.length) (s : Asked) :
    (each (range k) (liftStep K i r)).run.run s = (.ok (), { s with sds := (s.sds.mapIdx fun a x =>
      if a < k then covered s.ct i ((K.parties s.block.b)[a]!) ((r.drop (32 * a)).take 32) x else x) }) := by
  induction k with
  | zero => rw [List.range_zero, each, Q.run_pure]; simp [same_idx]
  | succ k ih =>
    rw [List.range_succ, each_append, Q.run_bind, ih (by omega)]
    simp only [each, liftStep, bind_assoc]
    rw [Q.must_bind, if_pos (by omega), Q.modify_bind, Q.run_pure]
    congr 2
    refine List.ext_getElem (by simp) fun a _ _ => ?_
    simp only [List.getElem_modify, List.getElem_mapIdx]
    by_cases e : k = a
    · subst e; simp
    · rw [if_neg e]; congr 1; exact propext (by omega)
theorem cover_all (K : Signer Γ) (l : List (Party Γ)) (m : Party Γ → Bytes) (h : ∀ i ∈ l, (m i).length = 32 * (Γ.row.f + 1)) (s : Asked) :
    (each l fun i => coverStep K i.val (m i)).run.run s = (.ok (), { s with sds := (s.sds.mapIdx fun a x =>
      if a < Γ.row.f + 1 then covers s.ct ((K.parties s.block.b)[a]!) (·.val) (fun i => ((m i).drop (32 * a)).take 32) l x else x) }) := by
  induction l generalizing s with
  | nil => rw [each, Q.run_pure]; simp [covers, same_idx]
  | cons i l ih =>
    have hi := h i (by simp)
    rw [each, coverStep, bind_assoc, Q.run_bind, lift_all K _ _ _ hi.ge]
    dsimp only
    rw [Q.must_bind, if_pos hi, ih fun j hj => h j (by simp [hj])]
    congr 2
    refine List.ext_getElem (by simp) fun a _ _ => ?_
    simp only [List.getElem_mapIdx]
    split
    · rw [covers_cons]
    · rfl
end Ho

end Refine.PingoHelped

import Cost.Proof.IntSum
import Rime.Counted.Proof.Library.BytesGame
import Rime.Counted.Proof.Library.BytesPack
import Rime.Counted.Proof.Library.ShapeRec
import Shared.Games.Signatures.Spec
open Common
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
namespace Cost
open Classical Shared.Games Shared.GamesRime Shared.Games.Strong
open Cost.Val hiding put
open Cost.Data (code)
variable {E : Library} {v w : Val} {c : Code} {a b m : ℕ} {y : Bytes}

theorem size_log (n : ℕ) : Nat.size n = if n = 0 then 0 else Nat.log 2 n + 1 := by
  split_ifs with h
  · simp [h]
  · exact le_antisymm (Nat.size_le.2 (Nat.lt_pow_succ_log_self (by norm_num) n)) (Nat.lt_size.2 (Nat.pow_log_le_self 2 h))
def sigParts (s : Sig) := (s.ct, s.z, s.h)
section
variable {s : Sig}
instance {ρ} [h : Ev E v s (via sigParts ρ) c m] : Ev E v (sigParts s) ρ c m := h.as fun _ => id
instance {ρ x₁ x₂ x₃} [h : Ev E v (x₁, x₂, x₃) ρ c m] : Ev E v (⟨x₁, x₂, x₃⟩ : Sig) (via sigParts ρ) c m := h.as fun _ => id
instance {r} [h : Ev E v (sigParts s).1 r c m] : Ev E v s.ct r c m := h
instance {r} [h : Ev E v (sigParts s).2.1 r c m] : Ev E v s.z r c m := h
end
abbrev decoded : Rep Sig := via sigParts (both (sized 386) (both (table (sized (wd q))) (table (sized 2))))

theorem z_made : Made 210 fun g => ∀ (E : Library) (x : ℕ) u, sized 25602 x u →
    Ev E u (fun i : Fin (5 * 256) => (524288 - (x / 2 ^ (20 * i.val) % 2 ^ 20 : ℕ) : Fq)) (table (sized (wd q))) g 68216386 :=
  ⟨_, fun _ x u p => have : Has _ x u := ⟨p⟩; Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance [h : Ev E v (y.take 3200) (sized (8 * 3200 + 2)) c m] : Ev E v (unpackZ (y.take 3200)) (table (sized (wd q)))
    (.comp (z_made).code (.comp (ap .low .id (span .id)) c)) (m + 68268000) :=
  (h.body.comp fun u p => (z_made).spec E _ u p).le (by rw [wd_eq, show Nat.size (8 * 3200 + 2) = 15 by decide +kernel]; omega)

def hintAt (y : Bytes) (j : ℕ) : ℕ := (y.getD j 0).val
def hintEnd (y : Bytes) (i : ℕ) : ℕ := hintAt y (55 + i)
def hintStart (y : Bytes) (i : ℕ) : ℕ := if i = 0 then 0 else hintEnd y (i - 1)
def hintMarks (y : Bytes) : Option (Vec 6 Bool) :=
  if (∀ i < 6, hintStart y i ≤ hintEnd y i ∧ hintEnd y i ≤ 55) ∧ (∀ i < 6, ∀ j < 55, hintStart y i < j → j < hintEnd y i → hintAt y (j - 1) < hintAt y j) ∧
    ∀ j < 55, hintEnd y 5 ≤ j → hintAt y j = 0
  then some fun c => decide (∃ j < 55, hintStart y c.divNat ≤ j ∧ j < hintEnd y c.divNat ∧ hintAt y j = c.modNat) else none
theorem if_eq {α : Type} {p p' : Prop} {d : Decidable p} {d' : Decidable p'} {x x' z : α} (h : p ↔ p') (h' : p' → x = x') :
    @ite α p d x z = @ite α p' d' x' z := if_ctx_congr h h' fun _ => rfl
theorem unpackH_eq (y : Bytes) : unpackH true true y = hintMarks y := by
  refine if_eq (and_congr_right fun h => and_congr ⟨fun g i hi j _ => g rfl i hi j, fun g _ i hi j l l' =>
    g i hi j (by have := (h i hi).2; omega) l l'⟩ ⟨fun g j l l' => g rfl j l' l, fun g _ j l l' => g j l' l⟩) fun h => ?_
  refine congrArg some (funext fun c => decide_eq_decide.2 ⟨fun ⟨j, g⟩ => ⟨j, ?_, g⟩, fun ⟨j, _, g⟩ => ⟨j, g⟩⟩)
  exact g.2.1.trans_le (h.1 _ c.divNat.isLt).2
local instance {p : Prop} {d : PLift (Decidable p)} [h : Ev E v p (sized a) c m] : Ev E v (@decide p d.down) (sized 2) c m :=
  h.bool (by simp)
theorem marks_made : Made 998 fun g => ∀ (E : Library) (y : Bytes) u, sized 490 y u →
    Ev E u (hintMarks y) (maybe (table (sized 2))) g 584815401 :=
  ⟨_, fun _ y u p => have : Has _ y u := ⟨p⟩; Ev.le (by unfold hintMarks hintStart hintEnd hintAt; infer_instance) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance [h : Ev E v (y.take 61) (sized (8 * 61 + 2)) c m] : Ev E v (hintMarks (y.take 61)) (maybe (table (sized 2)))
    (.comp (marks_made).code c) (m + 584815401 + 1) := h.comp fun u p => (marks_made).spec E _ u p
theorem sigDecode_eq (y : Bytes) : sigDecode y = if y.length = 3309 then (hintMarks ((y.drop 3248).take 61)).map
    fun h => ⟨y.take 48, unpackZ ((y.drop 48).take 3200), h⟩ else none :=
  (sigDecode_form y).trans <| if_eq Iff.rfl fun h => by rw [unpackH_eq, List.take_of_length_le (l := y.drop 3248) (by simp [h])]
theorem sig_made : Made 1651 fun g => ∀ (E : Library) (a : ℕ) (y : Bytes) u, sized a y u →
    Ev E u (sigDecode y) (maybe decoded) g (31 * a + 51 * wd a + 653084200) :=
  ⟨_, fun _ a y u p => have : Has _ y u := ⟨p⟩; Ev.le (by rw [sigDecode_eq]; infer_instance)
    (by generalize wd a = k; norm_num only [wd_eq, size_log, if_false, if_true]; omega), Sized.out.trans (by decide +kernel)⟩
end Cost

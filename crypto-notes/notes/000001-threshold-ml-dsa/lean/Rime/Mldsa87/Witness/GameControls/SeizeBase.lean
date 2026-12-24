import Common.Hops.Proof.Eval
import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Rime.Mldsa87.Masked.Proof.Figures.Defs
import Rime.Mldsa87.Witness.Live.KeyZero
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Controls
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live hiding Fair Flat Keyed Sound Sure Toy Width accept_zero bit_ofBits check_zero cross_zero energy_zero fine fineBall fine_admissible fine_ball fine_energy fine_small fine_weight hide_ones hide_zero hide_zeros image_zero lead_some length_others mem_above mem_below mem_led mem_others mem_parts ofBits recovered samp_of samp_when samp_zero samp_zeroStr scale_zero scaled_zero secret_le secret_pos sent_le shareOf_zero started toyF toyH toyTable toyTable_support toyWorld use_id use_piece val val_H val_all val_bind val_discard val_expand val_failure val_ite val_keyId val_map val_mapM val_mapM' val_mapM_none val_need val_piece val_pure val_test val_test_some value_zero vec_zero wide_of_zero wide_one wide_read_zero wide_xor_self wide_xor_zero widths zeroAns zeroBits zeroStr zero_wide_xor zero₁ zero₂ zero₃ zero₄ zero₅ zero₆ zero₇
open Rime.Mldsa87.Live
variable {G : Setting} {T : Signer G} {α ι : Type}
theorem xor_xor {n : ℕ} (a b : B n) : xor (xor a b) b = a := by funext i; simp [xor]
theorem wide_xor_xor (a b : Wide) : Wide.xor (Wide.xor a b) b = a := by funext i; simp [Wide.xor]
theorem read_of (v : Vec 8 Fq) : Wide.read (Wide.of v) = some v := by
  have e (i) : (Wide.of v i).val = (v i).val := Nat.mod_eq_of_lt ((ZMod.val_lt (v i)).trans (by decide))
  rw [Wide.read, if_pos fun i => by rw [e]; exact ZMod.val_lt _]
  congr 1; funext i; rw [e, ZMod.natCast_zmod_val]
theorem hide_length {x : List Key} (h : x.length ≤ G.width) (pad) : (hide (G := G) x pad).length = x.length := by simp [hide, h]
theorem hide_hide {x : List Key} (h : x.length ≤ G.width) (pad) : hide (G := G) (hide x pad) pad = x := by
  refine List.ext_getElem (by simp [hide, h]) fun k _ _ => by simp [hide, xor_xor]
theorem xorBytes_length {m : ℕ} {x : Bytes} (h : x.length ≤ m) (y : B m) : (xorBytes x y.bytes).length = x.length := by
  simp [xorBytes, B.bytes, h]
theorem xorBytes_twice {m : ℕ} {x : Bytes} (h : x.length ≤ m) (y : B m) : xorBytes (xorBytes x y.bytes) y.bytes = x := by
  refine List.ext_getElem (by simp [xorBytes, B.bytes, h]) fun k _ _ => Fin.ext ?_
  have l (a b : Fin 256) : (a.val ^^^ b.val) % 256 = a.val ^^^ b.val := Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) a.2 b.2)
  simp [xorBytes, B.bytes, l]
theorem flat_length (l : List Key) : (flat l).length = 32 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [flat, List.flatMap_cons, ← flat, List.length_append, ih]; simp [B.bytes]; omega
theorem flat_getD (l : List Key) (k : ℕ) (i : Fin 32) : (flat l).getD (32 * k + i) 0 = l.getD k 0 i := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    have e : (B.bytes a).length = 32 := List.length_ofFn
    rw [flat, List.flatMap_cons, ← flat]
    cases k with
    | zero => rw [List.getD_append _ _ _ _ (by rw [e]; omega)]; simp [B.bytes, -List.ofFn_succ]
    | succ k =>
      rw [List.getD_append_right _ _ _ _ (by rw [e]; omega), e, show 32 * (k + 1) + i - 32 = 32 * k + i by omega, ih]; rfl
theorem keys_flat (l : List Key) : keys (flat l) = l := by
  rw [keys, flat_length, Nat.mul_div_cancel_left _ (by decide)]
  refine List.ext_getElem (by simp) fun k _ h => funext fun i => ?_
  rw [List.getElem_map, List.getElem_range, flat_getD, List.getD_eq_getElem l _ h]
theorem below_get {i j : Party G} (h : j < i) : (below i)[j.val]? = some j := by
  have e : below i = (List.finRange G.n).take i := by
    rw [below]; conv_lhs => rw [← List.take_append_drop i (List.finRange G.n)]
    rw [List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.append_nil]
    · intro a ha
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      simp [Fin.lt_def]
    · intro a ha
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      simp only [List.length_take, List.length_finRange] at hk
      simp [Fin.lt_def]; omega
  rw [e, List.getElem?_take_of_lt h]; simp
theorem above_last {i : Party G} (h : ∀ j, j ≤ i) : above i = [] := List.filter_eq_nil_iff.2 fun j _ => by simpa using h j
theorem led_last {i : Party G} (h : ∀ j, j ≤ i) (n : G.n = G.t + 1) (t : 1 ≤ G.t) : dealtBy i = [] := by
  refine List.filter_eq_nil_iff.2 fun C _ e => ?_
  have e : dealer C = some i := by simpa using e
  have s : univ.erase i ⊆ C.1 := fun j hj => by
    by_contra c
    have l : j < i := lt_of_le_of_ne (h j) (mem_erase.1 hj).1
    obtain ⟨-, k, hk, e', f⟩ := List.find?_eq_some_iff_getElem.1 e
    have : k = i.val := by simpa using congrArg Fin.val e'
    have := f j.val (this ▸ l)
    simp [c] at this
  have := card_le_card s
  rw [C.2, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this; omega
theorem mem_held {i : Party G} {C : PieceSet G} : C ∈ held i ↔ i ∉ C.1 := by simp [held, mem_parts]
theorem map_idx [BEq ι] [LawfulBEq ι] {l : List ι} {j : ι} (h : j ∈ l) (φ : ι → α) : (l.map φ)[l.idxOf j]? = some (φ j) := by
  rw [List.getElem?_map, List.getElem?_idxOf h]; rfl
variable (g : (z : Ora T) → z.Ans)
theorem val_each : ∀ (n : ℕ) (f : Fin n → Y T α) (φ : Fin n → α), (∀ i, Live.val g (f i) = some (φ i)) → Live.val g (each n f) = some φ
  | 0, _, φ, _ => congrArg some (Subsingleton.elim _ _)
  | n + 1, f, φ, h => by
    simp only [each, val_bind, h, Option.bind_some, val_each n _ (fun i => φ i.succ) fun i => h _, val_pure]
    exact congrArg some (Fin.cons_self_tail φ)
theorem sure_each : ∀ (n : ℕ) (f : Fin n → Y T α), (∀ i, Sure (f i)) → Sure (each n f)
  | 0, _, _ => trivial
  | n + 1, _, h => (h 0).bind fun _ => (sure_each n _ fun _ => h _).bind fun _ => trivial
def viewAt (V : Dig) (k : ℕ) (es : Party G → Entry G) : Dig := g (.h (.view V k ((parties G).map fun j => g (.h (.entry (es j)))) []))
theorem val_viewAt (V k es) : Live.val g (view V k es) = some (viewAt g V k es) := by
  rw [view, val_bind, val_mapM _ _ _ (fun j => g (.h (.entry (es j)))) fun _ _ => rfl]; rfl
def idAt (K : Key) (sid : Dig) (i j : Party G) : Dig := G.W.prf.use K (.id (256 * pairNumber i j) (g (.h (.id sid))))
theorem val_idAt (K sid i j) : Live.val g (keyId K sid i j) = some (idAt g K sid i j) := rfl
theorem val_unbox (seed gid i) {x : Bytes} (h : x.length ≤ 32 * G.width) :
    Live.val g (unbox seed gid i (xorBytes x (B.bytes (g (.h (.box seed (g (.h (.mac seed gid i x))))))), g (.h (.mac seed gid i x)))) = some x := by
  simp only [unbox, val_bind, val_H, Option.bind_some, val_test, val_pure]
  rw [xorBytes_twice (m := 32 * G.width) h, if_pos rfl]; rfl
end Rime.Mldsa87.MaskedForm.Witness.Controls

import Common.Tools.Encoding
import Rime.Model.Encoding
/-! # Rime: encodings that are one to one -/
open Common
noncomputable section
namespace Rime.Encoding
open Function Shared.Games Finset
variable {α : Type} {n : ℕ}
@[simp] theorem bytes_length (x : B n) : x.bytes.length = n := List.length_ofFn
@[simp] theorem bytes_inj {x y : B n} : x.bytes = y.bytes ↔ x = y := List.ofFn_inj
@[simp] theorem le16_length (x : ℕ) : (le16 x).length = 2 := rfl
theorem Wire.attempts_le {G : Setting} (w : Wire G) : w.attemptBytes.length ≤ 2 := by
  unfold Wire.attemptBytes; cases w.attempts <;> simp
theorem le16_inj {x y : ℕ} (hx : x < 2 ^ 16) (hy : y < 2 ^ 16) (h : le16 x = le16 y) : x = y := by
  simp only [le16, List.cons.injEq, Fin.ext_iff, Fin.val_ofNat, and_true] at h; omega
theorem le64_length (x : ℕ) : (le64 x).length = 8 := by simp [le64]
theorem le64_inj {x y : ℕ} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : le64 x = le64 y) : x = y := by
  refine Digits.eq_of_digits (B := 256) (m := 8) (by omega) (by omega) fun j hj => ?_
  have := congrArg (·[j]?) h
  simpa [le64, List.getElem?_range hj, Fin.ext_iff] using this
theorem flat_len (f : α → Bytes) (m : ℕ) (h : ∀ x, (f x).length = m) (l : List α) : (l.flatMap f).length = m * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, h, List.length_cons]; ring
theorem flat_inj (f : α → Bytes) (m : ℕ) (hm : 0 < m) (h : ∀ x, (f x).length = m) (hf : Injective f) :
    Injective fun l : List α => l.flatMap f := by
  intro l l' e
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons b l' => have := congrArg List.length e; simp only [flat_len f m h] at this; simp at this; omega
  | cons a l ih => cases l' with
    | nil => have := congrArg List.length e; simp only [flat_len f m h] at this; simp at this; omega
    | cons b l' =>
      obtain ⟨x, y⟩ := List.append_inj e (by rw [h, h])
      rw [hf x, ih y]
theorem each_eq (f f' : α → Bytes) (l : List α) (h : ∀ x, (f x).length = (f' x).length) (e : l.flatMap f = l.flatMap f') :
    ∀ x ∈ l, f x = f' x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨x, y⟩ := List.append_inj e (h a)
    exact List.forall_mem_cons.2 ⟨x, ih y⟩
theorem each_len (f f' : α → Bytes) (l : List α) (h : ∀ x, (f x).length = (f' x).length) :
    (l.flatMap f).length = (l.flatMap f').length := by simp [List.length_flatMap, h]
theorem framed_inj {p p' : List Bytes} (h : (p.flatMap fun x => le64 x.length ++ x).length < 2 ^ 64)
    (h' : (p'.flatMap fun x => le64 x.length ++ x).length < 2 ^ 64)
    (e : (p.flatMap fun x => le64 x.length ++ x) = p'.flatMap fun x => le64 x.length ++ x) : p = p' := by
  induction p generalizing p' with
  | nil => cases p' with
    | nil => rfl
    | cons b l => have := congrArg List.length e; simp [le64_length] at this; omega
  | cons a l ih => cases p' with
    | nil => have := congrArg List.length e; simp [le64_length] at this
    | cons b l' =>
      simp only [List.flatMap_cons, List.append_assoc, List.length_append] at e h h'
      obtain ⟨x, y⟩ := List.append_inj e (by rw [le64_length, le64_length])
      obtain ⟨u, v⟩ := List.append_inj y (le64_inj (by omega) (by omega) x)
      rw [u, ih (by omega) (by omega) v]
/-- A prefix padded with zeros to 64 bytes. -/
def padded (s : String) : Bytes := ascii s ++ List.replicate (64 - s.length) 0
theorem frame_eq (s : String) (p : List Bytes) : frame s p = padded s ++ p.flatMap fun x => le64 x.length ++ x := rfl
theorem frame_head {s s' : String} {p p' : List Bytes} (h : (padded s).length = 64) (h' : (padded s').length = 64)
    (e : frame s p = frame s' p') : padded s = padded s' := (List.append_inj e (h.trans h'.symm)).1
theorem frame_parts {s : String} {p p' : List Bytes} (h : (frame s p).length < 2 ^ 64) (e : frame s p = frame s p') : p = p' := by
  have h' := e ▸ h
  rw [frame_eq, List.length_append] at h h'
  exact framed_inj (by omega) (by omega) (List.append_cancel_left e)
theorem setNo_map (S : Finset (Fin n)) : setNo S = ∑ i ∈ S.map Fin.valEmbedding, 2 ^ i := by rw [sum_map]; rfl
theorem setNo_inj (hn : n ≤ 5) {S S' : Finset (Fin n)} (e : le16 (setNo S) = le16 (setNo S')) : S = S' := by
  have lt (S : Finset (Fin n)) : setNo S < 2 ^ 16 := by
    rw [setNo_map]; exact Nat.geomSum_lt le_rfl fun k hk => by obtain ⟨i, -, rfl⟩ := mem_map.1 hk; have := i.2; simp; omega
  have := le16_inj (lt S) (lt S') e
  rw [setNo_map, setNo_map] at this
  exact map_injective _ (geomSum_injective le_rfl this)
theorem digs_inj : Injective digs := flat_inj _ 64 (by norm_num) bytes_length fun _ _ => bytes_inj.1
theorem digs_len (l : List Dig) : (digs l).length = 64 * l.length := flat_len _ 64 bytes_length l
theorem flatKeys_inj : Injective flat := flat_inj _ 32 (by norm_num) bytes_length fun _ _ => bytes_inj.1
theorem wide_len (x : Wide) : (wide x).length = 4416 := bitPack_length ..
theorem wide_inj : Injective wide := fun x y e => funext fun i => Fin.ext
  (congrFun (bitPack_inj (b := 23) (by norm_num) (fun i => (x i).2) (fun i => (y i).2) e) i)
theorem wraps_inj {t k : ℕ} (ht : 0 < t) : Injective (wraps (t := t) (k := k)) := fun x y e => by
  have hb : 0 < bits t := Nat.size_pos.2 (by omega)
  refine List.ofFn_injective (flat_inj wrapBytes (192 * bits t) (by omega) (fun z => ?_) (fun a b h => ?_) e)
  · rw [wrapBytes, bitPack_length]; omega
  · exact funext fun i => ZMod.val_injective _
      (congrFun (bitPack_inj (b := bits t) (by omega) (fun i => ZMod.val_lt _) (fun i => ZMod.val_lt _) h) i)
theorem members_inj (S : Finset (Fin n)) : Injective (members S) := fun d d' e => funext fun j => by
  have := each_eq _ _ _ (fun j => by split_ifs <;> simp) e j.1 (List.mem_finRange _)
  simpa [j.2] using this
theorem listBytes_inj {ℓ : Line} : Injective (listBytes (ℓ := ℓ)) := fun x y e =>
  List.ofFn_injective (flat_inj (fun x : Dig × Dig => x.1.bytes ++ x.2.bytes) 128 (by norm_num) (by simp)
    (fun a b h => by obtain ⟨u, v⟩ := List.append_inj h (by simp); exact Prod.ext (bytes_inj.1 u) (bytes_inj.1 v)) e)
end Rime.Encoding

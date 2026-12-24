import Sylvanite.Spec.Lemmas.Math.Hash
import Sylvanite.Spec.Lemmas.Math.Pack
import Sylvanite.Spec.Encode
import Sylvanite.Spec.Lemmas.Eqns.Spec.Encode
/-!
Injectivity and length lemmas for encodings of digests, field elements, ciphertexts, matrices and public-key bodies,
and injectivity of tg; some assume bounds on p or q.
-/
namespace Sylvanite
open Params Hash

theorem toNat_tg {id k i : ℕ} (h1 : id < 256) (h2 : k < 256) (h3 : i < 2 ^ 32) :
    (tg id k i).toNat = 0x5301 * 2 ^ 48 + id * 2 ^ 40 + k * 2 ^ 32 + i := by
  rw [tg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem tg_inj {id k i k' i' : ℕ} (h1 : id < 256) (h2 : k < 256) (h3 : i < 2 ^ 32)
    (h2' : k' < 256) (h3' : i' < 2 ^ 32) (h : tg id k i = tg id k' i') : k = k' ∧ i = i' := by
  have := congrArg BitVec.toNat h
  rw [toNat_tg h1 h2 h3, toNat_tg h1 h2' h3'] at this
  omega

theorem flatMap_ofFn_inj {α β : Type} {n c : ℕ} {f g : Fin n → α} {e : α → List β}
    (hl : ∀ a, (e a).length = c) (he : Function.Injective e)
    (h : (List.ofFn f).flatMap e = (List.ofFn g).flatMap e) : f = g := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [List.ofFn_succ, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [hl, hl])
    funext i
    exact Fin.cases (he h1) (congrFun (ih h2)) i

theorem flat3_eq {α : Type} {a b c : ℕ} (f : Fin a → Fin b → Fin c → α) :
    flat3 f = (List.ofFn f).flatMap fun x => (List.ofFn x).flatMap List.ofFn := by
  simp only [flat3, List.ofFn_eq_map (f := f), List.flatMap_map]
  congr 1; funext i
  rw [List.ofFn_eq_map (f := f i), List.flatMap_map]

theorem length_flat2 {α : Type} {b c : ℕ} (x : Fin b → Fin c → α) :
    ((List.ofFn x).flatMap List.ofFn).length = b * c := by
  simp [List.length_flatMap, List.map_ofFn, Function.comp_def]

theorem length_flat3 {α : Type} {a b c : ℕ} (f : Fin a → Fin b → Fin c → α) :
    (flat3 f).length = a * (b * c) := by
  simp [flat3_eq, List.length_flatMap, List.map_ofFn, Function.comp_def]

theorem flat3_inj {α : Type} {a b c : ℕ} {f g : Fin a → Fin b → Fin c → α}
    (h : flat3 f = flat3 g) : f = g := by
  rw [flat3_eq, flat3_eq] at h
  exact flatMap_ofFn_inj length_flat2
    (fun x y => flatMap_ofFn_inj (fun _ => List.length_ofFn) List.ofFn_injective) h

theorem mem_flat3 {α : Type} {a b c : ℕ} {f : Fin a → Fin b → Fin c → α} {y}
    (h : y ∈ flat3 f) : ∃ i j k, f i j k = y := by simpa [flat3] using h

theorem map_ofNat_inj {w : ℕ} {u v : List ℕ} (hu : ∀ y ∈ u, y < 2 ^ w) (hv : ∀ y ∈ v, y < 2 ^ w)
    (h : u.map (BitVec.ofNat w) = v.map (BitVec.ofNat w)) : u = v := by
  have e : ∀ l : List ℕ, (∀ y ∈ l, y < 2 ^ w) → (l.map (BitVec.ofNat w)).map BitVec.toNat = l :=
    fun l hl => by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id l]
      exact List.map_congr_left fun y hy => by simp [Nat.mod_eq_of_lt (hl y hy)]
  rw [← e u hu, h, e v hv]

theorem length_packW (bits v) : (packW bits v).length = packedWords bits v.length := by
  simp [packW]

theorem packW_flat3_inj {bits a b c : ℕ} {f g : Fin a → Fin b → Fin c → ℕ}
    (hf : ∀ i j k, f i j k < 2 ^ bits) (hg : ∀ i j k, g i j k < 2 ^ bits)
    (h : packW bits (flat3 f) = packW bits (flat3 g)) : f = g := by
  refine flat3_inj (pack_injective ?_ ?_ (by rw [length_flat3, length_flat3])
    (map_ofNat_inj (fun _ => pack_lt) (fun _ => pack_lt) h))
  · intro y hy; obtain ⟨i, j, k, rfl⟩ := mem_flat3 hy; exact hf ..
  · intro y hy; obtain ⟨i, j, k, rfl⟩ := mem_flat3 hy; exact hg ..

theorem encD_injective : Function.Injective encD := fun _ _ h =>
  List.ofFn_injective (bytes_injective h)
@[simp] theorem length_encD (d) : (encD d).length = num(digestBytes) := by simp [encD]

namespace Params
variable {P : Params}

@[simp] theorem length_encF (x : P.F) : (encF x).length = num(fpBytes) := by simp [encF, digitsN]

theorem encF_injective (hp : P.p ≤ 256 ^ num(fpBytes)) : Function.Injective (encF (P := P)) := by
  intro x y h
  have e : digitsN 256 num(fpBytes) x.val = digitsN 256 num(fpBytes) y.val := map_ofNat_inj (w := 8)
    (fun _ => digitsN_lt (b := 256) (by norm_num)) (fun _ => digitsN_lt (b := 256) (by norm_num)) h
  have := congrArg (Nat.ofDigits 256) e
  rw [ofDigits_digitsN, ofDigits_digitsN, Nat.mod_eq_of_lt (x.val_lt.trans_le hp),
    Nat.mod_eq_of_lt (y.val_lt.trans_le hp)] at this
  exact ZMod.val_injective _ this

@[simp] theorem length_encFs {n} (x : Fin n → P.F) : (encFs x).length = n * num(fpBytes) := by
  simp [encFs, List.length_flatMap, List.map_ofFn, Function.comp_def]

theorem encFs_injective (hp : P.p ≤ 256 ^ num(fpBytes)) {n} : Function.Injective (encFs (P := P) (n := n)) :=
  fun _ _ => flatMap_ofFn_inj length_encF (encF_injective hp)

theorem Ct.words_injective : Function.Injective (Ct.words (P := P)) := by
  intro c c' h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [length_packW, length_flat3])
  have e1 := packW_flat3_inj (fun _ _ _ => Fin.is_lt _) (fun _ _ _ => Fin.is_lt _) h1
  have e2 := packW_flat3_inj (fun _ _ _ => Fin.is_lt _) (fun _ _ _ => Fin.is_lt _) h2
  ext γ a i
  · exact congrFun (congrFun (congrFun e1 γ) a) i
  · exact congrFun (congrFun (congrFun e2 γ) a) i

theorem Ct.enc_injective : Function.Injective (Ct.enc (P := P)) := fun _ _ h =>
  Ct.words_injective (bytes_injective h)

end Params

namespace Consts
variable {P : Params} (C : Consts P)

theorem length_matWords {r c : ℕ} {κ : Type} (ix : κ ≃ Fin c) (M : Matrix (Fin r) κ P.Rq) :
    (C.matWords ix M).length = packedWords C.qb (r * (c * P.N)) := by
  simp [matWords, length_packW, length_flat3]

theorem matWords_injective (hq : P.q ≤ 2 ^ C.qb) {r c : ℕ} {κ : Type} (ix : κ ≃ Fin c) :
    Function.Injective (C.matWords (r := r) ix) := by
  intro M M' h
  have e := packW_flat3_inj (fun _ _ _ => (ZMod.val_lt _).trans_le hq)
    (fun _ _ _ => (ZMod.val_lt _).trans_le hq) h
  refine Matrix.ext fun i k => ?_
  refine (Neg.ntt_bijective C.h2 C.hN C.ψ C.hψ).1 (funext fun u => ZMod.val_injective _ ?_)
  simpa using congrFun (congrFun (congrFun e i) (ix k)) u

theorem length_bodyWords (pk pk' : PubKey C.hashes) :
    (C.bodyWords pk).length = (C.bodyWords pk').length := by
  simp only [bodyWords, List.length_append, length_matWords]
  rfl

theorem bodyWords_injective (hq : P.q ≤ 2 ^ C.qb) : Function.Injective C.bodyWords := by
  rintro ⟨s, B, U, V⟩ ⟨s', B', U', V'⟩ h
  simp only [bodyWords, List.append_assoc] at h
  obtain ⟨h0, h⟩ := digest_append_inj h
  obtain ⟨h1, h⟩ := List.append_inj h (by simp [length_matWords])
  obtain ⟨h2, h3⟩ := List.append_inj h (by simp [length_matWords])
  cases h0; cases C.matWords_injective hq _ h1; cases C.matWords_injective hq _ h2
  cases C.matWords_injective hq _ h3; rfl

end Consts
end Sylvanite

import Fips.Twin
import Signer.MaskDef
import Signer.LawsKey
import Routines.Math.Pack
import Orc.EnvA
/-! The laws of ρ and of ExpandMask on uniform bytes. -/
namespace MlDsa.Signer.Sd.Lw
open Skel Skel.Dist Classical
open Problems (Rho rhoBytes unifT unifNat tab bytesOf)
open Orc (octets)
open Sig.Encode (bytesToBits intToBits length_intToBits simpleBitUnpack bitUnpack)

theorem fold_bytes (l : Bytes) (h : ∀ x ∈ l, x < 256) : l.foldr (fun b a => b + 256 * a) 0 < 256 ^ l.length ∧
    tab l.length (fun i => l.foldr (fun b a => b + 256 * a) 0 / 256 ^ i % 256) = l := by
  induction l with
  | nil => exact ⟨by decide, rfl⟩
  | cons b l ih =>
    obtain ⟨i1, i2⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hb := h b List.mem_cons_self
    rw [List.foldr_cons, List.length_cons]
    generalize l.foldr (fun b a => b + 256 * a) 0 = v at i1 i2
    refine ⟨by rw [Nat.pow_succ]; omega, ?_⟩
    simp only [tab, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.pow_zero, Nat.div_one]
    rw [show (b + 256 * v) % 256 = b by omega]
    refine congrArg _ (Eq.trans (List.map_congr_left fun i _ => ?_) i2)
    show (b + 256 * v) / 256 ^ (i + 1) % 256 = _
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ i), ← Nat.div_div_eq_div_mul, show (b + 256 * v) / 256 = v by omega]
theorem rhoBytes_rhoOf {b : Bytes} (hl : b.length = 32) (hb : ∀ x ∈ b, x < 256) : rhoBytes (rhoOf b) = b := by
  obtain ⟨a, c⟩ := fold_bytes b hb
  rw [hl] at a c
  have e : (rhoOf b).val = b.foldr (fun b a => b + 256 * a) 0 := Nat.mod_eq_of_lt a
  unfold rhoBytes
  rw [e]; exact c
theorem bytes_onto {n : Nat} {b : Bytes} (hl : b.length = n) (hb : ∀ x ∈ b, x < 256) :
    bytesOf (fun j : Fin n => Fin.ofNat 256 (b.getD j 0)) = b := by
  subst hl
  refine List.ext_getElem (Problems.PF.bytesOf_length _) fun i h1 h2 => ?_
  have := hb _ (List.getElem_mem h2)
  simp [bytesOf, h2, Nat.mod_eq_of_lt this]
theorem bytes_inj {n : Nat} {a b : Fin n → Fin 256} (h : bytesOf a = bytesOf b) : a = b := by
  rw [← Orc.bytes_decode a, h, Orc.bytes_decode]
theorem law_rho (F : Rho → Rat) : (octets 32).E (fun b => F (rhoOf b)) = (unifT Rho).E F := by
  rw [← Orc.unifT_bytes 32 fun b => F (rhoOf b)]
  refine Problems.PF.unifT_bij (fun a : Fin 32 → Fin 256 => rhoOf (bytesOf a)) (fun a b e => bytes_inj ?_) (fun ρ => ?_) F
  · rw [← rhoBytes_rhoOf (Problems.PF.bytesOf_length a) (Orc.bytesOf_small a),
      ← rhoBytes_rhoOf (Problems.PF.bytesOf_length b) (Orc.bytesOf_small b)]
    exact congrArg rhoBytes e
  · refine ⟨fun j => Fin.ofNat 256 ((rhoBytes ρ).getD j 0), ?_⟩
    show rhoOf _ = ρ
    rw [bytes_onto (Orc.rhoBytes_len ρ) (Pm.rho_bytes ρ)]
    exact Orc.rho_decode ρ

theorem bits_drop (b : Bytes) (o : Nat) : bytesToBits (b.drop o) = (bytesToBits b).drop (8 * o) := by
  induction o generalizing b with
  | zero => rfl
  | succ o ih =>
    cases b with
    | nil => simp [bytesToBits]
    | cons x b =>
      have e : bytesToBits (x :: b) = intToBits x 8 ++ bytesToBits b := List.flatMap_cons
      rw [List.drop_succ_cons, ih, e, List.drop_append, length_intToBits,
        List.drop_of_length_le (l := intToBits x 8) (by rw [length_intToBits]; omega), List.nil_append]
      congr 1
theorem unpacked_eq (b : Bytes) (n : Nat) : Spec.unpacked 20 524288 b 0 n = 524288 - (MlDsa.Spec.unpack 20 b 0 n : Nat) := by
  have a := Pm.unpack_slice (c := 20) (b := b) (o := 0 + 32 * 20 * (n / 256)) (m := 32 * 20) (k := n % 256) (by omega)
  rw [Spec.unpacked, Fips.bitUnpack_eq]; unfold bitUnpack
  unfold MlDsa.Spec.unpack at a ⊢
  rw [List.drop_zero] at a
  rw [a, List.drop_zero]
  unfold simpleBitUnpack
  rw [bits_drop, List.drop_drop, show 8 * (0 + 32 * 20 * (n / 256)) + n % 256 * 20 = n * 20 by omega]
def fields (a : Fin 3200 → Fin 256) (j : Fin 1280) : Fin (2 ^ 20) := ⟨MlDsa.Spec.unpack 20 (bytesOf a) 0 j, Pm.unpack_lt ..⟩
theorem law_mask (F : (Nat → Int) → Rat) : (octets 3200).E (fun b => F (cut (Spec.unpacked 20 524288 b 0))) = maskLaw.E F := by
  let G : List Nat → Rat := fun l => F ((l.map fun x : Nat => 524288 - (x : Int)).getD · 0)
  have h1 : maskLaw.E F = (unifT (Fin 1280 → Fin (2 ^ 20))).E fun y => G ((List.finRange 1280).map fun i => (y i).val) := by
    rw [Orc.unifT_list 1280 (2 ^ 20) G, maskLaw, draws_list, Orc.iid_map]
  rw [h1, ← Orc.unifT_bytes 3200, ← Problems.PF.unifT_bij fields (fun a b e => bytes_inj ?_) (fun f => ?_)]
  · refine E_congr _ fun a => congrArg F (funext fun n => ?_)
    unfold cut
    split
    · next c =>
      rw [unpacked_eq]
      simp [fields, c]
    · next c =>
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by simp; omega)]; rfl
  · have l : ∀ a : Fin 3200 → Fin 256, 8 * (bytesOf a).length = 20 * 1280 := fun a => by rw [Problems.PF.bytesOf_length]
    rw [← Pm.pack_unpack (l a) (Orc.bytesOf_small a), ← Pm.pack_unpack (l b) (Orc.bytesOf_small b)]
    exact Pm.pack_congr fun i hi => congrArg Fin.val (congrFun e ⟨i, hi⟩)
  · let g : Nat → Nat := fun i => if h : i < 1280 then (f ⟨i, h⟩).val else 0
    refine ⟨fun j => Fin.ofNat 256 ((MlDsa.Spec.pack 20 1280 g).getD j 0), funext fun j => Fin.ext ?_⟩
    show MlDsa.Spec.unpack 20 _ 0 j = _
    rw [bytes_onto (n := 3200) (Pm.length_pack (c := 20) (n := 1280) (f := g) (by decide)) Pm.pack_bytes, Pm.unpack_pack (by decide) j.isLt]
    simp only [g, dif_pos j.isLt]
    exact Nat.mod_eq_of_lt (f j).isLt
end MlDsa.Signer.Sd.Lw

import Model.Smooth.DeliverSmooth
import Model.PF.Block
import Oracle.Valid
import Oracle.LandDef
import Oracle.Read
import Prog.Math.Pack
/-! Lemmas on bytes, keys and hints for MoulinProg.OAsm, which proves that a signature from Assemble passes the verifier. -/
namespace Threshold.AsmValid
open Skel Threshold.Orc
open Threshold.Spec (unpack pack)
open E2E (Y Key Mat Rho bytesOf rhoBytes tab)
open Vecs (T48 cut48)
open Sig.Encode Sig.Assemble

theorem digits (l : Bytes) (h : IsBytes l) : l.foldr (fun b a => b + 256 * a) 0 < 256 ^ l.length ∧
    (tab l.length fun i => l.foldr (fun b a => b + 256 * a) 0 / (256 : Nat) ^ i % 256) = l := by
  induction l with
  | nil => exact ⟨Nat.one_pos, rfl⟩
  | cons b l ih =>
    have hb := h b (by simp)
    obtain ⟨h1, h2⟩ := ih fun x hx => h x (by simp [hx])
    rw [List.foldr_cons, List.length_cons]
    generalize l.foldr (fun b a => b + 256 * a) 0 = v at h1 h2
    refine ⟨by rw [Nat.pow_succ]; omega, ?_⟩
    unfold tab at h2 ⊢
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.pow_zero, Nat.div_one,
      show (b + 256 * v) % 256 = b by omega]
    refine congrArg _ (Eq.trans (List.map_congr_left fun i _ => ?_) h2)
    show (b + 256 * v) / 256 ^ (i + 1) % 256 = _
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ i), ← Nat.div_div_eq_div_mul, show (b + 256 * v) / 256 = v by omega]
theorem rho_bytes {l : Bytes} (h : IsBytes l) (hl : l.length = 32) :
    rhoBytes (Fin.ofNat _ (l.foldr (fun b a => b + 256 * a) 0)) = l := by
  obtain ⟨h1, h2⟩ := digits l h
  rw [hl] at h1 h2
  have e : ((Fin.ofNat _ (l.foldr (fun b a => b + 256 * a) 0) : Rho)).val = l.foldr (fun b a => b + 256 * a) 0 :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq h1 (by decide))
  rw [rhoBytes, e, h2]
theorem keyFrom_t1 (pk : Bytes) {i j : Nat} (hi : i < 4) (hj : j < 256) : (keyFrom pk).t1 i j = unpack 10 pk 32 (256 * i + j) := by
  unfold Key.t1
  have hn : 256 * i + j < 1024 := by omega
  generalize 256 * i + j = n at hn
  have g : (keyFrom pk).t.getD n 0 = MM.nat (8192 * unpack 10 pk 32 n) := by
    simp [keyFrom, E2E.tab, List.getD_eq_getElem?_getD, hn]
  have l : unpack 10 pk 32 n < 2 ^ 10 := Pm.unpack_lt ..
  rw [g]
  generalize unpack 10 pk 32 n = v at l
  have e : (MM.nat (8192 * v) : Fields.Fq).val = 8192 * v := Nat.mod_eq_of_lt (show 8192 * v < 8380417 by omega)
  rw [e]
  have s := MLDSA.power2Round_spec ((8192 * v : Nat) : Int)
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at s
  omega
/-- Every string of 1,312 bytes is a public key. -/
theorem keyFrom_self {pk : Bytes} (h : IsBytes pk) (hl : pk.length = 1312) : (keyFrom pk).pk = pk := by
  have a : rhoBytes (keyFrom pk).ρ = pk.take 32 :=
    rho_bytes (fun x hx => h x (List.mem_of_mem_take hx)) (by rw [List.length_take]; omega)
  have b := Pm.pack_unpack (c := 10) (n := 1024) (b := pk.drop 32) (by rw [List.length_drop]; omega)
    fun x hx => h x (List.mem_of_mem_drop hx)
  rw [Key.pk_eq, a, Pm.rows_eq 10 4,
    Pm.pack_congr (g := unpack 10 (pk.drop 32) 0) fun n hn => by
      rw [keyFrom_t1 pk (by omega) (by omega), Nat.div_add_mod, unpack_drop], b, List.take_append_drop]
theorem useHints_congr {A : Mat} {t t' : Nat → Rq} {c : Rq} {z h} {i j : Nat} (e : t i = t' i) :
    useHints A t c z h i j = useHints A t' c z h i j := by
  unfold useHints approx; rw [e]

end Threshold.AsmValid

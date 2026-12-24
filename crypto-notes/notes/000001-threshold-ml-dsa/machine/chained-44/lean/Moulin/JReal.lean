import Moulin.JTied
import Oracle.Read
/-! Every oracle function is tied to oracles of the specification. -/
namespace Threshold.Moulin
open E2E E2E.RO Fields MM Spec Classical
set_option exponentiation.threshold 600

/-- The oracles of the specification, read from O. -/
noncomputable def opsAt (O : Lang.Oracle) : Ops where
  H x := O (.shake256, x, 0)
  ro c := (fun n => O (.cshake, input c (n / 4096), n % 4096 / 64) (Fin.ofNat _ n),
    fun n => nat (digit P (num (Chunk.bytes (O (.cshake, input c (n / 512), n % 512 / 8)))) (n % 8)),
    fun n => nat (digit q (num (Chunk.bytes (O (.cshake, input c (n / 1024), n % 1024 / 16)))) (n % 16)),
    fun x => Fin.ofNat _ (num (cut (Chunk.bytes (O (.cshake, input c (8 * x.2 + x.1 / 256), x.1 % 256 / 4))) (16 * (x.1 % 4)) 16)))
  E := ⟨fun ρ => Pf.matA O (rhoBytes ρ), fun c i => Fin.ofNat 256 ((Lang.stream O .shake256 (bytesOf c) 256).getD i 0)⟩
theorem digit_lt {m : Nat} (hm : 0 < m) (x k : Nat) : digit m x k < m :=
  Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos 512)) hm)
theorem nat_digit {p : Nat} [FermatPrime p] (hp : 0 < p) (x k : Nat) : (nat (digit p x k) : Zp p).val = digit p x k :=
  Nat.mod_eq_of_lt (digit_lt hp x k)
theorem sixteen (y : Y) (o : Nat) : (Fin.ofNat (2 ^ 128) (num (cut (Chunk.bytes y) o 16))).val = num (cut (Chunk.bytes y) o 16) := by
  refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (num_lt fun x hx => ?_)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (List.length_take_le ..)) (by decide)))
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  exact Fin.isLt _
attribute [local irreducible] digit num cut input Pf.matA in
theorem tied_all (O : Lang.Oracle) : Tied O (opsAt O) where
  H _ _ := rfl
  xa _ := rfl
  sib c := by
    have e : bytesOf (fun i : Fin 256 => Fin.ofNat 256 ((Lang.stream O .shake256 (bytesOf c) 256).getD i 0)) =
        Lang.stream O .shake256 (bytesOf c) 256 := by
      have l : (Lang.stream O .shake256 (bytesOf c) 256).length = 256 := by rw [Lang.stream_eq_map, List.length_map, List.length_range]
      refine Threshold.Orc.ext_getD (by rw [PF.bytesOf_length, l]) fun k hk => ?_
      rw [PF.bytesOf_length] at hk
      rw [PF.bytesOf_getD _ hk, Fin.val_ofNat, Lang.getD_stream hk]
      exact Nat.mod_eq_of_lt Lang.byteAt_lt
    rw [Env.sib, Orc.bytes_decode]
    refine Eq.trans (congrArg (fun x => (Sig.NP.ofCoeffs (Sig.sibLoop (fun t => ((Lang.stream O .shake256 x 256).getD (t / 8) 0).testBit (t % 8))
      ((Lang.stream O .shake256 x 256).drop 8) 217 fun _ => 0).1 : Sig.NP Int)) (List.take_of_length_le (Nat.le_of_eq (PF.bytesOf_length c)))) ?_
    exact congrArg (fun s : Bytes => Sig.sampleInBall (fun t => (s.getD (t / 8) 0).testBit (t % 8)) (s.drop 8)) e.symm
  bytes c b t _ _ hb ht := by
    have h : 4096 * b + t < 2 ^ 25 := by omega
    have e : (Fin.ofNat 64 (4096 * b + t)) = Fin.ofNat 64 t := Fin.ext (by simp only [Fin.val_ofNat]; omega)
    rw [Big.byte, dif_pos h]
    show _ = (O (.cshake, input c ((4096 * b + t) / 4096), (4096 * b + t) % 4096 / 64) (Fin.ofNat 64 (4096 * b + t))).val
    rw [e, show (4096 * b + t) / 4096 = b by omega, show (4096 * b + t) % 4096 = t by omega]
  modP c n _ _ := (nat_digit (by decide) _ _).symm
  modQ c n _ _ := (nat_digit (by decide) _ _).symm
  gauss c n k _ _ := (sixteen _ _).symm
end Threshold.Moulin

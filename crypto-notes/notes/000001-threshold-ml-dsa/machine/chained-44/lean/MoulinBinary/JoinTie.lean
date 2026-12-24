import Moulin.Wire
import Moulin.JBytes
/-! Every oracle function is tied to oracles of the specification. -/
namespace Threshold.Moulin.On
open E2E E2E.RO Fields Lang Spec Classical
set_option exponentiation.threshold 600

theorem digit_lt {m : Nat} (hm : 0 < m) (x k : Nat) : digit m x k < m :=
  Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.pow_pos (by decide))) hm)
theorem cut_lt (y : Chunk) (o : Nat) : num (cut y.bytes o 16) < 2 ^ 128 := by
  refine Nat.lt_of_lt_of_le (num_lt fun x hx => ?_) (Nat.le_trans (Nat.pow_le_pow_right (by decide) (List.length_take_le 16 _)) (by decide))
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  exact (y i).isLt
/-- The oracles of the specification, read from O. -/
noncomputable def opsAt (O : Oracle) : Ops where
  H x := O (.shake256, x, 0)
  ro c := ⟨fun n => O (.cshake, input c (n / 4096), n % 4096 / 64) (Fin.ofNat _ (n % 4096)),
    fun n => (⟨_, digit_lt (by decide) (num (Chunk.bytes (O (.cshake, input c (n / 512), n % 512 / 8)))) (n % 8)⟩ : Fin P),
    fun n => (⟨_, digit_lt (by decide) (num (Chunk.bytes (O (.cshake, input c (n / 1024), n % 1024 / 16)))) (n % 16)⟩ : Fin q),
    fun x => ⟨_, cut_lt (O (.cshake, input c (8 * x.2 + x.1 / 256), x.1 % 256 / 4)) (16 * (x.1 % 4))⟩⟩
  E := ⟨fun ρ => Pf.matA O (rhoBytes ρ), fun c i => Fin.ofNat 256 ((stream O .shake256 (bytesOf c) 256).getD i 0)⟩
theorem val_mk {m v : Nat} (h : v < m) : v = Sig.ZP.val (p := m) (⟨v, h⟩ : Fin m) := rfl
theorem val_mk' {m v : Nat} (h : v < m) : v = (⟨v, h⟩ : Fin m).val := rfl
theorem of_bytes {n : Nat} (c : Fin n → Fin 256) : (fun i : Fin n => Fin.ofNat 256 ((bytesOf c).getD i 0)) = c := funext fun i => by
  have : (bytesOf c).getD i 0 = (c i).val := by simp [bytesOf, List.getD_eq_getElem?_getD]
  rw [this]; exact Fin.ext (Nat.mod_eq_of_lt (c i).isLt)
theorem bytes_of {n : Nat} {l : Bytes} (hl : l.length = n) (hb : ∀ x ∈ l, x < 256) :
    bytesOf (fun i : Fin n => Fin.ofNat 256 (l.getD i 0)) = l := by
  apply List.ext_getElem (by rw [length_bytesOf, hl])
  intro i h1 h2
  simp only [bytesOf, List.getElem_map, List.getElem_finRange, Fin.val_ofNat, Fin.cast_mk, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2, Option.getD_some]
  exact Nat.mod_eq_of_lt (hb _ (List.getElem_mem h2))
theorem tied_sib (O : Oracle) (c : Fin 32 → Fin 256) : Pf.sib O (bytesOf c) = (opsAt O).E.sib (bytesOf c) := by
  have e : bytesOf ((opsAt O).E.sb fun i => Fin.ofNat 256 ((bytesOf c).getD i 0)) = stream O .shake256 (bytesOf c) 256 := by
    rw [of_bytes]; exact bytes_of (length_stream ..) (stream_lt _ _ _ _)
  rw [Env.sib, e, Pf.sib, Sig.sampleInBall, List.take_of_length_le (Nat.le_of_eq (length_bytesOf c))]
theorem tied_bytes (O : Oracle) (c) {b t : Nat} (hb : b < 2 ^ 13) (ht : t < 4096) :
    (O (.cshake, input c b, t / 64) (Fin.ofNat _ t)).val = ((opsAt O).ro c).byte (4096 * b + t) := by
  have k : ∀ x y, x = b → y = t → (O (.cshake, input c b, t / 64) (Fin.ofNat _ t)).val = (O (.cshake, input c x, y / 64) (Fin.ofNat _ y)).val :=
    fun _ _ p q => by rw [p, q]
  rw [Big.byte, dif_pos (by omega)]
  exact k ((4096 * b + t) / 4096) ((4096 * b + t) % 4096) (by omega) (by omega)
theorem tied_at (O : Oracle) : Tied O (opsAt O) where
  H _ _ := rfl
  xa _ := rfl
  sib := tied_sib O
  bytes c _ _ _ _ hb ht := tied_bytes O c hb ht
  modP _ _ _ _ := val_mk (digit_lt (by decide) ..)
  modQ _ _ _ _ := val_mk (digit_lt (by decide) ..)
  gauss _ _ _ _ _ := val_mk' (cut_lt ..)

end Threshold.Moulin.On

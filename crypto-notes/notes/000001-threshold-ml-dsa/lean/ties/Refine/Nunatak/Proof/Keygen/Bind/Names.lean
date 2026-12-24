import Refine.Nunatak.Statement.KeygenBind
import Refine.Nunatak.Proof.Keygen.Bodies
import Refine.Nunatak.Proof.Keygen.HonestLink
/-! # The input of the digest names the run -/
namespace Refine.Nunatak.Keygen
open Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen

theorem sized_inj {x y s t : Bytes} (hx : x.length < 2 ^ 30) (hy : y.length < 2 ^ 30)
    (e : le 8 x.length ++ (x ++ s) = le 8 y.length ++ (y ++ t)) : x = y ∧ s = t := by
  obtain ⟨a, b⟩ := List.append_inj e (by simp)
  have l := congrArg number a
  rw [number_le, number_le, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at l
  exact List.append_inj b l
theorem hello_inj {H : Hashes} {h h' : Hello (kem H)} {n : ℕ} {s t : Bytes} (l : h.2.length = n) (l' : h'.2.length = n)
    (e : helloBytes H h ++ s = helloBytes H h' ++ t) : h = h' ∧ s = t := by
  obtain ⟨a, b⟩ := List.append_inj e (by rw [helloBytes_length, helloBytes_length, l, l'])
  exact ⟨by rw [← read_hello h l, a, read_hello h' l'], b⟩
theorem names (H : Hashes) : Names H := by
  intro b b' keys keys' hs hs' hb hb' k l e
  simp only [runInput, Honest.flat3, List.append_assoc, List.append_cancel_left_eq, List.cons_append, List.nil_append,
    List.cons.injEq] at e
  obtain ⟨e₀, e⟩ := e
  obtain ⟨k₀, e⟩ := sized_inj (k 0).1 (k 0).2 e
  obtain ⟨k₁, e⟩ := sized_inj (k 1).1 (k 1).2 e
  obtain ⟨k₂, e⟩ := sized_inj (k 2).1 (k 2).2 e
  obtain ⟨h₀, e⟩ := hello_inj (l 0).1 (l 0).2 e
  obtain ⟨h₁, e⟩ := hello_inj (l 1).1 (l 1).2 e
  obtain ⟨h₂, -⟩ := hello_inj (s := []) (t := []) (l 2).1 (l 2).2 (by simpa using e)
  refine ⟨?_, funext fun p => ?_, funext fun p => ?_⟩
  · have := congrArg Fin.val e₀
    simp only [Fin.val_ofNat] at this
    omega
  · fin_cases p; exacts [k₀, k₁, k₂]
  · fin_cases p; exacts [h₀, h₁, h₂]
theorem roleByte_range (ρ : Roles) : 0 < roleByte ρ ∧ roleByte ρ < 256 := by
  have p : (ρ 0).val ≠ (ρ 1).val := fun e => absurd (ρ.injective (Fin.ext e)) (by decide)
  have := (ρ 0).2; have := (ρ 1).2
  show 0 < 3 * (ρ 0).val + (ρ 1).val ∧ 3 * (ρ 0).val + (ρ 1).val < 256
  omega
theorem roleByte_inj {a b : Roles} (h : roleByte a = roleByte b) : a = b := by
  change 3 * (a 0).val + (a 1).val = 3 * (b 0).val + (b 1).val at h
  have h0 : a 0 = b 0 := Fin.ext (by have := (a 1).2; have := (b 1).2; omega)
  have h1 : a 1 = b 1 := Fin.ext (by have := congrArg Fin.val h0; omega)
  have last (x : Roles) : (x 2).val = 3 - (x 0).val - (x 1).val := by
    have p : (x 0).val ≠ (x 1).val := fun e => absurd (x.injective (Fin.ext e)) (by decide)
    have q : (x 0).val ≠ (x 2).val := fun e => absurd (x.injective (Fin.ext e)) (by decide)
    have r : (x 1).val ≠ (x 2).val := fun e => absurd (x.injective (Fin.ext e)) (by decide)
    have := (x 0).2; have := (x 1).2; have := (x 2).2
    omega
  ext k
  match k with
  | 0 => exact congrArg Fin.val h0
  | 1 => exact congrArg Fin.val h1
  | 2 => rw [last a, last b, h0, h1]
theorem apart : Apart := fun H ρ keys keys' hs hs' k l => ⟨fun e =>
  (roleByte_range ρ).1.ne' (names H _ _ _ _ _ _ (roleByte_range ρ).2 (by omega) k l e).1, fun ρ' e =>
  let ⟨a, b⟩ := names H _ _ _ _ _ _ (roleByte_range ρ).2 (roleByte_range ρ').2 k l e; ⟨roleByte_inj a, b⟩⟩

end Refine.Nunatak.Keygen

import Refine.MoulinLines.Proof.Calls
import Refine.MoulinLines.Proof.Met
/-! # The calls give one distribution -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

variable {D : profile.Profile} {M : Profile} {first : Fin 3 → M.Line} {N : Source M.Public M.Secret M.attempts}
/-- The public bytes, the lines and the secret signs fit slices. -/
theorem Layout.fit (L : Layout D M first N) :
    publicBytes M ≤ Usize.max ∧ M.lines ≤ Usize.max ∧ outerAt M + 2816 * M.attempts ≤ Usize.max := by
  have hs := L.sizes
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at hs
  obtain ⟨a, -, ha⟩ := spec_imp_exists L.sized.public_bytes
  obtain ⟨b, -, hb⟩ := spec_imp_exists L.sized.lines
  obtain ⟨c, -, hc⟩ := spec_imp_exists (of_map hs.2.2.2.2.2.2.2.1)
  exact ⟨by rw [← ha]; scalar_tac, by rw [← hb]; scalar_tac, by rw [← hc]; scalar_tac⟩
theorem played (L : Layout D M first N) (H : Nonce D M N) : Played D M N := fun S => by
  have n := L.numbers.2.2.2
  have key (y : Slice U8) (σ : Signs M) (e : Slice U64) (ly le re) (he : ∀ t : Fin _, vals e.val t = sign (σ t)) :=
    H y σ 1 1 (fun _ => e) (fun t => vals e.val (outerAt M + t)) ly (fun _ => ⟨le, re⟩) (fun t _ => by rw [joined_one]; exact he t)
      fun t ht => by rw [Nat.add_sub_cancel' ht]; exact he t
  refine ⟨fun ⟨hv, hs, h⟩ => ?_, ?_⟩
  · obtain ⟨nonce, v, s⟩ := S
    simp only [onCode, Source.mk.injEq]
    refine ⟨funext fun b => funext fun σ => funext fun j => ?_, hv.trans n.1, hs.trans n.2⟩
    obtain ⟨y, e, u, f, U, z, hy, le, re, he, hf, lu, ru, hu, hU, hz, hx⟩ := h b σ
    obtain ⟨f', U', hf', hU', k⟩ := key y σ e (by simpa [Slice.length] using congrArg List.length hy) le re he
    obtain rfl : f = f' 0 := by simpa using hf.symm.trans (hf' 0)
    obtain rfl : U = U' := by simpa using hU.symm.trans hU'
    obtain ⟨z', hz', k⟩ := k 1 1 (fun _ => u) (fun _ => ⟨lu, ru⟩) (by simpa only [joined_one] using hu)
    obtain rfl : z = z' 0 := by simpa using hz.symm.trans (hz' 0)
    have k := k j
    simp only [joined_one, fixed, hy, fix_ofFn, onCode] at k
    exact (hx j).trans k.symm
  · rintro rfl
    refine ⟨n.1.symm, n.2.symm, fun b σ => ?_⟩
    let y : Slice U8 := .from (unbytes (.ofFn b)) (by simpa using L.fit.1)
    have ey : bytes y.val = .ofFn b := by simp [y]
    obtain ⟨e, le, re, he⟩ := exists_words _ L.fit.2.2 fun t => if h : t < _ then sign (σ ⟨t, h⟩) else 0
    replace he : ∀ t : Fin _, vals e.val t = sign (σ t) := fun t => (he t t.isLt).trans (dif_pos t.isLt)
    obtain ⟨f, U, hf, hU, h⟩ := key y σ e (by simp [y, Slice.length]) (by omega) re he
    obtain ⟨u, lu, ru, hu⟩ := exists_words M.lines L.fit.2.1 fun l => vals (held (f 0).1) l * vals (held (f 0).2) l
    obtain ⟨z, hz, h⟩ := h 1 1 (fun _ => u) (fun _ => ⟨lu, ru⟩) (by simpa only [joined_one] using hu)
    refine ⟨y, e, u, f 0, U, z 0, ey, by omega, re, he, hf 0, lu, ru, hu, hU, hz 0, fun j => ?_⟩
    simpa only [joined_one, fixed, ey, fix_ofFn] using h j
end Refine.MoulinLines

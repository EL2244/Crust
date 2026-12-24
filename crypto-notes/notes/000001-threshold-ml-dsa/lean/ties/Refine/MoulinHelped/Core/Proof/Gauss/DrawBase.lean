import Refine.MoulinHelped.Core.Proof.Gauss.DrawNarrow
import Refine.MoulinHelped.Core.Proof.Gauss.DrawWord
import Refine.MoulinHelped.Core.Proof.Hash.Spec
import MoulinHelped.Proof.Game.Run.TableMoulinHelped
open Common Moulin.Sampler MoulinHelped
noncomputable section
namespace Refine.Helped.Draw
open Rust hiding slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_core.gauss Shared.Games Refine.Helped.Scan
variable [X : moulin_core.Ext]

omit X in
theorem gaOf_eq {t : ℕ → Xof} {g : ℕ → MoulinHelped.Stream} (h : ∀ j < 4, (t j).Reads' (g j) 0) {d : ℕ × ℕ} (hd : d.1 ≤ 20) {i : ℕ} (hi : i < 2 ^ 16) :
    gaOf t (weights d.1 d.2) i = drawGa g d i := by
  rw [Run.drawGa_eq, gaOf, drawGaWith]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  have l : (weights d.1 d.2).length ≤ 21 := by unfold weights; split <;> simp <;> omega
  have k := (List.mem_zipIdx hx).2.1
  have m : i / 4 * (weights d.1 d.2).length ≤ i / 4 * 21 := Nat.mul_le_mul_left _ l
  have e : drawAt t (i % 4) (i / 4 * (weights d.1 d.2).length + x.2) =
      integer ((g (i % 4)).read (16 * (i / 4 * (weights d.1 d.2).length + x.2)) 16) := by
    rw [drawAt, ← integer_first, ((h _ (Nat.mod_lt _ (by decide))).past _).first (by omega), Nat.zero_add]
  rw [gaussOf, gaussWith, e, Scan.size]
omit X in
/-- Four streams that give the game's streams are unread streams of some outputs that read them. -/
theorem unread_of_opens {streams : Array hash.Stream 4#usize} {g : ℕ → MoulinHelped.Stream}
    (h : ∀ j, (hj : j < streams.val.length) → Opens streams.val[j] (g j)) :
    ∃ t, Unread streams t ∧ ∀ j < 4, (t j).Reads' (g j) 0 := by
  have l : streams.val.length = 4 := streams.property
  refine ⟨fun j => (streams.val[j]?.map (·.sponge.out)).getD 0, fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨t, e, -⟩ := h j hj
    beta_reduce; rw [List.getElem?_eq_getElem hj]; exact ⟨by rw [e]; rfl, rfl⟩
  · obtain ⟨t, e, r⟩ := h j (by omega)
    beta_reduce; rw [List.getElem?_eq_getElem (by omega), e]; exact r
/-- sample on the game's streams gives the game's draws of the Gaussian. -/
theorem sample_opens (streams : Array hash.Stream 4#usize) (law : widths.Gaussian) (count : Usize) {g : ℕ → MoulinHelped.Stream}
    (h : ∀ j, (hj : j < streams.val.length) → Opens streams.val[j] (g j)) (hd : law.draws.val ≤ 20)
    (hs : (weightsOf law).sum * 155 < 2 ^ 62) (hc : count.val ≤ 2 ^ 16) : gauss.sample streams law count ⦃ v =>
      ints (show alloc.vec.Vec I64 from v).val = (List.range count.val).map (drawGa g (chainOf law)) ⦄ := by
  obtain ⟨t, hu, hg⟩ := unread_of_opens h
  exact spec_mono (sample_spec streams law count hu hd hs) fun v hv => hv.trans (List.map_congr_left fun i hi =>
    gaOf_eq (d := chainOf law) hg hd (by have := List.mem_range.1 hi; omega))
/-- The same at the width of one party's dither. -/
theorem sample_thin (streams : Array hash.Stream 4#usize) (law : widths.Gaussian) (count : Usize) {g : ℕ → MoulinHelped.Stream} {f : ℕ}
    (h : ∀ j, (hj : j < streams.val.length) → Opens streams.val[j] (g j)) (hf : 1 ≤ f ∧ f ≤ 63)
    (hl : chainOf law ∈ [(thin f).d1, (thin f).d2]) (hc : count.val ≤ 2 ^ 16) : gauss.sample streams law count ⦃ v =>
      ints (show alloc.vec.Vec I64 from v).val = (List.range count.val).map (drawGa g (chainOf law)) ⦄ :=
  sample_opens streams law count h (thin_fits hf hl).1 (thin_fits hf hl).2 hc
/-- The 1,301 wide masks of key generation. -/
theorem sample_wideOf (streams : Array hash.Stream 4#usize) (law : widths.Gaussian) (count : Usize) {g : Fin 4 → MoulinHelped.Stream}
    (h : ∀ j, (hj : j < streams.val.length) → Opens streams.val[j] (Moulin.Engine.nth g j)) (hl : chainOf law = (13, 0))
    (hc : count.val = 1301) : gauss.sample streams law count ⦃ v => (show alloc.vec.Vec I64 from v).val.length = 1301 ∧
      (∀ x ∈ (show alloc.vec.Vec I64 from v).val, |x.val| < 2 ^ 62) ∧
      ∀ n, wideOf g n = (((ints (show alloc.vec.Vec I64 from v).val).getD n 0 : ℤ) : MoulinMajority.Twin) ⦄ := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj hl
  have fits : (weightsOf law).sum * 155 < 2 ^ 62 := by rw [weightsOf, h1, h2]; decide +kernel
  refine spec_mono (sample_opens streams law count h (by omega) fits (by omega)) fun v hv =>
    ⟨by simpa [hc] using congrArg List.length hv, fun x hx => ?_, fun n => ?_⟩
  · have : x.val ∈ ints (show alloc.vec.Vec I64 from v).val := List.mem_map_of_mem hx
    rw [hv] at this
    obtain ⟨i, hi, e⟩ := List.mem_map.1 this
    rw [← e, ← gaOf_eq (fun j _ => reads_nth _) (show (chainOf law).1 ≤ 20 by rw [hl]; decide) (by have := List.mem_range.1 hi; omega)]
    exact (gaOf_le ..).trans_lt (by exact_mod_cast fits)
  · rw [hv, hc, hl, wideOf]
    split
    · rw [List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_range]
    · rw [List.getD_eq_default _ _ (by simp; omega)]; rfl
omit X in
theorem dither_lt {f : ℕ} (hf : 1 ≤ f ∧ f ≤ 63) (g : ℕ → MoulinHelped.Stream) {d} (hd : d ∈ [(thin f).d1, (thin f).d2]) {i : ℕ} (hi : i < 2 ^ 16) :
    |drawGa g d i| < 2 ^ 62 := by
  rw [← gaOf_eq (fun j _ => reads_nth (g j)) (thin_fits hf hd).1 hi]
  exact (gaOf_le ..).trans_lt (by exact_mod_cast (thin_fits hf hd).2)
omit X in
theorem wide_law_spec : widths.WIDE_MASK ⦃ law => chainOf law = (13, 0) ⦄ := by
  unfold widths.WIDE_MASK Gaussian.levels
  exact (spec_ok _).2 rfl
end Refine.Helped.Draw

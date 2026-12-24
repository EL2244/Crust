import Refine.MoulinLines.Proof.Base
import Mathlib.Tactic.NormNum.LegendreSymbol
/-! # Words for given values, and a mixer of order 4 -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

theorem exists_words (n : ℕ) (hn : n ≤ Usize.max) (f : ℕ → Fp) :
    ∃ x : Slice U64, x.length = n ∧ Reduced x.val ∧ ∀ i < n, vals x.val i = f i := by
  have h : Fps (List.ofFn fun i : Fin n => (⟨BitVec.ofNat _ (f i).val⟩ : U64)) n f := ⟨by simp, fun i hi => by
    have hv := ZMod.val_lt (f i)
    have e : (⟨BitVec.ofNat _ (f i).val⟩ : U64).val = (f i).val :=
      (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (hv.trans (by decide)))
    rw [getElem!_pos _ i (by simpa using hi), List.getElem_ofFn]
    exact ⟨e.trans_lt hv, by rw [e]; exact ZMod.natCast_zmod_val _⟩⟩
  refine ⟨.from _ (h.1.trans_le hn), ?_⟩
  rw [Slice.length, Slice.from_val]
  exact ⟨h.1, fps_reduced h, fun i hi => fps_vals h hi⟩
theorem joined_one (x : Fin 1 → List U64) : joined 1 x = vals (x 0) := funext fun t => by simp [joined]
theorem read_nats {x : List U64} {l : List ℕ} (h : nats x = l) (hl : ∀ a ∈ l, a < P) :
    x.length = l.length ∧ Reduced x ∧ ∀ i, vals x i = l.getD i 0 := by
  subst h
  refine ⟨by simp, fun w hw => hl _ (List.mem_map_of_mem hw), fun i => ?_⟩
  rw [vals, nats, ← List.getD_map (f := fun w : U64 => w.val)]; rfl

/-- A profile with a mixer of order 4 and no attempts. -/
abbrev p4 : Profile := ⟨1, 0, 4, (0, 0), fun _ => [], 0, 0, by decide, by decide⟩
theorem mixer4 : p4.mixer = ![![1, 1, 1, 1], ![-1, 1, 1, -1], ![-1, -1, 1, 1], ![-1, 1, -1, 1]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [Profile.mixer] <;> norm_num
end Refine.MoulinLines

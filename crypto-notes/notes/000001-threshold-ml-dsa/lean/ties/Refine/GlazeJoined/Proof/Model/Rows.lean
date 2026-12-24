import Refine.GlazeJoined.Statement.Model
import Refine.GlazeJoined.Proof.Rows
/-! # The numbers of the four rows of the model -/
noncomputable section
namespace Refine.GlazeJoined.Model
open Aeneas Aeneas.Std Rust glaze_joined Classical
open _root_.Glaze.Game.Joined (Line lines)
open Glaze (roundedUp rounded units)

/-- What the claim reads of a line, and of the columns of a row. -/
def ofLine (L : Line) : List ℤ × List ℤ := let x := L.follow
  (L.record, [x.m₀, L.m₁, x.b, x.C, L.slack, x.N₁, x.level, L.D, x.halfT, x.root96, x.lift, x.scale, x.inverse, x.half])
def ofColumns (v : List ℤ) : List ℤ × List ℤ :=
  let f := follow (v[11]!) (v[12]!) (v[13]!)
  let lv := units (v[15]! * 2 ^ 64 / 1000)
  let C := units (roundedUp f.Ct 56)
  let N := (25998000 * f.b + 2 ^ 20 - 1) / 2 ^ 20
  (v ++ [f.m0, f.b, C, N, (((lv + window / 2).toNat + Moulin.P / 2) % Moulin.P : ℕ)],
    [f.m0, v[12]!, f.b, C, v[14]!, N, lv, ((Finset.Icc 1 (v[5]!.toNat - v[4]!.toNat + 1)).lcm id : ℕ), roundedUp f.t 25, roundedUp f.root 24,
      roundedUp (f.square / 2 + f.Ct) 40, rounded (f.scale * f.root) 120, f.inverse * 2 ^ 120 / f.root, (f.room + 2 ^ 72 / 10 ^ 6) / 2])
theorem agree : ∀ L ∈ lines, ∀ x ∈ allRows, x.1[0]! = L.number → ofColumns x.1 = ofLine L ∧ x.2 = [0, 0] := by decide +kernel
theorem listed : ∀ L ∈ lines, L.number < 256 ∧ ∃ x ∈ allRows, x.1.head? = some (L.number : ℤ) := by decide +kernel

theorem rows' : Rows := by
  intro L hL
  refine ⟨?_, fun r f ⟨hr, hn, hk, hv⟩ hf => ?_⟩
  · obtain ⟨h256, x, hx, e⟩ := listed L hL
    obtain ⟨o, _, h1, h2⟩ := WP.spec_imp_exists (rowsHold.1 (UScalar.ofNatCore L.number h256) ⟨1#u8, 192#u8⟩)
    obtain _ | r := o
    · exact absurd ⟨.inl (by simp), fun _ => by simp⟩ (h2.1 rfl x hx (by simpa using e))
    · obtain ⟨a, b, c⟩ := h1 r rfl
      exact ⟨r, a, by rw [b]; rfl, by rw [c]; rfl, by rw [c]; rfl⟩
  · obtain ⟨a, g⟩ := agree L hL _ hr.1 (by simp [columns, hn])
    have w : ∃ u v, ints r.core.widths.val = [u, v] := List.length_eq_two.1 (by simp)
    obtain ⟨u, v, w⟩ := w
    have z : groupSize r = 0 := by rw [groupSize, show ints r.groups.val = [0, 0] from g]; rfl
    simp only [ofColumns, ofLine, columns, w, List.cons_append, List.nil_append, List.getElem!_cons_succ, List.getElem!_cons_zero, Prod.mk.injEq,
      List.cons.injEq, and_true, Int.toNat_natCast] at a
    obtain ⟨a0, a1, am, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := a
    obtain ⟨-, c1, c2, c3⟩ := hf.check
    obtain ⟨d1, d2, d3, -⟩ := hf.widened
    refine ⟨?_, ?_, a6, by exact_mod_cast a7, ?_, ?_⟩
    · rw [record, ← a0, z, if_neg (lt_irrefl _), if_pos ⟨hk, hv⟩, columns, w]; rfl
    · rw [← a1, ← a2, ← a3, ← a4, ← a5, ← am]; rfl
    · rw [d1, d3, d2, ← a8, ← a9, ← a10]; rfl
    · rw [c1, c2, c3, ← a11, ← a12, ← a13]; rfl

end Refine.GlazeJoined.Model

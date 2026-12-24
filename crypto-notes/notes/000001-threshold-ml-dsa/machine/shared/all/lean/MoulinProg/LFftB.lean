import MoulinProg.LFftA
/-! The transform of 972 or 648 rows. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.JCode Lean.Grind Classical
variable (O : Oracle)
attribute [local instance] Semiring.natCast Ring.intCast

theorem dft_spec {y a t : Vec} {n c : Nat} {f : Nat → FP} {w : FP} (ha : IsV a (c * n) f) (hy : y.size = c * n) (ht : IsRoots t n w)
    (hn : n = 972 ∨ n = 648) (h2 : w ^ (n / 2) = -1) (h3 : w ^ (n / 3) * w ^ (n / 3) + w ^ (n / 3) + 1 = 0) (hc' : c < 2 ^ 20) :
    j_dft.Does O [n, c] [y, a, t] fun _ out => (IsL (out 0) (c * n) fun z => lsum (List.range n) fun j => w ^ (j * (z / c)) * f (c * j + z % c)) ∧
      (out 1).size = c * n := by
  have s0 : Rw a c n (At 16291530649 fun r s => dlay w (fun j => f (c * j + s)) 1 n r) := ⟨ha.size, fun r s hr hs => by
    have l := @lf_row_le c r n hr
    rw [ha.get (by omega)]
    exact ⟨Nat.le_of_lt (val_lt _), (nat_val _).trans (dlay_one w (fun j => f (c * j + s)) n r).symm⟩⟩
  have sa := ha.size
  vc_start
  vc_step 1
  vc_call lay2_spec O (h' := 2) (B' := 4 * 16291530649) s0 hy ht h2 (by omega) hc'
  have s1 := h_j_lay2
  have z1 := s1.1
  vc_call lay2_spec O (h' := 4) (B' := 7 * 16291530649) s1 sa ht h2 (by omega) hc'
  have s2 := h_j_lay2
  have z2 := s2.1
  vc_cut n = 81 * h ∧ (h = 8 ∨ h = 12) ∧ Rw y c n (At (13 * 16291530649) fun r s => dlay w (fun j => f (c * j + s)) h 81 r)
  · vc_split
    · vc_call lay2_spec O (h' := 8) (B' := 13 * 16291530649) s2 z1 ht h2 (by omega) hc'
      vc
      exact ⟨by omega, .inl (by omega), by first | exact h_j_lay2 | (subst_vars; exact h_j_lay2)⟩
    · vc_call lay3_spec O (h' := 12) (B' := 13 * 16291530649) s2 z1 ht h3 (by omega) hc'
      vc
      exact ⟨by omega, .inr (by omega), by first | exact h_j_lay3 | (subst_vars; exact h_j_lay3)⟩
  obtain ⟨u1, u2, s3⟩ := hcut
  have z3 := s3.1
  vc_call lay3_spec O (h' := 3 * h) (B' := 19 * 16291530649) s3 z2 ht h3 (by omega) hc'
  have s4 := h_j_lay3
  have z4 := s4.1
  vc_call lay3_spec O (h' := 9 * h) (B' := 25 * 16291530649) s4 z3 ht h3 (by omega) hc'
  have s5 := h_j_lay3
  have z5 := s5.1
  vc_call lay3_spec O (h' := 27 * h) (B' := 31 * 16291530649) s5 z4 ht h3 (by omega) hc'
  have s6 := h_j_lay3
  have z6 := s6.1
  vc_call lay3_spec O (h' := n) (B' := 37 * 16291530649) s6 z5 ht h3 (by omega) hc'
  have s7 := h_j_lay3
  vc
  refine ⟨⟨s7.1, Bnd.of_lt (by decide) fun z hz => ?_, fun z hz => ?_⟩, z6⟩
  · have := (s7.flat (s7.1 ▸ hz)).1; omega
  · exact (s7.flat hz).2.trans (dlay_top _ _ (row_of hz).1)
end Threshold.JPf

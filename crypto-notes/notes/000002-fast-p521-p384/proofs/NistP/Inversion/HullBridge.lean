import NistP.Inversion.HullSound

/-!
# Changing the rule in the middle of a run

After `m` steps of a first rule the state lies in the sets of a first certificate, with `|y| ≤ m`.  If each of
these finitely many sets is contained in the starting set of a second certificate for the same counter,
the second certificate takes over.
-/
namespace NistP.Inversion
namespace Cert

/-- For `|y| ≤ m` the set of `C` at phase `m` is contained in the set of `C'` at phase `0`. -/
def bridge (C C' : Cert) (m : Nat) : Bool :=
  (List.range (2 * m + 1)).all fun i =>
    (C.polyAt (C.phase m) ((i : Int) - m)).maps 1 1 1 0 0 1 (C'.polyAt (C'.phase 0) ((i : Int) - m))

/-- After `m` steps at the rate of `C` and `n` at the rate of `C'` from a start of size `M`, no state has
`|f| ≥ q` and `|g| ≥ q'`. -/
def finalAfter (C C' : Cert) (m n M q q' : Nat) : Bool :=
  C'.excludes (C'.phase n) (q * (C.A ^ m * C'.A ^ n)) (q' * (C.A ^ m * C'.A ^ n))
    (C.B ^ m * C'.B ^ n * M)

/-- STATUS: if the checker accepts two certificates, the containment after `m` steps and the end, then for odd
`0 ≤ f ≤ M` and `lo f ≤ d g ≤ hi f`, after `m` steps of the first rule and `n` of the second, `|f| < q` or
`|g| < q'`. -/
theorem bridge_sound {C C' : Cert} (hC : C.Valid) (hC' : C'.Valid) {r r' : Rule} (hr : C.Describes r)
    (hr' : C'.Describes r') {lo hi : Int} {d : Nat} (hs : C.checkStart lo hi d d = true) (hd : 0 < d)
    {m n M q q' : Nat} (hb : C.bridge C' m = true) (hM : 0 < M)
    (hx : C.finalAfter C' m n M q q' = true) {f g : Int} (hf : f % 2 = 1) (h0 : 0 ≤ f) (hfM : f ≤ M)
    (h1 : lo * f ≤ d * g) (h2 : d * g ≤ hi * f) :
    |(run (r.append m r') (start f g) (m + n)).f| < q ∨
      |(run (r.append m r') (start f g) (m + n)).g| < q' := by
  have hB : (0 : ℝ) < C.B := by exact_mod_cast (checkNumbers_sound hC.numbers).B
  have hB' : (0 : ℝ) < C'.B := by exact_mod_cast (checkNumbers_sound hC'.numbers).B
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hf' : (M : ℝ)⁻¹ * f ≤ 1 := by
    rw [inv_mul_le_iff₀ hM', mul_one]; exact_mod_cast hfM
  have hin := invariant hC hr (start f g) hf (M : ℝ)⁻¹
    (start_mem hs hd (by positivity) h0 (mul_le_of_le_one_right (by positivity) hf') h1 h2) m
  have hy : |(run r (start f g) m).y| ≤ m := by simpa [start] using run_y_abs_le r (start f g) m
  rw [abs_le] at hy
  have hb' := List.all_eq_true.1 hb ((run r (start f g) m).y + m).toNat
    (List.mem_range.2 (by omega))
  rw [show ((((run r (start f g) m).y + m).toNat : Int) - m) = (run r (start f g) m).y by omega] at hb'
  have hout := Poly.maps_sound hb' Nat.one_pos hin
  rw [run_append]
  refine not_large hC' hr' _ (run_odd r _ hf m) (t := ((C.A : ℝ) / C.B) ^ m * (M : ℝ)⁻¹)
    (by positivity) (by simpa using hout) hx ?_ ?_ <;>
    (apply le_of_eq; push_cast; rw [div_pow, div_pow]; field_simp)

end Cert
end NistP.Inversion

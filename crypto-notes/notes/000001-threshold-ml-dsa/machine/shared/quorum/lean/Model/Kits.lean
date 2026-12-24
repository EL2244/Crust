namespace MM
/-- The kits (noise and masks of a test) of a batch, its phase numbers, and the uniform values: a late coin for each phase number. -/
def nKit (_ : Nat) : Nat := 80
def nPh : Nat := 24
def nExt (_ _ : Nat) : Nat := nPh * 10
theorem le_nKit {K : Nat} (h : K ≤ 32) : K ≤ nKit K := by unfold nKit; omega
theorem nKit_le {K : Nat} : nKit K ≤ 80 := Nat.le_refl _
theorem nExt_le {K w : Nat} (_ : w ≤ 128) : nExt K w ≤ 192850 := by unfold nExt nPh; omega
end MM

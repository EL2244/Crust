import Pingo.Game.Wire.Tables.Clash

/-! # Pingo: what the table holds under a noted root

A leaf that opens to a root in any later record with no clash is the leaf that the outer layer read from its table. -/
noncomputable section
namespace Pingo.Game.Toss
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family} {L L' : Rec Γ}

/-- The table shows the nodes and leaves of party `i` that the record holds, and nothing outside the record. -/
structure Shows (B : Book Γ) (L : Rec Γ) (i : Party Γ) : Prop where
  table : ∀ p d, B.table (.other (.digest p)) = some d → L.Gave p d
  node : ∀ pid b n x y d, L.Gave (.node pid b i n x y) d → B.table (.other (.digest (.node pid b i n x y))) = some d
  leaf : ∀ pid b k salt v d, L.Gave (.leaf pid b k i salt v) d → B.table (.other (.digest (.leaf pid b k i salt v))) = some d

variable {B : Book Γ} {i : Party Γ}
theorem source_eq (hc : ¬ L'.Clash) (ho : L'.Once) (hs : L <:+ L') (hB : ∀ p d, B.table (.other (.digest p)) = some d → L.Gave p d)
    {p : Point Γ} {d : Dig} (h : B.table (.other (.digest p)) = some d) : B.source d = some p := by
  have e : ∃ p, B.table (.other (.digest p)) = some d := ⟨p, h⟩
  rw [Book.source, dif_pos e]
  exact congrArg some (((hB _ _ e.choose_spec).mono hs).inj ((hB _ _ h).mono hs) ho hc)

theorem descend_climbs (hc : ¬ L'.Clash) (ho : L'.Once) (hs : L <:+ L') (hB : Shows B L i) (pid : Dig) (b k : Serial) (p : ℕ) (r : Dig)
    (hr : L.Saw r) : ∀ (path : List Dig) (n : ℕ) (x : Dig), Rec.Climbs L' pid b i (p / 2 ^ n) x path r →
    L.Saw x ∧ B.descend pid b k i p (n + path.length) r = B.descend pid b k i p n x
  | [], n, x, h => by
    obtain rfl : x = r := h
    exact ⟨hr, rfl⟩
  | y :: l, n, x, ⟨d, hd, h⟩ => by
    rw [Nat.div_div_eq_div_mul, ← pow_succ] at h hd
    obtain ⟨held, eq⟩ := descend_climbs hc ho hs hB pid b k p r hr l (n + 1) d h
    have hd' := hd.early ho hc hs held
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm, eq]
    by_cases c : p / 2 ^ n % 2 = 0
    · rw [if_pos c] at hd'
      refine ⟨Rec.Has.saw hd' List.mem_cons_self, ?_⟩
      rw [Book.descend, source_eq hc ho hs hB.table (hB.node _ _ _ _ _ _ hd')]
      simp only [if_true, c]
    · rw [if_neg c] at hd'
      refine ⟨Rec.Has.saw hd' (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
      rw [Book.descend, source_eq hc ho hs hB.table (hB.node _ _ _ _ _ _ hd')]
      simp only [if_true, c, if_false]

/-- **Extraction.** The root of place `p` is held in the record, so a leaf that opens to it later is in the table now. -/
theorem descend_opens {Y : Layout Γ} {m : Place Γ → Roots Γ} {pid : Dig} {b k : Serial} {p : Place Γ} {v : Leaf → ℤ}
    (hB : Shows B L (Y.S p)) (hr : ∀ r, (m p).root b = some r → L.Saw r) :
    Rec.Later L fun L' => Rec.Opens L' Y m pid b k p v →
      ((m p).root b).bind (B.descend pid b k (Y.S p) (2 ^ Y.depth + k) Y.depth) = some v := by
  rintro L' hs hc ho ⟨salt, d, path, r, hd, hl, hroot, hclimb⟩
  have := descend_climbs hc ho hs hB pid b k (2 ^ Y.depth + k) r (hr r hroot) path 0 d (by simpa using hclimb)
  rw [hl, Nat.zero_add] at this
  rw [hroot, Option.bind_some, this.2, Book.descend, source_eq hc ho hs hB.table (hB.leaf _ _ _ _ _ _ (hd.early ho hc hs this.1))]
  simp only [if_true]
end Pingo.Game.Toss

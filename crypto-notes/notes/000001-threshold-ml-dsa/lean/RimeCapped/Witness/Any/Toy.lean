import RimeCapped.Witness.Any.ControlClaims
import RimeCapped.Witness.Any.Samplers
/-! # The toy is steady and short, and the corrupt parties can sign with each holder in turn -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Common Row
open RimeCapped.Wit (sure_some toy_places peak_sample small_ledgered small_holds)
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball
variable {G : Sharing}

theorem toy_room (C : One) {n : ℕ} (h : n ≤ 2) : (toy C).ρ.Ledgered ∧ 1 ≤ (toy C).ρ.T ∧ 1 ≤ (toy C).ρ.J ∧ 1 ≤ (toy C).ρ.ns ∧
    (toy C).ρ.ns ≤ (toy C).ρ.K ∧ n * (toy C).ρ.K ≤ (toy C).ρ.Qa ∧ n ≤ (toy C).ρ.Q ∧ (Books.empty : Books (toy C).ρ).Holds (n * (toy C).ρ.ns) :=
  ⟨small_ledgered (m := 256), one_le_two, le_rfl, one_le_two, le_rfl, show n * 2 ≤ 1024 by omega, show n ≤ 1024 by omega,
    small_holds (m := 256) (show n * 2 ≤ 4 by omega)⟩
theorem toy_steady (C : One) : Steady (toyDraws C) 2 where
  draws := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, rfl, rfl⟩
  tests := ⟨fun _ _ => rfl, fun _ o => ⟨trivial, peak_sample o⟩, fun _ _ => trivial, toy_places⟩
  room := toy_room C le_rfl
theorem nearest_stock (s : Pair) : nearest ((1024 : ℤ) • s) = s := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [nearest, whole] <;> omega
theorem toy_short (C : One) : Short (toyDraws C) 4 255 16368 16368 0 where
  grids := (RimeCapped.Wit.toy_short 256).grids
  piece x hx := by
    have e : (toyDraws C).piece = some <$> (((1024 : ℤ) • ·) <$> Stock.key) := (PMF.map_comp _ _ _).symm
    rw [e, sure_some] at hx
    obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    rw [nearest_stock]; exact Stock.key_short hs
  draws := (RimeCapped.Wit.toy_short 256).draws
  sizes := ⟨fun _ => size_le_iff.2 fun _ => le_rfl, show 0 + 2 * 255 + 49 * ((3 : ℕ).choose 1 * 4) < _ by norm_num,
    show 2 * (16368 + 3) + 49 * ((3 : ℕ).choose 1 * 4) + 200705 < _ by norm_num⟩
/-- The two holders sign together. -/
theorem toy_two (C : One) : ∃ S : Signers (toy C), #S.honest = 2 := by
  have c : #(C.1ᶜ) = 2 := by rw [card_compl, C.2]; rfl
  exact ⟨⟨C.1ᶜ, c⟩, (congrArg card (sdiff_eq_self_of_disjoint disjoint_compl_left)).trans c⟩
theorem toy_zero (C : One) (x : Pair) : ∃ D : Draws (toy C), Steady D 1 ∧ D.piece = pure (some x) ∧ (∀ A v, D.nonce A v = some 0) ∧
    (∀ A I v, D.finer A 0 I v = some 0) ∧ (toy C).ρ.offset = 0 :=
  ⟨{ toyDraws C with piece := pure (some x), nonce := fun _ _ => some 0, finer := fun _ _ _ _ => some 0 },
    ⟨⟨fun _ _ => rfl, fun _ _ _ _ => rfl, rfl, rfl⟩, (toy_steady C).tests, toy_room C one_le_two⟩, rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl⟩

/-- The corrupt set with one holder. -/
def alone (h : 1 ≤ G.ρ.T) (i : {i // i ∉ G.C.1}) : Signers G := ⟨insert i.1 G.C.1, by rw [card_insert_of_notMem i.2, G.C.2]; omega⟩
theorem honest_alone (h : 1 ≤ G.ρ.T) (i : {i // i ∉ G.C.1}) : (alone h i).honest = {i.1} := by
  rw [Signers.honest, alone, insert_sdiff_of_notMem _ i.2, Finset.sdiff_self]; rfl
theorem inTurn_exists (G : Sharing) (n : ℕ) (h : 1 ≤ G.ρ.T) : ∃ l : List (Signers G), InTurn l n := by
  let l := (univ : Finset {i // i ∉ G.C.1}).toList.map (alone h)
  have one (i) (hi : i ∉ G.C.1) : l.countP (i ∈ ·.1) = 1 := by
    have e (j : {i // i ∉ G.C.1}) : i ∈ (alone h j).1 ↔ j = ⟨i, hi⟩ :=
      mem_insert.trans ⟨fun k => Subtype.ext (k.resolve_right hi).symm, fun k => .inl (congrArg Subtype.val k).symm⟩
    rw [List.countP_map, List.countP_congr (q := (· == ⟨i, hi⟩)) fun j _ => by rw [comp_apply, decide_eq_true_iff, beq_iff_eq, e]]
    exact List.count_eq_one_of_mem (nodup_toList _) (mem_toList.2 (mem_univ _))
  induction n with
  | zero => exact ⟨[], nofun, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨l', a, b⟩ := ih
    refine ⟨l ++ l', fun S m => (List.mem_append.1 m).elim (fun m => ?_) (a S), fun i hi => by rw [List.countP_append, one i hi, b i hi, add_comm]⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
    rw [honest_alone, card_singleton]
end RimeCapped.Any.Wit

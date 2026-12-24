import Refine.LargeEngine.Proof.Honest.Lists
import Refine.LargeEngine.Witness.Keys
/-! # A list can be taken -/
noncomputable section
namespace Refine.LargeEngine.Proof.Lists
open Aeneas Aeneas.Std Classical Rust Refine.SeedEngine Pairs
open large_engine.base (Ring)
open large_engine.points (Terms)
open large_engine.keys (Keys)
open large_engine.list (Part)
open Common (Bytes)

theorem mapM_all {α β : Type} {f : α → Option β} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, f a = some (g a)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by simp [List.mapM_cons, h a (by simp), mapM_all (l := l) fun b hb => h b (by simp [hb])]
theorem plane_zero (ρ : Ring) (count : ℕ) :
    planeOf ρ (bitsOf ρ) count (pack (bitsOf ρ) (List.replicate count 0)) = some (List.replicate count 0) := by
  have a := unpack_pack (w := bitsOf ρ) (l := List.replicate count 0) (by simp)
  have b := unpackQ_pack (l := List.replicate count 0) (by simp)
  rw [List.length_replicate] at a b
  cases ρ
  case Q => exact b
  all_goals exact a
theorem grid_zero (ρ : Ring) (planes count : ℕ) :
    gridOf ρ (bitsOf ρ) planes count ((Grid.zero planes count).bytes ρ (bitsOf ρ)) = some (.zero planes count) := by
  have e : ∀ c, (Grid.zero planes count).shown ρ (bitsOf ρ) c = List.replicate count 0 := fun c => by simp [Grid.shown, Grid.zero, low]
  simp only [gridOf]
  rw [if_pos (by rw [grid_length]; rfl), mapM_all (g := fun _ => List.replicate count 0)]
  · refine congrArg some ?_
    simp only [Grid.ofLists, Grid.zero, List.length_map, List.length_range, Grid.mk.injEq, true_and]
    funext c i
    by_cases h : c < planes <;> by_cases h' : i < count <;> simp [List.getD_eq_getElem?_getD, h, h']
  · intro c hc
    rw [Nat.mul_comm c, Grid.bytes, Setup.flat_piece _ _ _ (fun _ _ => by simp [pack, e]) c (by simpa [Grid.zero] using hc), e, plane_zero]
theorem part_zero {t : Terms} {p : Part} (h : p.degree.val + 1 + t.f.val ≤ t.n.val) : ∃ s,
    openPart t p ((Grid.zero ((p.degree.val + 1) * coords p.ring) p.count.val).bytes p.ring (bitsOf p.ring)) =
      .ok (s, fun _ => (Grid.zero (coords p.ring) p.count.val).bytes p.ring (bitsOf p.ring)) := by
  simp only [openPart]
  rw [if_neg (by omega), grid_zero, orElse, Except.map]
  refine ⟨_, congrArg Except.ok (Prod.ext rfl (funext fun j => ?_))⟩
  dsimp only
  congr 1
  split <;> simp only [Grid.rows, Grid.zero, Mat.times, mul_zero, Finset.sum_const_zero]
theorem open_zero {t : Terms} {p : Part} (h : p.degree.val + 1 + t.f.val ≤ t.n.val) : ∃ b s, b.length = handedBytes [p] ∧
    openParts t [p] b = .ok ([s], fun _ => (Grid.zero (coords p.ring) p.count.val).bytes p.ring (bitsOf p.ring) ++ []) := by
  obtain ⟨s, hs⟩ := part_zero h
  have len : ((Grid.zero ((p.degree.val + 1) * coords p.ring) p.count.val).bytes p.ring (bitsOf p.ring)).length =
      (p.degree.val + 1) * partBytes p := by rw [grid_length, partBytes, ← Nat.mul_assoc]; rfl
  refine ⟨_, s, len.trans (by simp [handedBytes]), ?_⟩
  simp only [openParts]
  rw [List.take_of_length_le len.le, hs]
  rfl

/-- Keys that are zero. -/
def plainKeys (t : Terms) (j : ℕ) : Keys :=
  ⟨t, [0#usize, 1#usize, 2#usize, 3#usize, 4#usize, 5#usize, 6#usize].getD j 0#usize, Array.repeat 64#usize 0#u8, Array.repeat 64#usize 0#u8,
    ⟨(Array.repeat 7#usize (Array.repeat 32#usize 0#u8)).to_slice⟩, alloc.vec.Vec.new _⟩
theorem plain_me (t : Terms) {j : ℕ} (h : j < 7) : (plainKeys t j).me.val = j := by interval_cases j <;> rfl
theorem plain_pair (t : Terms) (j : ℕ) {l : ℕ} (h : l < 7) : pairAt (plainKeys t j) l = pairAt (plainKeys t 0) 0 := by
  interval_cases l <;> rfl

theorem listMet : ListMet := by
  intro w ρ
  have : Fact Words64 := ⟨w⟩
  obtain ⟨t, -, L, V, -⟩ := Witness.terms_met
  obtain ⟨d, hd⟩ := Witness.data_met ρ
  obtain ⟨b, s, len, hs⟩ := open_zero (t := t) (p := ⟨ρ, 8#usize, 1#usize⟩) (by simp [L.1, L.2.1])
  have A : Matched t (plainKeys t) := fun j hj => ⟨rfl, plain_me t (L.1 ▸ hj), fun l hl => by
    rw [plain_pair t j (L.1 ▸ hl), plain_pair t l (L.1 ▸ hj)]⟩
  refine ⟨t, plainKeys t, ⟨ρ, 8#usize, 1#usize⟩, fun _ => d, fun _ => .zero (coords ρ) 8, [s], L, A, rfl, by simp, by simp [PartsOk], by simp,
    fun ν => ?_⟩
  obtain ⟨r, h1, h2⟩ := listPasses t _ ν _ _ _ (fun _ => [some (ρ, .zero (coords ρ) 8)]) V A len hs fun _ _ => rfl
  rw [L.1] at h1 h2
  refine ⟨r, h1, fun v hv => ⟨⟨V, ?_, ?_, .inl rfl, .inl L.2.2.2⟩, .cons hd .nil, ?_, (h2 v hv).2⟩⟩
  · rw [plain_me t hv]; exact L.1 ▸ hv
  · exact L.1.symm
  · cases ρ <;> simp [Light, Vector.grid, Grid.zero, coords]

end Refine.LargeEngine.Proof.Lists

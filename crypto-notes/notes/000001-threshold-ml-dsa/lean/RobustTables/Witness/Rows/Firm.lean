import RobustTables.Statement.Claims
import MoulinTables.Witness.Sampled
import MoulinTables.Witness.Wire.Rings

/-! # The premises are met among 4 and among 25 holders

Each batch has 36 attempts, 128 kits and 36 coins. The bits of its number name its preparers, so each set of `2f + 1` or more holders prepares infinitely many
batches. The panels of an attempt follow from the preparers and from its index in the batch. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (bits Picked)
open MoulinTables.Wire.Witness (AsInText rings_exist)

namespace Rows
variable {N : ℕ}
/-- The rank of `j` among the members of `S`, from 0. -/
def rank (S : Finset (Fin N)) (j : Fin N) : ℕ := #{l ∈ S | l < j}
/-- The members of `S` with the ranks `y, y + 1, …, y + t - 1` modulo the size of `S`. -/
def panel (S : Finset (Fin N)) (y t : ℕ) : Finset (Fin N) := {j ∈ S | ∃ k < t, rank S j = (y + k) % #S}
theorem image_rank (S : Finset (Fin N)) : Set.InjOn (rank S) S ∧ S.image (rank S) = range #S := by
  have lt {i j : Fin N} (hi : i ∈ S) (h : i < j) : rank S i < rank S j :=
    card_lt_card ⟨fun l hl => mem_filter.2 ⟨(mem_filter.1 hl).1, (mem_filter.1 hl).2.trans h⟩,
      fun e => lt_irrefl i (mem_filter.1 (e (mem_filter.2 ⟨hi, h⟩))).2⟩
  have inj : Set.InjOn (rank S) S := fun i hi j hj e => by
    rcases lt_trichotomy i j with h | h | h
    exacts [absurd e (lt hi h).ne, h, absurd e (lt hj h).ne']
  refine ⟨inj, eq_of_subset_of_card_le (fun n hn => ?_) (by rw [card_range, card_image_of_injOn inj])⟩
  obtain ⟨j, hj, rfl⟩ := mem_image.1 hn
  exact mem_range.2 (card_lt_card ⟨filter_subset _ _, fun e => lt_irrefl j (mem_filter.1 (e hj)).2⟩)
theorem card_panel (S : Finset (Fin N)) (y : ℕ) {t : ℕ} (h : t ≤ #S) : #(panel S y t) = t := by
  obtain ⟨inj, onto⟩ := image_rank S
  have e : (panel S y t).image (rank S) = (range t).image fun k => (y + k) % #S := by
    ext n
    simp only [mem_image, panel, mem_filter, mem_range]
    refine ⟨fun ⟨j, ⟨_, k, hk, e⟩, e'⟩ => ⟨k, hk, e.symm.trans e'⟩, fun ⟨k, hk, e⟩ => ?_⟩
    obtain ⟨j, hj, e'⟩ := mem_image.1 (onto ▸ mem_range.2 (Nat.mod_lt (y + k) (by omega)) : (y + k) % #S ∈ S.image (rank S))
    exact ⟨j, ⟨hj, k, hk, e'⟩, e'.trans e⟩
  rw [← card_image_of_injOn (s := panel S y t) (inj.mono (coe_subset.2 (filter_subset _ _))), e, card_image_of_injOn, card_range]
  intro a ha b hb e
  exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' y e) ((mem_range.1 ha).trans_le h) ((mem_range.1 hb).trans_le h)
theorem panel_mono (S : Finset (Fin N)) (y : ℕ) {t u : ℕ} (h : t ≤ u) : panel S y t ⊆ panel S y u := fun _ hj =>
  let ⟨a, k, hk, e⟩ := mem_filter.1 hj; mem_filter.2 ⟨a, k, hk.trans_le h, e⟩

/-- The preparers of batch `b`: the holders whose bit is set in `b`, or all holders if these are fewer than `T`. -/
def crew (N T b : ℕ) : Finset (Fin N) := let S : Finset (Fin N) := {j | b.testBit j}; if T ≤ #S then S else univ
theorem le_crew {T : ℕ} (h : T ≤ N) (b : ℕ) : T ≤ #(crew N T b) := by
  unfold crew; dsimp only; split_ifs with e
  exacts [e, by simpa using h]
theorem exists_bits (g : ℕ → Bool) (n : ℕ) : ∃ c < 2 ^ n, ∀ j < n, c.testBit j = g j := by
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc, e⟩ := ih
    refine ⟨2 ^ n * (g n).toNat + c, by have := Bool.toNat_le (g n); rw [pow_succ]; nlinarith, fun j hj => ?_⟩
    rw [Nat.testBit_two_pow_mul_add _ hc]
    split_ifs with h
    · exact e j h
    · obtain rfl : j = n := by omega
      cases g j <;> simp
theorem crew_often {T : ℕ} {S : Finset (Fin N)} (h : T ≤ #S) : {b | crew N T b = S}.Infinite := by
  obtain ⟨c, hc, e⟩ := exists_bits (fun j => decide (∃ i ∈ S, i.val = j)) N
  refine Set.infinite_of_injective_forall_mem (f := fun k => 2 ^ N * k + c) (fun a b h => by simpa using h) fun k => ?_
  have : ({j | (2 ^ N * k + c).testBit j} : Finset (Fin N)) = S := by
    ext j; simp [Nat.testBit_two_pow_mul_add _ hc, e j j.2, Fin.val_inj]
  simp only [Set.mem_ofPred_eq, crew, this, if_pos h]

/-- The items of batch `b`. -/
def items (b : Name) : List Item :=
  (List.range' (36 * b) 36).map .attempt ++ (List.range' (128 * b) 128).map .kit ++ (List.range' (36 * b) 36).map .coin
/-- The batch of an item. -/
def batch : Item → Name | .attempt a => a / 36 | .kit κ => κ / 128 | .coin n => n / 36
theorem items_ok (b : Name) : (items b).Nodup ∧ ∀ y, y ∈ items b ↔ batch y = b := by
  have e (a b : ℕ) : (36 * b ≤ a ∧ a < 36 * b + 36 ↔ a / 36 = b) ∧ (128 * b ≤ a ∧ a < 128 * b + 128 ↔ a / 128 = b) := by omega
  refine ⟨?_, fun y => by cases y <;> simp [items, batch, List.mem_range'_1, e]⟩
  have one {g : Name → Item} (h : Injective g) (s n) : ((List.range' s n).map g).Nodup := (List.nodup_range' (step := 1)).map h
  refine ((one (fun _ _ => Item.attempt.inj) _ _).append (one (fun _ _ => Item.kit.inj) _ _) ?_).append (one (fun _ _ => Item.coin.inj) _ _) ?_ <;>
    intro y <;> cases y <;> simp

/-- The profile among `3f + 1` holders, with panels of `T₁` and `T₂`, the deviations `σ` and Moulin's ranking. -/
def row (f T₁ T₂ : ℕ) (σ : ℝ × ℝ) : Profile where
  N := 3 * f + 1
  f := f
  T := 2 * f + 1
  T₁ := T₁
  T₂ := T₂
  seeds := (3 * f + 1).choose f - 1
  preparers := univ
  wide a _ := panel (crew _ (2 * f + 1) (a / 36)) (a % 36) T₁
  narrow a _ := panel (crew _ (2 * f + 1) (a / 36)) (a % 36) T₂
  dev := σ
  rank := Moulin.ranked
/-- What the profile adds, on the rings `R` and with `r` digits. -/
def firm {f T₁ T₂ : ℕ} {σ : ℝ × ℝ} (R : Rings (row f T₁ T₂ σ)) (r : ℕ) : Firm (row f T₁ T₂ σ) where
  R := R
  F := GaloisField q 11
  finF := Fintype.ofFinite _
  emb := algebraMap _ _
  batch := batch
  items := items
  crew := crew _ (2 * f + 1)
  digits := r
end Rows
open Rows

/-- A layout that proofs/frazil-robust.md admits, within the caps on a batch of specs/frazil-robust.md: a field of `q^11` elements, batches of 36 attempts, 128
kits and 36 coins, infinitely many batches for each set of `T` or more
holders, and panels by ranks from the index of the attempt on. -/
structure Laid {p : Profile} (X : Firm p) : Prop where
  field : Fintype.card X.F = q ^ 11
  items : ∀ b, X.items b =
    (List.range' (36 * b) 36).map .attempt ++ (List.range' (128 * b) 128).map .kit ++ (List.range' (36 * b) 36).map .coin
  often : ∀ S : Finset p.Party, p.T ≤ #S → {b | X.crew b = S}.Infinite
  panels : ∀ a i k, p.wide a i = panel (X.makers (.attempt a)) (a % 36) p.T₁ ∧ p.narrow a k = panel (X.makers (.attempt a)) (a % 36) p.T₂
theorem Laid.attempts {p : Profile} {X : Firm p} (h : Laid X) (b : Name) : X.attempts b = List.range' (36 * b) 36 := by
  simp [Firm.attempts, h.items, List.filterMap_append, List.filterMap_map]

/-- All that the rows meet. The chains are those that the rule of proofs/serac-keys.md picks for the least widths. -/
structure Met (p : Profile) (d : MoulinTables.Chains) (X : Firm p) : Prop where
  seeds : p.seeds + 1 = p.N.choose p.f
  rank : p.rank = Moulin.ranked
  fit : ChainsFit d
  dev : p.dev = devs 17 d
  picked : Picked (2 ^ 17 * √((Row.three.smooth₁ + 32 * 1183 ^ 2) / (p.T₁ - p.f : ℕ))) d.first ∧
    Picked (2 ^ 16 * √((Row.three.smooth₂ + 1200 ^ 2) / (p.T₂ - p.f : ℕ))) d.second
  ok : X.Ok (bits 256)
  rings : AsInText X.R 256 (p.f + 1)
  laid : Laid X
  sets : ∀ C : Finset p.Party, #C ≤ p.f → ∃ C', X.Fine C C' (bits 256)

theorem Rows.met {f T₁ T₂ : ℕ} (r : ℕ) (hf : f ≤ 8) (hs : (3 * f + 1).choose f ≤ 5200300) (h₁ : f + 1 ≤ T₁) (h₂ : T₁ ≤ T₂) (h₃ : T₂ ≤ 2 * f + 1) :
    ∃ (d : MoulinTables.Chains) (R : Rings (row f T₁ T₂ (devs 17 d))), Met _ d (firm R r) := by
  obtain ⟨d, fit, x, y⟩ := MoulinTables.chainsExist .three (T₁ - f) (T₂ - f) (by omega) (by omega) (by omega) (by omega)
  have s := Sampled.smooth_pos .three
  have u := MoulinTables.Witness.wide_enough (n := 17) (by omega) (by linarith [s.1]) x.2.2.1
  have v := MoulinTables.Witness.wide_enough (n := 16) (by omega) (by linarith [s.2]) y.2.2.1
  have pos : 0 < (3 * f + 1).choose f := Nat.choose_pos (by omega)
  have big (b) : 2 * f + 1 ≤ #(crew (3 * f + 1) (2 * f + 1) b) := le_crew (by omega) b
  obtain ⟨R, hR, text⟩ := rings_exist (row f T₁ T₂ (devs 17 d)) 8 256 f (by decide) le_rfl le_rfl (show 2 * f + 1 ≤ 256 by omega)
    (show 3 * f + 1 ≤ 256 by omega) (show 3 * f + 1 + (f + 1) ≤ 2 ^ 8 by omega)
  have ok : (firm R r).Ok (bits 256) :=
    { profile := ⟨by simp [row]; omega, ⟨show 3 * f + 1 ≤ 256 by omega, show _ - 1 + 1 ≤ _ by omega, h₁, h₁.trans h₂⟩,
        fun _ => ⟨fun _ => card_panel _ _ (h₂.trans (h₃.trans (big _))), fun _ => card_panel _ _ (h₃.trans (big _))⟩, ⟨u.1, v.1, u.2, v.2⟩,
        Honest.ranked_injective⟩
      holders := ⟨rfl, rfl, rfl⟩, rings := hR, salts := le_rfl, items := items_ok, crews := big
      panels := fun _ => ⟨fun _ => rfl, fun _ => rfl, union_subset (filter_subset _ _) (filter_subset _ _)⟩
      nested := fun _ => .inl (panel_mono _ _ h₂) }
  refine ⟨d, R, Nat.sub_add_cancel pos, rfl, fit, rfl, ⟨x, y⟩, ok, text, ⟨?_, fun _ => rfl, fun _ => crew_often, fun _ _ _ => ⟨rfl, rfl⟩⟩, fun C hC => ?_⟩
  · exact Nat.card_eq_fintype_card.symm.trans (GaloisField.card q 11 (by norm_num))
  · obtain ⟨C', a, -, b⟩ := exists_subsuperset_card_eq (subset_univ C) hC ((show f ≤ 3 * f + 1 by omega).trans_eq (card_fin _).symm)
    exact ⟨C', ok, a, b⟩

/-- **The premises are met** among 4 holders beside 1 (panels of 2 and 3, 11 digits) and among 25 beside 8 (panels of 12 and 17, 12 digits). -/
theorem premises_met : ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)],
    ∃ (p : Profile) (d : MoulinTables.Chains) (X : Firm p), (p.N, p.f, p.T₁, p.T₂, X.digits) = x ∧ Met p d X := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  obtain ⟨d, R, h⟩ := Rows.met (f := 1) (T₁ := 2) (T₂ := 3) 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨d', R', h'⟩ := Rows.met (f := 8) (T₁ := 12) (T₂ := 17) 12 (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
  exact ⟨⟨_, d, _, rfl, h⟩, _, d', _, rfl, h'⟩

end RobustTables.Witness

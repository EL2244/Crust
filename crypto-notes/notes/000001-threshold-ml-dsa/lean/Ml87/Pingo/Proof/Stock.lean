import Ml87.Pingo.Statement.Stock
import Ml87.Pingo.Proof.Rows
import Ml87.Pingo.Proof.Base.Ramp.Cover
import Ml87.Pingo.Proof.Base.Scores.Twist.Main
import Ml87.Glaze.JointTest.Proof.Ends
/-! # Stock pieces, lists and coverings -/
noncomputable section
namespace Ml87.Pingo.Proof
open Classical Finset Function _root_.Pingo
open Common Coin Game
open JointTest hiding Ends
open scoped ENNReal

theorem bound_mono (ρ : Row) (a s q m : ℕ) {R α x y : ℝ} (R0 : 0 ≤ R) (h2 : 2 ≤ α) (x0 : 0 ≤ x) (e : x ≤ y) :
    bound ρ a s q m R α x ≤ bound ρ a s q m R α y := by
  have c0 : (0 : ℝ) ≤ (q + 2 ^ 27 * m + 4) ^ 2 / 2 ^ 513 := div_nonneg (sq_nonneg _) (pow_nonneg zero_le_two _)
  refine add_le_add_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg R0 (add_nonneg x0 c0))
    (mul_le_mul_of_nonneg_left (add_le_add_left e _) R0) ?_) (Real.exp_pos _).le) _
  rw [sub_nonneg, div_le_one (by linarith)]; linarith
theorem rate_pos {x : ℝ≥0∞} {R : ℝ} (rate : x.toReal * R = 1) : 0 < R :=
  (mul_pos_iff_of_pos_left (ENNReal.toReal_nonneg.lt_of_ne fun z => by simp [← z] at rate)).1 (rate ▸ one_pos)
/-- From `Core` to an ending, given the sums of rests and a bound on key-only forgery. -/
theorem ends_of (core : Core) [Nonempty Scores.KeptWords] {ρ : Row} {b : ℕ} {X : Type} {C : Finset (Fin ρ.N)}
    {o : Handed (design ρ b X)} {listed : Team (design ρ b X) → Prop} {deal : PMF (Dealt (design ρ b X) × Pair)} {last}
    (row : (ρ, b) ∈ rows) (few : #C ≤ ρ.f)
    (sums : ∀ d ∈ deal.support, ∀ A, listed A → ∑ i ∈ A.1 \ C, (d.1.2 i A.1).pair = JointTest.real d.2 + o.rests (o.seen d.1) A)
    (key : ∀ B, keyOnly (deal.map fun d => (o.seen d.1, d.2)) B ≤ last B) : Ends C o listed deal last := by
  intro a s q m pass R α A all rate ha h2 h28 calls
  exact (core (design ρ b X) C o listed a s q m deal pass R α A row few Scores.printedHolds.2
    (fun d hd ok A hA => ⟨sums d hd A hA, fun i hi => all d hd ok A hA i (mem_sdiff.1 hi).1⟩) rate ha h2 h28 calls).trans
    (bound_mono ρ a s q m (rate_pos rate).le h2 ENNReal.toReal_nonneg (key _))
theorem endsInStock_of (core : Core) [Nonempty Scores.KeptWords] {ρ : Row} {b : ℕ}
    {C : Finset (Fin ρ.N)} {listed : Team (design ρ b Unit) → Prop} {deal : PMF (Dealt (design ρ b Unit) × Pair)} {plant}
    (row : (ρ, b) ∈ rows) (few : #C ≤ ρ.f)
    (sums : ∀ d ∈ deal.support, ∀ A, listed A → ∑ i ∈ A.1, (d.1.2 i A.1).pair = JointTest.real d.2)
    (same : ∀ D, decides (deal.map fun d => ((ownParts (design ρ b Unit) C).seen d.1, d.2)) D = World.rom.mlwe87 (plant D)) :
    EndsInStock ρ b C listed deal plant := by
  unfold EndsInStock
  refine ends_of (o := ownParts (design ρ b Unit) C) core row few (fun d hd A hA => sum_honest A.1 C d.1.2 _ (fun o => (o A.1).pair) (sums d hd A hA)) fun B => ?_
  have e := (JointTest.Proof.ends _ B).1 (deal.map fun d => ((ownParts (design ρ b Unit) C).seen d.1, d.2))
  rw [same, PMF.map_comp] at e
  exact e

theorem pieces_same [Nonempty Scores.KeptWords] {ρ : Row} {b : ℕ} (K : Pieces ρ.N) (C : Finset (Fin ρ.N)) (x : K.ι)
    (apart : Disjoint (K.holders x) C) (D) : decides (K.deal.map fun d => ((ownParts (design ρ b Unit) C).seen d.1, d.2)) D =
      World.rom.mlwe87 (planting K C x D) := by
  let seen (s : K.ι → Pair) (i : Fin ρ.N) := if i ∈ C then K.part s i else fun _ => ⟨0, 0, 0⟩
  refine Eq.trans (congrArg (decides · D) ?_) ((decides_map _ seen D).trans
    ((JointTest.Proof.ends _ fun _ _ => pure ([], ⟨[], 0, fun _ => false⟩)).2 ((update · x 0) <$> indep fun _ : K.ι => Stock.key) Stock.key
      (∑ u, · u) fun s => D (seen s)))
  have same (s b) : seen (update s x b) = seen s := funext fun i => by
    simp only [seen]; split_ifs with hi
    exacts [part_update K s (disjoint_right.1 apart hi) b, rfl]
  exact (PMF.map_comp _ _ _).trans (planted Stock.key x seen same)
theorem onPieces_of (core : Core) : OnPieces := by
  intro _ ρ b K C listed x row few meet apart
  refine endsInStock_of core row few (fun d hd A hA => ?_) (pieces_same K C x apart)
  obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hd
  exact sum_pairs K s A.1 fun u => meet u A hA

open Ramp Ramp.Proof in
theorem cover_same [Nonempty Scores.KeptWords] {ρ : Row} {b : ℕ} (K : Ramp.Cover ρ.N) (C : Finset (Fin ρ.N)) (x : _ → K.ι) (hx : ∀ c, C ⊆ K.lack (x c) c) (D) :
    decides (K.deal.map fun d => ((ownParts (design ρ b Unit) C).seen d.1, d.2)) D = World.rom.mlwe87 (K.planting C x D) := by
  let seen (s : K.Values) (i : Fin ρ.N) := if i ∈ C then K.store s i else fun _ => ⟨0, 0, 0⟩
  refine Eq.trans (congrArg (decides · D) ?_) ((decides_map _ seen D).trans
    ((JointTest.Proof.ends _ fun _ _ => pure ([], ⟨[], 0, fun _ => false⟩)).2
      ((fun (s : K.Values) u c => if u = x c then 0 else s u c) <$> K.draw) Stock.key (fun s : K.Values => parts (∑ u, s u))
      fun s => D (seen s)))
  refine Eq.trans (PMF.map_comp _ _ _ : _ = K.draw.map fun s => (seen s, parts (∑ u, s u)))
    (ext_mean fun g : (Fin ρ.N → Finset (Fin ρ.N) → Part) × Pair → ℝ≥0∞ => ?_)
  simp only [mean_map, mean_map', mean_bind', mean_pure', mean_key]
  rw [resample K x]
  refine mean_congr _ fun s _ => mean_congr _ fun b _ => congrArg g (Prod.ext (funext fun i => ?_) ?_)
  · show (if i ∈ C then _ else _) = if i ∈ C then _ else _
    split_ifs with hi
    · refine store_congr K fun u c hu => ?_
      have : u ≠ x c := fun e => hu (e ▸ hx c hi)
      rw [if_neg this, if_neg this]
    · rfl
  · refine congrArg parts (?_ : _ = b + ∑ u, fun c => if u = x c then 0 else s u c)
    funext c
    simp only [Finset.sum_apply, Pi.add_apply]
    rw [← add_sum_erase _ _ (mem_univ (x c)), ← add_sum_erase _ _ (mem_univ (x c)), if_pos rfl, if_pos rfl, zero_add]
    exact congrArg _ (sum_congr rfl fun u hu => by rw [if_neg (ne_of_mem_erase hu), if_neg (ne_of_mem_erase hu)])
open Ramp Ramp.Proof in
theorem onCover_of (core : Core) : OnCover := by
  intro _ ρ b K C listed x row few small hx
  refine endsInStock_of core row few (fun d hd A _ => ?_) (cover_same K C x hx)
  obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hd
  exact cover_rests K s fun u => (small u).trans_eq A.2.symm

theorem onList_of (core : Core) {x : Row × ℕ} (row : x ∈ rows) {H : Finset (Finset (Fin x.1.N))} (hides : Lists.Hides x.1.f H) : OnList x.1 x.2 H := by
  intro _ shape C few K
  refine ⟨?_, fun u apart => onPieces_of core x.1 x.2 K C _ u row few (fun v A hA => hA v.1 v.2) apart⟩
  obtain ⟨u, hu, apart⟩ := hides C few
  exact ⟨⟨u, hu⟩, apart⟩
theorem onTeams_of (core : Core) (teams : Lists.Teams) : OnTeams := fun _ row g team ok => onList_of core row (teams _ _ g team ok).1
theorem onPairs_of (core : Core) (pairs : Lists.Pairs) : OnPairs := fun x row pair tri ok =>
  onList_of core row (pairs _ _ pair tri (sized (r := x.1) (b := x.2) row).corrupt.1 ok).2.1
open Rime.Turns.Covers in
theorem onPlanes_of (core : Core) : OnPlanes :=
  ⟨onList_of core (x := rows[0]) (List.getElem_mem _) (show Lists.Hides 2 (four.image compl) by unfold Lists.Hides; decide +kernel),
    onList_of core (x := rows[1]) (List.getElem_mem _) (show Lists.Hides 2 (fano.image compl) by unfold Lists.Hides; decide +kernel),
    onList_of core (x := rows[2]) (List.getElem_mem _) (show Lists.Hides 2 (affine.image compl) by unfold Lists.Hides; decide +kernel)⟩

/-- The listed sets of a covering. -/
def listedAt (N : ℕ) (u : Fin (masks N).length) : Finset (Fin N) := {i | (masks N)[u].testBit i}
theorem of_bits {N : ℕ} (l : List (Fin N)) (h : (masks N).any fun m => (l.map Fin.val).all m.testBit) : ∃ u, l.toFinset ⊆ listedAt N u := by
  obtain ⟨m, hm, h⟩ := List.any_eq_true.1 h
  obtain ⟨u, rfl⟩ := List.mem_iff_get.1 hm
  exact ⟨u, fun i hi => mem_filter.2 ⟨mem_univ _, List.all_eq_true.1 h _ (List.mem_map_of_mem (List.mem_toFinset.1 hi))⟩⟩
theorem ten : ∀ a < 10, ∀ b < 10, ∀ c < 10, (masks 10).any fun m => [a, b, c].all m.testBit := by decide +kernel
theorem thirteen : ∀ a < 13, ∀ b < 13, ∀ c < 13, ∀ d < 13, (masks 13).any fun m => [a, b, c, d].all m.testBit := by decide +kernel
theorem lists {r : Row × ℕ} (row : r ∈ rows) (cover : r.1.key = .covering) :
    (∀ u, #(listedAt r.1.N u) < r.1.active) ∧ ∀ C, #C ≤ r.1.f → ∃ u, C ⊆ listedAt r.1.N u := by
  have two : ∀ r ∈ rows, r.1.key = .covering → r.1.N = 10 ∧ r.1.f = 3 ∧ r.1.active = 7 ∨ r.1.N = 13 ∧ r.1.f = 4 ∧ r.1.active = 9 := by decide
  have := two r row cover
  generalize r.1.N = N, r.1.f = f, r.1.active = T at this ⊢
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := this <;> refine ⟨by decide +kernel, fun C hC => ?_⟩ <;>
    obtain ⟨C', sub, -, hC'⟩ := exists_subsuperset_card_eq (subset_univ C) hC (by simp) <;>
    suffices ∃ u, C' ⊆ listedAt _ u from this.imp fun _ h => sub.trans h
  · obtain ⟨a, b, c, -, -, -, rfl⟩ := card_eq_three.1 hC'
    simpa using of_bits [a, b, c] (ten a a.2 b b.2 c c.2)
  · obtain ⟨d, C, -, rfl, h3⟩ := card_eq_succ.1 hC'
    obtain ⟨a, b, c, -, -, -, rfl⟩ := card_eq_three.1 h3
    simpa using of_bits [d, a, b, c] (thirteen d d.2 a a.2 b b.2 c c.2)
theorem onCoverings_of (core : Core) : OnCoverings := by
  intro _ r row cover turn shape C few K
  obtain ⟨small, covers⟩ := lists row cover
  refine ⟨?_, fun x hx => onCover_of core r.1 r.2 K C _ x row few small hx⟩
  choose x hx using fun c => covers (C.map (K.turn c).symm.toEmbedding) ((card_map _).trans_le few)
  exact ⟨x, fun c i hi => mem_map_equiv.2 (hx c (mem_map_of_mem _ hi))⟩
end Ml87.Pingo.Proof

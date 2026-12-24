import RobustTools.Statement.Keys
import SeedEngine.Proof.SharingTools
import SeedEngine.Proof.PadsTable
/-! Hidden families, keys as wires, and points as values. -/
noncomputable section
namespace RobustTools
open Finset Function Classical Common Polynomial
open SeedEngine (Points Sets Slots)
open SeedEngine.Points (Shares)
open scoped ENNReal

/-! ## Families -/
section Families
variable {H A : Type} {f : ℕ}

@[simp] theorem mem_holding [Fintype H] {D : Finset H} {U : Sets H f} : U ∈ holding f D ↔ D ⊆ U.1 := by simp [holding]
@[simp] theorem mem_missing [Fintype H] {B : Finset H} {U : Sets H f} : U ∈ missing f B ↔ Disjoint U.1 B := by simp [missing]
theorem only_mem [Zero A] {F : Finset (Sets H f)} (p : Sets H f → A) {U} (h : U ∈ F) : only F p U = p U := if_pos h
theorem only_notMem [Zero A] {F : Finset (Sets H f)} (p : Sets H f → A) {U} (h : U ∉ F) : only F p U = 0 := if_neg h
theorem only_add [AddZeroClass A] (F : Finset (Sets H f)) (p p' : Sets H f → A) : only F (p + p') = only F p + only F p' :=
  funext fun U => by by_cases h : U ∈ F <;> simp [only, h]
theorem only_zero [Zero A] (F : Finset (Sets H f)) : only F (0 : Sets H f → A) = 0 := funext fun U => by simp [only]
theorem only_add_compl [Fintype H] [AddZeroClass A] (F : Finset (Sets H f)) (p : Sets H f → A) : only F p + only Fᶜ p = p :=
  funext fun U => by by_cases h : U ∈ F <;> simp [only, h]
theorem sum_only [Fintype H] [AddCommMonoid A] (F : Finset (Sets H f)) (p : Sets H f → A) : ∑ U, only F p U = ∑ U ∈ F, p U := by
  simp [only]

/-- A set between `D` and `W` of a given size. -/
theorem exists_between {D W : Finset H} (h : D ⊆ W) (h1 : #D ≤ f) (h2 : f ≤ #W) : ∃ U : Sets H f, D ⊆ U.1 ∧ U.1 ⊆ W := by
  obtain ⟨U, a, b, c⟩ := exists_subsuperset_card_eq h h1 h2
  exact ⟨⟨U, c⟩, a, b⟩

/-- A hidden family has a set without a given honest holder. -/
theorem Hides.exists_without {C : Finset H} {F : Finset (Sets H f)} (h : Hides C F) {j : H} (hj : j ∉ C) : ∃ U ∈ F, j ∉ U.1 := by
  obtain ⟨hC, -, W, hW, hc, hF⟩ := h
  obtain ⟨U, a, b⟩ := exists_between (f := f) (W := W.erase j) (subset_erase.2 ⟨hW, hj⟩) hC
    (by have := pred_card_le_card_erase (s := W) (a := j); omega)
  exact ⟨U, hF U a (b.trans (erase_subset _ _)), fun k => notMem_erase j W (b k)⟩
end Families

/-! ## Points on one polynomial -/
namespace Lies
variable {H R : Type} [CommRing R] {π : Points H R} {S S' : Set H} {d d' f : ℕ} {y y' : H → R}

theorem of_shares {a v : R} (h : π.Shares a S d y v) : Lies π S d y := let ⟨g, h1, _, h3⟩ := h; ⟨g, h1, h3⟩
theorem shares (h : Lies π S d y) (a : R) : ∃ v, π.Shares a S d y v := let ⟨g, h1, h3⟩ := h; ⟨_, g, h1, rfl, h3⟩
theorem sharesAt (h : Lies π S d y) {j : H} (hj : j ∈ S) : π.Shares (π.x j) S d y (y j) := let ⟨g, h1, h3⟩ := h; ⟨g, h1, h3 j hj, h3⟩
theorem congr (h : Lies π S d y) (e : ∀ l ∈ S, y l = y' l) : Lies π S d y' :=
  let ⟨g, h1, h3⟩ := h; ⟨g, h1, fun l hl => (h3 l hl).trans (e l hl)⟩
theorem mono (h : Lies π S d y) (hd : d ≤ d') : Lies π S d' y := let ⟨g, h1, h3⟩ := h; ⟨g, h1.trans hd, h3⟩
theorem subset (h : Lies π S d y) (hS : S' ⊆ S) : Lies π S' d y := let ⟨g, h1, h3⟩ := h; ⟨g, h1, fun l hl => h3 l (hS hl)⟩
theorem const (π : Points H R) (S : Set H) (d : ℕ) (c : R) : Lies π S d fun _ => c := of_shares (Shares.const π 0 S d c)
theorem add (h : Lies π S d y) (h' : Lies π S d y') : Lies π S d fun l => y l + y' l :=
  let ⟨_, a⟩ := h.shares 0; let ⟨_, b⟩ := h'.shares 0; of_shares (a.add b)
theorem sub (h : Lies π S d y) (h' : Lies π S d y') : Lies π S d fun l => y l - y' l :=
  let ⟨_, a⟩ := h.shares 0; let ⟨_, b⟩ := h'.shares 0; of_shares (a.sub b)
theorem const_mul (c : R) (h : Lies π S d y) : Lies π S d fun l => c * y l := let ⟨_, a⟩ := h.shares 0; of_shares (a.const_mul c)
end Lies

section Points
variable {H R : Type} [Fintype H] [CommRing R] (π : Points H R) {f : ℕ}
/-- For any `a`, the points of a value from seeds share its value at each `b`. -/
theorem shares_point_at (a b : R) (S : Set H) (p : Sets H f → R) :
    π.Shares b S f (π.point a p) (∑ U, p U * π.phi a U.1 b) :=
  (Shares.sum (π := π) (a := b) (S := S) (d := f) univ (y := fun U j => p U * π.phi a U.1 (π.x j))
    (v := fun U => p U * π.phi a U.1 b) fun U _ => ((Shares.phi π b a S U.1).mono U.2.le).const_mul _).congr
    (fun j _ => (π.point_eq_sum a p j).symm) rfl
theorem lies_point (a : R) (S : Set H) (p : Sets H f → R) : Lies π S f (π.point a p) := .of_shares (shares_point_at π a 0 S p)
theorem point_add (a : R) (p p' : Sets H f → R) (l : H) : π.point a (p + p') l = π.point a p l + π.point a p' l := by
  simp [Points.point, add_mul, sum_add_distrib]
theorem point_zero (a : R) (l : H) : π.point a (0 : Sets H f → R) l = 0 := by simp [Points.point]
/-- A holder in each set of the family has the point zero. -/
theorem point_only_zero (a : R) {F : Finset (Sets H f)} {l : H} (h : ∀ U ∈ F, l ∈ U.1) (p : Sets H f → R) :
    π.point a (only F p) l = 0 :=
  (π.point_congr a fun U hU => only_notMem p fun k => hU (h U k)).trans (point_zero π a l)
end Points

namespace Proof

theorem allHide : AllHide := fun H _ f C hC hf => by
  have span (D : Finset H) (hD : #D ≤ f + 1) (k : C ⊆ D) : Spans D (holding f C) := by
    obtain ⟨W, a, -, c⟩ := exists_subsuperset_card_eq (subset_univ D) hD (by rw [card_univ]; omega)
    exact ⟨W, a, c, fun U hU _ => mem_holding.2 (k.trans hU)⟩
  exact ⟨⟨hC, fun U hU => mem_holding.1 hU, span C (by omega) subset_rfl⟩,
    fun j => span _ ((card_insert_le _ _).trans (by omega)) (subset_insert _ _)⟩

theorem keyWire : KeyWire := fun H K _ _ π f a B p => by
  refine ⟨fun j p' h => ⟨fun hj => sum_congr rfl fun U hU => h U fun k => disjoint_left.1 (mem_missing.1 hU) k hj,
    π.point_congr a fun U hU => by simp only [only, h U hU]⟩, fun ha => ?_⟩
  exact (Points.shares_point ha _ _).congr (fun _ _ => rfl) (sum_only _ _)

theorem keyHidden : KeyHidden := fun H K I _ _ _ _ f C B hC hB known => by
  have pick (i : I) : ∃ U : Sets H f, C ⊆ U.1 ∧ Disjoint U.1 (B i) := by
    obtain ⟨U, a, b⟩ := exists_between (f := f) (D := C) (W := (B i)ᶜ) (subset_compl_comm.1 (subset_compl_iff_disjoint_right.2 (hB i).1)) hC
      (by have := (hB i).2; rw [card_compl]; omega)
    exact ⟨U, a, subset_compl_iff_disjoint_right.1 b⟩
  choose U hU hU' using pick
  refine ext_mean fun g => ?_
  have := SeedEngine.Proof.Hidden.shows_shift (K := fun _ : I → Sets H f → K => True)
    (φ := fun hid i => key (B i) fun V => if C ⊆ V.1 then hid i V else known i V) (fun δ i => Pi.single (U i) (δ i))
    (fun _ _ => Iff.rfl) (fun δ w => funext fun i => ?_) g
  · simpa only [mean_map, ind_true, one_mul, mean_const] using this
  · have e (V : Sets H f) : (if C ⊆ V.1 then (w + fun i => Pi.single (U i) (δ i) : I → Sets H f → K) i V else known i V) =
        (if C ⊆ V.1 then w i V else known i V) + (Pi.single (U i) (δ i) : Sets H f → K) V := by
      split_ifs with h
      · rfl
      · rw [Pi.single_eq_of_ne (fun k : V = U i => h (k ▸ hU i)), add_zero]
    rw [key, sum_congr rfl fun V _ => e V, sum_add_distrib, sum_pi_single', if_pos (mem_missing.2 (hU' i))]
    rfl

theorem keyKnown : KeyKnown := fun H K _ _ π f a C B p p' hB h => by
  have e (U : Sets H f) (hU : U ∈ missing f B) : p U = p' U :=
    h U fun k => hB ((mem_missing.1 hU).symm.mono_right k)
  refine ⟨sum_congr rfl e, ?_⟩
  have : only (missing f B) p = only (missing f B) p' := funext fun U => by
    unfold only; split_ifs with k; exacts [e U k, rfl]
  funext l; rw [keyPoint, this, keyPoint]

theorem keyRoom : KeyRoom := fun H _ f B hN hB => by
  have := card_le_univ B
  omega

theorem readAt : ReadAt := fun _ _ _ _ _ _ _ => ⟨fun _ _ => .of_shares, fun h _ => h.sharesAt⟩

theorem described : Described := fun H R _ _ π f a e S p h => by
  let q : Sets H f → R := fun U => if k : ∃ l ∈ S, l ∉ U.1 then p k.choose U else 0
  refine ((Lies.const π S f e).add (lies_point π a S q)).congr fun l hl => congrArg _ (π.point_congr a fun U hU => ?_)
  have k : ∃ l ∈ S, l ∉ U.1 := ⟨l, hl, hU⟩
  simp only [q, dif_pos k]
  exact h _ k.choose_spec.1 l hl U k.choose_spec.2 hU

theorem describedWires : DescribedWires := fun H R Seed W _ _ π f d S copy store => by
  refine ⟨fun h hs => ?_, fun l c h => congrArg (· + _) (π.point_congr _ fun U hU => by rw [h U hU])⟩
  have one := described H R π f d.slot 0 S (fun l U => d.rule U (copy l U)) fun l hl l' hl' U a b => by rw [h l hl l' hl' U a b]
  choose v hv using fun w => (hs w).shares 0
  exact (one.add (.of_shares (Shares.list_sum d.stored (v := fun y => y.1 * v y.2) fun y _ => (hv y.2).const_mul y.1))).congr
    fun l _ => by rw [zero_add]; rfl

theorem liesClosed : LiesClosed := fun _ _ _ _ _ π π' S d _ _ e c h h' =>
  ⟨((h.const_mul c).add h').add (Lies.const π S d e), fun ρ hx => let ⟨g, h1, h2⟩ := h
    ⟨g.map ρ, natDegree_map_le.trans h1, fun l hl => by rw [← hx, eval_map, eval₂_at_apply, h2 l hl]⟩⟩

theorem knownAt : KnownAt := fun H R _ _ π f j p =>
  (shares_point_at π (π.x j) (π.x j) _ p).congr (fun _ _ => rfl) <| by
    rw [← π.point_eq_sum]
    exact sum_congr rfl fun U hU => by rw [π.phi_self (mem_filter.1 hU).2, mul_one]

theorem scaled : Scaled := fun H R R' _ _ π π' ρ c onto hx hc S d y ⟨g', h1, h2⟩ => by
  obtain ⟨g, e, hd⟩ := exists_natDegree_eq_of_mem_lifts (mem_lifts_of_surjective onto g')
  refine ⟨C c * g, (natDegree_C_mul_le _ _).trans (hd.le.trans h1), fun l hl => ?_⟩
  have : ρ (g.eval (π.x l) - y l) = 0 := by
    rw [map_sub, ← (show _ = ρ (y l) from h2 l hl), ← e, ← hx, eval_map, eval₂_at_apply, sub_self]
  have := hc _ this
  rw [eval_mul, eval_C]
  linear_combination this

theorem card_honest {H : Type} {f : ℕ} {C T : Finset H} (hC : #C ≤ f) (hT : 2 * f + 1 ≤ #T) : f < #(T \ C) := by
  have := le_card_sdiff C T
  omega

theorem fitTrue : FitTrue := fun _ _ _ π _ C T g g₀ hC hT h h₀ e =>
  SeedEngine.Interp.ext π.x (T \ C) (π.apart_on _) g g₀ (h.trans_lt (card_honest hC hT)) (h₀.trans_lt (card_honest hC hT)) e

/-- The same, with the honest members written out. -/
theorem fit_eq {H R : Type} [CommRing R] (π : Points H R) {f : ℕ} {C T : Finset H} {g g₀ : R[X]} (hC : #C ≤ f) (hT : 2 * f + 1 ≤ #T)
    (h : g.natDegree ≤ f) (h₀ : g₀.natDegree ≤ f) (e : ∀ l ∈ T, l ∉ C → g.eval (π.x l) = g₀.eval (π.x l)) : g = g₀ :=
  fitTrue H R π f C T g g₀ hC hT h h₀ fun l hl => e l (mem_sdiff.1 hl).1 (mem_sdiff.1 hl).2

theorem twoSets : TwoSets := fun H _ f C A B hN hC => by
  refine ⟨fun hA hB => ?_, fun hA hB hA' hB' k => ?_⟩
  · have h1 := card_union_add_card_inter A B
    have h2 := card_le_univ (A ∪ B)
    have : f + 1 ≤ #(A ∩ B) := by omega
    exact ⟨this, exists_mem_notMem_of_card_lt_card (by omega)⟩
  · have h1 := card_union_of_disjoint k
    have h2 := card_union_of_disjoint (disjoint_union_left.2 ⟨hA, hB⟩)
    have h3 := card_le_univ (A ∪ B ∪ C)
    omega

end Proof
end RobustTools

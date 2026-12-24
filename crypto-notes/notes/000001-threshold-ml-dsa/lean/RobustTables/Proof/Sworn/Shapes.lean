import RobustTables.Proof.Sworn.Plan
import RobustTools.Proof.FormsAffine

/-! # The four statements are valid and of degree two -/
noncomputable section
namespace RobustTables.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
open RobustTools (Affine Claim)
open RobustTools.Proof.Form (mem_mul mem_add mem_sub mem_sum mem_list)

namespace Shaping
variable (Y) in
/-- Constants and sums of wires. -/
abbrev forms (c : Ring) : Submodule (Y.carrier c) (Y.Form c) := Submodule.span _ (insert 1 (Set.range fun y u => u y))
variable {c : Ring}
theorem mem_wire (y : X.WireOf c) : (fun u => u y) ∈ forms Y c := Submodule.subset_span (.inr ⟨y, rfl⟩)
theorem mem_const (k : Y.carrier c) : (fun _ => k) ∈ forms Y c := by
  simpa using mem_mul k (Submodule.subset_span (.inl rfl) : (1 : Y.Form c) ∈ forms Y c)
theorem mem_ite {P : Prop} [Decidable P] {φ ψ : Y.Form c} (h : φ ∈ forms Y c) (h' : ψ ∈ forms Y c) : (fun u => if P then φ u else ψ u) ∈ forms Y c := by
  split_ifs; exacts [h, h']
theorem mem_signed (j l : p.Party) {φ : Y.Form c} (h : φ ∈ forms Y c) : (fun u => signed j l (φ u)) ∈ forms Y c :=
  mem_ite h ((forms Y c).neg_mem h)
theorem mem_wires {ι : Type} (s : Finset ι) (k : ι → Y.carrier c) (y : ι → X.WireOf c) : (fun u => ∑ i ∈ s, k i * u (y i)) ∈ forms Y c :=
  mem_sum s fun _ _ => mem_mul _ (mem_wire _)
theorem affine_of {φ : Y.Form c} (h : φ ∈ forms Y c) : Affine (J := ℕ) (forms Y c) fun v => φ v.1 := ⟨φ, h, 0, fun _ _ => by simp⟩

variable (Y) in
/-- What the claim asks of a statement in one ring. -/
structure Fair (c : Ring) (x : Claim (X.WireOf c → Y.carrier c) (Y.carrier c)) : Prop where
  ok : x.Ok Y.cap
  straight : ∀ y ∈ x.all, y.1.All (Affine (forms Y c))
  deep : x.blocks.length ≤ Y.deep
  inner : x.inner = [] ∧ x.small = 0
theorem length_products {η K : Type} [CommRing K] (l : List (RobustTools.Quad η K)) (n : ℕ) :
    ((l.zipIdx n).flatMap fun y => y.1.prods.map (y.2, ·)).length = (l.map (·.prods.length)).sum := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih => simp only [List.zipIdx_cons, List.flatMap_cons, List.length_append, List.length_map, ih, List.map_cons, List.sum_cons]
theorem fair_rows (ok : Y.Ok C) {l : List (List (Y.Form c × Y.Form c) × Y.Form c)} (h₁ : l.length ≤ Y.cap) (h₂ : (l.map (·.1.length)).sum ≤ 18)
    (h₃ : ∀ r ∈ l, (∀ y ∈ r.1, y.1 ∈ forms Y c ∧ y.2 ∈ forms Y c) ∧ r.2 ∈ forms Y c) : Fair Y c (rows c l) := by
  have e : (rows (Y := Y) c l).products.length = (l.map (·.1.length)).sum := by
    simp only [Claim.products, Claim.all, rows, List.mapIdx_nil, List.nil_append, length_products, List.map_map, comp_def, List.length_map]
  have plain : (rows (Y := Y) c l).Plain ↔ (l.map (·.1.length)).sum = 0 := by rw [Claim.Plain, ← List.length_eq_zero_iff, e]
  have b : (rows (Y := Y) c l).blocks = if (l.map (·.1.length)).sum = 0 then [] else Y.blocks (l.map (·.1.length)).sum := rfl
  refine ⟨⟨by simpa [Claim.all, rows] using h₁, ?_⟩, fun y hy => ?_, ?_, rfl, rfl⟩
  · rw [e, b]
    by_cases z : (l.map (·.1.length)).sum = 0
    · rw [if_pos (plain.2 z), if_pos z]
    · rw [if_neg (mt plain.1 z), if_neg z]
      have := ok.room.2.2.2 _ h₂ (Nat.pos_of_ne_zero z)
      exact ⟨this.1, this.2.1⟩
  · have := List.fst_mem_of_mem_zipIdx hy
    simp only [rows, List.mapIdx_nil, List.nil_append, List.mem_map] at this
    obtain ⟨r, hr, e⟩ := this
    rw [← e]
    refine ⟨fun z hz => ?_, affine_of (h₃ r hr).2⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    exact ⟨affine_of ((h₃ r hr).1 w hw).1, affine_of ((h₃ r hr).1 w hw).2⟩
  · rw [b]
    split_ifs with z
    exacts [Nat.zero_le _, (ok.room.2.2.2 _ h₂ (Nat.pos_of_ne_zero z)).2.2]
theorem fair_plain (ok : Y.Ok C) {l : List (Y.Form c)} (h₁ : l.length ≤ Y.cap) (h₃ : ∀ r ∈ l, r ∈ forms Y c) : Fair Y c (plain c l) := by
  refine fair_rows ok (by simpa using h₁) (by simp [comp_def]) fun r hr => ?_
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hr
  exact ⟨nofun, h₃ w hw⟩
theorem fair_nil (ok : Y.Ok C) (c : Ring) : Fair Y c (plain c []) := fair_plain ok (Nat.zero_le _) nofun
theorem fair_one (ok : Y.Ok C) {φ : Y.Form c} (h : φ ∈ forms Y c) : Fair Y c (plain c [φ]) :=
  fair_plain ok (le_trans (by simp) ok.room.1) fun _ e => List.mem_singleton.1 e ▸ h

theorem fair_sums (ok : Y.Ok C) (a w y) (c : Ring) : Fair Y c (onSums a w y c) := by
  cases c with
  | key => exact fair_one ok (mem_sub (mem_wires _ _ _) (mem_const _))
  | wide => exact fair_nil ok _
  | lane => exact fair_one ok (mem_sub (mem_wires _ _ _) (mem_const _))
  | word =>
    refine fair_plain ok (le_trans (by simp) ok.room.1) fun r hr => ?_
    rcases List.mem_append.1 hr with e | e <;> obtain ⟨t, rfl⟩ := List.mem_ofFn.1 e <;> exact mem_sub (mem_wires _ _ _) (mem_const _)
theorem fair_keys (ok : Y.Ok C) (a y) (c : Ring) : Fair Y c (onKeys a y c) := by
  cases c with
  | key =>
    refine fair_plain ok (le_trans (by simp) ok.room.2.1) fun r hr => ?_
    obtain ⟨o, -, rfl⟩ := List.mem_map.1 hr
    exact mem_sub (mem_wire _) (mem_const _)
  | _ => exact fair_nil ok _
theorem fair_lanes (ok : Y.Ok C) (hT : p.T - p.f ≤ 128) (a ch χ y) (c : Ring) : Fair Y c (onLanes a ch χ y c) := by
  cases c with
  | lane =>
    refine fair_plain ok (le_trans (by simpa using hT) ok.room.1) fun r hr => ?_
    obtain ⟨s, rfl⟩ := List.mem_ofFn.1 hr
    refine mem_sub (mem_sum _ fun i _ => mem_mul _ (mem_add (mem_wire _) ?_)) (mem_const _)
    simp only [scale, ringMul]
    exact mem_wires (Y := Y) (c := .lane) _ _ fun e => LaneWire.key s (finProdFinEquiv (i.divNat, e))
  | _ => exact fair_nil ok _
theorem short (P : Fin 16 → Bool) : ((List.finRange 16).filter P).length ≤ 16 := (List.length_filter_le ..).trans (by simp)
theorem fair_row (ok : Y.Ok C) (slot j d ω mine ψ) (c : Ring) : Fair Y c (onRow slot j d ω mine ψ c) := by
  have one : 1 ≤ Y.cap := le_trans (by simp) ok.room.1
  have ends {c : Ring} (S : Finset p.Party) (k : p.Party → Y.carrier c) (y : p.Party → X.WireOf c) :
      (fun u => ∑ l ∈ S, signed j l (k l + u (y l))) ∈ forms Y c := mem_sum _ fun _ _ => mem_signed _ _ (mem_add (mem_const _) (mem_wire _))
  cases c with
  | key =>
    refine fair_rows ok one ?_ fun r hr => ?_
    · have := (List.length_filter_le (fun i : Fin 16 => decide (i.val < d.height)) _).trans (short fun i => decide (i.val < done d.view))
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_append, List.length_map]
      split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
    · obtain rfl := List.mem_singleton.1 hr
      refine ⟨fun y hy => ?_, mem_add (mem_sub (mem_add (mem_add (mem_mul _ (mem_add (mem_mul _ (mem_wire _)) (mem_mul _ (mem_wire _))))
        (mem_ite (mem_mul _ (mem_wires _ _ _)) (mem_const _))) (mem_list _ fun _ _ => mem_mul _ (mem_wires _ _ _))) (mem_const _)) (ends _ _ _)⟩
      rcases List.mem_append.1 hy with e | e
      · split_ifs at e
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at e
          rcases e with rfl | rfl <;> exact ⟨mem_mul _ (mem_wires _ _ _), mem_sub (mem_wire _) (mem_const _)⟩
        · cases e
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 e
        exact ⟨mem_mul _ (mem_wires _ _ _), mem_wire _⟩
  | wide =>
    have masked (k k' : Fin 256 → X.R.L) (a κ : Name) :
        (fun u : X.WireOf .wide → Y.carrier .wide => ∑ l, k l * u (.second a l) + ∑ l, k' l * u (.gram l) + u (.sum κ)) ∈ forms Y .wide :=
      mem_add (mem_add (mem_wires _ _ _) (mem_wires _ _ _)) (mem_wire _)
    refine fair_rows ok one ?_ fun r hr => ?_
    · have := short fun i => decide (i.val < done d.view)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_map]
      omega
    · obtain rfl := List.mem_singleton.1 hr
      refine ⟨fun y hy => ?_, mem_add (mem_sub (mem_add (mem_mul _ (mem_sum _ fun _ _ => mem_mul _ (masked _ _ _ _)))
        (mem_mul _ (mem_sum _ fun _ _ => mem_wires _ _ _))) (mem_const _)) (ends _ _ _)⟩
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
      exact ⟨mem_mul _ (mem_wires _ _ _), mem_sub (masked _ _ _ _) (mem_const _)⟩
  | _ => exact fair_nil ok _
end Shaping
open Shaping

theorem shapes : Shapes := fun p X Y C C' ε a F j c fine ok => by
  have hT : p.T - p.f ≤ 128 := by
    have := fine.ok.holders
    have := fine.ok.profile.sizes.1
    omega
  have h (r : Ring) : Fair Y r (statementOf Y a F j c r) := by
    rcases c with (⟨n, K, s, y⟩ | ⟨n, y⟩) | (⟨v, i, c, s, y⟩ | ⟨d, mine, ψ⟩)
    · rw [statementOf]; exact fair_sums ok _ _ _ r
    · rw [statementOf]; exact fair_keys ok _ _ r
    · rw [statementOf]; exact fair_lanes ok hT _ _ _ _ r
    · rw [statementOf]; exact fair_row ok _ _ _ _ _ _ r
  intro G S
  refine ⟨fun r => (h r).ok, fun r => (h r).straight, ?_, fun r => (h r).inner⟩
  unfold Checks.depth
  exact Finset.sup_le fun r _ => (h r).deep

end RobustTables.Sworn

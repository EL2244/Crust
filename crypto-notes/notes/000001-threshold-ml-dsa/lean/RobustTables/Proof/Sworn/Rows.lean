import RobustTables.Proof.Sworn.RowKey

/-! # The rows say what the claims say -/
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

namespace Exact
theorem all_rings {P : Ring → Prop} : (∀ c, P c) ↔ P .key ∧ P .wide ∧ P .lane ∧ P .word :=
  ⟨fun h => ⟨h _, h _, h _, h _⟩, fun h c => by cases c; exacts [h.1, h.2.1, h.2.2.1, h.2.2.2]⟩
/-- With no input, the rows are those of the statement. -/
theorem holds_iff {η K : Type} [CommRing K] (x : RobustTools.Claim η K) (h : x.inner = []) (v : η × (ℕ → K)) :
    x.Holds v ↔ ∀ z ∈ x.rows.map (·.eval v), z = 0 := by
  rw [RobustTools.Claim.Holds, RobustTools.Claim.all, h, List.mapIdx_nil, List.nil_append, List.forall_mem_map]
  refine ⟨fun e r hr => ?_, fun e y hy => e _ (List.fst_mem_of_mem_zipIdx hy)⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  exact e (x.rows[i], i) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi))
theorem holds_plain (c : Ring) (l : List (Y.Form c)) (u : X.WireOf c → Y.carrier c) (m e) :
    (plain c l).Holds ((plain c l).wires (u, m) e) ↔ ∀ r ∈ l, r u = 0 := by
  rw [holds_iff _ rfl, RobustTools.Claim.wires, plain, KeyRow.rows_eval]
  simp only [List.map_map, List.forall_mem_map, comp_apply, List.map_nil, List.sum_nil, zero_add]
theorem up_val {n : ℕ} [NeZero n] {R : Type} [CommRing R] (f : ZMod n →+* R) (c : ZMod n) : f c = (c.val : R) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val c]
  exact map_natCast f _
variable {C' : Finset p.Party} (W : X.World) (j : p.Party)
/-- All rows are zero on the points of the holder. -/
abbrev Zero (C C' : Finset p.Party) (W : X.World) (j : p.Party) (S : Y.Statement) : Prop :=
  Checks.Sound (G := (Y.accounting C).toChecks) S (fun c => (W.hand C' Y.away Y.toWords j c, 0)) 0
/-- A statement with no product, ring by ring. -/
theorem zero_plain (k : List (Y.Form .key)) (w : List (Y.Form .wide)) (l : List (Y.Form .lane)) (o : List (Y.Form .word)) {S : Y.Statement}
    (h : S .key = plain .key k ∧ S .wide = plain .wide w ∧ S .lane = plain .lane l ∧ S .word = plain .word o) : Zero (Y := Y) C C' W j S ↔
    (∀ r ∈ k, r (W.hand C' Y.away Y.toWords j .key) = 0) ∧ (∀ r ∈ w, r (W.hand C' Y.away Y.toWords j .wide) = 0) ∧
    (∀ r ∈ l, r (W.hand C' Y.away Y.toWords j .lane) = 0) ∧ ∀ r ∈ o, r (W.hand C' Y.away Y.toWords j .word) = 0 := by
  refine all_rings.trans ?_
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]
  exact and_congr (holds_plain ..) (and_congr (holds_plain ..) (and_congr (holds_plain ..) (holds_plain ..)))

theorem on_sums (ok : Y.Ok C) (a w y) : Zero (Y := Y) C C' W j (onSums a w y) ↔
    y = sums C' (W.named (some (.attempt a))) (W.points a) a (W.nonce a) (W.values.μ a) (W.keys a) w j := by
  set z := sums C' (W.named (some (.attempt a))) (W.points a) a (W.nonce a) (W.values.μ a) (W.keys a) w j with hz
  have one (t) : ∑ i, ((w.1 t i).val : Y.Λ) * W.hand C' Y.away Y.toWords j .word (.first a i) = Y.in₁ (z.1 t) := by
    simp only [hz, sums, map_sum, map_mul, up_val, map_natCast]; rfl
  have two (t) : ∑ i, ((w.2.1 t i).val : Y.Λ) * W.hand C' Y.away Y.toWords j .word (.second a i) = Y.in₂ (z.2.1 t) := by
    simp only [hz, sums, map_sum, up_val, ← nsmul_eq_mul, map_nsmul]; rfl
  have three : ∑ i, w.2.2.1 i * W.hand C' Y.away Y.toWords j .lane (.zero a i) = z.2.2.1 := by simp only [hz, sums, World.hand]
  have four : ∑ o, w.2.2.2 o * W.hand C' Y.away Y.toWords j .key (.owner a o) = z.2.2.2 := by simp only [hz, sums, World.hand]
  clear_value z
  rw [zero_plain W j _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩]
  simp only [List.forall_mem_append, List.forall_mem_ofFn_iff, List.forall_mem_singleton, List.not_mem_nil, false_imp_iff,
    implies_true, true_and, sub_eq_zero, one, two, three, four, ok.words.2.2.1.eq_iff, ok.words.2.2.2.eq_iff]
  refine ⟨fun ⟨k, l, f, s⟩ => Prod.ext (funext fun t => (f t).symm) (Prod.ext (funext fun t => (s t).symm) (Prod.ext l.symm k.symm)), ?_⟩
  rintro rfl
  exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
theorem on_keys (a y) : Zero (Y := Y) C C' W j (onKeys a y) ↔ y = keyPoints C' (W.points a) a (W.keys a) j := by
  rw [zero_plain W j _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩]
  simp only [List.forall_mem_map, mem_toList, mem_univ, List.not_mem_nil, false_imp_iff, implies_true, and_true, true_imp_iff,
    sub_eq_zero]
  exact ⟨fun h => funext fun o => (h o).symm, fun h o => (congrFun h o).symm⟩
theorem on_lanes (a c χ y) : Zero (Y := Y) C C' W j (onLanes a c χ y) ↔
    y = laneSums χ (places C' (W.named none) (W.named (some (.attempt a))) W.values.s₁ (W.values.μ a) c j) := by
  have one (s : Fin (p.T - p.f)) (i : Fin (5 * 256)) (h : i.val % (p.T - p.f) = s.val) :
      W.hand C' Y.away Y.toWords j .lane (.lane a i) + scale c (fun l => W.hand C' Y.away Y.toWords j .lane (.key s l)) i =
        X.emb (places C' (W.named none) (W.named (some (.attempt a))) W.values.s₁ (W.values.μ a) c j i) := by
    have e : ({s' | s'.val = i.val % (p.T - p.f)} : Finset (Fin (p.T - p.f))) = {s} := by
      ext s'; simp [h, Fin.ext_iff]
    simp only [World.hand, places, e, sum_singleton, map_add]
    exact congrArg _ (map_scale X.emb c _ i).symm
  rw [zero_plain W j _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩]
  simp only [List.forall_mem_ofFn_iff, List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and, sub_eq_zero]
  rw [funext_iff]
  refine forall_congr' fun s => ?_
  rw [laneSums, sum_congr rfl fun i hi => by rw [one s i (mem_filter.1 hi).2], eq_comm]
end Exact
open Exact

theorem rowsExact_of (k : RowKey) (w : RowWide) : RowsExact := fun p X Y C C' ε W j fine ok => by
  refine ⟨on_sums W j ok, on_keys W j, on_lanes W j, fun d ω mine ψ A res reg => ?_⟩
  refine all_rings.trans ((and_congr (holds_iff _ rfl _) (and_congr (holds_iff _ rfl _) (and_congr (holds_plain ..) (holds_plain ..)))).trans ?_)
  rw [RobustTools.Claim.wires, RobustTools.Claim.wires,
    k p X Y C C' ε W j d ω mine ψ A _ fine ok res reg, w p X Y C C' ε W j d ω mine ψ A _ fine ok res reg]
  simp only [List.forall_mem_singleton, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact (Prod.ext_iff (x := rowSum d ω j (termsIn C' W A d j) mine ψ (W.masks d)) (y := 0)).symm

end RobustTables.Sworn

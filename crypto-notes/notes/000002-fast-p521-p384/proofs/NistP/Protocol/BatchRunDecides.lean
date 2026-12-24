import NistP.Protocol.BatchOrdinary
import NistP.Protocol.BatchDecides

/-!
# A batch without exceptional additions is decided

Over routines that give up only at equal or opposite points and at vanishing sums of some points of one table, the
models of `batch_add` and of the whole run decide every batch that meets neither.
-/
namespace NistP.Vartime
open Finset Api Curve
variable {C : Curve} {o : Routines C}

open private lt_size withPoints_ok lane_drop callSize_ok from NistP.Protocol.BatchApi

/-- STATUS: Given routines that meet `Routines.Decisive`, a state that holds the columns `col`,
one to `8 q` signatures and points that decode, the model of `batch_add` returns OK and holds the columns plus the points of
its rounds, if no sum of some points of one table with signs vanishes and no round adds equal or opposite points. -/
theorem batchAdd_of_ordinary (ho : o.Decisive) {count : ℕ} (h1 : 1 ≤ count) (h8 : count ≤ 8 * groupSize C.toParams)
    {e A z R : Bytes} (dec : ∀ j < count, Decodes C A R j) {col : ℕ → C.Point} {st : ℕ → Aff C}
    (hst : AllAff (columns C.toParams) col st) (hx : AddOrdinary col count e A z R) (room : ℕ → Aff C) :
    (batchAdd o st room count e A z R).1 = .ok ∧
      AllAff (columns C.toParams) (colsAdd col count e A z R) (batchAdd o st room count e A z R).2 := by
  obtain ⟨p1, -, p3, hs, p5⟩ := plan_ok h8 e A R
  have aff (t) (ht : t < 2 * groupSize C.toParams) := withPoints_ok (room := room)
    (sizes := tableCount (groupSize C.toParams) count (dealtKeys C.toParams count e A))
    (point := fun t m => lift C (tablePoint C.toParams R (dealtKeys C.toParams count e A) t m)) (hs t) ht (p5 dec t)
  have z₀ := ho.tables (fun t _ => hs t) aff hx.tables
  have hT := o.tables_exact (fun t _ => hs t) aff z₀
  unfold batchAdd
  rw [ite_eq_left ⟨⟨h1, h8⟩, (decodes_iff count e A R).2 dec⟩]
  dsimp only
  generalize o.tables _ _ = T at z₀ hT ⊢
  have hqN : groupSize C.toParams * 130 ≤ columns C.toParams := le_max_left _ _
  have hst' : AllAff (min count (groupSize C.toParams) * 130) col st := fun i hi => hst i (by omega)
  have pk : AllAff (min count (groupSize C.toParams) * 130) (roundPoint C count e A z R 0)
      (weightPick T.1 (tableCount (groupSize C.toParams) count (dealtKeys C.toParams count e A)) z) := fun i hi => by
    have ht : i / 130 < groupSize C.toParams := by omega
    have h0 : 0 < tableCount (groupSize C.toParams) count (dealtKeys C.toParams count e A) (i / 130) := by
      rw [tableCount, ite_eq_left ht, lt_size ht]; omega
    have := pick_ok h0 (hs _) (hT _ (by omega) h0) fun m =>
      plusSign 130 (beNat (lane 16 (i / 130 + groupSize C.toParams * m) z)) (i % 130)
    simp only [tablePoint, ht, ite_true] at this
    simp only [roundPoint, hi, ite_true]
    exact this
  have z₁ := ho.sums hst' pk hx.weights
  have a₁ : AllAff (columns C.toParams) (colsAfter col count e A z R 1) (o.sums _ st _).1 := fun i hi => by
    rw [colsAfter, sum_range_one]
    by_cases hi' : i < min count (groupSize C.toParams) * 130
    · exact o.sums_exact hst' pk z₁ i hi'
    · rw [o.sums_keep _ _ _ i (by omega)]
      simpa only [roundPoint, hi', ite_false, add_zero] using hst i hi
  generalize o.sums _ st _ = s₁ at z₁ a₁ ⊢
  have key (g) (hg : g ≤ (dealtKeys C.toParams count e A).length) :
      (keyRounds o T.1 (dealtKeys C.toParams count e A) (s₁.1, T.2 || s₁.2) g).2 = false ∧
      AllAff (columns C.toParams) (colsAfter col count e A z R (g + 1))
        (keyRounds o T.1 (dealtKeys C.toParams count e A) (s₁.1, T.2 || s₁.2) g).1 := by
    induction g with
    | zero => exact ⟨by simp only [keyRounds, z₀, z₁, Bool.or_self], a₁⟩
    | succ g ih =>
      obtain ⟨z₂, a₂⟩ := ih (by omega)
      have hl := (p3 ((dealtKeys C.toParams count e A).getD g []) (by simp [show g < _ from hg])).1
      have pk : AllAff (columns C.toParams) (roundPoint C count e A z R (g + 1))
          (keyPick T.1 (dealtKeys C.toParams count e A) g) := fun i _ => by
        have := hT (groupSize C.toParams + g) (by omega)
        simp only [tableCount, tablePoint, show ¬ groupSize C.toParams + g < groupSize C.toParams by omega, ite_false,
          Nat.add_sub_cancel_left] at this
        exact pick_ok hl.1 hl.2 (this hl.1) _
      have z₃ := ho.sums a₂ pk (hx.keys g hg)
      refine ⟨by simp only [keyRounds, z₂, z₃, Bool.or_self], fun i hi => ?_⟩
      rw [colsAfter, sum_range_succ, ← add_assoc]
      exact o.sums_exact a₂ pk z₃ i hi
  exact ⟨by rw [(key _ le_rfl).1]; rfl, (key _ le_rfl).2⟩

theorem batchLoop_of_ordinary (ho : o.Decisive) {most t : ℕ} (hm : most = groupSize C.toParams * t)
    (ht : 1 ≤ t ∧ t ≤ 8) {m : ℕ} {e A z R : Bytes} (dec : ∀ j < m, Decodes C A R j) {col : ℕ → C.Point}
    {st : ℕ → Aff C} (hst : AllAff (columns C.toParams) col st)
    (hx : ∀ k, most * k < m → AddOrdinary (colsLoop col most m e A z R k) (min most (m - most * k))
      (e.drop (C.bytes * (most * k))) (A.drop ((C.bytes + 1) * (most * k))) (z.drop (16 * (most * k)))
      (R.drop ((C.bytes + 1) * (most * k)))) (room : ℕ → ℕ → Aff C) (k : ℕ) :
    (batchLoop o st room most m e A z R k).1 = .ok ∧
      AllAff (columns C.toParams) (colsLoop col most m e A z R k) (batchLoop o st room most m e A z R k).2 := by
  have hq : 1 ≤ groupSize C.toParams := by have := C.bits_large; unfold groupSize; omega
  have h1 : 1 ≤ most := hm ▸ Nat.mul_pos hq ht.1
  have h8 : most ≤ 8 * groupSize C.toParams := by rw [hm, mul_comm]; exact Nat.mul_le_mul_right _ ht.2
  induction k with
  | zero => exact ⟨rfl, hst⟩
  | succ k ih =>
    by_cases hi : most * k < m
    · simp only [batchLoop, colsLoop, ih.1, hi, and_self, ite_true]
      exact batchAdd_of_ordinary ho (by omega) (by omega)
        (fun j hj => by simpa only [Decodes, lane_drop] using dec (most * k + j) (by omega)) ih.2 (hx k hi) _
    · simpa only [batchLoop, colsLoop, hi, and_false, ite_false] using ih

theorem colsStart_ok (s : Bytes) : AllAff (columns C.toParams) (colsStart C s) (batchStart C s) :=
  fun _ _ => signed_ok (p := (C.gx, C.gy)) C.G_isAff _

/-- STATUS: Given routines that meet `Routines.Decisive` and points that decode, the run of the three
models over `m ≥ 1` signatures is decided if no sum of some points of one table with signs `-1` or `1` vanishes and no
round or step of Horner's rule adds equal or opposite points. -/
theorem batchRun_of_ordinary (ho : o.Decisive) {m : ℕ} (hm : 1 ≤ m) {s e A z R : Bytes}
    (dec : ∀ j < m, Decodes C A R j) (hx : RunOrdinary C s m e A z R) (room : ℕ → ℕ → Aff C) :
    batchRun o room s m e A z R ≠ .infinity := by
  have hq : 1 ≤ groupSize C.toParams := by have := C.bits_large; unfold groupSize; omega
  obtain ⟨t, ht, ht'⟩ := callSize_ok hq hm
  obtain ⟨z₁, a₁⟩ := batchLoop_of_ordinary ho ht ht' dec (colsStart_ok s) hx.1 room m
  simp only [batchRun, z₁, ite_true, batchFinish, ho.horner a₁ hx.2, ite_false]
  split <;> nofun

end NistP.Vartime

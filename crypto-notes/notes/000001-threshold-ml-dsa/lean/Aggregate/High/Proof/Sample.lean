import Aggregate.High.Proof.Complete
import Aggregate.High.Statement.Sample
import Aggregate.Honest.Proof.Met
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fields Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim Aggregate.Reader

/-! # Near category 3: the test gives the relation -/

namespace Aggregate.High
open Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Fidelity.Tie Aggregate.Honest
open Aggregate.Iop.Fields (K E2 E4)

theorem wide : ∀ s ∈ systems, 0 + 2 ≤ s.2.2.MU ∧ 11 ≤ s.2.2.M := by decide +kernel

theorem mstar_eq (X : More.System K E4) (P) : X.sys.tab P =
    (⟨X.ly, 0, X.MU, X.M, X.lty, 0, X.Ms, 0, 0, X.β, []⟩ : Sys K E2 E4).tab P := by
  simp only [Sys.tab, More.System.sys]
theorem none_sum (MU M tab P) : entrySum MU M (mtEntries (E := E4) 0 0 tab) P = 0 := by
  simp [entrySum, mtEntries]
theorem statement_eq (F₀ file) (x : Claim) (y) : x.statement (fixed F₀ file) y = x.statement F₀ y := by
  simp only [Claim.statement, fixed]

theorem of_met {F₀ file} {x : Claim} {n y L w} (hs : systems.lookup x.cls.val = some (n, y))
    (hL : Fidelity.Tie.read (file x.cls.val) = some L) (e : x.shown.1 = x.com.1)
    (hl : x.bytes.length = 1 + (KeyLists.listSize x.shown + 7) / 8 + 8 * 2236) (fits : x.Fits n)
    (h : Run.Met ⟨y.ly.mu, y.ly.lu, y.ly.nn, y.ly.nb, y.ly.na, y.ly.mi, y.ly.sl, y.ly.cut, y.MU, y.M, y.lty⟩ L
      ((x.statement F₀ y).map UInt64.ofFin) 0 0 (fun _ _ _ => 0) w) : let F := fixed F₀ file
    Relation F x w ∧ Hashed.Completes (opened F) x (2 ^ 32) (1 / 2 ^ 38) := by
  intro F
  have hM : F.Ms x.cls = mats L := by
    show (Fidelity.Tie.read (file x.cls.val)).elim _ mats = _
    rw [hL]; rfl
  have hW := h.witness _ (x.system F y).sys rfl hM (by rw [List.map_map, ← statement_eq F₀ file]; rfl) rfl rfl
  have hc := h.claim ⟨y.ly, 0, y.MU, y.M, y.lty, 0, F.Ms x.cls, 0, 0, β, []⟩ hM rfl
  have acc : (x.acc y).length = 4 * (y.MU + y.M + 6) + 4 := by
    rw [Claim.acc, List.length_append, Flat.flat_len (c := 4)]
    · simp
    · intro k _; split <;> simp
  have g : ∀ i < 4 * (y.MU + y.M + 6) + 4, (((x.statement F₀ y).map UInt64.ofFin).getD (32 + i) 0).toNat =
      ((x.acc y).getD i 0).val := fun i hi => by
    have : (x.statement F₀ y).getD (32 + i) 0 = (x.acc y).getD i 0 := by
      simp only [Claim.statement, List.append_assoc]
      iterate 5 rw [List.getD_append_right _ _ _ _ (by simp [saltOf, -List.reduceReplicate]; try omega)]
      rw [List.getD_append _ _ _ _ (by simp [saltOf, acc, -List.reduceReplicate]; omega)]
      congr 1
      simp [saltOf, -List.reduceReplicate]
      omega
    rw [← this, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (x.statement F₀ y)[32 + i]? <;> rfl
  have rel : Relation F x w := by
    refine ⟨Subtype.ext e, (n, y), hs, fits, hW, ?_⟩
    have el : ∀ i ≤ y.MU + y.M + 6, (e4 fun l => (x.acc y).getD (4 * i + l) 0) = of4
        (((x.statement F₀ y).map UInt64.ofFin).getD (32 + 4 * i) 0).toNat
        (((x.statement F₀ y).map UInt64.ofFin).getD (32 + 4 * i + 1) 0).toNat
        (((x.statement F₀ y).map UInt64.ofFin).getD (32 + 4 * i + 2) 0).toNat
        (((x.statement F₀ y).map UInt64.ofFin).getD (32 + 4 * i + 3) 0).toNat := fun i hi => by
      simp only [Nat.add_assoc 32]
      rw [g _ (by omega), g _ (by omega), g _ (by omega), g _ (by omega), e4_apply]
      rfl
    simp only [Claim.AccTrue]
    rw [el _ le_rfl, funext fun k => el (y.MU + y.M + 6 - 1 - k) (by omega)]
    dsimp only at hc
    rw [none_sum, add_zero] at hc
    exact (mstar_eq _ _).trans hc
  exact ⟨rel, Proof.complete F x _ hl rel⟩

theorem witnessed : Witnessed := by
  intro F₀ file x W h
  unfold passes at h
  split at h
  swap
  · cases h
  rename_i n y L hs hL
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨e, hl, fits⟩, h1⟩, h2⟩ := h
  obtain ⟨a, b⟩ := wide _ (mem_of_lookup hs)
  exact of_met hs hL e hl fits (.of_test hL (by omega) a b h1 h2)

end Aggregate.High

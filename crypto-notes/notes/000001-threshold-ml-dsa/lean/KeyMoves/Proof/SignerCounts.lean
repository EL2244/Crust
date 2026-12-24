import KeyMoves.Proof.SignerPlan
import MoulinTables.Proof.Keys.Hosts
import MoulinTables.Proof.Fresh

/-! # Many working keys: counts of calls, fresh attempts and short steps -/
noncomputable section
namespace ManyBooks
open Common Common.KeyOnly Common.Ladder Function Classical MoulinTables
open MoulinCores (bits smoothFactor Costs costs_iff)
open KeyMoves (Crew CrewCalls VaultCalls Books aroundAll gameMany bareAll forgerAll)
open scoped ENNReal
variable {ι : Type} {s : ι → Crew}

theorem costs_aroundAll {α : Type} (Q : ℕ) {j a n : ℕ} (hn : 16 * (a + 34 * j) + 16 * a ≤ n) {c : VaultCalls s → ℕ} (ha : ∀ x, c x ≤ n)
    (plus : ∀ i κ l u, c ⟨i, .plus κ l u⟩ ≤ a) (mask : ∀ i x κ y, c ⟨i, .mask x κ y⟩ ≤ a) {A : KeyMoves.Forger s α} {h m : ℕ}
    (hh : Law.Calls Sum.isLeft A h) (hm : Law.Calls Sum.isRight A m) : Costs (Sum.elim (fun _ => j) c) (aroundAll s Q A) (j * h + n * m) := by
  refine Counted.serve_kept (I := fun B : Books s => ∀ i, Counted.Short (B.1 i)) ?_ (Costs.two hh hm j n) _ fun _ _ _ _ e => nomatch e
  rintro (x | ⟨i, x⟩) B hB
  · exact ⟨(Costs.call le_rfl).map, Counted.leaves_map fun _ => hB⟩
  · obtain ⟨c, l⟩ := Keys.step_three (s i).C (s i).C' (Q - B.2 + (B.1 i).tries) (c := Sum.elim (fun _ => j) fun y => c ⟨i, y⟩) (n := n) (j := j) (a := a)
      (b := a) (fun _ => le_rfl) (plus i) (mask i) (fun _ => ha _) hn x (hB i)
    refine ⟨(Costs.via (by rintro (y | y) <;> exact Costs.call le_rfl) c).map, Keys.leaves_mapped (Keys.leaves_via l _) fun r hr j => ?_⟩
    by_cases e : j = i
    · subst e; simpa only [update_self] using hr
    · simpa only [update_of_ne e] using hB j
theorem countsAll : CountsAll := fun _ _ Q _ _ _ _ hh hm =>
  ⟨costs_iff.1 ((costs_aroundAll Q (j := 1) (a := 0) (n := 544) (c := fun _ => 0) le_rfl (by simp) (by simp) (by simp) hh hm).mono (by rintro (x | x) <;> simp) (by omega)),
  costs_iff.1 ((costs_aroundAll Q (j := 0) (a := 1) (n := 32) (c := fun _ => 1) le_rfl (by simp) (by simp) (by simp) hh hm).mono (by rintro (x | x) <;> simp) (by omega))⟩

/-- The forger for many working keys calls the hash as the forger for one key does. -/
theorem forgerAll_calls (Q : ℕ) {A : KeyMoves.Forger s (Bytes × Sig)} {h m : ℕ} (k : Public) (hh : Law.Calls Sum.isLeft A h) (hm : Law.Calls Sum.isRight A m) :
    Law.Calls (fun _ => true) (forgerAll s Q A k) (h + 544 * m) := by
  have one := costs_aroundAll Q (j := 1) (a := 0) (n := 544) (c := fun x => Counted.price (.inr x.2)) le_rfl
    (fun ⟨_, x⟩ => by cases x <;> simp [Counted.price]) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) hh hm
  refine costs_iff.1 ((Costs.serve ?_ one.map _).map.le (by omega))
  rintro (x | ⟨i, x⟩) z
  · exact (MoulinCores.costs_read _ _).map
  · have e : simHost (bareAll s) k (.inr ⟨i, x⟩) z = (fun r => (r.1, update z.1 i r.2.1, r.2.2)) <$> simHost (bare (s i).p) k (.inr x) (z.1 i, z.2) := by
      simp only [simHost, via_map, bind_map_left, _root_.map_bind]; rfl
    exact e ▸ (Counted.costs_simHost k _ _).map

theorem freshAll {rank} (ok : ∀ i, (s i).Ok rank) (N : Counts) : Fresh (ruledAll s N) N.caps (fun _ => True) ∧ Light (ruledAll s N) 272 := by
  refine ⟨fun key x z _ => ?_, fun key x z => ?_, fun k x z => ?_⟩
  · show Only _ (stepAll s N key x z)
    unfold stepAll; split_ifs
    exacts [Fresh.only_map ((stepFresh _ N (ok x.1).1).1 key x.2 _ trivial), trivial]
  · show (stepAll s N key x z).Calls _ 272
    unfold stepAll; split_ifs
    exacts [((stepFresh _ N (ok x.1).1).2.step key x.2 _).map, trivial]
  · have := (stepFresh _ N (ok x.1).1).2.sim k x.2 (z x.1)
    exact ⟨this.1.map, Keys.leaves_mapped this.2 fun _ e => e⟩
theorem toNma_ruledAll (N : Counts) (Q : ℕ) (A : KeyMoves.Forger s (Bytes × Sig)) :
    toNma (ruledAll s N) (Prod.fst <$> aroundAll s Q A) = forgerAll s Q A := by
  funext k
  have e : simHost (ruledAll s N) k = simHost (bareAll s) k := by funext x s; cases x <;> rfl
  rw [forgerAll, toNma, toNma, e]

end ManyBooks

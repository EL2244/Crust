import Refine.MoulinMajorityFull.Proof.KeyMakingRuns
open Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Finset Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
variable {pts : Bool → ℕ → Fp} {ys : Ys} {m m' : Prog}

def testsAt (k : ℕ) (T : ℕ → List (Fp × Fp)) : Program Fp (ℕ → ℕ → Fp × Fp) :=
  all 4 fun n => (fun l j => l.getD j 0) <$> mergeRounds k (T n)
def capStage (r : Row) (o : ℕ → Fp) (l : ℕ → ℕ → Fp × Fp) : Program Fp (ℕ → Fp) :=
  maskedOpen true 2 (capPairs l) (capVals l o fun i => if i = 0 then r.cap0 else r.cap1)
def testSegsOf (r : Row) (c : ℕ → MoulinMajority.Num Fp) (o : ℕ → Fp) (n : ℕ) : List (Fp × Fp) :=
  (c (n / 2)).segmentsC (if n % 2 = 0 then (o (n / 2)).val + 1 else (o (n / 2) - ((if n / 2 = 0 then r.cap0 else r.cap1 : ℕ) : Fp)).val)

theorem keyTestRest_eq (r : Row) (c : ℕ → MoulinMajority.Num Fp) (o : ℕ → Fp) :
    keyTestRest r c o = testsAt 4 (testSegsOf r c o) >>= capStage r o := by
  rfl

theorem tests_round {k : ℕ} (T T' : ℕ → List (Fp × Fp))
    (h : Steps pts ys m m' ((List.range 4).map fun n => mergeRounds (k + 1) (T n)) ((List.range 4).map fun n => mergeRounds k (T' n))) :
    Steps pts ys m m' [testsAt (k + 1) T] [testsAt k T'] := by
  have h1 := h.map (fun l j => l.getD j (0 : Fp × Fp))
  simp only [List.map_map, Function.comp_def] at h1
  have h3 := (Steps.beside h1).map_one (fun l i => l.getD i 0)
  simpa only [testsAt, all_eq, List.map_map, Function.comp_def] using h3

theorem stepTest {k : ℕ} (r : Row) (o : ℕ → Fp) (kept : ℕ → Fp) (z : (ℕ → Fp) × ((ℕ → Fp) × Fp) × (ℕ → (ℕ → Fp) × Fp))
    (T T' : ℕ → List (Fp × Fp))
    (h : Steps pts ys m m' ((List.range 4).map fun n => mergeRounds (k + 1) (T n)) ((List.range 4).map fun n => mergeRounds k (T' n)))
    (fl : ∀ n < 4, (mergeRounds (k + 1) (T n)).Flies) :
    Steps pts ys m m' [testsAt (k + 1) T >>= capStage r o >>= makingEnd kept z] [testsAt k T' >>= capStage r o >>= makingEnd kept z] := by
  have ha : (testsAt (k + 1) T).Flies := all_sends (fun n hn => (map_sends _ _).2 (fl n hn)) (by norm_num)
  exact Steps.bind (Steps.bind (tests_round T T' h) ha _) (ha.bind _).1 _

theorem step16 (r : Row) (o : ℕ → Fp) (kept : ℕ → Fp) (z : (ℕ → Fp) × ((ℕ → Fp) × Fp) × (ℕ → (ℕ → Fp) × Fp))
    (T : ℕ → List (Fp × Fp)) {bits : ℕ → Fp}
    (h : Steps pts ys m m' [maskedOpen true 2 (capPairs (segsAt ((List.range 4).map T))) (capVals (segsAt ((List.range 4).map T)) o
      fun i => if i = 0 then r.cap0 else r.cap1)] [Program.done bits]) :
    Steps pts ys m m' [testsAt 0 T >>= capStage r o >>= makingEnd kept z] [makingEnd kept z bits] := by
  have e0 : testsAt 0 T = Program.done (segsAt ((List.range 4).map T)) := by
    unfold testsAt
    rw [show (all 4 fun n => (fun l j => l.getD j (0 : Fp × Fp)) <$> mergeRounds 0 (T n)) = all 4 fun n => Program.done fun j => (T n).getD j 0 from
      all_congr fun n _ => rfl, all_done]
    congr 1; funext n j
    by_cases hn : n < 4 <;> simp [hn, segsAt, List.getD_eq_getElem?_getD]
  rw [e0]
  exact Steps.bind h trivial (makingEnd kept z)

end Refine.MoulinMajorityFull.Key

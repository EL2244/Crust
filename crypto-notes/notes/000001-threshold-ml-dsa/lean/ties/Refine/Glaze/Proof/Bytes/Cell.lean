import Refine.Glaze.Proof.Bytes.Base
import Refine.Glaze.Proof.Game.Typed
import Refine.Glaze.Proof.Carried.Top.Mean
/-! # A point with one stream -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open scoped ENNReal
variable {Y : Setup} {α : Type}

theorem gives_meas {S : Sampler α} (h : Local S) (i a) : MeasurableSet (gives S i a) := by
  rw [gives_eq]; exact .iUnion fun j => (atom_dep h _ _).measurable
theorem streams_at (y : Spot) {E : Set Flow} (h : MeasurableSet E) : streams ((fun h : Spot → Flow => h y) ⁻¹' E) = flows E := by
  rw [← Measure.map_apply (measurable_pi_apply y) h, streams, Measure.infinitePi_map_eval]
theorem Law.stops [Countable α] {S : Sampler α} {p} (h : Law S p) (i) : flows (⋃ a, gives S i a)ᶜ = 0 := by
  rw [prob_compl_eq_zero_iff (.iUnion fun a => gives_meas h.near i a), measure_iUnion _ fun a => gives_meas h.near i a]
  · simp only [h.mass, PMF.tsum_coe]
  · exact fun a b n => Set.disjoint_left.2 fun f ⟨_, e⟩ ⟨_, e'⟩ => n (Prod.mk.inj (Option.some.inj (e.symm.trans e'))).1
theorem prefix_meas (L : ℕ) (x : List (Fin L → Fin 256)) : MeasurableSet {f : Flow | [string L f 0] = x} :=
  Dep.measurable (s := Finset.range L) fun f hf f' e => by
    rw [Set.mem_setOf_eq, ← hf]
    exact congrArg (fun u => [u]) (funext fun m => e _ (by simp))

/-- A sampler with the law of the oracle, whose value alone the hash gives. -/
theorem cell_of (z : Y.Point) (y : Spot) (hs : spots z = [y]) (S : Sampler (Streams.Hashes₅ Y.N z)) (law : Law S (biased z))
    (sub : ∀ v ∈ (biased z).support, v ∈ (Streams.oracles Y.N z).support)
    (iff : ∀ (X : Outer) B v, Gives X B z v ↔ X.H y.1 y.2 ∈ gives S 0 v)
    (hb : ∀ h v, Exact h z v ↔ ∀ X : Outer, (∀ y ∈ spots z, X.H y.1 y.2 = h y) → Gives X 0 z v) (na : ¬ Point.Argues z := by rintro ⟨_, f, ⟨⟩⟩ <;> exact f) :
    Nonempty (Cell z) := by
  have val {f : Flow} {v w} (e : f ∈ gives S 0 v) : ((S f 0).map (·.1)).getD w = v := by obtain ⟨j, e⟩ := e; rw [e]; rfl
  have back {f : Flow} {v w} (e : f ∈ ⋃ a, gives S 0 a) (r : ((S f 0).map (·.1)).getD w = v) : f ∈ gives S 0 v := by
    obtain ⟨a, e⟩ := Set.mem_iUnion.1 e
    rwa [← r, val e]
  have null : streams ((fun h : Spot → Flow => h y) ⁻¹' (⋃ a, gives S 0 a)ᶜ) = 0 :=
    (streams_at y (MeasurableSet.iUnion fun a => gives_meas law.near 0 a).compl).trans (law.stops 0)
  have ends : ∀ᵐ h ∂streams, h y ∈ ⋃ a, gives S 0 a := null
  refine ⟨⟨fun h w => ((S (h y) 0).map (·.1)).getD w, fun h h' w e => by rw [e y (by simp [hs])], fun w v => ?_,
    ends.mono fun h e w _ => ?_, fun _ _ c => (na c).elim, fun v x => ?_⟩⟩
  · have : {h : Spot → Flow | ((S (h y) 0).map (·.1)).getD w = v} =
        (fun h => h y) ⁻¹' (gives S 0 v ∪ ((⋃ a, gives S 0 a)ᶜ ∩ {_f | w = v})) := by
      ext h
      refine ⟨fun r => ?_, fun r => r.elim val fun ⟨n, e⟩ => ?_⟩
      · by_cases c : h y ∈ ⋃ a, gives S 0 a
        · exact .inl (back c r)
        · refine .inr ⟨c, ?_⟩
          rcases e : S (h y) 0 with _ | ⟨a, j⟩
          · simpa [e] using r
          · exact (c (Set.mem_iUnion.2 ⟨a, j, e⟩)).elim
      · rcases e' : S (h y) 0 with _ | ⟨a, j⟩
        · simpa [e'] using e
        · exact (n (Set.mem_iUnion.2 ⟨a, j, e'⟩)).elim
    rw [this]
    exact measurable_pi_apply y ((gives_meas law.near 0 v).union
      ((MeasurableSet.iUnion fun a => gives_meas law.near 0 a).compl.inter (MeasurableSet.const _)))
  · obtain ⟨a, j, e⟩ := Set.mem_iUnion.1 e
    rw [val ⟨j, e⟩]
    exact ⟨sub _ (law.pos e), fun X B => (iff _ B a).2 ⟨j, e⟩⟩
  let c (x : List (Fin Y.L → Fin 256)) := flows (gives S 0 v ∩ {f | [string Y.L f 0] = x})
  have cm (x) : MeasurableSet (gives S 0 v ∩ {f : Flow | [string Y.L f 0] = x}) := (gives_meas law.near 0 v).inter (prefix_meas _ x)
  have left (w) : streams {h | ((S (h y) 0).map (·.1)).getD w = v ∧ prefixes z h = x} = c x := by
    refine Eq.trans (measure_congr (ends.mono fun h e => propext ?_)) (streams_at y (cm x))
    show (_ ∧ prefixes z h = x) ↔ _
    rw [prefixes, hs]
    exact and_congr_left' ⟨back e, val⟩
  have E : {h : Spot → Flow | Exact h z v} = (fun h => h y) ⁻¹' gives S 0 v := by
    ext h
    refine (hb h v).trans ⟨fun e => (iff ⟨fun l x => h (l, x), default, default, default, default, default, default, default⟩ 0 v).1 (e _ fun _ _ => rfl),
      fun e X hX => (iff X 0 v).2 (by rw [hX y (by simp [hs])]; exact e)⟩
  have total : ∑' x, c x = biased z v := by
    rw [← law.mass 0 v, ← measure_iUnion _ cm, ← Set.inter_iUnion,
      Set.eq_univ_of_forall (s := ⋃ x, {f : Flow | [string Y.L f 0] = x}) fun f => Set.mem_iUnion.2 ⟨_, rfl⟩, Set.inter_univ]
    exact fun a b n => Set.disjoint_left.2 fun f e e' => n (e.2.symm.trans e'.2)
  simp only [left, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  by_cases p0 : biased z v = 0
  · rw [p0, zero_mul]
    exact le_zero_iff.1 ((ENNReal.le_tsum x).trans (total.trans p0).le)
  have pt := (biased z).apply_ne_top v
  have m (x : List (Fin Y.L → Fin 256)) : streams ((fun h => h y) ⁻¹' gives S 0 v ∩ {h | [y].map (fun y => string Y.L (h y) 0) = x}) /
      streams ((fun h => h y) ⁻¹' gives S 0 v) = c x / biased z v := by
    rw [streams_at y (gives_meas law.near 0 v), law.mass]
    exact congrArg (· / _) (streams_at y (cm x))
  have sum : HasSum (fun x => c x / biased z v) 1 := by
    rw [← ENNReal.div_self p0 pt]
    nth_rw 2 [← total]
    simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    exact ENNReal.summable.hasSum
  have em : (fun x => streams ({h : Spot → Flow | Exact h z v} ∩ {h | (spots z).map (fun y => string Y.L (h y) 0) = x}) /
      streams {h : Spot → Flow | Exact h z v}) = fun x => c x / biased z v := funext fun x => by rw [E, hs]; exact m x
  have : behind z v = ⟨_, em ▸ sum⟩ := dif_pos (em ▸ sum)
  rw [this]
  exact (ENNReal.mul_div_cancel p0 pt).symm.trans (congrArg _ (congrFun em x).symm)

end Refine.Glaze.Play

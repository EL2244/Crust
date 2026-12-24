import Refine.Glaze.Proof.Bytes.Cell
import Refine.Glaze.Proof.Bytes.Laws
import Refine.Glaze.Proof.Game.Tables
/-! # The stream of the coefficients -/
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

/-- The value that a sampler reads from the stream y. -/
def readAt (y : Spot) (S : Sampler α) (d : α) (h : Spot → Flow) : α := ((S (h y) 0).map (·.1)).getD d
theorem sampled [Countable α] (L : ℕ) (y : Spot) {S : Sampler α} {p} (law : Law S p) (d : α) :
    (∀ v, MeasurableSet {h | readAt y S d h = v}) ∧ (∀ᵐ h ∂streams, h y ∈ gives S 0 (readAt y S d h)) ∧
    ∀ v x, streams {h | readAt y S d h = v ∧ [y].map (fun y => string L (h y) 0) = x} =
      p v * leading L [y] ((fun h : Spot → Flow => h y) ⁻¹' gives S 0 v) x := by
  have val {h : Spot → Flow} {v} (e : h y ∈ gives S 0 v) : readAt y S d h = v := by obtain ⟨j, e⟩ := e; rw [readAt, e]; rfl
  have back {h : Spot → Flow} (e : h y ∈ ⋃ a, gives S 0 a) : h y ∈ gives S 0 (readAt y S d h) := by
    obtain ⟨a, e⟩ := Set.mem_iUnion.1 e
    rwa [val e]
  have all := MeasurableSet.iUnion fun a => gives_meas law.near 0 a
  have null : streams ((fun h : Spot → Flow => h y) ⁻¹' (⋃ a, gives S 0 a)ᶜ) = 0 := (streams_at y all.compl).trans (law.stops 0)
  have ends : ∀ᵐ h ∂streams, h y ∈ ⋃ a, gives S 0 a := null
  refine ⟨fun v => ?_, ends.mono fun h e => back e, fun v x => ?_⟩
  · have : {h : Spot → Flow | readAt y S d h = v} = (fun h => h y) ⁻¹' (gives S 0 v ∪ ((⋃ a, gives S 0 a)ᶜ ∩ {_f | d = v})) := by
      ext h
      have off (c : h y ∉ ⋃ a, gives S 0 a) : readAt y S d h = d := by
        rcases e : S (h y) 0 with _ | ⟨a, j⟩
        · rw [readAt, e]; rfl
        · exact (c (Set.mem_iUnion.2 ⟨a, j, e⟩)).elim
      refine ⟨fun r => ?_, fun r => r.elim val fun ⟨n, e⟩ => (off n).trans e⟩
      by_cases c : h y ∈ ⋃ a, gives S 0 a
      · exact .inl (r ▸ back c)
      · exact .inr ⟨c, (off c).symm.trans r⟩
    rw [this]
    exact measurable_pi_apply y ((gives_meas law.near 0 v).union (all.compl.inter (MeasurableSet.const _)))
  let c (x : List (Fin L → Fin 256)) := flows (gives S 0 v ∩ {f | [string L f 0] = x})
  have cm (x) : MeasurableSet (gives S 0 v ∩ {f : Flow | [string L f 0] = x}) := (gives_meas law.near 0 v).inter (prefix_meas _ x)
  have left : streams {h | readAt y S d h = v ∧ [y].map (fun y => string L (h y) 0) = x} = c x :=
    Eq.trans (measure_congr (ends.mono fun h e => propext (and_congr_left' ⟨fun r => r ▸ back e, val⟩))) (streams_at y (cm x))
  have total : ∑' x, c x = p v := by
    rw [← law.mass 0 v, ← measure_iUnion _ cm, ← Set.inter_iUnion,
      Set.eq_univ_of_forall (s := ⋃ x, {f : Flow | [string L f 0] = x}) fun f => Set.mem_iUnion.2 ⟨_, rfl⟩, Set.inter_univ]
    exact fun a b n => Set.disjoint_left.2 fun f e e' => n (e.2.symm.trans e'.2)
  rw [left]
  by_cases p0 : p v = 0
  · rw [p0, zero_mul]
    exact le_zero_iff.1 ((ENNReal.le_tsum x).trans (total.trans p0).le)
  have pt := p.apply_ne_top v
  have em : (fun x => streams ((fun h => h y) ⁻¹' gives S 0 v ∩ {h | [y].map (fun y => string L (h y) 0) = x}) /
      streams ((fun h => h y) ⁻¹' gives S 0 v)) = fun x => c x / p v := funext fun x => by
    rw [streams_at y (gives_meas law.near 0 v), law.mass]
    exact congrArg (· / _) (streams_at y (cm x))
  have sum : HasSum (fun x => c x / p v) 1 := by
    rw [← ENNReal.div_self p0 pt]
    nth_rw 2 [← total]
    simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    exact ENNReal.summable.hasSum
  have : leading L [y] ((fun h : Spot → Flow => h y) ⁻¹' gives S 0 v) = ⟨_, em ▸ sum⟩ := dif_pos (em ▸ sum)
  rw [this]
  exact (ENNReal.mul_div_cancel p0 pt).symm.trans (congrArg _ (congrFun em x).symm)

/-- Twelve elements for each attempt. -/
def byAttempt (N : ℕ) : (Fin (12 * N) → Score) ≃ (Fin N → Fin 4 → Glaze.Game.Ext) where
  toFun v n j e := v ⟨12 * n + 3 * j + e, by omega⟩
  invFun w k := w ⟨k / 12, by omega⟩ ⟨k % 12 / 3, by omega⟩ ⟨k % 3, by omega⟩
  left_inv v := funext fun k => congrArg v (Fin.ext (by dsimp only; omega))
  right_inv w := funext fun n => funext fun j => funext fun e => by
    have same {a b c} (x : a = n) (y : b = j) (z : c = e) : w a b c = w n j e := by rw [x, y, z]
    exact same (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
def weightsAt (N : ℕ) (f : Flow) (i : ℕ) : Option ((Fin N → Fin 4 → Glaze.Game.Ext) × ℕ) :=
  (scoresAt (12 * N) f i).map fun y => (byAttempt N y.1, y.2)
theorem law_weights (N : ℕ) : Law (weightsAt N) (Common.each N fun _ => Common.unif (Fin 4 → Glaze.Game.Ext)) :=
  ((law_scores (12 * N)).map (byAttempt N)).congr (fun _ _ => rfl) (by rw [← Common.unif_pi]; exact (Common.unif_map_equiv _).symm)
theorem weight_iff {l : List F} {count n : ℕ} (hn : n < count) (w : Fin 4 → Glaze.Game.Ext) :
    (∀ j : Fin 4, ext (w j) = ((List.range (4 * count)).map fun i => three (l.drop (3 * i)))[4 * n + j.val]!) ↔
      ∀ (j : Fin 4) (e : Fin 3), l[12 * n + 3 * j + e]! = field (w j e) := by
  refine forall_congr' fun j => ?_
  rw [getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range, ext, three, Moulin.coords.symm.injective.eq_iff, funext_iff]
  refine forall_congr' fun e => ?_
  rw [show (l.drop (3 * (4 * n + j.val)))[e.val]! = l[12 * n + 3 * j + e]! by
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]; congr 2; omega, eq_comm]
theorem gives_weights {N : ℕ} (h0 : 0 < N) {f : Flow} {v} : f ∈ gives (weightsAt N) 0 v ↔ ∀ n : Fin N, ∀ count > n.val, count ≤ N →
    ∃ rho ∈ (drawF f (12 * count) 0).map fun x => (List.range (4 * count)).map fun i => three (x.1.drop (3 * i)),
      ∀ j, ext (v n j) = rho[4 * n.val + j.val]! := by
  have one : f ∈ gives (weightsAt N) 0 v ↔ f ∈ gives (scoresAt (12 * N)) 0 ((byAttempt N).symm v) :=
    ⟨fun ⟨j, e⟩ => by
      obtain ⟨⟨a, k⟩, e', e⟩ := Option.map_eq_some_iff.1 e
      cases e
      exact ⟨k, by rw [Equiv.symm_apply_apply]; exact e'⟩, fun ⟨j, e⟩ => ⟨j, by rw [weightsAt, e]; simp⟩⟩
  have two (l : List F) : (∀ k : Fin (12 * N), l[k.val]! = field ((byAttempt N).symm v k)) ↔
      ∀ (n : Fin N) (j : Fin 4) (e : Fin 3), l[12 * n.val + 3 * j.val + e.val]! = field (v n j e) :=
    ⟨fun h n j e => (h ⟨_, by omega⟩).trans (congrArg field (congrFun (congrFun (congrFun ((byAttempt N).apply_symm_apply v) n) j) e)),
      fun h k => (congrArg (l[·]!) (by dsimp only; omega)).trans (h ⟨k / 12, by omega⟩ ⟨k % 12 / 3, by omega⟩ ⟨k % 3, by omega⟩)⟩
  rw [one, gives_scores]
  refine ⟨fun ⟨y, e, h⟩ n count c₁ c₂ => ?_, fun h => ?_⟩
  · rw [show 12 * N = 12 * count + 12 * (N - count) by omega] at e
    obtain ⟨p, e', u, eu⟩ := draws_prefix e
    have l : p.1.length = 12 * count := draws_length e'
    refine ⟨_, Option.mem_map_of_mem _ e', (weight_iff c₁ _).2 fun j t => Eq.trans ?_ ((two _).1 h n j t)⟩
    rw [← eu, getElem!_pos _ _ (by omega), getElem!_pos _ _ (by simp; omega), List.getElem_append_left]
  · obtain ⟨_, e, -⟩ := h ⟨0, h0⟩ N h0 le_rfl
    obtain ⟨y, e, -⟩ := Option.map_eq_some_iff.1 e
    refine ⟨y, e, (two _).2 fun n => ?_⟩
    obtain ⟨rho, e', r⟩ := h n N n.isLt le_rfl
    rw [e] at e'
    cases e'
    exact (weight_iff n.isLt _).1 r
theorem exact_weights (seed : Dig) (v : Fin (2 ^ 16) → Fin 4 → Glaze.Game.Ext) :
    {h | ∀ n : Fin (2 ^ 16), Exact (Y := Y) h (weightAt seed n) (v n)} = (fun h : Spot → Flow => h (weighing seed)) ⁻¹' gives (weightsAt (2 ^ 16)) 0 v := by
  ext h
  rw [Set.mem_preimage, gives_weights (by norm_num)]
  refine forall_congr' fun n => ⟨fun e => e ⟨fun l x => h (l, x), default, default, default, default, default, default, default⟩ fun _ _ => rfl,
    fun e X hX => ?_⟩
  have : stream X.H "glaze/check-coefficients" [str seed] = h (weighing seed) := hX (weighing seed) (by rw [spots_weight n.isLt]; simp)
  rw [← this] at e
  exact e

end Refine.Glaze.Play

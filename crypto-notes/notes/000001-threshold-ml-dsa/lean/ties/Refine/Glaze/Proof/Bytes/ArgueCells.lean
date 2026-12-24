import Refine.Glaze.Proof.Bytes.ArgueLaws
import Refine.Glaze.Proof.Bytes.Cell
import Refine.GlazeProof.Proof.ExactApart
/-! # The cells of prover and verifier -/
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
open Argument (Formed Answers Streamed streamsOf Ruled flat)
open Common (unif)
open scoped ENNReal
variable {Y : Setup}

theorem exact_arg {a : Ora₃ Y.G} (f : Formed a) (h v) : Exact h (argAt a) v ↔ Answers (curry h) (naming Y) a v := by
  cases a <;> first | exact f.elim | rfl
/-- The point has a cell, and almost each table of streams answers it. -/
def Answered (a : Ora₃ Y.G) : Prop := Nonempty (Cell (argAt a)) ∧
  ∀ᵐ h ∂streams, ∀ w, ∃ v, Answers (curry h) (naming Y) a v ∧ unruled a v = unruled a w
/-- A point whose value, up to the free rows, is an event of its streams. -/
theorem arg_cell (a : Ora₃ Y.G) (f : Formed a) (E : a.Ans → Set (Spot → Flow)) (B : ℝ≥0∞) (iff : ∀ h v, Answers (curry h) (naming Y) a v ↔ h ∈ E v)
    (near : ∀ h h' v, (∀ y ∈ streamsOf (naming Y) a, h y = h' y) → h ∈ E v → h' ∈ E v) (meas : ∀ v, MeasurableSet (E v))
    (one : ∀ h v v', h ∈ E v → h ∈ E v' → unruled a v = unruled a v' → v = v') (all : ∀ᵐ h ∂streams, ∀ w, ∃ v, h ∈ E v ∧ unruled a v = unruled a w)
    (mass : ∀ v, a.law v = streams (E v) * B) (gives : ∀ h v, h ∈ E v → ∀ (X : Outer) n, Gives (X.over h) n (argAt a) v) :
    Answered a := by
  have ex (h v) : Exact h (argAt a) v ↔ h ∈ E v := (exact_arg f h v).trans (iff h v)
  refine ⟨?_, by simpa only [iff] using all⟩
  refine Cell.of _ rfl (unruled a) (fun _ => B) (fun h h' v e => ?_) (fun v => ?_) (fun h v v' => ?_) ?_ (fun v => ?_) (fun h v => ?_) fun h g _ => ?_
  · rw [ex, ex]; exact near h h' v (spots_arg f ▸ e)
  · simp only [ex]; exact meas v
  · rw [ex, ex]; exact one h v v'
  · simpa only [ex] using all
  · simp only [ex]; exact mass v
  · rw [ex]; exact gives h v
  · simp only [reread, exact_arg f, f, true_and]
/-- The same for one stream and a sampler whose value the point shows. -/
theorem one_cell {β : Type} [Countable β] (a : Ora₃ Y.G) (f : Formed a) {y : Spot} (hy : streamsOf (naming Y) a = [y]) {S : Sampler β} {p} (law : Law S p)
    (enc : a.Ans → β) (B : ℝ≥0∞) (iff : ∀ (s s' : Flow) v, Streamed s s' a v ↔ s ∈ gives S 0 (enc v))
    (one : ∀ v v', enc v = enc v' → unruled a v = unruled a v' → v = v') (all : ∀ s x j w, S s 0 = some (x, j) → ∃ v, enc v = x ∧ unruled a v = unruled a w)
    (mass : ∀ v, a.law v = p (enc v) * B) (own : ∀ h v, h y ∈ gives S 0 (enc v) → ∀ (X : Outer) n, Gives (X.over h) n (argAt a) v) :
    Answered a := by
  refine arg_cell a f (fun v => (fun h => h y) ⁻¹' gives S 0 (enc v)) B (fun h v => ?_) (fun h h' v e m => ?_)
    (fun v => measurable_pi_apply y (law.measurable ..)) (fun h v v' ⟨_, c⟩ ⟨_, d⟩ => one v v' (Prod.mk.inj (Option.some.inj (c.symm.trans d))).1) ?_
    (fun v => by rw [streams_at y (law.measurable ..), law.mass, mass]) own
  · rw [Answers, hy]; exact iff _ _ v
  · rwa [Set.mem_preimage, ← e y (by rw [hy]; exact .head _)]
  · have := law.ends 0
    rw [← Measure.infinitePi_map_eval (fun _ : Spot => flows) y] at this
    exact (ae_of_ae_map (measurable_pi_apply y).aemeasurable this).mono fun h ⟨⟨x, j⟩, e⟩ w =>
      let ⟨v, c, d⟩ := all _ x j w e; ⟨v, ⟨j, c ▸ e⟩, d⟩
theorem two_mass {x y : Spot} (a : x ≠ y) {A B : Set Flow} (mA : MeasurableSet A) (mB : MeasurableSet B) :
    streams {h | h x ∈ A ∧ h y ∈ B} = flows A * flows B := by
  let t (s : Spot) : Set Flow := if s = x then A else B
  have : {h : Spot → Flow | h x ∈ A ∧ h y ∈ B} = (({x, y} : Finset Spot) : Set Spot).pi t := by ext h; simp [t, a.symm]
  rw [this, streams, Measure.infinitePi_pi _ fun s _ => by unfold t; split_ifs <;> assumption, Finset.prod_pair a]
  simp only [t, if_true, if_neg a.symm]

theorem answered_arg (a : Ora₃ Y.G) (f : Formed a) : Answered a := by
  have P0 : (Moulin.P : ℝ≥0∞) ≠ 0 := by norm_num [Moulin.P]
  cases a with
  | tree => exact f.elim
  | leaf | node | block =>
    exact one_cell _ f rfl (law_string 48) id 1 (fun _ _ _ => gives_string.symm) (fun _ _ e _ => e) (fun _ x _ _ _ => ⟨x, rfl, rfl⟩)
      (fun _ => (mul_one _).symm) fun _ _ _ _ _ => trivial
  | entries b k x salt =>
    refine one_cell _ f rfl (law_string 48) id 1 (fun _ _ _ => gives_string.symm) (fun _ _ e _ => e) (fun _ x _ _ _ => ⟨x, rfl, rfl⟩)
      (fun _ => (mul_one _).symm) fun h v e X _ _ _ => ?_
    have l : (leafList x).length = 1035 := by rw [leafList, Argument.listed, List.length_map, Argument.lengths.1]
    show Argument.leafDigest _ _ _ _ _ _ = _
    rw [Argument.leafDigest, l, Argument.digest]
    refine (congrArg (· ++ _) (gives_string.1 e).symm).trans (List.ext_getElem ?_ fun j _ _ => ?_)
    · simp only [List.length_append, str, List.length_ofFn, List.length_replicate]; rfl
    · simp only [str, List.getElem_append, List.length_ofFn, List.getElem_ofFn, widen, List.getElem_replicate, id]
  | degree =>
    refine one_cell _ f rfl (law_rows 20 88) (fun v => .ofFn fun j => flat (v j)) 1 (fun _ _ _ => matrix_iff) (fun v v' e _ => ?_)
      (fun s x j _ e => ?_) (fun v => ?_) fun _ _ _ _ _ => trivial
    · exact funext fun j => Argument.flat_same' (congrFun (List.ofFn_injective e) j)
    · obtain ⟨a, b⟩ := Argument.matrix_sized (matrix_iff.2 ⟨j, e⟩)
      refine ⟨fun j k r => (x.getD j []).getD (k * 22 + r) 0, List.ext_getElem (by rw [List.length_ofFn, a]) fun i _ c => ?_, rfl⟩
      rw [List.getElem_ofFn]
      dsimp only
      rw [List.getD_eq_getElem _ _ c]
      exact Argument.flat_of_list (m := 4) (n := 22) _ (b _ (List.getElem_mem c)) 0
    · simp only [Argument.flat_eq]
      rw [← (law_rows 20 88).mass 0, rows_mass (r := 20) (n := 88), mul_one]
      exact unif_mass (by simp only [Nat.card_fun, card_score, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin, ← pow_mul]) v
  | mix =>
    refine one_cell _ f rfl (law_rows 5 762) (fun v => .ofFn fun j => .ofFn fun t => v j (placeOf t)) ((Moulin.P : ℝ≥0∞) ^ 215)⁻¹
      (fun _ _ _ => mix_iff.trans matrix_iff) (fun v v' e r => funext fun j => funext fun i => ?_) (fun s x j w e => ?_) (fun v => ?_)
      fun _ _ _ _ _ => trivial
    · by_cases c : Ruled i
      · obtain ⟨t, rfl⟩ := ruled_place c
        exact congrFun (List.ofFn_injective (congrFun (List.ofFn_injective e) j)) t
      · rcases i with i | i
        · simpa only [unruled, if_neg c] using congrFun (congrFun r j) i
        · exact (c trivial).elim
    · obtain ⟨a, b⟩ := Argument.matrix_sized (matrix_iff.2 ⟨j, e⟩)
      refine ⟨fun j i => if Ruled i then Argument.mixOf (x.getD j []) i else w j i, Eq.trans ?_ (Argument.rows_of_list _ a b 0),
        funext fun j => funext fun r => ?_⟩
      · exact congrArg List.ofFn (funext fun j => congrArg List.ofFn (funext fun t => (if_pos (mix_place [] t).1).trans (mix_place _ t).2))
      · simp only [unruled]; split <;> rfl
    · rw [← (law_rows 5 762).mass 0, rows_mass (r := 5) (n := 762), ← ENNReal.mul_inv (.inl (pow_ne_zero _ P0)) (.inr (pow_ne_zero _ P0)), ← pow_add]
      exact unif_mass (by simp only [Nat.card_fun, Nat.card_sum, card_law, card_score, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin,
        ← pow_mul]) v
  | points =>
    refine one_cell _ f rfl law_points List.ofFn 1 (fun _ _ _ => points_iff) (fun _ _ e _ => List.ofFn_injective e) (fun s x j _ e => ?_)
      (fun v => ?_) fun _ _ _ _ _ => trivial
    · exact ⟨_, Argument.ofFn_getD x (draws_of e).1 0, rfl⟩
    · rw [mul_one, newLaw_tuple (by convert six_le)]
      rfl
  | finish t q v nonce =>
    obtain ⟨x, y, e⟩ : ∃ x y, streamsOf (naming Y) (.finish t q v nonce) = [x, y] := ⟨_, _, rfl⟩
    have ne : x ≠ y := by have := Argument.streams_nodup (K := naming Y) (.finish t q v nonce); rw [e] at this; simpa using this
    have work := law_low 4096 (2 ^ 52) 8 (by norm_num)
    refine arg_cell _ f (fun u => {h | h x ∈ gives (lowAt 4096 8) 0 u.1 ∧ h y ∈ gives placesAt 0 u.2}) 1 (fun h u => ?_) (fun h h' u c m => ?_)
      (fun u => by
        rw [Set.setOf_and]
        exact (measurable_pi_apply x (work.measurable 0 u.1)).inter (measurable_pi_apply y (law_places.measurable 0 u.2)))
      (fun h u u' ⟨⟨_, a⟩, _, b⟩ ⟨⟨_, c⟩, _, d⟩ _ => Prod.ext (Prod.mk.inj (Option.some.inj (a.symm.trans c))).1
        (Prod.mk.inj (Option.some.inj (b.symm.trans d))).1) ?_ (fun u => ?_) fun _ _ _ _ _ => trivial
    · rw [Answers, e]
      exact and_congr ((gives_fun (S := fun s i => Fin.ofNat 4096 (number (read s i 8))) (e := (· + 8))).trans Fin.ext_iff).symm places_iff
    · rwa [Set.mem_setOf_eq, ← c x (by simp [e]), ← c y (by simp [e])]
    · have := law_places.ends 0
      rw [← Measure.infinitePi_map_eval (fun _ : Spot => flows) y] at this
      exact (ae_of_ae_map (measurable_pi_apply y).aemeasurable this).mono fun h ⟨⟨s, j⟩, c⟩ _ => ⟨(_, s), ⟨⟨_, rfl⟩, j, c⟩, rfl⟩
    · rw [two_mass ne (work.measurable ..) (law_places.measurable ..), work.mass, law_places.mass, mul_one]
      exact finish_mass u
theorem arg_cells (z : Y.Point) (n : Point.Argues z) : Nonempty (Cell z) := let ⟨a, f, e⟩ := n; e ▸ (answered_arg a f).1
theorem rereads : Rereads := fun Y => by
  haveI : Countable (Ora₃ Y.G) := (show Injective (argAt (Y := Y)) from fun _ _ e => by cases e; rfl).countable
  have one (a : Ora₃ Y.G) : ∀ᵐ h ∂streams, ∀ g : Y.Tables, Formed a → Answers (curry h) (naming Y) a (reread h g (argAt a)) ∧
      (Y.Drawn g → reread h g (argAt a) ∈ (Streams.oracles Y.N (argAt a)).support) := by
    by_cases f : Formed a
    swap; · exact .of_forall fun _ _ c => (f c).elim
    obtain ⟨⟨c⟩, all⟩ := answered_arg a f
    filter_upwards [all, c.gives] with h e s g _
    refine ⟨?_, fun d => c.own h g ⟨a, f, rfl⟩ ▸ (s _ (d _)).1⟩
    obtain ⟨v, p⟩ := e (g (argAt a))
    have ex : ∃ v, Formed a ∧ Answers (curry h) (naming Y) a v ∧ unruled a v = unruled a (g (argAt a)) := ⟨v, f, p⟩
    simp only [reread, anyOf, dif_pos ex, Option.getD_some]
    exact ex.choose_spec.2.1
  refine (ae_all_iff.2 one).mono fun h e g => ⟨fun a f => (e a g f).1, fun d z => ?_⟩
  rcases z with (_ | _ | a) | _ <;> try exact d _
  by_cases f : Formed a
  · exact (e a g f).2 d
  · exact (reread_off h g f).symm ▸ d _

end Refine.Glaze.Play

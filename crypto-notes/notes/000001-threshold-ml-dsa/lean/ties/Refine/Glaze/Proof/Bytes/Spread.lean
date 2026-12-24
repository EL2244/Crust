import Refine.Glaze.Proof.Bytes.World
import Refine.Glaze.Proof.Bytes.Mix
import Refine.Glaze.Proof.Carried.StartArg
/-! # A place read whole, or point by point -/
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
open Common.Threshold.Witness (lazy_eq_lintegral measurable_fixed)
variable {Y : Setup} {α : Type}

instance (c : Place Y) : MeasurableSpace (Place.Val Y c) := ⊤
instance (c : Place Y) : DiscreteMeasurableSpace (Place.Val Y c) := ⟨fun _ => trivial⟩
instance (c : Place Y) : Countable (Place.Val Y c) := by cases c <;> infer_instance
def Place.law : (c : Place Y) → PMF (Place.Val Y c)
  | .inl z => biased z
  | .inr _ => Common.each (2 ^ 16) fun _ => Common.unif (Fin 4 → Glaze.Game.Ext)
/-- A weight is read from its place. -/
def grouped : (c : Place Y) → Prog (Place Y) (Place.Val Y) (Place.Val Y c)
  | .inl (.inl (.inr (.inl (.inr (.weights seed n))))) => if h : n < 2 ^ 16 then (· ⟨n, h⟩) <$> call (R := Place.Val Y) (.inr seed)
      else call (R := Place.Val Y) (.inl (weightAt seed n))
  | c => call c
def Shared (z : Y.Point) : Prop := ∃ seed n, n < 2 ^ 16 ∧ z = weightAt seed n
theorem grouped_own {c : Place Y} (h : ∀ z, c = .inl z → ¬ Shared z) : grouped c = call c := by
  unfold grouped
  split
  · exact dif_neg fun l => h _ rfl ⟨_, _, l, rfl⟩
  · rfl
theorem fixed_grouped {u w : (c : Place Y) → Place.Val Y c} (h : ∀ c, (∀ z, c = .inl z → ¬ Shared z) → u c = w c)
    (e : ∀ seed (n : Fin (2 ^ 16)), u (.inr seed) n = w (.inl (weightAt seed n))) (c) : fixed u (grouped c) = .pure (w c) := by
  by_cases s : ∀ z, c = .inl z → ¬ Shared z
  · rw [grouped_own s, ← h c s]; rfl
  · push_neg at s
    obtain ⟨_, rfl, seed, n, l, rfl⟩ := s
    rw [grouped, dif_pos l, fix_map]
    exact (PMF.pure_map _ _).trans (congrArg _ (e seed ⟨n, l⟩))
def gather (g : Y.Tables) : (c : Place Y) → Place.Val Y c | .inl z => g z | .inr seed => fun n => g (weightAt seed n)
def parted : (c : Place Y) → Y.Tables × Y.Tables → Place.Val Y c
  | .inl z, p => if Shared z then p.1 z else p.2 z
  | .inr seed, p => fun n => p.2 (weightAt seed n)
theorem tuple_law {Z W : Type} {V : Z → Type} [∀ z, MeasurableSpace (V z)] [MeasurableSpace W] [DiscreteMeasurableSpace W] [Countable W]
    (μ : (z : Z) → Measure (V z)) [∀ z, IsProbabilityMeasure (μ z)] {N : ℕ} (pt : Fin N → Z) (inj : Injective pt) (r : ∀ n, V (pt n) → W)
    (m : ∀ n, Measurable (r n)) (l : PMF W) (law : ∀ n, (μ (pt n)).map (r n) = l.toMeasure) (v : Fin N → W) :
    ((Measure.infinitePi μ).prod (Measure.infinitePi μ)) {p | (fun n => r n (p.2 (pt n))) = v} = Common.each N (fun _ => l) v := by
  have ms (n) : Measurable fun p : ((z : Z) → V z) × ((z : Z) → V z) => r n (p.2 (pt n)) := (m n).comp ((measurable_pi_apply _).comp measurable_snd)
  have := Cells.map_cells μ μ (fun _ : Fin N => l.toMeasure) (fun n p => r n (p.2 (pt n))) ms (fun _ => ∅) (fun n => {pt n})
    (fun n p p' _ e => congrArg (r n) (e _ rfl)) (fun a b n => ⟨Set.disjoint_empty _, Set.disjoint_singleton.2 fun e => n (inj e)⟩) fun n => by
      rw [← law n, ← Measure.infinitePi_map_eval μ (pt n), Measure.map_map (m n) (measurable_pi_apply _)]
      conv_rhs => rw [← Measure.snd_prod (μ := Measure.infinitePi μ) (ν := Measure.infinitePi μ), Measure.snd,
        Measure.map_map ((m n).comp (measurable_pi_apply _)) measurable_snd]
      rfl
  have box : MeasurableSet (Set.pi (Finset.univ : Finset (Fin N)) fun n => {v n}) :=
    MeasurableSet.pi (Set.to_countable _) fun _ _ => MeasurableSet.of_discrete
  have e := congrArg (· (Set.pi (Finset.univ : Finset (Fin N)) fun n => {v n})) this
  rw [Measure.map_apply (Measurable.of_eval ms) box, Measure.infinitePi_pi _ fun _ _ => MeasurableSet.of_discrete] at e
  rw [Common.each_apply, ← Finset.prod_congr rfl fun n _ => PMF.toMeasure_apply_singleton l (v n) MeasurableSet.of_discrete, ← e]
  congr 1
  ext p
  simp [funext_iff]
theorem biased_weight (seed : Dig) (n : ℕ) : biased (Y := Y) (weightAt seed n) = Common.unif (Fin 4 → Glaze.Game.Ext) :=
  congrArg (fun i => @Common.unif (Fin 4 → Glaze.Game.Ext) i _) (Subsingleton.elim _ _)
theorem tuple_mass {Z W : Type} {V : Z → Type} [∀ z, MeasurableSpace (V z)] [MeasurableSpace W] [DiscreteMeasurableSpace W] [Countable W]
    (μ : (z : Z) → Measure (V z)) [∀ z, IsProbabilityMeasure (μ z)] {N : ℕ} (pt : Fin N → Z) (inj : Injective pt) (r : ∀ n, V (pt n) → W)
    (m : ∀ n, Measurable (r n)) (l : PMF W) (law : ∀ n, (μ (pt n)).map (r n) = l.toMeasure) (v : Fin N → W) {q : PMF (Fin N → W)}
    (e : Common.each N (fun _ => l) = q) : ((Measure.infinitePi μ).prod (Measure.infinitePi μ)) {p | (fun n => r n (p.2 (pt n))) = v} = q v :=
  e ▸ tuple_law μ pt inj r m l law v
theorem parted_meas (c : Place Y) : Measurable (parted c) := by
  rcases c with z | seed
  · unfold parted
    by_cases s : Shared z <;> simp only [s, if_true, if_false]
    exacts [(measurable_pi_apply z).comp measurable_fst, (measurable_pi_apply z).comp measurable_snd]
  · refine @measurable_to_countable' _ _ ⊤ _ _ _ fun v => ?_
    rw [show parted (.inr seed) ⁻¹' {v} = ⋂ n : Fin (2 ^ 16), (fun p : Y.Tables × Y.Tables => p.2 (weightAt seed n)) ⁻¹' {v n} from
      Set.ext fun p => by simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]; exact funext_iff]
    exact .iInter fun n => ((measurable_pi_apply _).comp measurable_snd) trivial
theorem parted_mass (seed : Dig) (v) : ((Common.Threshold.Witness.drawn (biased (Y := Y))).prod (Common.Threshold.Witness.drawn biased))
    (parted (.inr seed) ⁻¹' {v}) = Common.each (2 ^ 16) (fun _ => Common.unif (Fin 4 → Glaze.Game.Ext)) v := by
  letI : MeasurableSpace (Fin 4 → Glaze.Game.Ext) := ⊤
  haveI : DiscreteMeasurableSpace (Fin 4 → Glaze.Game.Ext) := ⟨fun _ => trivial⟩
  exact tuple_mass (fun z => (biased (Y := Y) z).toMeasure) (fun n : Fin (2 ^ 16) => weightAt seed n) (fun a b e => Fin.ext (by
      simpa only [Sum.inl.injEq, Sum.inr.injEq, Ora₂.weights.injEq, true_and] using e))
    (fun _ => id) (fun _ => measurable_id) (Common.unif (Fin 4 → Glaze.Game.Ext)) (fun n => Measure.map_id.trans (by rw [biased_weight])) v rfl
theorem law_inr (seed : Dig) : Place.law (Y := Y) (.inr seed) = Common.each (2 ^ 16) fun _ => Common.unif (Fin 4 → Glaze.Game.Ext) := by
  rw [Place.law]
theorem parted_map (c : Place Y) (μ : Measure (Y.Tables × Y.Tables)) (h : ∀ v, μ (parted c ⁻¹' {v}) = c.law v) :
    μ.map (parted c) = c.law.toMeasure := Measure.ext_of_singleton fun v => by
  rw [Measure.map_apply (parted_meas c) MeasurableSet.of_discrete, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete, h]
theorem parted_law : ((Common.Threshold.Witness.drawn (biased (Y := Y))).prod (Common.Threshold.Witness.drawn biased)).map (fun p c => parted c p) =
    Common.Threshold.Witness.drawn Place.law := by
  refine Cells.map_cells _ _ _ parted parted_meas (fun | .inl z => {y | y = z ∧ Shared z} | .inr _ => ∅)
    (fun | .inl z => {y | y = z ∧ ¬ Shared z} | .inr seed => {y | ∃ n : Fin (2 ^ 16), y = weightAt seed n}) ?_ ?_ ?_
  · rintro (z | seed) p p' e e'
    · show (if Shared z then p.1 z else p.2 z) = if Shared z then p'.1 z else p'.2 z
      split
      exacts [e z ⟨rfl, ‹_›⟩, e' z ⟨rfl, ‹_›⟩]
    · exact funext fun n => e' _ ⟨n, rfl⟩
  · rintro (z | s) (z' | s') n
    · exact ⟨Set.disjoint_left.2 fun y b b' => n (by rw [← b.1, ← b'.1]), Set.disjoint_left.2 fun y b b' => n (by rw [← b.1, ← b'.1])⟩
    · exact ⟨Set.disjoint_empty _, Set.disjoint_left.2 fun y b ⟨m, b'⟩ => b.2 ⟨_, _, m.isLt, b.1.symm.trans b'⟩⟩
    · exact ⟨Set.empty_disjoint _, Set.disjoint_left.2 fun y ⟨m, b'⟩ b => b.2 ⟨_, _, m.isLt, b.1.symm.trans b'⟩⟩
    · exact ⟨Set.disjoint_empty _, Set.disjoint_left.2 fun y ⟨m, b⟩ ⟨m', b'⟩ => n (by
        have := b.symm.trans b'
        simp only [Sum.inl.injEq, Sum.inr.injEq, Ora₂.weights.injEq] at this
        rw [this.1])⟩
  · rintro (z | seed)
    · have one : parted (.inl z) = if Shared z then (fun g : Y.Tables => g z) ∘ Prod.fst else (fun g : Y.Tables => g z) ∘ Prod.snd :=
        funext fun p => by show (if Shared z then p.1 z else p.2 z) = _; split <;> rfl
      rw [one]
      split
      · rw [← Measure.map_map (measurable_pi_apply z) measurable_fst, ← Measure.fst, Measure.fst_prod, Measure.infinitePi_map_eval]; rfl
      · rw [← Measure.map_map (measurable_pi_apply z) measurable_snd, ← Measure.snd, Measure.snd_prod, Measure.infinitePi_map_eval]; rfl
    · exact parted_map (.inr seed) _ fun v => (parted_mass seed v).trans (by rw [law_inr])
/-- To read places whole is to read their points. -/
theorem split_places (R : Prog (Place Y) (Place.Val Y) α) (a : α) :
    Common.lazy Place.law (R.via grouped) (fun _ => none) a = Common.lazy biased (R.via spread) (fun _ => none) a := by
  have M : Measurable fun (p : Y.Tables × Y.Tables) c => parted c p := Measurable.of_eval parted_meas
  rw [lazy_eq_lintegral, lazy_eq_lintegral, ← parted_law]
  erw [lintegral_map (measurable_fixed (R.via grouped) a) M]
  conv_rhs => rw [← Measure.snd_prod (μ := Common.Threshold.Witness.drawn (biased (Y := Y)))
    (ν := Common.Threshold.Witness.drawn (biased (Y := Y))), Measure.snd]
  erw [lintegral_map (measurable_fixed (R.via spread) a) measurable_snd]
  refine lintegral_congr fun p => ?_
  rw [fixed_through (w := gather p.2) (fixed_grouped (fun c s => ?_) fun _ _ => rfl), fixed_through (w := gather p.2) fun c => ?_]
  · rcases c with z | seed
    exacts [rfl, fixed_each₅ _ _ _ _ fun _ => rfl]
  · rcases c with z | seed
    exacts [if_neg (s z rfl), rfl]
/-- The calls of points go to their places. -/
def toPlaces : (y : Y.Point ⊕ Spot) → Prog (Place Y ⊕ Spot) (Cells.Both (Place.Val Y) (Pre Y)) (Cells.Both (Streams.Hashes₅ Y.N) (Pre Y) y)
  | .inl z => (grouped (.inl z)).via fun c => call (R := Cells.Both (Place.Val Y) (Pre Y)) (.inl c)
  | .inr y => call (R := Cells.Both (Place.Val Y) (Pre Y)) (.inr y)
theorem places_filled (Q : OnBoth Y α) (t) : (Q.via toPlaces).serve fillIn t = (Q.serve fillOn t).via grouped := by
  rw [Common.serve_via, Common.via_serve]
  congr 1
  funext y t
  rcases y with z | y
  · have up {β : Type} (p : Prog (Place Y) (Place.Val Y) β) :
        (p.via fun c => call (R := Cells.Both (Place.Val Y) (Pre Y)) (.inl c)).serve fillIn t = (·, t) <$> p := by
      induction p with
      | ret a => rfl
      | draw q c ih => exact congrArg (Prog.draw q) (funext ih)
      | ask z c ih => exact congrArg (Prog.ask z) (funext ih)
    rw [toPlaces, up, fillOn, Common.via_map, Common.via_call]
  · rw [toPlaces, Common.serve_call, fillOn]
    unfold fillIn Cells.fill
    dsimp only
    cases e : ownerOf (Y := Y) y with
    | none => cases t.2 y <;> rfl
    | some c =>
      dsimp only
      cases t.1 c
      swap; · rfl
      have : grouped c = call c := grouped_own fun z ez ⟨_, _, _, w⟩ => by
        have := anyOf_some (P := fun c : Place Y => y ∈ c.spots) e
        rw [ez, w] at this
        cases this
      simp only [Option.elim_none, Common.via_bind, Common.via_call, this, Common.via_sample]
      rfl

end Refine.Glaze.Play

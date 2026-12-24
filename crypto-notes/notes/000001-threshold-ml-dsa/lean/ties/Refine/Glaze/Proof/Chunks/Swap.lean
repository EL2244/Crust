import Refine.Glaze.Proof.Chunks.Segments
/-! # A stream read whole, or in pieces -/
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

@[reducible] def noBytes : Zero Bytes := ⟨[]⟩
attribute [local instance] noBytes
abbrev Cuts (Y : Setup) : Y.Point ⊕ Dig × ℕ → Type := Two (Streams.Hashes₅ Y.N) fun _ => Pre Y
def toSpots : (y : Y.Point ⊕ Dig × ℕ) → OnBoth Y (Cuts Y y)
  | .inl z => call (R := Cells.Both (Streams.Hashes₅ Y.N) (Pre Y)) (.inl z)
  | .inr (s, c) => upTo c <$> call (R := Cells.Both (Streams.Hashes₅ Y.N) (Pre Y)) (.inr (weighing s))
def toPieces : (y : Y.Point ⊕ Dig × ℕ) → Prog (Y.Point ⊕ Piece) (Cells.Both (Streams.Hashes₅ Y.N) Bytes) (Cuts Y y)
  | .inl z => call (R := Cells.Both (Streams.Hashes₅ Y.N) Bytes) (.inl z)
  | .inr (s, c) => (chunksOf Y.L s c).via fun p => call (R := Cells.Both (Streams.Hashes₅ Y.N) Bytes) (.inr p)
def pieceOf : Piece → Option Y.Point | (s, some n) => some (weightAt s n) | (_, none) => none
def behindP : (z : Y.Point) → Streams.Hashes₅ Y.N z → PMF (List Bytes)
  | .inl (.inr (.inl (.inr (.weights _ n)))), v =>
    if n < 2 ^ 16 then ((Common.given segments (weightOf ·.1 = v)).map (·.2)).map ([·]) else .pure []
  | _, _ => .pure []
abbrev fillP (Y : Setup) := Cells.fill (V := Streams.Hashes₅ Y.N) pieceOf (fun _ _ => 0) behindP ((Common.unif (Pre Y)).map str)
abbrev Fine (Y : Setup) : Y.Point ⊕ Piece → Type := Cells.Held (Streams.Hashes₅ Y.N) Bytes
abbrev fineLaw (Y : Setup) := Cells.law (V := Streams.Hashes₅ Y.N) pieceOf biased behindP ((Common.unif (Pre Y)).map str)
  (fun _ => none) (fun _ => none, fun _ => none)
instance (c : Y.Point ⊕ Piece) : MeasurableSpace (Fine Y c) := ⊤
instance (c : Y.Point ⊕ Piece) : DiscreteMeasurableSpace (Fine Y c) := ⟨fun _ => trivial⟩
instance (c : Y.Point ⊕ Piece) : Countable (Fine Y c) := by cases c <;> infer_instance
def Bit (Y : Setup) : Piece → Type | (_, some _) => List F × Bytes | (_, none) => Pre Y
instance (p : Piece) : MeasurableSpace (Bit Y p) := ⊤
instance (p : Piece) : DiscreteMeasurableSpace (Bit Y p) := ⟨fun _ => trivial⟩
instance (p : Piece) : Countable (Bit Y p) := by rcases p with ⟨_, _ | _⟩ <;> unfold Bit <;> infer_instance
def bitLaw (Y : Setup) : (p : Piece) → PMF (Bit Y p) | (_, some _) => segments | (_, none) => Common.unif (Pre Y)
abbrev Both₈ (Y : Setup) := ((c : Place Y ⊕ Spot) → Cells₆ Y c) × ((p : Piece) → Bit Y p)
abbrev both₈ (Y : Setup) := (Common.Threshold.Witness.drawn (cellLaw Y)).prod (Common.Threshold.Witness.drawn (bitLaw Y))
def bitsAt (s : Dig) (t : Both₈ Y) : (Fin (2 ^ 16) → List F × Bytes) × Pre Y := (fun n => t.2 (s, some n), t.2 (s, none))
def coarse : (c : Place Y ⊕ Spot) → Both₈ Y → Cells₆ Y c
  | .inl (.inr s), t => joinedUp Y.L (bitsAt s t)
  | c, t => t.1 c
def fine : (c : Y.Point ⊕ Piece) → Both₈ Y → Fine Y c
  | .inl (.inl (.inr (.inl (.inr (.weights s n))))), t => if h : n < 2 ^ 16 then (weightOf (t.2 (s, some ⟨n, h⟩)).1, [(t.2 (s, some ⟨n, h⟩)).2])
      else ((t.1 (.inl (.inl (weightAt s n)))).1, [])
  | .inl z, t => ((t.1 (.inl (.inl z))).1, [])
  | .inr (_, some _), _ => 0
  | .inr (s, none), t => str (t.2 (s, none))
theorem fine_own {z : Y.Point} (h : ¬ Shared z) (t) : fine (.inl z) t = ((t.1 (.inl (.inl z))).1, []) := by
  rcases z with (_ | (_ | z) | _) | _ <;> try rfl
  cases z <;> first | rfl | exact dif_neg fun l => h ⟨_, _, l, rfl⟩
theorem behind_own {z : Y.Point} (h : ¬ Shared z) (v) : behindP z v = .pure [] := by
  rcases z with (_ | (_ | z) | _) | _ <;> try rfl
  cases z <;> first | rfl | exact if_neg fun l => h ⟨_, _, l, rfl⟩

theorem left_law {β : Type} (_ : MeasurableSpace β) (c) (f : Cells₆ Y c → β) : (both₈ Y).map (fun t => f (t.1 c)) = ((cellLaw Y c).map f).toMeasure := by
  have m : Measurable f := measurable_from_top
  rw [← PMF.toMeasure_map _ _ m, ← Measure.infinitePi_map_eval (fun c => (cellLaw Y c).toMeasure) c, Measure.map_map m (measurable_pi_apply _)]
  conv_rhs => rw [← Measure.fst_prod (μ := Measure.infinitePi fun c => (cellLaw Y c).toMeasure) (ν := Common.Threshold.Witness.drawn (bitLaw Y)), Measure.fst,
    Measure.map_map (m.comp (measurable_pi_apply _)) measurable_fst]
  rfl
theorem right_law {β : Type} (_ : MeasurableSpace β) (p) (f : Bit Y p → β) : (both₈ Y).map (fun t => f (t.2 p)) = ((bitLaw Y p).map f).toMeasure := by
  have m : Measurable f := measurable_from_top
  rw [← PMF.toMeasure_map _ _ m, ← Measure.infinitePi_map_eval (fun c => (bitLaw Y c).toMeasure) p, Measure.map_map m (measurable_pi_apply _)]
  conv_rhs => rw [← Measure.snd_prod (ν := Measure.infinitePi fun c => (bitLaw Y c).toMeasure) (μ := Common.Threshold.Witness.drawn (cellLaw Y)), Measure.snd,
    Measure.map_map (m.comp (measurable_pi_apply _)) measurable_snd]
  rfl
theorem map_to {β γ : Type} [MeasurableSpace γ] [Countable β] (μ : Measure γ) (φ : γ → β) (p : PMF β) (m : @Measurable _ _ _ ⊤ φ)
    (h : ∀ x, μ (φ ⁻¹' {x}) = p x) : @Measure.map _ _ _ ⊤ φ μ = @PMF.toMeasure _ ⊤ p := by
  letI : MeasurableSpace β := ⊤
  haveI : DiscreteMeasurableSpace β := ⟨fun _ => trivial⟩
  exact Measure.ext_of_singleton fun x => by
    rw [Measure.map_apply m MeasurableSet.of_discrete, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete, h]
theorem box_mass {S : Type} {N : ℕ} {W : S × Option (Fin N) → Type} [∀ p, MeasurableSpace (W p)] [∀ p, DiscreteMeasurableSpace (W p)]
    (l : ∀ p, PMF (W p)) (s : S) (v : ∀ p, W p) : MeasurableSet {g : ∀ p, W p | ∀ o, g (s, o) = v (s, o)} ∧
    Measure.infinitePi (fun p => (l p).toMeasure) {g | ∀ o, g (s, o) = v (s, o)} = (∏ n, l (s, some n) (v (s, some n))) * l (s, none) (v (s, none)) := by
  have e : {g : ∀ p, W p | ∀ o, g (s, o) = v (s, o)} = Set.pi (Finset.univ.map ⟨Prod.mk s, Prod.mk_right_injective s⟩ : Finset (S × Option (Fin N))) fun p => {v p} :=
    Set.ext fun g => ⟨fun h p hp => by obtain ⟨o, -, rfl⟩ := Finset.mem_map.1 hp; exact h o, fun h o => h (s, o) (by simp)⟩
  rw [e]
  refine ⟨.pi (Finset.countable_toSet _) fun _ _ => .of_discrete, ?_⟩
  rw [Measure.infinitePi_pi _ fun _ _ => MeasurableSet.of_discrete, Finset.prod_map, Fintype.prod_option, mul_comm]
  simp only [PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete, Embedding.coeFn_mk]
theorem pair_mass {β γ : Type} (p : PMF β) (u : PMF γ) (a : β × γ) : (p.bind fun b => u.map (b, ·)) a = p a.1 * u a.2 := by
  rw [PMF.bind_apply, tsum_eq_single a.1 fun u hu => by rw [PMF.map_apply]; simp [Prod.ext_iff, hu.symm], PMF.map_apply,
    tsum_eq_single a.2 fun u hu => by simp [Prod.ext_iff, hu.symm], if_pos rfl]
theorem map_sub {β γ : Type} (p : PMF β) (f : β → γ) (y : γ) : (p.map f) y = ∑' a : {a // f a = y}, p a := by
  rw [PMF.map_apply]
  exact ((tsum_subtype {a | f a = y} p).trans (tsum_congr fun a => by simp [Set.indicator, eq_comm])).symm
theorem joinedUp_sum (L N : ℕ) (y : Spot) (v x) {q} (e : ((Common.each N fun _ => segments).bind fun a => (Common.unif (Fin L → Fin 256)).map (a, ·)) = q) :
    streams {h | readAt y (weightsAt N) 0 h = v ∧ [y].map (fun y => string L (h y) 0) = x} = ∑' a : {a // joinedUp L a = (v, x)}, q a := by
  rw [joinedUp_mass, map_sub, e]
theorem bits_mass (s : Dig) (a) : MeasurableSet (bitsAt (Y := Y) s ⁻¹' {a}) ∧
    both₈ Y (bitsAt s ⁻¹' {a}) = ((Common.each (2 ^ 16) fun _ => segments).bind fun a => (Common.unif (Pre Y)).map (a, ·)) a := by
  let v : (p : Piece) → Bit Y p | (_, some n) => a.1 n | (_, none) => a.2
  have e : bitsAt (Y := Y) s ⁻¹' {a} = Set.univ ×ˢ {g | ∀ o, g (s, o) = v (s, o)} := Set.ext fun t =>
    ⟨fun h => ⟨trivial, fun | some n => congrFun (congrArg Prod.fst h) n | none => congrArg Prod.snd h⟩,
      fun h => Prod.ext (funext fun n => h.2 (some n)) (h.2 none)⟩
  rw [e]
  refine ⟨MeasurableSet.univ.prod (box_mass (bitLaw Y) s v).1, ?_⟩
  rw [Measure.prod_prod, measure_univ, one_mul, pair_mass, Common.each_apply]
  exact (box_mass (bitLaw Y) s v).2.trans (congrArg₂ _ (Finset.prod_congr rfl fun _ _ => rfl) rfl)
theorem bits_set (s : Dig) (x) : coarse (Y := Y) (.inl (.inr s)) ⁻¹' {x} = ⋃ a : {a // joinedUp Y.L a = x}, bitsAt s ⁻¹' {a.1} :=
  Set.ext fun t => ⟨fun h => Set.mem_iUnion.2 ⟨⟨_, h⟩, rfl⟩, fun h => let ⟨a, e⟩ := Set.mem_iUnion.1 h; (congrArg _ e).trans a.2⟩
theorem coarse_meas (c) : Measurable (coarse (Y := Y) c) := by
  rcases c with (z | s) | y
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact @measurable_to_countable' _ _ ⊤ _ _ _ fun x => bits_set s x ▸ .iUnion fun a => (bits_mass s a.1).1
  · exact (measurable_pi_apply _).comp measurable_fst
theorem coarse_law : (both₈ Y).map (fun t c => coarse c t) = Common.Threshold.Witness.drawn (cellLaw Y) := by
  refine Cells.map_cells _ _ _ coarse coarse_meas (fun c => {c}) (fun | .inl (.inr s) => {p | p.1 = s} | _ => ∅) ?_ ?_ ?_
  · rintro ((z | s) | y) p p' e e'
    exacts [e _ rfl, congrArg (joinedUp Y.L) (Prod.ext (funext fun n => e' (s, some n) rfl) (e' (s, none) rfl) : bitsAt s p = bitsAt s p'), e _ rfl]
  · refine fun c d n => ⟨Set.disjoint_singleton.2 n, ?_⟩
    rcases c with (z | s) | y <;> rcases d with (z' | s') | y' <;> first | exact Set.empty_disjoint _ | exact Set.disjoint_empty _ | skip
    exact Set.disjoint_left.2 fun p b b' => n (by rw [← b, ← b'])
  rintro ((z | s) | y)
  · exact (left_law ⊤ _ id).trans (by rw [PMF.map_id])
  swap; · exact (left_law ⊤ _ id).trans (by rw [PMF.map_id])
  refine map_to _ _ _ (coarse_meas _) fun ⟨v, x⟩ => ?_
  rw [bits_set,
    measure_iUnion (fun a b n => Set.disjoint_left.2 fun t e e' => n (Subtype.ext (e.symm.trans e'))) fun a => (bits_mass s a.1).1]
  have e : cellLaw Y (.inl (.inr s)) (v, x) = Place.law (Y := Y) (.inr s) v * behind' (.inr s) v x := by
    show ((Place.law (Y := Y) (.inr s)).bind fun v => (behind' (.inr s) v).map (v, ·)) (v, x) = _
    rw [PMF.bind_apply, tsum_eq_single v fun u hu => by rw [PMF.map_apply]; simp [hu.symm], PMF.map_apply, tsum_eq_single x fun u hu => by simp [hu.symm]]
    simp
  rw [e, law_inr, behind', Place.spots_inr, exact_weights, ← (sampled Y.L _ (law_weights _) 0).2.2]
  refine Eq.trans (tsum_congr fun a => ?_) (joinedUp_sum _ _ _ _ _ rfl).symm
  exact ((bits_mass (Y := Y) s a.1).2 :)
theorem fine_meas (c) : Measurable (fine (Y := Y) c) := by
  have r {β : Type} (_ : MeasurableSpace β) (p) (f : Bit Y p → β) : Measurable fun t : Both₈ Y => f (t.2 p) :=
    (measurable_from_top (f := f)).comp ((measurable_pi_apply _).comp measurable_snd)
  rcases c with z | ⟨s, _ | n⟩
  · by_cases h : Shared z
    · obtain ⟨s, n, l, rfl⟩ := h
      rw [show fine (Y := Y) (.inl (weightAt s n)) = _ from funext fun t => dif_pos l]
      exact r ⊤ (s, some ⟨n, l⟩) (β := Fine Y (.inl (weightAt s n))) fun a => (weightOf a.1, [a.2])
    · rw [funext (fine_own h)]
      exact (@measurable_from_top _ _ ⊤ fun a : Cells₆ Y (.inl (.inl z)) => ((a.1, []) : Fine Y (.inl z))).comp
        ((measurable_pi_apply _).comp measurable_fst)
  · exact r ⊤ (s, none) (β := Fine Y (.inr (s, none))) str
  · exact measurable_const
theorem fine_law : (both₈ Y).map (fun t c => fine c t) = Common.Threshold.Witness.drawn (fineLaw Y) := by
  refine Cells.map_cells _ _ _ fine fine_meas (fun | .inl z => {.inl (.inl z)} | _ => ∅)
    (fun | .inl z => {p | pieceOf p = some z} | .inr q => {p | p = q ∧ pieceOf (Y := Y) p = none}) ?_ ?_ ?_
  · rintro (z | ⟨s, _ | n⟩) p p' e e'
    · by_cases h : Shared z
      · obtain ⟨s, n, l, rfl⟩ := h
        exact (dif_pos l).trans (Eq.trans (by rw [e' (s, some ⟨n, l⟩) rfl]) (dif_pos l).symm)
      · rw [fine_own h, fine_own h, e _ rfl]
    exacts [congrArg str (e' _ ⟨rfl, rfl⟩), rfl]
  · rintro (z | q) (z' | q') n
    · exact ⟨Set.disjoint_singleton.2 fun e => n (by cases e; rfl), Set.disjoint_left.2 fun p b b' => n (congrArg _ (Option.some.inj (b.symm.trans b')))⟩
    · exact ⟨Set.disjoint_empty _, Set.disjoint_left.2 fun p b b' => nomatch b.symm.trans b'.2⟩
    · exact ⟨Set.empty_disjoint _, Set.disjoint_left.2 fun p b b' => nomatch b'.symm.trans b.2⟩
    · exact ⟨Set.empty_disjoint _, Set.disjoint_left.2 fun p b b' => n (by rw [← b.1, ← b'.1])⟩
  rintro (z | ⟨s, _ | n⟩)
  · by_cases h : Shared z
    · obtain ⟨s, n, l, rfl⟩ := h
      rw [show fine (Y := Y) (.inl (weightAt s n)) = _ from funext fun t => dif_pos l]
      refine (right_law ⊤ (s, some ⟨n, l⟩) (β := Fine Y (.inl (weightAt s n))) fun a => (weightOf a.1, [a.2])).trans (congrArg (@PMF.toMeasure _ ⊤) ?_)
      refine (seg_split fun v b => (v, [b])).symm.trans ?_
      show _ = (biased (weightAt s n)).bind fun v => (behindP (weightAt s n) v).map (v, ·)
      rw [biased_weight]
      exact congrArg _ (funext fun v => by rw [behindP, if_pos l, PMF.map_comp (f := ([·]))]; rfl)
    · rw [funext (fine_own h)]
      refine (left_law ⊤ (.inl (.inl z)) (β := Fine Y (.inl z)) fun a => (a.1, [])).trans (congrArg (@PMF.toMeasure _ ⊤) ?_)
      show ((biased z).bind fun v => (behind' (.inl z) v).map (v, ·)).map _ = (biased z).bind fun v => (behindP z v).map (v, ·)
      rw [PMF.map_bind]
      exact congrArg _ (funext fun v => by rw [behind_own h, PMF.map_comp, PMF.pure_map]; exact PMF.map_const _ (v, []))
  · exact right_law ⊤ (s, none) (β := Fine Y (.inr (s, none))) str
  · exact (right_law ⊤ (s, none) (β := Fine Y (.inr (s, some n))) fun _ => 0).trans (congrArg (@PMF.toMeasure _ ⊤) (PMF.map_const _ _))

theorem upTo_eq {L N : ℕ} (c : ℕ) (x : Fin N → Bytes) (h : ∀ n, 96 ≤ (x n).length) (t : Bytes) :
    upTo c (cut L ((List.ofFn fun n : Fin (min (c + 1) N) => x (n.castLE (min_le_right ..))).flatten ++ if N ≤ c then t else [])) =
      upTo c (cut L ((List.ofFn x).flatten ++ t)) := by
  have e : (List.ofFn fun n : Fin (min (c + 1) N) => x (n.castLE (min_le_right ..))) = (List.ofFn x).take (c + 1) :=
    List.ext_getElem (by simp) fun n _ _ => by simp
  rw [e]
  split
  · rw [List.take_of_length_le (by simp; omega)]
  funext j
  unfold upTo cut
  split
  swap; · rfl
  have long : ∀ (l : List Bytes), (∀ a ∈ l, 96 ≤ a.length) → 96 * l.length ≤ l.flatten.length := fun l => by
    induction l with
    | nil => simp
    | cons a l ih => intro w; have := ih fun b hb => w b (by simp [hb]); have := w a (by simp); simp at *; omega
  have := long ((List.ofFn x).take (c + 1)) fun a ha => by obtain ⟨n, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_take ha); exact h n
  rw [List.length_take, List.length_ofFn, min_eq_left (by omega)] at this
  conv_rhs => rw [← List.take_append_drop (c + 1) (List.ofFn x), List.flatten_append, List.append_assoc]
  simp only [List.getElem!_eq_getElem?_getD, List.append_nil]
  rw [List.getElem?_append_left (by omega)]
theorem seed_owner (a : Apart₆ Y) (s : Dig) : ownerOf (Y := Y) (weighing s) = some (.inr s) := by
  have m : weighing s ∈ Place.spots (Y := Y) (.inr s) := by rw [Place.spots_inr]; exact List.mem_singleton_self _
  cases e : ownerOf (Y := Y) (weighing s) with
  | none => exact (anyOf_none e (.inr s) m).elim
  | some c => rw [a.1 _ _ _ (anyOf_some (P := fun c : Place Y => weighing s ∈ c.spots) e) m]
theorem swap (a : Apart₆ Y) (R : Prog (Y.Point ⊕ Dig × ℕ) (Cuts Y) α) (x : α) :
    Common.lazy biased (Prod.fst <$> (R.via toSpots).serve fillAt (fun _ => none, fun _ => none)) (fun _ => none) x =
      Common.lazy biased (Prod.fst <$> (R.via toPieces).serve (fillP Y) (fun _ => none, fun _ => none)) (fun _ => none) x := by
  have s (Q : OnBoth Y α) : Prod.fst <$> Q.serve fillAt (fun _ => none, fun _ => none) =
      (Prod.fst <$> Q.serve fillOn (fun _ => none, fun _ => none)).via spread := by rw [Common.via_map, Common.via_serve]; rfl
  rw [s, ← split_places, Common.via_map, ← places_filled, Cells.filled_eq _ _ _ _ _ _ _ _ (fun _ c => (c rfl).elim),
    Cells.filled_eq _ _ _ _ _ _ _ _ (fun _ c => (c rfl).elim), lazy_eq_lintegral, lazy_eq_lintegral, ← coarse_law, ← fine_law]
  erw [lintegral_map (measurable_fixed (((R.via toSpots).via toPlaces).via (Cells.toCells ownerOf fun c y => c.spots.idxOf y)) x)
    (Measurable.of_eval coarse_meas), lintegral_map (measurable_fixed ((R.via toPieces).via (Cells.toCells pieceOf fun _ _ => 0)) x)
    (Measurable.of_eval fine_meas)]
  have long : ∀ᵐ t ∂both₈ Y, ∀ s n, 96 ≤ (t.2 (s, some n)).2.length := ae_all_iff.2 fun s => ae_all_iff.2 fun n => by
    have := congrArg (· {False}) (right_law (Y := Y) ⊤ (s, some n) fun b => 96 ≤ b.2.length)
    erw [Measure.map_apply ((measurable_from_top (f := fun b : Bit Y (s, some n) => 96 ≤ b.2.length)).comp
      ((measurable_pi_apply _).comp measurable_snd)) trivial, PMF.toMeasure_apply_singleton _ _ MeasurableSpace.measurableSet_top, (PMF.apply_eq_zero_iff _ _).2 fun m => by
        obtain ⟨b, hb, e⟩ := (PMF.mem_support_map_iff _ _ _).1 m; exact e ▸ seg_long hb] at this
    rw [ae_iff, ← this]
    exact congrArg _ (Set.ext fun t => ⟨eq_false, of_eq_false⟩)
  refine lintegral_congr_ae (long.mono fun t h => congrFun (congrArg _ ?_) x)
  let w : (y : Y.Point ⊕ Dig × ℕ) → Cuts Y y
    | .inl z => (fine (.inl z) t).1 | .inr (s, c) => upTo c ((coarse (.inl (.inr s)) t).2.getD 0 0)
  let w₂ : (y : Y.Point ⊕ Piece) → Cells.Both (Streams.Hashes₅ Y.N) Bytes y
    | .inl z => (fine (.inl z) t).1 | .inr (s, some n) => (t.2 (s, some n)).2 | .inr (s, none) => str (t.2 (s, none))
  rw [Common.via_via, Common.via_via]
  refine (fixed_through (w := w) (fun y => ?_) R).trans (Eq.symm ((fixed_through (w := w₂) (fun y => ?_) _).trans (fixed_through (w := w) (fun y => ?_) R)))
  · rcases y with z | ⟨s, c⟩
    · rw [toSpots, Common.via_call, toPlaces, Common.via_via]
      refine (fixed_through (w := fun c => (coarse (.inl c) t).1) (fun _ => rfl) _).trans
        (fixed_grouped (w := fun | .inl z => (fine (.inl z) t).1 | .inr s => (coarse (.inl (.inr s)) t).1) ?_ (fun s n => ?_) (.inl z))
      · rintro (z | s) n
        exacts [(congrArg Prod.fst (fine_own (n z rfl) t)).symm, rfl]
      · exact (congrArg Prod.fst (dif_pos n.isLt : fine (Y := Y) (.inl (weightAt s n)) t = _)).symm
    · have o := seed_owner a s
      rw [toSpots, Common.via_map, Common.via_call, toPlaces, Common.via_call, fix_map]
      simp only [Cells.toCells, o, Place.spots_inr, List.idxOf_cons_self]
      exact PMF.pure_map _ _
  · rcases y with z | ⟨s, _ | n⟩
    · rfl
    · rfl
    · exact congrArg (fun c : Fine Y (.inl (weightAt s n)) => PMF.pure (c.2.getD 0 0)) (dif_pos n.isLt)
  · rcases y with z | ⟨s, c⟩
    · rfl
    refine (fixed_through (w := fun p => w₂ (.inr p)) (fun _ => rfl) _).trans ?_
    rw [chunksOf, fix_bind, fixed_each₅ _ _ _ (fun n => (t.2 (s, some (n.castLE (min_le_right ..)))).2) fun _ => rfl, PMF.pure_bind]
    refine Eq.trans ?_ (congrArg PMF.pure (upTo_eq c (fun n => (t.2 (s, some n)).2) (h s) (str (t.2 (s, none)))))
    split <;> rfl

end Refine.Glaze.Play

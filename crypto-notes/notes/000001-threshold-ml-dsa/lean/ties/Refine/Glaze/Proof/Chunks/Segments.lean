import Refine.Glaze.Statement.Chunks
import Refine.Glaze.Proof.Bytes.Mean
import Refine.Glaze.Witness.Carried.Tools
import Common.Ladder.Proof.Merge
import Refine.Glaze.Proof.Reasons.Run
/-! # A stream falls into segments -/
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

def later' (i : ℕ) (f : Flow) (n : ℕ) : Fin 256 := f (i + n)
theorem read_later (f : Flow) (i a n : ℕ) : read (later' i f) a n = read f (i + a) n := by
  simp only [Mldsa.read, later', Nat.add_assoc]
theorem kept_later (w : ℕ) (k : Bytes → Option α) (f : Flow) (i a : ℕ) :
    firstKept w k f (i + a) = (firstKept w k (later' i f) a).map fun x => (x.1, i + x.2) := by
  unfold firstKept
  simp only [read_later, Nat.add_assoc]
  split <;> rfl
theorem drawF_later (f : Flow) (i : ℕ) : ∀ n a, drawF f n (i + a) = (drawF (later' i f) n a).map fun x => (x.1, i + x.2)
  | 0, _ => rfl
  | n + 1, a => by
    have := drawF_later f i n a
    unfold drawF at this ⊢
    rw [draws, draws, this]
    rcases draws _ n a with _ | ⟨xs, j⟩
    · rfl
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Glaze.below, kept_later]
    cases firstKept 8 _ (later' i f) j <;> rfl
theorem kept_long {w : ℕ} {k : Bytes → Option α} {f : Flow} {i x j} (e : firstKept w k f i = some (x, j)) : i + w ≤ j := by
  unfold firstKept at e
  split at e
  · rw [← (Prod.mk.inj (Option.some.inj e)).2, Nat.mul_succ]; omega
  · cases e
theorem drawF_long (f : Flow) (i : ℕ) : ∀ n y, drawF f n i = some y → i + 8 * n ≤ y.2 ∧ y.1.length = n
  | 0, _, e => by cases e; exact ⟨le_rfl, rfl⟩
  | n + 1, y, e => by
    unfold drawF at e
    rw [draws] at e
    obtain ⟨⟨xs, j⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨⟨x, k⟩, e2, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨⟨x', k'⟩, e2, e3⟩ := Option.map_eq_some_iff.1 e2
    cases e; cases e3
    have a := drawF_long f i n _ e1
    have := kept_long e2
    exact ⟨by dsimp only at a ⊢; omega, by simp [a.2]⟩
theorem drawF_add (f : Flow) (i m : ℕ) {x j} (e : drawF f m i = some (x, j)) : ∀ n, drawF f (m + n) i = (drawF f n j).map fun y => (x ++ y.1, y.2)
  | 0 => by simpa [drawF, draws] using e
  | n + 1 => by
    have := drawF_add f i m e n
    unfold drawF at this ⊢
    rw [← Nat.add_assoc, draws, draws, this]
    rcases draws _ n j with _ | ⟨xs, k⟩
    · rfl
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
    cases (Glaze.below Moulin.P f k).map _ <;> simp
/-- Twelve elements, with their bytes. -/
def segAt (f : Flow) (i : ℕ) : Option ((List F × Bytes) × ℕ) := (drawF f 12 i).map fun y => ((y.1, read f i (y.2 - i)), y.2)
theorem near_draw : Local fun f i => drawF f 12 i := (law_element.many 12).near
theorem near_seg : Local segAt := fun f i x j e => by
  obtain ⟨⟨l, k⟩, e1, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  obtain ⟨a, b⟩ := near_draw f i l _ e1
  refine ⟨a, fun f' h => ?_⟩
  rw [segAt, show drawF f' 12 i = _ from b f' h, Option.map_some]
  exact congrArg (fun r => some ((l, r), k)) (congrArg List.ofFn (funext fun n => h _ (by omega) (by have := n.isLt; dsimp only at this; omega)))
theorem seg_later (f : Flow) (i : ℕ) : segAt f i = (segAt (later' i f) 0).map fun x => (x.1, i + x.2) := by
  have := drawF_later f i 12 0
  rw [segAt, segAt, ← Nat.add_zero i, this, Option.map_map, Option.map_map]
  exact congrArg (Option.map · _) (funext fun y => by simp [read_later])
theorem seg_end {f i a j} (e : segAt f i = some (a, j)) : drawF f 12 i = some (a.1, j) ∧ j = i + a.2.length ∧ read f i a.2.length = a.2 ∧
    96 ≤ a.2.length ∧ a.1.length = 12 := by
  obtain ⟨⟨l, k⟩, e1, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  have := drawF_long f i 12 _ e1
  have len : (read f i (k - i)).length = k - i := List.length_ofFn
  dsimp only at this ⊢
  rw [len]
  exact ⟨e1, by omega, rfl, by omega, this.2⟩
theorem seg_mass (i a) : flows (gives segAt i a) = flows (gives segAt 0 a) := by
  have one (i) : (∃ f, f ∈ gives segAt i a) → flows (gives segAt i a) = 256⁻¹ ^ a.2.length := fun ⟨f, j, e⟩ => by
    obtain ⟨-, rfl, r, -⟩ := seg_end e
    rw [show gives segAt i a = {f' | ∀ n ∈ Finset.Ico i (i + a.2.length), f' n = f n} from Set.ext fun f' => ⟨fun ⟨j, e'⟩ n hn => ?_,
      fun h => ⟨_, (near_seg f i a _ e).2 f' fun n x y => h n (Finset.mem_Ico.2 ⟨x, y⟩)⟩⟩, cylinder, Nat.card_Ico, Nat.add_sub_cancel_left]
    rw [Finset.mem_Ico] at hn
    have := congrFun (List.ofFn_injective ((seg_end e').2.2.1.trans r.symm)) ⟨n - i, by omega⟩
    simpa [Nat.add_sub_cancel' hn.1] using this
  by_cases c : ∃ f, f ∈ gives segAt 0 a
  · obtain ⟨f, j, e⟩ := c
    have back : later' i (fun n => f (n - i)) = f := funext fun n => by simp [later']
    rw [one 0 ⟨f, j, e⟩, one i ⟨fun n => f (n - i), i + j, by rw [seg_later, back, e]; rfl⟩]
  · rw [Set.eq_empty_of_forall_notMem fun f h => c ⟨f, h⟩, Set.eq_empty_of_forall_notMem (s := gives segAt i a) fun f ⟨j, e⟩ => ?_]
    rw [seg_later] at e
    obtain ⟨⟨b, k⟩, e', e⟩ := Option.map_eq_some_iff.1 e
    cases e
    exact c ⟨_, k, e'⟩
theorem law_seg : Law segAt segments := by
  have em : (fun a : List F × Bytes => flows {f | ∃ j, drawF f 12 0 = some (a.1, j) ∧ read f 0 j = a.2}) = fun a => flows (gives segAt 0 a) :=
    funext fun a => congrArg _ (Set.ext fun f => exists_congr fun j => Iff.intro (fun ⟨x, y⟩ => by rw [segAt, x, ← Prod.mk.eta (p := a), ← y]; rfl)
      fun e => And.intro (seg_end e).1 (by rw [(seg_end e).2.1, Nat.zero_add, (seg_end e).2.2.1]))
  have sum : HasSum (fun a => flows (gives segAt 0 a)) 1 := by
    have all : flows (⋃ a, gives segAt 0 a) = 1 := by
      refine le_antisymm prob_le_one (le_trans ((prob_compl_eq_zero_iff (.iUnion fun a => gives_meas near_draw 0 a)).1
        ((law_element.many 12).stops 0)).ge (measure_mono fun f hf => ?_))
      obtain ⟨l, j, e⟩ := Set.mem_iUnion.1 hf
      exact Set.mem_iUnion.2 ⟨_, j, by rw [segAt, show drawF f 12 0 = _ from e]; rfl⟩
    rw [← all, measure_iUnion (f := gives segAt 0) (fun a b n => Set.disjoint_left.2 fun f ⟨_, x⟩ ⟨_, y⟩ => n (Prod.mk.inj (Option.some.inj (x.symm.trans y))).1)
      fun a => gives_meas near_seg 0 a]
    exact ENNReal.summable.hasSum
  have : segments = (⟨_, em ▸ sum⟩ : PMF _) := dif_pos (em ▸ sum)
  exact ⟨near_seg, fun i a => (seg_mass i a).trans (by rw [this]; exact (congrFun em a).symm)⟩
theorem seg_long {a} (h : a ∈ segments.support) : 96 ≤ a.2.length := by
  by_contra n
  refine h ((law_seg.mass 0 a).symm.trans ?_)
  rw [Set.eq_empty_of_forall_notMem (s := gives segAt 0 a) fun f ⟨j, e⟩ => n (seg_end e).2.2.2.1, measure_empty]
theorem seg_value : segments.map (weightOf ·.1) = Common.unif (Fin 4 → Glaze.Game.Ext) := by
  let e : (Fin 12 → Score) ≃ (Fin 4 → Glaze.Game.Ext) := (byAttempt 1).trans (Equiv.funUnique (Fin 1) _)
  have two := ((law_scores 12).map e).congr (S' := fun f i => (segAt f i).map fun y => (weightOf y.1.1, y.2))
    (p' := Common.unif (Fin 4 → Glaze.Game.Ext)) (fun f i => by
      rw [segAt, scoresAt, Option.map_map, Option.map_map]
      exact congrArg (Option.map · _) (funext fun y => Prod.ext (funext fun j => funext fun k => by simp [e, byAttempt, weightOf]) rfl))
    (Common.unif_map_equiv _).symm
  exact PMF.ext fun v => ((law_seg.map (weightOf ·.1)).mass 0 v).symm.trans (two.mass 0 v)
/-- The value first and then the bytes, or both at once. -/
theorem seg_split {β : Type} (u : (Fin 4 → Glaze.Game.Ext) → Bytes → β) :
    ((Common.unif (Fin 4 → Glaze.Game.Ext)).bind fun v => ((Common.given segments (weightOf ·.1 = v)).map (·.2)).map (u v)) =
      segments.map fun a => u (weightOf a.1) a.2 := by
  conv_rhs => rw [← Common.Ladder.map_bind_given segments (weightOf ·.1), PMF.map_bind]
  rw [seg_value]
  refine congrArg _ (funext fun v => ?_)
  rw [PMF.map_comp, PMF.map, PMF.map]
  refine bind_same fun a ha => ?_
  have := Common.Ladder.given_spec segments (weightOf ·.1) (c := v) (by rw [seg_value]; exact PMF.mem_support_uniformOfFintype _) ha
  exact congrArg (fun w => PMF.pure (u w a.2)) this.symm

theorem segs_end {f : Flow} : ∀ {n l j}, draws (segAt f) n 0 = some (l, j) → drawF f (12 * n) 0 = some ((l.map (·.1)).flatten, j) ∧
    read f 0 j = (l.map (·.2)).flatten ∧ ∀ a ∈ l, a.1.length = 12
  | 0, _, _, e => by cases e; exact ⟨rfl, rfl, nofun⟩
  | n + 1, l, j, e => by
    rw [draws] at e
    obtain ⟨⟨xs, k⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨⟨x, k'⟩, e2, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    obtain ⟨a1, a2, a3⟩ := segs_end e1
    obtain ⟨b1, rfl, b3, -, b5⟩ := seg_end e2
    refine ⟨by rw [Nat.mul_succ, drawF_add f 0 _ a1, b1]; simp, by rw [Reader.read_add, a2, Nat.zero_add, b3]; simp, fun a ha => ?_⟩
    rcases List.mem_append.1 ha with h | h
    exacts [a3 a h, List.mem_singleton.1 h ▸ b5]
theorem flat_at {β : Type} (d : β) : ∀ (l : List (List β)), (∀ a ∈ l, a.length = 12) → ∀ n k, k < 12 → l.flatten.getD (12 * n + k) d = (l.getD n []).getD k d
  | [], _, _, _, _ => by simp
  | a :: l, h, 0, k, c => by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (h a (by simp) ▸ c)]
  | a :: l, h, n + 1, k, c => by
    have := flat_at d l (fun b hb => h b (by simp [hb])) n k c
    have e := h a (by simp)
    simp only [List.getD_eq_getElem?_getD, List.flatten_cons, List.getElem?_cons_succ] at this ⊢
    rw [List.getElem?_append_right (by omega), e, show 12 * (n + 1) + k - 12 = 12 * n + k by omega, this]
/-- What segments and tail give: the values of all attempts, and the first L bytes. -/
def joinedUp (L : ℕ) {N : ℕ} (a : (Fin N → List F × Bytes) × (Fin L → Fin 256)) : (Fin N → Fin 4 → Glaze.Game.Ext) × List (Fin L → Fin 256) :=
  (fun n => weightOf (a.1 n).1, [cut L ((List.ofFn fun n => (a.1 n).2).flatten ++ str a.2)])
theorem joinedUp_mass (L N : ℕ) (y : Spot) (v x) : streams {h | readAt y (weightsAt N) 0 h = v ∧ [y].map (fun y => string L (h y) 0) = x} =
    (((Common.each N fun _ => segments).bind fun a => (Common.unif (Fin L → Fin 256)).map (a, ·)).map (joinedUp L)) (v, x) := by
  have law := (law_seg.tuple N default).both (law_string L)
  have lw := law.map (joinedUp L)
  rw [← lw.mass 0, ← streams_at y (gives_meas lw.near 0 _)]
  have ends : ∀ᵐ h ∂streams, h y ∈ ⋃ a, gives _ 0 a :=
    (streams_at y (MeasurableSet.iUnion fun a => gives_meas law.near 0 a).compl).trans (law.stops 0)
  refine measure_congr (ends.mono fun h e => propext ?_)
  obtain ⟨a, k, e⟩ := Set.mem_iUnion.1 e
  have key : joinedUp L a = (readAt y (weightsAt N) 0 h, [string L (h y) 0]) := by
    obtain ⟨⟨b, j⟩, e0, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨⟨l, j'⟩, e1, e3⟩ := Option.map_eq_some_iff.1 e0
    clear e0
    cases e2; cases e3
    obtain ⟨a1, a2, a3⟩ := segs_end e1
    have len : l.length = N := draws_length e1
    refine Prod.ext (funext fun n => funext fun s => funext fun t => ?_) (congrArg (fun u => [u]) (funext fun m => ?_))
    · simp only [joinedUp, readAt, weightsAt, scoresAt, a1, Option.map_some, Option.getD_some, byAttempt, Equiv.coe_fn_mk, weightOf]
      rw [Nat.add_assoc, flat_at 0 _ (by simpa using a3) _ _ (by omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (n.isLt.trans_eq len.symm)]
    · have : (List.ofFn fun n : Fin N => (l.getD n default).2) = l.map (·.2) := List.ext_getElem (by simp [len]) fun n _ c => by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show n < l.length by simpa using c)]
      have all : read (h y) 0 j' ++ str (string L (h y) j') = read (h y) 0 (j' + L) := by rw [Reader.read_add, Nat.zero_add]; rfl
      simp only [joinedUp, cut, this, ← a2, all]
      rw [getElem!_pos _ _ (by simp [Mldsa.read]; omega)]
      simp [Mldsa.read, string]
  refine ⟨fun ⟨r, s⟩ => ⟨k, by dsimp only at e ⊢; rw [e, ← r, ← s]; exact congrArg (fun u => some (u, k)) key⟩, fun ⟨k', w⟩ => ?_⟩
  dsimp only at e w
  rw [e] at w
  exact Prod.mk.inj (key.symm.trans (Prod.mk.inj (Option.some.inj w)).1)

end Refine.Glaze.Play

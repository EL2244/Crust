import Rime.Counted.Proof.Library.Programs.KeyUse
import Rime.Counted.Proof.Steering.StubHash
import Rime.Counted.Proof.Sums.IdRep
open Cost Rime.Core.Many
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace Rime.Counted.Sums
open Classical Finset Cost.Val Common
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Cost.Data (code)
open scoped ENNReal
open Rime.Core Rime.Core.Many
open Rime.Counted.Library.Programs (atop)
open Common (scale modq)
variable {α β : Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' d d' : Code} {a b j j' k m m' n N : ℕ} {ρ : Row} {W : World ρ.n} {x : Caps} {φ : Fees}

theorem zeroPieces_made (n k : ℕ) : Made 600 fun c => ∀ [Fact (n ≤ 5)] E v, Ev E v (0 : Sets n k → Pair) pieces c 2651000 := by
  apply Exists.intro; refine ⟨fun E v => ?_, ?_⟩
  · exact ((evBySets (f := fun _ : Sets n k => (0 : Pair)) (r := pairs 0) (h := inferInstance)).into (r' := pieces)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance (priority := 1200) [Fact (n ≤ 5)] : Ev E v (0 : Sets n k → Pair) pieces (zeroPieces_made n k).code 2651000 := (zeroPieces_made n k).spec E v
theorem rest_made (x : Caps) : Made 5000 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] E (y : Content x.ρ x.W × (Fin x.ρ.n → Option (Pieces x.ρ x.W))) w,
    both content (table (maybe pieces)) y w → Ev E w (rest (W := x.W) x.U y.1 y.2) (pairs 20) c 176400000 := by
  apply Exists.intro; refine ⟨fun E y w h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩
    exact (Ev.into (r' := pairs 20) (by unfold rest; infer_instance)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def others (y : Content ρ W) (i : Fin ρ.n) (k : Fin ρ.K) : Vec 6 Fq := ∑ j ∈ y.honest.erase i, (y.w j).elim 0 (· k)
theorem others_made (x : Caps) : Made 2000 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] E (y : Content x.ρ x.W × Fin x.ρ.n × Fin x.ρ.K) w,
    both content (both (sized 4) (sized 9)) y w → Ev E w (others y.1 y.2.1 y.2.2) six c 3380000 := by
  apply Exists.intro; refine ⟨fun E y w h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩
    have g : Ev E w (∑ j ∈ y.1.honest.erase y.2.1, (y.1.w j).elim 0 (· y.2.2)) six _ _ := Ev.want
    exact g.le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
section
variable [Fact (x.ρ ∈ Rime.rows)] {y : Content x.ρ x.W}
instance evRest {s r r'} [h : Ev E v y r c m] [t : _root_.Cost.Sub r content] [h' : Ev E v s r' c' m'] [t' : _root_.Cost.Sub r' (table (maybe pieces))] :
    Ev E v (rest (W := x.W) x.U y s) (pairs 20) (.comp (rest_made x).code (.pair c c')) (m + m' + 1 + 176400000 + 1) :=
  h.via h' fun u w p p' => (rest_made x).spec E (y, s) _ ⟨t.out _ _ p, t'.out _ _ p'⟩
instance evOthers {i k r m''} [h : Ev E v y r c m] [t : _root_.Cost.Sub r content] [h' : Ev E v i (sized a) c' m'] [h'' : Ev E v k (sized b) d m''] :
    Ev E v (others y i k) six (.comp (others_made x).code (.pair c (.pair c' d))) (m + (m' + m'' + 1) + 1 + 3380000 + 1) :=
  Ev.via h (h'.two h'') (k := 3380000) fun u _ p ⟨_, _, e, p', p''⟩ => e ▸ (others_made x).spec E (y, i, k) (pair _ (pair _ _))
    ⟨t.out _ _ p, ⟨p'.1, p'.1 ▸ (Small.out i).trans (by decide +kernel)⟩, p''.1, p''.1 ▸ (Small.out k).trans (by decide +kernel)⟩
end
theorem put_made (x : Caps) : Made 600 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] E (y : PieceSet x.G → Vec 6 Fq) (z : Vec 6 Fq),
    Ev E (code (y, z)) (Function.update y x.U z) (bySets exact) c 2000 := by
  apply Exists.intro; refine ⟨fun E y z => ?_, ?_⟩
  · exact (evUpdateSets (r'' := exact) (h := evSetsIn (h := evSetsExact (h := ev_fst (v := code (y, z)) rfl))) (h' := evHidden)
      (h'' := ev_snd' (r := exact) rfl)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem dealt_made (x : Caps) : Made 1600 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] E (y : PieceSet x.G → Vec 6 Fq),
    Ev E (code y) (∑ C ∈ univ.erase x.U, y C) six c 5450000 := by
  apply Exists.intro; refine ⟨fun E y => ?_, ?_⟩
  · have e : ∑ C ∈ univ.erase x.U, y C = ((sets _ _).map (Function.update y x.U 0)).sum := by
      rw [← sum_sets (d := inferInstance), sum_update_of_mem (mem_univ _), zero_add, sdiff_singleton_eq_erase]
    rw [e]
    exact ((Ev.onTwo (ev_id (r := exact) rfl) (evZeroVec (n := 6)) ((put_made x).spec E y 0)).comp (sumSets_made.spec _ _ E _)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

theorem branch {Q : Type} {R : Q → Type} {J : Port Q R} {P : Prop} {_ : Decidable P} {p p' : Prog Q R α} {r} {c'' n' n''}
    (h : Ev E v P (sized b) c n) (h' : _root_.Cost.Ex E δ J v p r c' n') (h'' : _root_.Cost.Ex E δ J v p' r c'' n'') :
    _root_.Cost.Ex E δ J v (if P then p else p') r (.ite c c' c'') (n + max n' n'' + 1) := Ex.ite (j := ⟨fun _ _ => id, fun _ _ => id⟩)
abbrev after [Data α] (j : ℕ) : _root_.Cost.Rep (α × Many.Relay ρ W) := both exact (relay (j + 1))
theorem tries_made (x : Caps) : Made 200 fun c => ∀ E j [Fact (j < 2 ^ 290)] (s : Many.Relay x.ρ x.W) p t, relay j s t →
    Ev E (pair p t) (if s.asked then none else some s.r, { s with asked := true }) (after j) c 70 := by
  apply Exists.intro; refine ⟨fun E j _ s p t h => ?_, ?_⟩
  · have : Has _ _ t := ⟨h⟩
    exact (Ev.into inferInstance).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem deal_made (x : Caps) : Made 2000 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] E φ δ j [Fact (j < 2 ^ 290)] (y : PieceSet x.G → Vec 6 Fq)
    (s : Many.Relay x.ρ x.W) t, relay j s t → _root_.Cost.Ex E δ (atop E (corePort x φ)) (pair (code y) t) (if s.asked then (·, { s with dealt := true }) <$>
      call (Sum.inl (Core.Call.deal (∑ C ∈ univ.erase x.U, y C))) else pure (none, s) : Below x _) (after j) c (5490000 + φ.op) := by
  apply Exists.intro; refine ⟨fun E φ δ j _ y s t h => ?_, ?_⟩
  · have : Has _ _ t := ⟨h⟩
    have := ((dealt_made x).spec E y).inRound (s := t)
    refine (branch inferInstance (Library.Programs.Key.Ex.into inferInstance) (Ex.pure (h := Ev.into inferInstance))).mono
      (fun _ _ => id) ?_
    norm_num; omega
  · exact Sized.out.trans (by decide +kernel)
theorem load_made (x : Caps) : Made 500 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] E j [Fact (j < 2 ^ 290)] (y : Fin x.ρ.n × Pieces x.ρ x.W)
    (s : Many.Relay x.ρ x.W) p t, both (sized 4) pieces y p → relay j s t → Ev E (pair p t) (if s.dealt ∧ y.1 ∉ x.W.C ∧ s.shares y.1 = none then
      (true, { s with shares := Function.update s.shares y.1 (some y.2) }) else (false, s)) (after j) c 200 := by
  apply Exists.intro; refine ⟨fun E j _ y s p t g h => ?_, ?_⟩
  · have : Has _ _ t := ⟨h⟩; have : Has _ _ p := ⟨g⟩
    exact (Ev.into inferInstance).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem fresh_made (x : Caps) : Made 100 fun c => ∀ E (y : SignerSet x.G × Dig) p, both (sized 6) (sized 514) y p →
    Ev E p (⟨y.1, y.2, fun _ => none, none, false, ∅⟩ : Content x.ρ x.W) content c 20 :=
  ⟨.pair .fst (.pair .snd (.num 0)), fun E y p h => ⟨_, _, rfl, ⟨h.1, h.2, fun _ => get_zero _, rfl, ⟨rfl, Nat.le_succ 1⟩, asSet_zero (α := Fin x.ρ.n) (σ := Finset _) notMem_empty⟩,
    by norm_num⟩, by decide⟩
theorem start_made (x : Caps) : Made 1000 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] [Capped x.W] E j [Fact (j < 2 ^ 290)] (y : SignerSet x.G × Dig)
    (s : Many.Relay x.ρ x.W) p t, both (sized 6) (sized 514) y p → relay j s t → Ev E (pair p t)
      (if s.contents.length < x.W.qS ∧ ∀ i ∉ x.W.C, (s.shares i).isSome then
        (true, { s with contents := s.contents ++ [(⟨y.1, y.2, fun _ => none, none, false, ∅⟩, 0)] }) else (false, s)) (after j) c 2600 := by
  apply Exists.intro; refine ⟨fun E j _ y s p t g h => ?_, ?_⟩
  · have : Has _ _ t := ⟨h⟩
    have e := ((fresh_made x).spec E y p g).inRound (s := t)
    generalize (⟨y.1, y.2, fun _ => none, none, false, ∅⟩ : Content x.ρ x.W) = z at e ⊢
    exact (Ev.keep e fun u e => have : Has _ _ u := ⟨e⟩; Ev.into inferInstance).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Sums

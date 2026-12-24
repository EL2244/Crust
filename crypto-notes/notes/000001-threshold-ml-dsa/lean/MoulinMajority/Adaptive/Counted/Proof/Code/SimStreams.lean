-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.SimStreams`.
import MoulinMajority.Adaptive.Counted.Proof.Code.SeatCode
import MoulinMajority.Adaptive.Counted.Proof.Code.SimDith
import MoulinMajority.Counted.Proof.Programs.SimSparse
open Cost Moulin
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Adaptive.Code.Simulator
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {Q : Type} {R : Q → Type} {δ : ℝ≥0∞} {J : Port Q R} {E : Library} {v : Val}

def tops : Val := pair (pair (num 0) (num (Moulin.P - 1))) (pair (num 0) (num (q - 1)))
theorem twinDraw_made : Made 30 fun g => ∀ (E : Library) [Dice E] (Q : Type) (R : Q → Type) δ (J : Port Q R) u,
    _root_.Cost.Ex E δ J (pair tops u) (sample (unif Twin)) cell g 94 := by
  refine ⟨.comp (.comp (.pair (.comp .snd .fst) .snd) (.pair .id (.comp (.draw 0) (.comp .snd (.comp .fst .fst)))))
    (.pair .id (.comp (.draw 0) (.comp .fst .fst))), fun E D Q R δ J u => ?_, by decide +kernel⟩
  have X : _root_.Cost.Ex E δ J (pair tops u) (sample (unif Fp)) (sized 45) _ _ :=
    (Ex.coded (law_zmod (k := Moulin.P) (num 0)) fun x _ => ⟨rfl, (Small.out x).trans (by decide +kernel)⟩).after (c' := .comp .fst .fst) rfl
  have Y (w) : _root_.Cost.Ex E δ J (pair (pair tops u) w) (sample (unif Fq)) (sized 24) _ _ :=
    (Ex.coded (law_zmod (k := q) (num 0)) fun x _ => ⟨rfl, (Small.out x).trans (by decide +kernel)⟩).after (c' := .comp .snd (.comp .fst .fst)) rfl
  have K := Ex.next (k := fun x => sample ((unif Fq).map (x, ·))) X fun x => ((Y x.w).mapThrough' (f := fun y => (x.a, y)) fun y =>
      ev_twin (c := .comp .snd .fst) (c' := .snd) (m := 3) (m' := 1) ⟨_, _, rfl, x.ok, le_rfl⟩ ⟨_, _, rfl, y.ok, le_rfl⟩).alike (alike_map _ _)
  rw [unif_pair]
  exact (K.alike (alike_bind _ _)).mono (fun _ _ => id) (by simp only [(D.below _).2]; decide +kernel)
theorem again_fits {α : Type} {r : _root_.Cost.Rep α} {c : Code} {n b N : ℕ} (hb : ∀ x w, r x w → w.size ≤ b) :
    ∀ (k i : ℕ) (f : Fin k → Prog Q R α) (s : Val), i + k ≤ N → (∀ j : Fin k, _root_.Cost.Ex E δ J (pair v (num (i + j))) (f j) r c n) →
    Sim δ J (fun g (y : Val × ℕ) e => (∀ j : Fin k, r (g j) (y.1.snd.get (num (i + j)).path)) ∧
      (∀ j < i, y.1.snd.get (num j).path = s.get (num j).path) ∧ y.1.snd.size ≤ s.size + k * (4 * N.size + 4 + b) ∧
        y.2 + e ≤ k * (n + 4 * N.size + 28) + 1) (each k f) (_root_.Cost.again (run E (_root_.Cost.round (eachBody c))) k (pair (pair v (num i)) s))
  | 0, i, f, s, _, _ => .ret ⟨fun j => j.elim0, fun _ _ => rfl, by simp [Val.snd], by simp⟩
  | k + 1, i, f, s, hk, h => by
    rw [_root_.Cost.again, run_eachBody]
    refine Sim.bind ((h 0).out.right' _) ?_
    rintro a _ g ⟨y, ⟨h1, h2⟩, rfl⟩
    change Sim _ _ _ _ (Prog.bind (if num 1 = num 0 then _ else _) _)
    rw [if_neg (by simp)]
    refine ((again_fits (N := N) hb k (i + 1) (fun j => f j.succ) (s.put (num i).path y.1) (by omega) fun j => by
      rw [Nat.add_right_comm]; exact h j.succ).maps _ _).mono ?_
    rintro _ _ g' ⟨a', z, ⟨h3, h4, h6, h5⟩, rfl, rfl⟩
    have := Nat.size_le_size (show i ≤ N by omega); have := Nat.size_le_size (show k + 1 ≤ N by omega)
    have := size_put y.1 (num i).path s; have := length_path (num i); have := hb _ _ h1
    refine ⟨fun j => ?_, fun j hj => ?_, by simp only [Nat.succ_mul, Val.size] at *; omega, by simp only [Nat.succ_mul] at *; omega⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · change r a (z.1.snd.get (num i).path); rw [h4 i (by omega), get_put, if_pos rfl]; exact h1
      · have := h3 j; rwa [Nat.add_right_comm] at this
    · change z.1.snd.get _ = _; rw [h4 j (by omega), get_put, if_neg (by simp; omega)]
theorem column_made (n : ℕ) (hn : n ≤ 2 ^ 21) : Made 200 fun g => ∀ (E : Library) [Dice E] (Q : Type) (R : Q → Type) δ (J : Port Q R) u,
    _root_.Cost.Ex E δ J u (sample (unif (Fin n → Twin))) (fits (n * 162 + 1) (table cell)) g (n * 210 + 120) := by
  have s : n.size ≤ 22 := Nat.size_le.2 (by omega)
  refine ⟨.comp (times (.num n) (.num 0) (eachBody twinDraw_made.code)) (quote tops), fun E _ Q R δ J u => ?_, ?_⟩
  · have H : _root_.Cost.Ex E δ J tops (each n fun _ => sample (unif Twin)) (fits (n * 162 + 1) (table cell))
        (times (.num n) (.num 0) (eachBody twinDraw_made.code)) (n * 210 + 40) := by
      refine ⟨?_⟩
      simp only [run]
      change Sim _ _ _ _ (Prog.bind (Prog.bind (_root_.Cost.again (run E (_root_.Cost.round (eachBody _))) n (pair (pair tops (num 0)) (num 0))) _) _)
      refine ((again_fits (r := cell) (N := n) (fun _ _ g => g.2) n 0 _ (num 0) (by omega) fun j =>
        twinDraw_made.spec E Q R δ J _).right' _).right _ ?_
      rintro g _ e ⟨y, ⟨h1, -, h2, h3⟩, rfl⟩
      have := Nat.mul_le_mul_left n (show 94 + 4 * n.size + 28 ≤ 210 by omega)
      have := Nat.mul_le_mul_left n (show 4 * n.size + 4 + 70 ≤ 162 by omega)
      exact ⟨⟨fun j => by have := h1 j; rwa [Nat.zero_add] at this, by simp only [Val.size, Nat.size_zero] at *; omega⟩,
        by simp only [Nat.size_zero]; omega⟩
    have H' : _root_.Cost.Ex E δ J tops (sample (unif (Fin n → Twin))) _ _ _ := inferInstance
    exact (H'.after (run_quote E u tops)).mono (fun _ _ => id) (by rw [show tops.size = 74 by decide +kernel]; omega)
  · have := (inferInstance : Sized twinDraw_made.code _).out
    simp only [Code.size, Nat.size_one, Nat.size_zero, size_quote, show tops.size = 74 by decide +kernel]; omega
def uses : List Use := [.point false, .point true, .deal false, .deal true, .rounding, .online] ++ (List.finRange 32).map .opening
theorem mem_uses : ∀ u, u ∈ uses := by decide
theorem arc_made : Made 2000 fun g => ∀ (E : Library) [Dice E] (Q : Type) (R : Q → Type) δ (J : Port Q R) u,
    _root_.Cost.Ex E δ J u (sample (unif PairStreams)) arc g (3991 * 2 ^ 22) := by
  have A := column_made (2 ^ 21) le_rfl
  have s : (code uses).size ≤ 500 := by decide +kernel
  have : Sized (quote (code uses)) 500 := ⟨(size_quote _).trans_le s⟩
  refine ⟨sparseCode (quote (code uses)) A.code, fun E _ Q R δ J u => ?_, Sized.out.trans (by decide +kernel)⟩
  refine (ex_sparse (l := uses) (b := 11) (k := 38) (n := 500) ⟨_, _, run_quote E u _, many_code fun x _ => ⟨rfl, Small.out x⟩, s⟩
    (A.spec E Q R δ J u) fun _ _ g => g.2).mono (fun f w g => ⟨fun x i => ((g.1 x (mem_uses x)).1 i).1, g.2.trans ?_⟩) (by decide +kernel)
  decide +kernel
theorem streams_proved (G : Setup) : Made (2 ^ 12) fun g => ∀ (E : Library) [Dice E] (Q : Type) (R : Q → Type) δ (J : Port Q R)
    (t : Task G) w, many (cnt (α := Party G)) 256 (seats t) w →
      _root_.Cost.Ex E δ J w (sample (unif (Table G))) (atSeats t (atSeats t arc)) g (3992 * 2 ^ 38) := by
  refine ⟨sparseCode .id (sparseCode .id arc_made.code), fun E _ Q R δ J t w h => ?_, Sized.out.trans (by decide +kernel)⟩
  have L : Ev E w (seats t) (many cnt 256) .id 1 := ⟨_, _, rfl, h, le_rfl⟩
  have A := ex_sparse L (arc_made.spec E Q R δ J w) fun _ _ g => g.2
  refine (ex_sparse (s := 256 * (4 * 301 + 2 ^ 35) + 1) L A fun _ _ g => g.2.trans ?_).mono
    (fun f w g j hj i hi => (g.1 j hj).1 i hi) (by decide +kernel)
  exact Nat.succ_le_succ (Nat.mul_le_mul_right _ h.1)
def lateArc (x : PairStreams) : PairStreams := fun u => if u = .online then x u else 0
theorem lateArc_made : Made 500 fun g => ∀ (E : Library) [Dice E] (Q : Type) (R : Q → Type) δ (J : Port Q R) u,
    _root_.Cost.Ex E δ J u (sample (unif PairStreams)) (fun x => arc (lateArc x)) g (211 * 2 ^ 21) := by
  have A := column_made (2 ^ 21) le_rfl
  refine ⟨.comp (ap .put (.num 0) (.pair (.num 4) (ap .get .id (.num 4)))) (sparseCode (.pair (.num 4) (.num 0)) A.code),
    fun E _ Q R δ J u => ?_, Sized.out.trans (by decide +kernel)⟩
  refine ((ex_sparse (l := [.online]) (b := 11) (k := 1) (n := 6) ⟨_, _, rfl, many_code fun x _ => ⟨rfl, Small.out x⟩, by decide +kernel⟩
    (A.spec E Q R δ J u) fun _ _ g => g.2).recode (n' := 40) fun z => ⟨_, _, rfl, ⟨fun x i => ?_, ?_⟩, by
      simp only [Val.fst, Val.snd]; decide +kernel⟩).mono
    (fun _ _ => id) (by decide +kernel)
  · have p := z.ok.1 .online (by simp)
    change twin _ ((((num 0).put (code Use.online).path (z.w.get (code Use.online).path)).get (code x).path).get _)
    rw [get_put, lateArc]
    by_cases e : x = .online
    · subst e; rw [if_pos rfl, if_pos rfl]; exact (p.1 i).1
    · rw [if_neg fun q => e (Inj.out q), if_neg e, get_zero, get_zero]; exact ⟨⟨rfl, by decide⟩, rfl, by decide⟩
  · have := (z.ok.1 .online (by simp)).2
    have := size_put (z.w.get (code Use.online).path) (code Use.online).path (num 0)
    have := length_path (code Use.online); have := Small.out Use.online
    change ((num 0).put (code Use.online).path (z.w.get (code Use.online).path)).size ≤ _
    simp only [Val.size, Nat.size_zero] at *; omega
theorem lates_made (G : Setup) : Made (2 ^ 11) fun g => ∀ (E : Library) [Dice E] (Q : Type) (R : Q → Type) δ (J : Port Q R)
    (t : Task G) w, many (cnt (α := Party G)) 256 (seats t) w → _root_.Cost.Ex E δ J w (sample (unif (Table G)))
      (fun T => atSeats t (atSeats t arc) fun j i => lateArc (T j i)) g (212 * 2 ^ 37) := by
  refine ⟨sparseCode .id (sparseCode .id lateArc_made.code), fun E _ Q R δ J t w h => ?_, Sized.out.trans (by decide +kernel)⟩
  have L : Ev E w (seats t) (many cnt 256) .id 1 := ⟨_, _, rfl, h, le_rfl⟩
  have A := ex_sparse (s := 2 ^ 35) L (lateArc_made.spec E Q R δ J w) fun _ _ g => g.2
  refine (ex_sparse (s := 256 * (4 * 301 + 2 ^ 35) + 1) L A fun _ _ g => g.2.trans ?_).mono
    (fun f w g j hj i hi => (g.1 j hj).1 i hi) (by decide +kernel)
  exact Nat.succ_le_succ (Nat.mul_le_mul_right _ h.1)
end MoulinMajority.Adaptive.Code.Simulator

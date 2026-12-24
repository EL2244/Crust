-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.AlgTag`.
import MoulinHelped.Adaptive.Counted.Proof.Code.AlgKeep
import MoulinHelped.Adaptive.Counted.Proof.Code.AlgRoot
import MoulinHelped.Counted.Proof.Programs.AlgWide
open Common Cost MoulinMajority MoulinMajority.Check
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {α γ : Type} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j m m' m'' n N β π : ℕ}

theorem subB : Made 900 fun g => ∀ E (z : Held (_root_.Cost.both broad broad)), Ev E z.w (z.a.1 - z.a.2) broad g (2 ^ 16 + 64) :=
  ⟨_, fun _ z => Ev.le (e := (z.a.1.1 - z.a.2.1, z.a.1.2 - z.a.2.2)) inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem mulB : Made 2900 fun g => ∀ E (z : Held (_root_.Cost.both broad broad)), Ev E z.w (z.a.1 * z.a.2) broad g (81 * 2 ^ 14) :=
  ⟨_, fun _ z => Ev.le (e := (z.a.1.1 * z.a.2.1, z.a.1.2 * z.a.2.2)) inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem element_made : Made 600 fun g => ∀ E (z : Held (_root_.Cost.both cellsT (sized 20))), Ev E z.w (element z.a.1 z.a.2) broad g (17000) :=
  ⟨_, fun _ z => Ev.le (by unfold element; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem recordAt_eq (x : Vals) (b : ℕ) : shareBlock x b = if b = 0 then wide (skip (2944, 1280) x) else
    (ofCoords fun c => if 8 * (b - 1) + c < 2944 then (x (8 * (b - 1) + c)).1 else 0,
      coordsq.symm fun c => if 16 * (b - 1) + c < 1280 then (x (16 * (b - 1) + c)).2 else 0) := rfl
theorem recordAt_made : Made 1500 fun g => ∀ E (z : Held (_root_.Cost.both cellsT (sized 20))), Ev E z.w (shareBlock z.a.1 z.a.2) broad g (17000) :=
  ⟨_, fun _ z => Ev.le (by rw [recordAt_eq]; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem tagAt_eq (x : Vals) (b : ℕ) : tagAt x b = (ofCoords fun c => (x (2960 + 369 * c + b)).1, coordsq.symm fun c => (x (1312 + 81 * c + b)).2) := rfl
theorem tagAt_made : Made 1000 fun g => ∀ E (z : Held (_root_.Cost.both cellsT (sized 20))), Ev E z.w (tagAt z.a.1 z.a.2) broad g (2 ^ 14) :=
  ⟨_, fun _ z => Ev.le (by rw [tagAt_eq]; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
section
variable {x : Vals} {y y' : Kp × Kq} {r : _root_.Cost.Rep Vals} {s : _root_.Cost.Rep ℕ}
instance [h : Ev E v y broad c m] [h' : Ev E v y' broad c' m'] :
    Ev E v (y - y') broad (.comp subB.code (.pair c c')) (m + m' + 1 + (2 ^ 16 + 64) + 1) := call2 (f := (· - ·)) (subB.spec E) h h'
instance [h : Ev E v y broad c m] [h' : Ev E v y' broad c' m'] :
    Ev E v (y * y') broad (.comp mulB.code (.pair c c')) (m + m' + 1 + (81 * 2 ^ 14) + 1) := call2 (f := (· * ·)) (mulB.spec E) h h'
instance [h : Ev E v x r c m] [_root_.Cost.Sub r cellsT] [h' : Ev E v n s c' m'] [_root_.Cost.Sub s (sized 20)] :
    Ev E v (element x n) broad (.comp element_made.code (.pair c c')) (m + m' + 1 + 17000 + 1) := call2 (element_made.spec E) h h'
instance [h : Ev E v x r c m] [_root_.Cost.Sub r cellsT] [h' : Ev E v n s c' m'] [_root_.Cost.Sub s (sized 20)] :
    Ev E v (shareBlock x n) broad (.comp recordAt_made.code (.pair c c')) (m + m' + 1 + 17000 + 1) := call2 (recordAt_made.spec E) h h'
instance [h : Ev E v x r c m] [_root_.Cost.Sub r cellsT] [h' : Ev E v n s c' m'] [_root_.Cost.Sub s (sized 20)] :
    Ev E v (tagAt x n) broad (.comp tagAt_made.code (.pair c c')) (m + m' + 1 + 2 ^ 14 + 1) := call2 (tagAt_made.spec E) h h'
instance {t} [h : Ev E v (wide (skip (2952, 1296) x)) t c m] : Ev E v (tagKey x) t c m := h
end

theorem weigh4 : Made 3200 fun g => ∀ E (z : Held (_root_.Cost.both broad (lower 369 broad))) (i : Held (upto 368)) (u : Held (_root_.Cost.both four four)),
    Ev E (pair (pair z.w i.w) u.w) (u.a.1 + u.a.2 * (z.a.2 i.a).1, u.a.2 * z.a.1.1) (_root_.Cost.both four four) g (2 ^ 20 + 2 ^ 15) :=
  ⟨_, fun _ _ _ _ => Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem weigh8 : Made 3200 fun g => ∀ E (z : Held (_root_.Cost.both broad (lower 369 broad))) (i : Held (upto 368)) (u : Held (_root_.Cost.both eight eight)),
    Ev E (pair (pair z.w i.w) u.w) (u.a.1 + u.a.2 * (z.a.2 i.a).2, u.a.2 * z.a.1.2) (_root_.Cost.both eight eight) g (98 * 2 ^ 14) :=
  ⟨_, fun _ _ _ _ => Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem weighedBy_made : Made 6500 fun g => ∀ E (z : Held (_root_.Cost.both broad (lower 369 broad))), Ev E z.w (combineBy z.a.1 z.a.2) broad g (2 ^ 30) :=
  ⟨_, fun E z => by
    have A := (ev_loop (E := E) (v := z.w) (f := fun i => (∑ b ∈ range i, z.a.1.1 ^ (b + 1) * (z.a.2 b).1, z.a.1.1 ^ (i + 1)))
      (_root_.Cost.both four four) (ev_upto (N := 369) (by decide)) (by simp only [range_zero, sum_empty, zero_add, pow_one]; exact Ev.want) fun i l u p =>
        (weigh4.spec E z ⟨i.a, i.w, i.ok.1, Nat.le_of_lt_succ l⟩ ⟨_, u, p⟩).as fun _ q => by
          rw [sum_range_succ, pow_succ _ (i.a + 1)]; exact q).comp (m' := 1) (c' := .fst) (r' := four) fun _ p => ⟨_, _, rfl, p.1, le_rfl⟩
    have B := (ev_loop (E := E) (v := z.w) (f := fun i => (∑ b ∈ range i, z.a.1.2 ^ (b + 1) * (z.a.2 b).2, z.a.1.2 ^ (i + 1)))
      (_root_.Cost.both eight eight) (ev_upto (N := 81) (by decide)) (by simp only [range_zero, sum_empty, zero_add, pow_one]; exact Ev.want) fun i l u p =>
        (weigh8.spec E z ⟨i.a, i.w, i.ok.1, by omega⟩ ⟨_, u, p⟩).as fun _ q => by
          rw [sum_range_succ, pow_succ _ (i.a + 1)]; exact q).comp (m' := 1) (c' := .fst) (r' := eight) fun _ p => ⟨_, _, rfl, p.1, le_rfl⟩
    exact (ev_pair A B).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ev_weighedBy {r : Kp × Kq} {y : ℕ → Kp × Kq} (h : Ev E v r broad c m) (h' : ∀ i : Held (upto 369), Ev E (pair v i.w) (y i.a) broad c' m') :
    Ev E v (combineBy r y) broad (.comp weighedBy_made.code (.pair c (fill (.num 369) c'))) (m + 369 * m' + 2 ^ 30 + 2 ^ 16) :=
  (call2 (weighedBy_made.spec E) h (ev_lower (ev_upto (by decide)) fun i _ => h' i)).le (by rw [show Nat.size 369 = 9 by decide +kernel]; omega)
theorem coefP : Made 300 fun g => ∀ E M (z : Held (_root_.Cost.both (_root_.Cost.both (upto 369) (lower M broad)) (upto 2952))), z.a.1.1 ≤ M →
    Ev E z.w (if z.a.2 < 8 * z.a.1.1 then nth (coords (z.a.1.2 (z.a.2 % z.a.1.1)).1) (z.a.2 / z.a.1.1) else 0) fp g 900 :=
  ⟨_, fun E M z e => ((Ev.want (e := z.a.2 < 8 * z.a.1.1) (r := sized 2)).branch (fun _ => test_zero) (fun l =>
      have A : Ev E z.w (z.a.1.2 (z.a.2 % z.a.1.1)) broad _ _ := ev_at Ev.want Ev.wantCode ((Nat.mod_lt _ (by omega)).trans_le e)
      (Ev.want (e := nth (coords (z.a.1.2 (z.a.2 % z.a.1.1)).1) (z.a.2 / z.a.1.1)) (r := fp)).as fun _ q => by rwa [if_pos l])
    fun l => (Ev.blank (x := (0 : Moulin.Fp)) (r := fp)).as fun _ q => by rwa [if_neg l]).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem coefQ : Made 300 fun g => ∀ E M (z : Held (_root_.Cost.both (_root_.Cost.both (upto 369) (lower M broad)) (upto 2952))), z.a.1.1 ≤ M →
    Ev E z.w (if z.a.2 < 16 * z.a.1.1 then nth (coordsq (z.a.1.2 (z.a.2 % z.a.1.1)).2) (z.a.2 / z.a.1.1) else 0) fq g 900 :=
  ⟨_, fun E M z e => ((Ev.want (e := z.a.2 < 16 * z.a.1.1) (r := sized 2)).branch (fun _ => test_zero) (fun l =>
      have A : Ev E z.w (z.a.1.2 (z.a.2 % z.a.1.1)) broad _ _ := ev_at Ev.want Ev.wantCode ((Nat.mod_lt _ (by omega)).trans_le e)
      (Ev.want (e := nth (coordsq (z.a.1.2 (z.a.2 % z.a.1.1)).2) (z.a.2 / z.a.1.1)) (r := fq)).as fun _ q => by rwa [if_pos l])
    fun l => (Ev.blank (x := (0 : Fq)) (r := fq)).as fun _ q => by rwa [if_neg l]).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem byCoef_made : Made 1000 fun g => ∀ E M (z : Held (_root_.Cost.both (_root_.Cost.both (upto 369) (upto 184)) (lower M broad))), z.a.1.1 ≤ M → z.a.1.2 ≤ M →
    Ev E z.w (byCoef z.a.1 z.a.2) (short 2952) g (2 ^ 23) :=
  ⟨_, fun E M z e e' => (ev_short (ev_upto (N := 2952) (by decide)) (by decide) (fun i _ => ev_pair
      ((Ev.want (e := ((z.a.1.1, z.a.2), i.a)) (r := _root_.Cost.both (_root_.Cost.both (upto 369) (lower M broad)) (upto 2952))).comp fun u p => coefP.spec E M ⟨_, u, p⟩ e)
      ((Ev.want (e := ((z.a.1.2, z.a.2), i.a)) (r := _root_.Cost.both (_root_.Cost.both (upto 184) (lower M broad)) (upto 2952))).comp fun u p =>
        coefQ.spec E M ⟨((z.a.1.2, z.a.2), i.a), u, ⟨⟨p.1.1.1, p.1.1.2.trans (by decide)⟩, p.1.2⟩, p.2⟩ e'))
    fun i l => cut_zero (by have := z.ok.1.1.2; simp only; omega) (by have := z.ok.1.2.2; simp only; omega)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem ev_two (a b : ℕ) (e : a ≤ 369 ∧ b ≤ 184 := by decide) : Ev E v (a, b) (_root_.Cost.both (upto 369) (upto 184)) (.pair (.num a) (.num b)) 49 :=
  (ev_pair (ev_upto (e.1.trans (by decide))) (ev_upto (e.2.trans (by decide)))).as fun _ q => ⟨⟨q.1.1, e.1⟩, q.2.1, e.2⟩
theorem ev_byCoef {p : ℕ × ℕ} {y : ℕ → Kp × Kq} (M : ℕ) (h : Ev E v p (_root_.Cost.both (upto 369) (upto 184)) c m) (e : p.1 ≤ M) (e' : p.2 ≤ M)
    (h' : ∀ i : Held (upto M), i.a < M → Ev E (pair v i.w) (y i.a) broad c' m') (l : M ≤ 369 := by decide) :
    Ev E v (byCoef p y) (short 2952) (.comp byCoef_made.code (.pair c (fill (.num M) c'))) (m + M * m' + 2 ^ 23 + 2 ^ 16) :=
  ((ev_pair h (ev_lower (ev_upto (l.trans (by decide))) h')).comp fun u q => byCoef_made.spec E M ⟨_, u, q⟩ e e').le (by
    have : M.size ≤ 10 := Nat.size_le.2 (by omega)
    have := Nat.mul_le_mul l (show 4 * M.size + 28 ≤ 68 by omega)
    rw [Nat.add_assoc m', Nat.mul_add]; omega)

theorem triples_made : Made 13000 fun g => ∀ E (z : Held keep), Ev E z.w (triples z.a) (short 32) g (2 ^ 22) :=
  ⟨_, fun _ z => Ev.le (by simp only [triples]; exact ev_into) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {o : OutputShares} [h : Ev E v o keep c m] : Ev E v (triples o) (short 32) (.comp triples_made.code c) (m + 2 ^ 22 + 1) := call1 (triples_made.spec E) h
theorem keyHeld_made : Made 1000 fun g => ∀ E (z : Held keep), Ev E z.w (keyWithMasks z.a) cellsT g (2 ^ 33) :=
  ⟨_, fun E z => ((ev_short (x := keyWithMasks z.a) (ev_upto (N := long + 2944) (by decide)) (by decide) (fun i _ => by unfold keyWithMasks; exact ev_twin inferInstance)
    fun i l => by
      have e := (z.ok.2 .macKeys inferInstance).2
      simp only [keyWithMasks, cat]; rw [if_neg (by omega), if_neg (by omega), e _ (by omega), e _ (by omega)]).as fun _ q => q.1.1).le
    (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem claimsOn_made : Made 7900 fun g => ∀ E (z : Held cellsT),
    Ev E z.w (byCoef (369, 81) fun b => shareBlock z.a b * tagKey z.a - tagAt z.a b) (short 2952) g (2 ^ 30) :=
  ⟨_, fun E z => (ev_byCoef 369 (ev_two 369 81) le_rfl (by decide) fun _ _ => Ev.want).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem tagClaims_made : Made 23000 fun g => ∀ E (z : Held keep), Ev E z.w (tagRelations z.a) (short 2984) g (2 ^ 33 + 2 ^ 31) :=
  ⟨_, fun E z => by
    have A := call1 (f := fun x => byCoef (369, 81) fun b => shareBlock x b * tagKey x - tagAt x b) (claimsOn_made.spec E) (keyHeld_made.spec E z)
    simp only [tagRelations]; exact ev_into.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def lowOf (r : Vals) : Vals := cut (0, 1280) (ofQ fun k => (r k).1.valMinAbs + (r k).2)
theorem lowOf_made : Made 1700 fun g => ∀ E (z : Held cellsT), Ev E z.w (lowOf z.a) (short 1280) g (2 ^ 25) :=
  ⟨_, fun E z => (ev_short (x := lowOf z.a) (ev_upto (N := 1280) (by decide)) (by decide) (fun i _ => by unfold lowOf; exact ev_twin inferInstance)
    fun i l => cut_zero (Nat.zero_le _) l).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem lowTags_made : Made 5900 fun g => ∀ E (z : Held (_root_.Cost.both cellsT cellsT)),
    Ev E z.w (byCoef (0, 81) fun b => shareBlock z.a.1 b * tagKey z.a.2) (short 2952) g (2 ^ 28) :=
  ⟨_, fun E z => (ev_byCoef 81 (ev_two 0 81) (by decide) le_rfl fun _ _ => Ev.want).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem taggedOn_made : Made 3000 fun g => ∀ E (z : Held (_root_.Cost.both (_root_.Cost.both cellsT cellsT) (_root_.Cost.both cellsT cellsT))),
    Ev E z.w (cut (5912, 2608) (z.a.1.1 + z.a.1.2 + cat (2960, 1312) 0 (skip (1301, 1301) z.a.2.1 + z.a.2.2))) (short 5912) g (2 ^ 27) :=
  ⟨_, fun E z => (ev_short (ev_upto (N := 5912) (by decide)) (by decide) (fun i _ => ev_twin inferInstance)
    fun i l => cut_zero l (le_trans (by decide) l)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem keyTagged_made : Made 12000 fun g => ∀ E (z : Held (_root_.Cost.both cellsT keep)), Ev E z.w (keyTagged z.a.1 z.a.2) (short 5912) g (2 ^ 33 + 2 ^ 29) :=
  ⟨_, fun E z => ((ev_pair (call1 (keyHeld_made.spec E) (Ev.want (e := z.a.2) (r := keep))) (call1 (lowOf_made.spec E) (Ev.want (e := z.a.1) (r := cellsT)))).keep
    fun u p => (fun y : Held (_root_.Cost.both cellsT (short 1280)) => call1 (f := fun z : (Vals × Vals) × Vals × Vals => cut (5912, 2608)
        (z.1.1 + z.1.2 + cat (2960, 1312) 0 (skip (1301, 1301) z.2.1 + z.2.2))) (taggedOn_made.spec E)
      (ev_pair (ev_snd (v := z.w) y.ok) (ev_pair (Ev.want (e := z.a.1) (r := cellsT)) (call2 (f := fun x y => byCoef (0, 81) fun b => shareBlock x b * tagKey y)
        (lowTags_made.spec E) (Ev.want (e := y.a.2) (r := short 1280)) (Ev.want (e := y.a.1) (r := cellsT)))))) ⟨_, u, p⟩).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance {x : Vals} {o : OutputShares} {r} [h : Ev E v x r c m] [_root_.Cost.Sub r cellsT] [h' : Ev E v o keep c' m'] :
    Ev E v (keyTagged x o) (short 5912) (.comp keyTagged_made.code (.pair c c')) (m + m' + 1 + (2 ^ 33 + 2 ^ 29) + 1) := call2 (keyTagged_made.spec E) h h'
theorem recordOn_made : Made 13000 fun g => ∀ E (z : Held (_root_.Cost.both (sized (α := Bool) 2) (_root_.Cost.both cellsT keep))),
    Ev E z.w (recordOn z.a.1 z.a.2.1 z.a.2.2) (short 5912) g (2 ^ 33 + 2 ^ 30) :=
  ⟨_, fun E z => ((Ev.want (e := z.a.1) (r := sized 2)).branch (fun _ => test_bool)
    (fun e => (ev_short (x := cut (5912, 2608) (z.a.2.2 .keyMask + z.a.2.1)) (ev_upto (N := 5912) (by decide)) (by decide) (fun i _ => ev_twin inferInstance)
      fun i l => cut_zero l (le_trans (by decide) l)).as fun _ q => by rw [recordOn, if_pos e]; exact q)
    fun e => (Ev.want (e := keyTagged z.a.2.1 z.a.2.2) (r := short 5912)).as fun _ q => by rw [recordOn, if_neg e]; exact q).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code

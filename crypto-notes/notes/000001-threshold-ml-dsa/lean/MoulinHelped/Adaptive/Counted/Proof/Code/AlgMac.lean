-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.AlgMac`.
import MoulinHelped.Adaptive.Counted.Proof.Code.AlgRoot
import MoulinHelped.Proof.RunCodeFieldSmall
open Common Cost Moulin MoulinMajority MoulinHelped.MacField
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code.Mac
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j s m m' m'' n N β π : ℕ}

def four : _root_.Cost.Rep K := fun x => fits (2 ^ 9) (table fp) (MacField.coords x)
instance : Blank four 0 := ⟨show fits _ _ (MacField.coords 0) _ from map_zero MacField.coords ▸ Blank.out⟩
theorem ev_four {x : K} (h : ∀ i : Held (sized (wd 4) : _root_.Cost.Rep (Fin 4)), Ev E (pair v i.w) (MacField.coords x i.a) fp c m) :
    Ev E v x four (fill (.num 4) c) (4 * m + 400) :=
  ((ev_fin_fits (N := 4) (j := 5) ⟨_, _, rfl, ⟨rfl, le_rfl⟩, by decide⟩ h).as fun _ u => ⟨u.1, u.2.trans (by decide)⟩).le (by
    rw [show Nat.size 4 = 3 from rfl]; omega)
instance {x : K} [h : Ev E v x four c m] : Ev E v (MacField.coords x) (table fp) c m := h.as fun _ u => u.1
theorem vals4_mul' (x y : K) (k : Fin 4) :
    MacField.coords (x * y) k = ∑ i, if i ≤ k then MacField.coords x i * MacField.coords y (k - i) else lit (7 : Fp) * (MacField.coords x i * MacField.coords y (k - i)) := by
  rw [Run.Mac.vals4_mul]; fin_cases k <;> simp [Run.Mac.mul4, Fin.sum_univ_succ, lit] <;> ring_nf <;> rfl
theorem add4 : Made 300 fun g => ∀ E (z : Held (_root_.Cost.both four four)), Ev E z.w (z.a.1 + z.a.2) four g (2 ^ 14) :=
  ⟨_, fun _ z => (ev_four fun i => by rw [map_add, Pi.add_apply]; exact ev_fp inferInstance).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem sub4 : Made 400 fun g => ∀ E (z : Held (_root_.Cost.both four four)), Ev E z.w (z.a.1 - z.a.2) four g (2 ^ 15) :=
  ⟨_, fun _ z => (ev_four fun i => by rw [map_sub, Pi.sub_apply]; exact ev_fp inferInstance).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem smul4 : Made 300 fun g => ∀ E (z : Held (_root_.Cost.both fp four)), Ev E z.w (z.a.1 • z.a.2) four g (2 ^ 15) :=
  ⟨_, fun _ z => (ev_four fun i => by rw [map_smul, Pi.smul_apply]; exact ev_fp inferInstance).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem mul4 : Made 800 fun g => ∀ E (z : Held (_root_.Cost.both four four)), Ev E z.w (z.a.1 * z.a.2) four g (2 ^ 19) :=
  ⟨_, fun _ z => (ev_four fun i => by rw [vals4_mul']; exact ev_fp inferInstance).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
section
variable {x y : K} {z : Fp}
instance : Ev E v (0 : K) four (.num 0) 1 := Ev.blank
instance [h : Ev E v x four c m] [h' : Ev E v y four c' m'] :
    Ev E v (x + y) four (.comp add4.code (.pair c c')) (m + m' + 1 + 2 ^ 14 + 1) := call2 (f := (· + ·)) (add4.spec E) h h'
instance [h : Ev E v x four c m] [h' : Ev E v y four c' m'] :
    Ev E v (x - y) four (.comp sub4.code (.pair c c')) (m + m' + 1 + 2 ^ 15 + 1) := call2 (f := (· - ·)) (sub4.spec E) h h'
instance [h : Ev E v x four c m] [h' : Ev E v y four c' m'] :
    Ev E v (x * y) four (.comp mul4.code (.pair c c')) (m + m' + 1 + 2 ^ 19 + 1) := call2 (f := (· * ·)) (mul4.spec E) h h'
instance [h : Ev E v z (sized a) c m] [h' : Ev E v y four c' m'] :
    Ev E v (z • y) four (.comp smul4.code (.pair c c')) (m + m' + 1 + 2 ^ 15 + 1) := call2 (f := (· • ·)) (smul4.spec E) h h'
instance : Adds four four add4.code (2 ^ 14) := ⟨inferInstance, Blank.out, add4.spec⟩
instance {f : Fin 4 → Fp} [h : ∀ i : Held (sized (wd 4) : _root_.Cost.Rep (Fin 4)), Ev E (pair v i.w) (f i.a) (sized b) c m] :
    Ev E v (MacField.coords.symm f) four (fill (.num 4) c) (4 * m + 400) :=
  ev_four fun i => by rw [LinearEquiv.apply_symm_apply]; exact ev_fp (h i)
end

def eight : _root_.Cost.Rep MacField.Kq := fun x => fits (2 ^ 9) (table fq) (MacField.coordsq x)
instance : Blank eight 0 := ⟨show fits _ _ (MacField.coordsq 0) _ from map_zero MacField.coordsq ▸ Blank.out⟩
theorem ev_eight {x : MacField.Kq} (h : ∀ i : Held (sized (wd 8) : _root_.Cost.Rep (Fin 8)), Ev E (pair v i.w) (MacField.coordsq x i.a) fq c m) :
    Ev E v x eight (fill (.num 8) c) (8 * m + 400) :=
  ((ev_fin_fits (N := 8) (j := 5) ⟨_, _, rfl, ⟨rfl, le_rfl⟩, by decide⟩ h).as fun _ u => ⟨u.1, u.2.trans (by decide)⟩).le (by
    rw [show Nat.size 8 = 4 from rfl]; omega)
instance {x : MacField.Kq} [h : Ev E v x eight c m] : Ev E v (MacField.coordsq x) (table fq) c m := h.as fun _ u => u.1
theorem vals8_mul' (x y : MacField.Kq) (k : Fin 8) :
    MacField.coordsq (x * y) k = ∑ i, if i ≤ k then MacField.coordsq x i * MacField.coordsq y (k - i) else lit (5 : Fq) * (MacField.coordsq x i * MacField.coordsq y (k - i)) := by
  rw [Run.Mac.vals8_mul]; fin_cases k <;> simp [Run.Mac.mul8, Fin.sum_univ_succ, lit] <;> ring_nf <;> rfl
theorem add8 : Made 300 fun g => ∀ E (z : Held (_root_.Cost.both eight eight)), Ev E z.w (z.a.1 + z.a.2) eight g (2 ^ 14) :=
  ⟨_, fun _ z => (ev_eight fun i => by rw [map_add, Pi.add_apply]; exact ev_fq inferInstance).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem mul8 : Made 800 fun g => ∀ E (z : Held (_root_.Cost.both eight eight)), Ev E z.w (z.a.1 * z.a.2) eight g (2 ^ 19) :=
  ⟨_, fun _ z => (ev_eight fun i => by rw [vals8_mul']; exact ev_fq inferInstance).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
section
variable {x y : MacField.Kq}
instance : Ev E v (0 : MacField.Kq) eight (.num 0) 1 := Ev.blank
instance [h : Ev E v x eight c m] [h' : Ev E v y eight c' m'] :
    Ev E v (x * y) eight (.comp mul8.code (.pair c c')) (m + m' + 1 + 2 ^ 19 + 1) := call2 (f := (· * ·)) (mul8.spec E) h h'
instance : Adds eight eight add8.code (2 ^ 14) := ⟨inferInstance, Blank.out, add8.spec⟩
instance {f : Fin 8 → Fq} [h : ∀ i : Held (sized (wd 8) : _root_.Cost.Rep (Fin 8)), Ev E (pair v i.w) (f i.a) (sized b) c m] :
    Ev E v (MacField.coordsq.symm f) eight (fill (.num 8) c) (8 * m + 400) :=
  ev_eight fun i => by rw [LinearEquiv.apply_symm_apply]; exact ev_fq (h i)
end
abbrev broad : _root_.Cost.Rep (K × MacField.Kq) := _root_.Cost.both four eight
theorem widen_made : Made 300 fun g => ∀ E (z : Held cellsT), Ev E z.w (MacField.wide z.a) broad g (2 ^ 11) :=
  ⟨_, fun _ z => Ev.le (by unfold MacField.wide; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem wideSkip_made : Made 400 fun g => ∀ E (z : Held (_root_.Cost.both counts cellsT)), Ev E z.w (MacField.wide (skip z.a.1 z.a.2)) broad g (2 ^ 12) :=
  ⟨_, fun _ z => Ev.le (by unfold MacField.wide; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem narrow_made : Made 400 fun g => ∀ E (z : Held broad), Ev E z.w (MacField.narrow z.a) (short 8) g (2 ^ 12) :=
  ⟨_, fun _ z => (ev_short (ev_upto (by decide)) (by decide) (fun i _ => ev_twin (x := nth (MacField.coords z.a.1) i.a) (y := nth (MacField.coordsq z.a.2) i.a)
    inferInstance) fun i e => Prod.ext (Ends.out (x := nth _) i (by omega)) (Ends.out (x := nth _) i e)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
section
variable {x : Vals} {y y' : K × MacField.Kq} {p : ℕ × ℕ}
instance {r} [h : Ev E v x r c m] [_root_.Cost.Sub r cellsT] : Ev E v (MacField.wide x) broad (.comp widen_made.code c) (m + 2 ^ 11 + 1) :=
  call1 (widen_made.spec E) h
instance (priority := 1100) {r t} [h : Ev E v p t c m] [_root_.Cost.Sub t counts] [h' : Ev E v x r c' m'] [_root_.Cost.Sub r cellsT] :
    Ev E v (MacField.wide (skip p x)) broad (.comp wideSkip_made.code (.pair c c')) (m + m' + 1 + 2 ^ 12 + 1) :=
  call2 (f := fun p x => MacField.wide (skip p x)) (wideSkip_made.spec E) h h'
instance [h : Ev E v y broad c m] : Ev E v (MacField.narrow y) (short 8) (.comp narrow_made.code c) (m + 2 ^ 12 + 1) := call1 (narrow_made.spec E) h
end
theorem mulB : Made 1700 fun g => ∀ E (z : Held (_root_.Cost.both broad broad)), Ev E z.w (z.a.1 * z.a.2) broad g (2 ^ 20 + 64) :=
  ⟨_, fun _ z => Ev.le (e := (z.a.1.1 * z.a.2.1, z.a.1.2 * z.a.2.2)) inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem element_made : Made 600 fun g => ∀ E (z : Held (_root_.Cost.both cellsT (sized 20))), Ev E z.w (MacField.element z.a.1 z.a.2) broad g (2 ^ 13) :=
  ⟨_, fun _ z => Ev.le (by unfold MacField.element; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
section
variable {x : Vals} {y y' : K × MacField.Kq} {r : _root_.Cost.Rep Vals} {s : _root_.Cost.Rep ℕ}
instance [h : Ev E v y broad c m] [h' : Ev E v y' broad c' m'] :
    Ev E v (y * y') broad (.comp mulB.code (.pair c c')) (m + m' + 1 + (2 ^ 20 + 64) + 1) := call2 (f := (· * ·)) (mulB.spec E) h h'
instance [h : Ev E v x r c m] [_root_.Cost.Sub r cellsT] [h' : Ev E v n s c' m'] [_root_.Cost.Sub s (sized 20)] :
    Ev E v (MacField.element x n) broad (.comp element_made.code (.pair c c')) (m + m' + 1 + 2 ^ 13 + 1) := call2 (element_made.spec E) h h'
end
theorem coefP : Made 300 fun g => ∀ E M (z : Held (_root_.Cost.both (_root_.Cost.both (upto 737) (lower M broad)) (upto 2948))), z.a.1.1 ≤ M →
    Ev E z.w (if z.a.2 < 4 * z.a.1.1 then nth (MacField.coords (z.a.1.2 (z.a.2 % z.a.1.1)).1) (z.a.2 / z.a.1.1) else 0) fp g 900 :=
  ⟨_, fun E M z e => ((Ev.want (e := z.a.2 < 4 * z.a.1.1) (r := sized 2)).branch (fun _ => test_zero) (fun l =>
      have A : Ev E z.w (z.a.1.2 (z.a.2 % z.a.1.1)) broad _ _ := ev_at Ev.want Ev.wantCode ((Nat.mod_lt _ (by omega)).trans_le e)
      (Ev.want (e := nth (MacField.coords (z.a.1.2 (z.a.2 % z.a.1.1)).1) (z.a.2 / z.a.1.1)) (r := fp)).as fun _ q => by rwa [if_pos l])
    fun l => (Ev.blank (x := (0 : Fp)) (r := fp)).as fun _ q => by rwa [if_neg l]).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem coefQ : Made 300 fun g => ∀ E M (z : Held (_root_.Cost.both (_root_.Cost.both (upto 737) (lower M broad)) (upto 2948))), z.a.1.1 ≤ M →
    Ev E z.w (if z.a.2 < 8 * z.a.1.1 then nth (MacField.coordsq (z.a.1.2 (z.a.2 % z.a.1.1)).2) (z.a.2 / z.a.1.1) else 0) fq g 900 :=
  ⟨_, fun E M z e => ((Ev.want (e := z.a.2 < 8 * z.a.1.1) (r := sized 2)).branch (fun _ => test_zero) (fun l =>
      have A : Ev E z.w (z.a.1.2 (z.a.2 % z.a.1.1)) broad _ _ := ev_at Ev.want Ev.wantCode ((Nat.mod_lt _ (by omega)).trans_le e)
      (Ev.want (e := nth (MacField.coordsq (z.a.1.2 (z.a.2 % z.a.1.1)).2) (z.a.2 / z.a.1.1)) (r := fq)).as fun _ q => by rwa [if_pos l])
    fun l => (Ev.blank (x := (0 : Fq)) (r := fq)).as fun _ q => by rwa [if_neg l]).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem byCoef_made : Made 1000 fun g => ∀ E M (z : Held (_root_.Cost.both (_root_.Cost.both (upto 737) (upto 368)) (lower M broad))), z.a.1.1 ≤ M → z.a.1.2 ≤ M →
    Ev E z.w (MacField.byCoef z.a.1 z.a.2) (short 2948) g (2 ^ 23) :=
  ⟨_, fun E M z e e' => (ev_short (ev_upto (N := 2948) (by decide)) (by decide) (fun i _ => ev_pair
      ((Ev.want (e := ((z.a.1.1, z.a.2), i.a)) (r := _root_.Cost.both (_root_.Cost.both (upto 737) (lower M broad)) (upto 2948))).comp fun u p => coefP.spec E M ⟨_, u, p⟩ e)
      ((Ev.want (e := ((z.a.1.2, z.a.2), i.a)) (r := _root_.Cost.both (_root_.Cost.both (upto 368) (lower M broad)) (upto 2948))).comp fun u p =>
        coefQ.spec E M ⟨((z.a.1.2, z.a.2), i.a), u, ⟨⟨p.1.1.1, p.1.1.2.trans (by decide)⟩, p.1.2⟩, p.2⟩ e'))
    fun i l => cut_zero (by have := z.ok.1.1.2; simp only; omega) (by have := z.ok.1.2.2; simp only; omega)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem ev_byCoef {p : ℕ × ℕ} {y : ℕ → K × MacField.Kq} (M : ℕ) (h : Ev E v p (_root_.Cost.both (upto 737) (upto 368)) c m) (e : p.1 ≤ M) (e' : p.2 ≤ M)
    (h' : ∀ i : Held (upto M), i.a < M → Ev E (pair v i.w) (y i.a) broad c' m') (l : M ≤ 737 := by decide) :
    Ev E v (MacField.byCoef p y) (short 2948) (.comp byCoef_made.code (.pair c (fill (.num M) c'))) (m + M * m' + 2 ^ 23 + 2 ^ 16) :=
  ((ev_pair h (ev_lower (ev_upto (l.trans (by decide))) h')).comp fun u q => byCoef_made.spec E M ⟨_, u, q⟩ e e').le (by
    have : M.size ≤ 10 := Nat.size_le.2 (by omega)
    have := Nat.mul_le_mul l (show 4 * M.size + 28 ≤ 68 by omega)
    rw [Nat.add_assoc m', Nat.mul_add]; omega)

end MoulinHelped.Adaptive.Code.Mac

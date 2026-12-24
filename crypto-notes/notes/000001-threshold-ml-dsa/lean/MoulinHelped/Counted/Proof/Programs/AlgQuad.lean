import MoulinHelped.Counted.Proof.Programs.ProgDot
import MoulinHelped.Proof.Game.Run.CodeField
open Common Cost Moulin MoulinMajority MoulinMajority.Check
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option maxRecDepth 4000
namespace MoulinHelped.Counted.Programs
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s D N : ℕ}

instance [NeZero n] {x : ZMod n} : Ev E v (lit x) (sized (wd n)) (.num x.val) (wd n) :=
  ⟨_, _, rfl, ⟨rfl, Small.out x⟩, Small.out x⟩

def four : _root_.Cost.Rep Kp := fun x => fits (2 ^ 10) (table fp) (Check.coords x)
instance : Narrow' four (2 ^ 10) := ⟨fun _ _ h => h.2⟩
instance : Blank four 0 := ⟨show fits _ _ (Check.coords 0) _ from map_zero Check.coords ▸ Blank.out⟩
theorem ev_four {x : Kp} (h : ∀ i : Held (sized (wd 8) : _root_.Cost.Rep (Fin 8)), Ev E (pair v i.w) (Check.coords x i.a) fp c m) :
    Ev E v x four (fill (.num 8) c) (8 * m + 500) :=
  ((ev_fin_fits (N := 8) (j := 5) ⟨_, _, rfl, ⟨rfl, le_rfl⟩, by decide⟩ h).as fun _ u => ⟨u.1, u.2.trans (by decide)⟩).le (by
    rw [show Nat.size 8 = 4 from rfl]; omega)
instance {x : Kp} [h : Ev E v x four c m] : Ev E v (Check.coords x) (table fp) c m := h.as fun _ u => u.1
theorem vals4_mul' (x y : Kp) : x * y = Check.coords.symm fun k => ∑ i ∈ range 8, nth (Check.coords x) i *
    if i ≤ k.val then nth (Check.coords y) (k.val - i) else nth (Check.coords (lit (7 : Fp) • y)) (8 + k.val - i) := by
  refine Check.coords.eq_symm_apply.2 ((Run.vals4_mul x y).trans (funext fun k => ?_))
  rw [sum_range]
  show Run.folded 7 (Check.coords x) (Check.coords y) k = _
  unfold Run.folded
  refine sum_congr rfl fun i _ => ?_
  have hi := i.2; have hk := k.2
  simp only [nth, dif_pos hi, Fin.le_def]
  split_ifs with e e' e'
  · exact congrArg (fun j => Check.coords x i * Check.coords y j) (Fin.ext (Fin.coe_sub_iff_le.2 e))
  · omega
  · rw [map_smul]; exact congrArg (fun j => Check.coords x i * (7 * Check.coords y j)) (Fin.ext (Fin.coe_sub_iff_lt.2 (not_le.1 e)))
  · omega
theorem vals4_map (z : Fp) (k : Fin 8) : Check.coords (algebraMap Fp Kp z) k = if k = 0 then z else 0 := Run.vals_map 7 (by decide) z k
theorem add4 : Made 300 fun g => ∀ E (z : Held (_root_.Cost.both four four)), Ev E z.w (z.a.1 + z.a.2) four g (2 ^ 14) :=
  ⟨_, fun _ z => (ev_four fun i => by rw [map_add, Pi.add_apply]; exact ev_fp (ev_addMod (x := Check.coords z.a.1 i.a) (y := Check.coords z.a.2 i.a) (a := 45) inferInstance inferInstance)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem sub4 : Made 400 fun g => ∀ E (z : Held (_root_.Cost.both four four)), Ev E z.w (z.a.1 - z.a.2) four g (2 ^ 15) :=
  ⟨_, fun _ z => (ev_four fun i => by rw [map_sub, Pi.sub_apply]; exact ev_fp (Ev.wantCode.zmod val_sub')).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem smul4 : Made 300 fun g => ∀ E (z : Held (_root_.Cost.both fp four)), Ev E z.w (z.a.1 • z.a.2) four g (2 ^ 16) :=
  ⟨_, fun _ z => (ev_four fun i => by rw [map_smul, Pi.smul_apply]; exact ev_fp inferInstance).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem mul4 : Made 1400 fun g => ∀ E (z : Held (_root_.Cost.both four four)), Ev E z.w (z.a.1 * z.a.2) four g (2 ^ 19) :=
  ⟨_, fun E z => by
    have h := (ev_pair (Ev.want : Ev E z.w z.a (_root_.Cost.both four four) _ _) (call2 (f := (· • ·)) (smul4.spec E)
      (inferInstance : Ev E z.w (lit (7 : Fp)) _ _ _) (Ev.want : Ev E z.w z.a.2 four _ _))).once
      (f := fun y : (Kp × Kp) × Kp => Check.coords.symm fun k => ∑ i ∈ range 8, nth (Check.coords y.1.1) i *
        if i ≤ k.val then nth (Check.coords y.1.2) (k.val - i) else nth (Check.coords y.2) (8 + k.val - i))
      (r' := four) fun y => ev_four fun k => by
        rw [LinearEquiv.apply_symm_apply]
        exact Early.ev_dot (N := 8) (ev_upto (by decide)) (by decide) fun i _ => ev_pair (ev_fp Ev.wantCode) (ev_fp Ev.wantCode)
    rw [vals4_mul']; exact h.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem map4 : Made 200 fun g => ∀ E (z : Held fp), Ev E z.w (algebraMap Fp Kp z.a) four g (2 ^ 11) :=
  ⟨_, fun _ z => (ev_four fun i => by rw [vals4_map]; exact ev_fp inferInstance).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem eq4 : Made 200 fun g => ∀ E (z : Held (_root_.Cost.both four four)), Ev E z.w (z.a.1 = z.a.2) (sized 2) g (2 ^ 12) :=
  ⟨_, fun _ z => ((inferInstance : Ev _ z.w (∀ i, Check.coords z.a.1 i = Check.coords z.a.2 i) _ _ _).test
    (by rw [← funext_iff, Check.coords.injective.eq_iff])).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
section
variable {x y : Kp} {z : Fp}
instance : Ev E v (0 : Kp) four (.num 0) 1 := Ev.blank
instance [h : Ev E v z (sized a) c m] : Ev E v (algebraMap Fp Kp z) four (.comp map4.code c) (m + 2 ^ 11 + 1) :=
  call1 (map4.spec E) h
instance : Ev E v (1 : Kp) four (.comp map4.code (.num 1)) (2 + 2 ^ 11 + 1) :=
  map_one (algebraMap Fp Kp) ▸ call1 (map4.spec E) oneP
instance {r} [h : Ev E v (algebraMap Fp Kp n) r c m] : Ev E v (n : Kp) r c m := map_natCast (algebraMap Fp Kp) n ▸ h
instance [h : Ev E v x four c m] [h' : Ev E v y four c' m'] :
    Ev E v (x + y) four (.comp add4.code (.pair c c')) (m + m' + 1 + 2 ^ 14 + 1) := call2 (f := (· + ·)) (add4.spec E) h h'
instance [h : Ev E v x four c m] [h' : Ev E v y four c' m'] :
    Ev E v (x - y) four (.comp sub4.code (.pair c c')) (m + m' + 1 + 2 ^ 15 + 1) := call2 (f := (· - ·)) (sub4.spec E) h h'
instance {r} [h : Ev E v (0 - x) r c m] : Ev E v (-x) r c m := zero_sub x ▸ h
instance [h : Ev E v x four c m] [h' : Ev E v y four c' m'] :
    Ev E v (x * y) four (.comp mul4.code (.pair c c')) (m + m' + 1 + 2 ^ 19 + 1) := call2 (f := (· * ·)) (mul4.spec E) h h'
instance [h : Ev E v z (sized a) c m] [h' : Ev E v y four c' m'] :
    Ev E v (z • y) four (.comp smul4.code (.pair c c')) (m + m' + 1 + 2 ^ 16 + 1) := call2 (f := (· • ·)) (smul4.spec E) h h'
instance [h : Ev E v x four c m] [h' : Ev E v y four c' m'] :
    Ev E v (x = y) (sized 2) (.comp eq4.code (.pair c c')) (m + m' + 1 + 2 ^ 12 + 1) := call2 (f := (· = ·)) (eq4.spec E) h h'
instance : Adds four four add4.code (2 ^ 14) := ⟨inferInstance, Blank.out, add4.spec⟩
instance : Muls four four (.comp map4.code (.num 1)) (2 + 2 ^ 11 + 1) mul4.code (2 ^ 19) :=
  ⟨inferInstance, fun _ _ => inferInstance, mul4.spec⟩
instance {f : Fin 8 → Fp} [h : ∀ i : Held (sized (wd 8) : _root_.Cost.Rep (Fin 8)), Ev E (pair v i.w) (f i.a) (sized b) c m] :
    Ev E v (Check.coords.symm f) four (fill (.num 8) c) (8 * m + 500) :=
  ev_four fun i => by rw [LinearEquiv.apply_symm_apply]; exact ev_fp (h i)
end

def eight : _root_.Cost.Rep Kq := fun x => fits (2 ^ 10) (table fq) (coordsq x)
instance : Blank eight 0 := ⟨show fits _ _ (coordsq 0) _ from map_zero coordsq ▸ Blank.out⟩
theorem ev_eight {x : Kq} (h : ∀ i : Held (sized (wd 16) : _root_.Cost.Rep (Fin 16)), Ev E (pair v i.w) (coordsq x i.a) fq c m) :
    Ev E v x eight (fill (.num 16) c) (16 * m + 900) :=
  ((ev_fin_fits (N := 16) (j := 6) ⟨_, _, rfl, ⟨rfl, le_rfl⟩, by decide⟩ h).as fun _ u => ⟨u.1, u.2.trans (by decide)⟩).le (by
    rw [show Nat.size 16 = 5 from rfl]; omega)
instance {x : Kq} [h : Ev E v x eight c m] : Ev E v (coordsq x) (table fq) c m := h.as fun _ u => u.1
theorem vals8_mul' (x y : Kq) : x * y = coordsq.symm fun k =>
    ∑ i, coordsq x i * if i ≤ k then coordsq y (k - i) else coordsq (lit (5 : Fq) • y) (k - i) :=
  coordsq.eq_symm_apply.2 ((Run.vals8_mul x y).trans (funext fun k => by simp only [Run.folded, map_smul, Pi.smul_apply, smul_eq_mul, lit]))
theorem add8 : Made 300 fun g => ∀ E (z : Held (_root_.Cost.both eight eight)), Ev E z.w (z.a.1 + z.a.2) eight g (2 ^ 14) :=
  ⟨_, fun _ z => (ev_eight fun i => by rw [map_add, Pi.add_apply]; exact ev_fq (ev_addMod (x := coordsq z.a.1 i.a) (y := coordsq z.a.2 i.a) (a := 24) inferInstance inferInstance)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem sub8 : Made 400 fun g => ∀ E (z : Held (_root_.Cost.both eight eight)), Ev E z.w (z.a.1 - z.a.2) eight g (2 ^ 15) :=
  ⟨_, fun _ z => (ev_eight fun i => by rw [map_sub, Pi.sub_apply]; exact ev_fq (Ev.wantCode.zmod val_sub')).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem smul8 : Made 300 fun g => ∀ E (z : Held (_root_.Cost.both fq eight)), Ev E z.w (z.a.1 • z.a.2) eight g (2 ^ 16) :=
  ⟨_, fun _ z => (ev_eight fun i => by rw [map_smul, Pi.smul_apply]; exact ev_fq inferInstance).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem mul8 : Made 1400 fun g => ∀ E (z : Held (_root_.Cost.both eight eight)), Ev E z.w (z.a.1 * z.a.2) eight g (3 * 2 ^ 18) :=
  ⟨_, fun E z => by
    have h := (ev_pair (Ev.want : Ev E z.w z.a (_root_.Cost.both eight eight) _ _) (call2 (f := (· • ·)) (smul8.spec E)
      (inferInstance : Ev E z.w (lit (5 : Fq)) _ _ _) (Ev.want : Ev E z.w z.a.2 eight _ _))).once
      (f := fun y : (Kq × Kq) × Kq => coordsq.symm fun k => ∑ i, coordsq y.1.1 i * if i ≤ k then coordsq y.1.2 (k - i) else coordsq y.2 (k - i))
      (r' := eight) fun y => ev_eight fun i => by rw [LinearEquiv.apply_symm_apply]; exact ev_fq inferInstance
    rw [vals8_mul']; exact h.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem eq8 : Made 200 fun g => ∀ E (z : Held (_root_.Cost.both eight eight)), Ev E z.w (z.a.1 = z.a.2) (sized 2) g (2 ^ 13) :=
  ⟨_, fun _ z => ((inferInstance : Ev _ z.w (∀ i, coordsq z.a.1 i = coordsq z.a.2 i) _ _ _).test
    (by rw [← funext_iff, coordsq.injective.eq_iff])).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
section
variable {x y : Kq} {z : Fq}
instance : Ev E v (0 : Kq) eight (.num 0) 1 := Ev.blank
instance [h : Ev E v x eight c m] [h' : Ev E v y eight c' m'] :
    Ev E v (x + y) eight (.comp add8.code (.pair c c')) (m + m' + 1 + 2 ^ 14 + 1) := call2 (f := (· + ·)) (add8.spec E) h h'
instance [h : Ev E v x eight c m] [h' : Ev E v y eight c' m'] :
    Ev E v (x - y) eight (.comp sub8.code (.pair c c')) (m + m' + 1 + 2 ^ 15 + 1) := call2 (f := (· - ·)) (sub8.spec E) h h'
instance [h : Ev E v x eight c m] [h' : Ev E v y eight c' m'] :
    Ev E v (x * y) eight (.comp mul8.code (.pair c c')) (m + m' + 1 + 3 * 2 ^ 18 + 1) := call2 (f := (· * ·)) (mul8.spec E) h h'
instance [h : Ev E v z (sized a) c m] [h' : Ev E v y eight c' m'] :
    Ev E v (z • y) eight (.comp smul8.code (.pair c c')) (m + m' + 1 + 2 ^ 16 + 1) := call2 (f := (· • ·)) (smul8.spec E) h h'
instance [h : Ev E v x eight c m] [h' : Ev E v y eight c' m'] :
    Ev E v (x = y) (sized 2) (.comp eq8.code (.pair c c')) (m + m' + 1 + 2 ^ 13 + 1) := call2 (f := (· = ·)) (eq8.spec E) h h'
instance {f : Fin 16 → Fq} [h : ∀ i : Held (sized (wd 16) : _root_.Cost.Rep (Fin 16)), Ev E (pair v i.w) (f i.a) (sized b) c m] :
    Ev E v (coordsq.symm f) eight (fill (.num 16) c) (16 * m + 900) :=
  ev_eight fun i => by rw [LinearEquiv.apply_symm_apply]; exact ev_fq (h i)
end

end MoulinHelped.Counted.Programs

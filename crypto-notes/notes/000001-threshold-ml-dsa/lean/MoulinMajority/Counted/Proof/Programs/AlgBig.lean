import MoulinMajority.Counted.Proof.Programs.AlgQuad
open Common Cost Moulin MoulinMajority.ResharingField
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option maxRecDepth 4000
namespace MoulinMajority.Counted.Programs
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s D N : ℕ}

def bigP : _root_.Cost.Rep KP := fun x => fits (2 ^ 11) (table fp) (valsP x)
instance : Blank bigP 0 := ⟨show fits _ _ (valsP 0) _ from map_zero valsP ▸ Blank.out⟩
theorem ev_bigP {x : KP} (h : ∀ i : Held (sized (wd 16) : _root_.Cost.Rep (Fin 16)), Ev E (pair v i.w) (valsP x i.a) fp c m) :
    Ev E v x bigP (fill (.num 16) c) (16 * m + 900) :=
  ((ev_fin_fits (N := 16) (j := 6) ⟨_, _, rfl, ⟨rfl, le_rfl⟩, by decide⟩ h).as fun _ u => ⟨u.1, u.2.trans (by decide)⟩).le (by
    rw [show Nat.size 16 = 5 from rfl]; omega)
instance {x : KP} [h : Ev E v x bigP c m] : Ev E v (valsP x) (table fp) c m := h.as fun _ u => u.1
theorem valsP_mul' (x y : KP) : x * y = valsP.symm fun k => ∑ i ∈ range 16, nth (valsP x) i *
    if i ≤ k.val then nth (valsP y) (k.val - i) else nth (valsP (lit (7 : Fp) • y)) (16 + k.val - i) := by
  refine valsP.eq_symm_apply.2 ((Run.valsP_mul x y).trans (funext fun k => ?_))
  rw [sum_range]
  show Run.folded 7 (valsP x) (valsP y) k = _
  unfold Run.folded
  refine sum_congr rfl fun i _ => ?_
  have hi := i.2; have hk := k.2
  simp only [nth, dif_pos hi, Fin.le_def]
  split_ifs with e e' e'
  · exact congrArg (fun j => valsP x i * valsP y j) (Fin.ext (Fin.coe_sub_iff_le.2 e))
  · omega
  · rw [map_smul]; exact congrArg (fun j => valsP x i * (7 * valsP y j)) (Fin.ext (Fin.coe_sub_iff_lt.2 (not_le.1 e)))
  · omega
theorem addKP : Made 300 fun g => ∀ E (z : Held (_root_.Cost.both bigP bigP)), Ev E z.w (z.a.1 + z.a.2) bigP g (2 ^ 15) :=
  ⟨_, fun _ z => (ev_bigP fun i => by rw [map_add, Pi.add_apply]; exact ev_fp (ev_addMod (x := valsP z.a.1 i.a) (y := valsP z.a.2 i.a) (a := 45) inferInstance inferInstance)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem smulKP : Made 300 fun g => ∀ E (z : Held (_root_.Cost.both fp bigP)), Ev E z.w (z.a.1 • z.a.2) bigP g (2 ^ 17) :=
  ⟨_, fun _ z => (ev_bigP fun i => by rw [map_smul, Pi.smul_apply]; exact ev_fp inferInstance).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem mulKP : Made 1400 fun g => ∀ E (z : Held (_root_.Cost.both bigP bigP)), Ev E z.w (z.a.1 * z.a.2) bigP g (5 * 2 ^ 19) :=
  ⟨_, fun E z => by
    have h := (ev_pair (Ev.want : Ev E z.w z.a (_root_.Cost.both bigP bigP) _ _) (call2 (f := (· • ·)) (smulKP.spec E)
      (inferInstance : Ev E z.w (lit (7 : Fp)) _ _ _) (Ev.want : Ev E z.w z.a.2 bigP _ _))).once
      (f := fun y : (KP × KP) × KP => valsP.symm fun k => ∑ i ∈ range 16, nth (valsP y.1.1) i *
        if i ≤ k.val then nth (valsP y.1.2) (k.val - i) else nth (valsP y.2) (16 + k.val - i))
      (r' := bigP) fun y => ev_bigP fun k => by
        rw [LinearEquiv.apply_symm_apply]
        exact Early.ev_dot (N := 16) (ev_upto (by decide)) (by decide) fun i _ => ev_pair (ev_fp Ev.wantCode) (ev_fp Ev.wantCode)
    rw [valsP_mul']; exact h.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
section
variable {x y : KP} {z : Fp}
instance : Ev E v (0 : KP) bigP (.num 0) 1 := Ev.blank
instance [h : Ev E v x bigP c m] [h' : Ev E v y bigP c' m'] :
    Ev E v (x + y) bigP (.comp addKP.code (.pair c c')) (m + m' + 1 + 2 ^ 15 + 1) := call2 (f := (· + ·)) (addKP.spec E) h h'
instance [h : Ev E v x bigP c m] [h' : Ev E v y bigP c' m'] :
    Ev E v (x * y) bigP (.comp mulKP.code (.pair c c')) (m + m' + 1 + 5 * 2 ^ 19 + 1) := call2 (f := (· * ·)) (mulKP.spec E) h h'
instance [h : Ev E v z (sized a) c m] [h' : Ev E v y bigP c' m'] :
    Ev E v (z • y) bigP (.comp smulKP.code (.pair c c')) (m + m' + 1 + 2 ^ 17 + 1) := call2 (f := (· • ·)) (smulKP.spec E) h h'
instance {f : Fin 16 → Fp} [h : ∀ i : Held (sized (wd 16) : _root_.Cost.Rep (Fin 16)), Ev E (pair v i.w) (f i.a) (sized b) c m] :
    Ev E v (valsP.symm f) bigP (fill (.num 16) c) (16 * m + 900) :=
  ev_bigP fun i => by rw [LinearEquiv.apply_symm_apply]; exact ev_fp (h i)
end

def bigq : _root_.Cost.Rep ResharingField.Kq := fun x => fits (2 ^ 11) (table fq) (valsq x)
instance : Blank bigq 0 := ⟨show fits _ _ (valsq 0) _ from map_zero valsq ▸ Blank.out⟩
theorem ev_bigq {x : ResharingField.Kq} (h : ∀ i : Held (sized (wd 32) : _root_.Cost.Rep (Fin 32)), Ev E (pair v i.w) (valsq x i.a) fq c m) :
    Ev E v x bigq (fill (.num 32) c) (32 * m + 1900) :=
  ((ev_fin_fits (N := 32) (j := 7) ⟨_, _, rfl, ⟨rfl, le_rfl⟩, by decide⟩ h).as fun _ u => ⟨u.1, u.2.trans (by decide)⟩).le (by
    rw [show Nat.size 32 = 6 from rfl]; omega)
instance {x : ResharingField.Kq} [h : Ev E v x bigq c m] : Ev E v (valsq x) (table fq) c m := h.as fun _ u => u.1
theorem valsq_mul' (x y : ResharingField.Kq) : x * y = valsq.symm fun k =>
    ∑ i, valsq x i * if i ≤ k then valsq y (k - i) else valsq (lit (5 : Fq) • y) (k - i) :=
  valsq.eq_symm_apply.2 ((Run.valsq_mul x y).trans (funext fun k => by simp only [Run.folded, map_smul, Pi.smul_apply, smul_eq_mul, lit]))
theorem addKq : Made 300 fun g => ∀ E (z : Held (_root_.Cost.both bigq bigq)), Ev E z.w (z.a.1 + z.a.2) bigq g (2 ^ 15) :=
  ⟨_, fun _ z => (ev_bigq fun i => by rw [map_add, Pi.add_apply]; exact ev_fq (ev_addMod (x := valsq z.a.1 i.a) (y := valsq z.a.2 i.a) (a := 24) inferInstance inferInstance)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem smulKq : Made 300 fun g => ∀ E (z : Held (_root_.Cost.both fq bigq)), Ev E z.w (z.a.1 • z.a.2) bigq g (2 ^ 17) :=
  ⟨_, fun _ z => (ev_bigq fun i => by rw [map_smul, Pi.smul_apply]; exact ev_fq inferInstance).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem mulKq : Made 1400 fun g => ∀ E (z : Held (_root_.Cost.both bigq bigq)), Ev E z.w (z.a.1 * z.a.2) bigq g (3 * 2 ^ 20) :=
  ⟨_, fun E z => by
    have h := (ev_pair (Ev.want : Ev E z.w z.a (_root_.Cost.both bigq bigq) _ _) (call2 (f := (· • ·)) (smulKq.spec E)
      (inferInstance : Ev E z.w (lit (5 : Fq)) _ _ _) (Ev.want : Ev E z.w z.a.2 bigq _ _))).once
      (f := fun y : (ResharingField.Kq × ResharingField.Kq) × ResharingField.Kq => valsq.symm fun k => ∑ i, valsq y.1.1 i * if i ≤ k then valsq y.1.2 (k - i) else valsq y.2 (k - i))
      (r' := bigq) fun y => ev_bigq fun i => by rw [LinearEquiv.apply_symm_apply]; exact ev_fq inferInstance
    rw [valsq_mul']; exact h.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
section
variable {x y : ResharingField.Kq} {z : Fq}
instance : Ev E v (0 : ResharingField.Kq) bigq (.num 0) 1 := Ev.blank
instance [h : Ev E v x bigq c m] [h' : Ev E v y bigq c' m'] :
    Ev E v (x + y) bigq (.comp addKq.code (.pair c c')) (m + m' + 1 + 2 ^ 15 + 1) := call2 (f := (· + ·)) (addKq.spec E) h h'
instance [h : Ev E v x bigq c m] [h' : Ev E v y bigq c' m'] :
    Ev E v (x * y) bigq (.comp mulKq.code (.pair c c')) (m + m' + 1 + 3 * 2 ^ 20 + 1) := call2 (f := (· * ·)) (mulKq.spec E) h h'
instance [h : Ev E v z (sized a) c m] [h' : Ev E v y bigq c' m'] :
    Ev E v (z • y) bigq (.comp smulKq.code (.pair c c')) (m + m' + 1 + 2 ^ 17 + 1) := call2 (f := (· • ·)) (smulKq.spec E) h h'
instance {f : Fin 32 → Fq} [h : ∀ i : Held (sized (wd 32) : _root_.Cost.Rep (Fin 32)), Ev E (pair v i.w) (f i.a) (sized b) c m] :
    Ev E v (valsq.symm f) bigq (fill (.num 32) c) (32 * m + 1900) :=
  ev_bigq fun i => by rw [LinearEquiv.apply_symm_apply]; exact ev_fq (h i)
end

abbrev broader : _root_.Cost.Rep (KP × ResharingField.Kq) := _root_.Cost.both bigP bigq
theorem BigWiden_made : Made 300 fun g => ∀ E (z : Held cellsT), Ev E z.w (ResharingField.wide z.a) broader g (2 ^ 15) :=
  ⟨_, fun _ z => Ev.le (by unfold ResharingField.wide; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem BigWideSkip_made : Made 400 fun g => ∀ E (z : Held (_root_.Cost.both counts cellsT)), Ev E z.w (ResharingField.wide (skip z.a.1 z.a.2)) broader g (2 ^ 14) :=
  ⟨_, fun _ z => Ev.le (by unfold ResharingField.wide; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem BigNarrow_made : Made 400 fun g => ∀ E (z : Held broader), Ev E z.w (ResharingField.narrow z.a) (short 32) g (2 ^ 14) :=
  ⟨_, fun _ z => (ev_short (ev_upto (by decide)) (by decide) (fun i _ => ev_twin (x := nth (valsP z.a.1) i.a) (y := nth (valsq z.a.2) i.a)
    inferInstance) fun i e => Prod.ext (Ends.out (x := nth _) i (by omega)) (Ends.out (x := nth _) i e)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
section
variable {x : Vals} {y y' : KP × ResharingField.Kq} {p : ℕ × ℕ}
instance {r} [h : Ev E v x r c m] [_root_.Cost.Sub r cellsT] : Ev E v (ResharingField.wide x) broader (.comp BigWiden_made.code c) (m + 2 ^ 15 + 1) :=
  call1 (BigWiden_made.spec E) h
instance (priority := 1100) {r t} [h : Ev E v p t c m] [_root_.Cost.Sub t counts] [h' : Ev E v x r c' m'] [_root_.Cost.Sub r cellsT] :
    Ev E v (ResharingField.wide (skip p x)) broader (.comp BigWideSkip_made.code (.pair c c')) (m + m' + 1 + 2 ^ 14 + 1) :=
  call2 (f := fun p x => ResharingField.wide (skip p x)) (BigWideSkip_made.spec E) h h'
instance [h : Ev E v y broader c m] : Ev E v (ResharingField.narrow y) (short 32) (.comp BigNarrow_made.code c) (m + 2 ^ 14 + 1) := call1 (BigNarrow_made.spec E) h
theorem BigAddB : Made 700 fun g => ∀ E (z : Held (_root_.Cost.both broader broader)), Ev E z.w (z.a.1 + z.a.2) broader g (131072) :=
  ⟨_, fun _ z => Ev.le (e := (z.a.1.1 + z.a.2.1, z.a.1.2 + z.a.2.2)) inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance [h : Ev E v y broader c m] [h' : Ev E v y' broader c' m'] :
    Ev E v (y + y') broader (.comp BigAddB.code (.pair c c')) (m + m' + 1 + 131072 + 1) := call2 (f := (· + ·)) (BigAddB.spec E) h h'
theorem BigStep4 : Made 2700 fun g => ∀ E (z : Held (_root_.Cost.both counts (_root_.Cost.both broader cellsT))) (i : Index) (u : Held (_root_.Cost.both bigP bigP)),
    Ev E (pair (pair z.w i.w) u.w) (u.a.1 + (z.a.2.2 i.a).1 • u.a.2, u.a.2 * z.a.2.1.1) (_root_.Cost.both bigP bigP) g 2800000 :=
  ⟨_, fun _ _ _ _ => Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem BigPowers4 : Made 2800 fun g => ∀ E N (z : Held (_root_.Cost.both counts (_root_.Cost.both broader cellsT))), z.a.1.1 ≤ N → N ≤ longer →
    Ev E z.w (∑ k ∈ range z.a.1.1, (z.a.2.2 k).1 • z.a.2.1.1 ^ (k + 1)) bigP g (N * 2 ^ 22 + 100) :=
  ⟨_, fun E N z e l => ((ev_loop (f := fun i => (∑ k ∈ range i, (z.a.2.2 k).1 • z.a.2.1.1 ^ (k + 1), z.a.2.1.1 ^ (i + 1)))
      (_root_.Cost.both bigP bigP) (Ev.upto Ev.wantCode e) (by simp only [range_zero, sum_empty, zero_add, pow_one]; exact Ev.want) fun i _ u p =>
        (BigStep4.spec E z (i.place l) ⟨_, u, p⟩).as fun _ q => by rw [sum_range_succ, pow_succ _ (i.a + 1)]; exact q).comp (m' := 1) (c' := .fst)
      fun _ p => ⟨_, _, rfl, p.1, le_rfl⟩).le (by
    have : N.size ≤ 23 := Nat.size_le.2 (l.trans_lt (by decide))
    have := Nat.mul_le_mul_left N (show 2800000 + 2 * N.size + 17 ≤ 2 ^ 22 by omega)
    omega), Sized.out.trans (by decide +kernel)⟩
theorem BigStep8 : Made 2700 fun g => ∀ E (z : Held (_root_.Cost.both counts (_root_.Cost.both broader cellsT))) (i : Index) (u : Held (_root_.Cost.both bigq bigq)),
    Ev E (pair (pair z.w i.w) u.w) (u.a.1 + (z.a.2.2 i.a).2 • u.a.2, u.a.2 * z.a.2.1.2) (_root_.Cost.both bigq bigq) g 3400000 :=
  ⟨_, fun _ _ _ _ => Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem BigPowers8 : Made 2800 fun g => ∀ E N (z : Held (_root_.Cost.both counts (_root_.Cost.both broader cellsT))), z.a.1.2 ≤ N → N ≤ longer →
    Ev E z.w (∑ k ∈ range z.a.1.2, (z.a.2.2 k).2 • z.a.2.1.2 ^ (k + 1)) bigq g (N * 2 ^ 22 + 100) :=
  ⟨_, fun E N z e l => ((ev_loop (f := fun i => (∑ k ∈ range i, (z.a.2.2 k).2 • z.a.2.1.2 ^ (k + 1), z.a.2.1.2 ^ (i + 1)))
      (_root_.Cost.both bigq bigq) (Ev.upto Ev.wantCode e) (by simp only [range_zero, sum_empty, zero_add, pow_one]; exact Ev.want) fun i _ u p =>
        (BigStep8.spec E z (i.place l) ⟨_, u, p⟩).as fun _ q => by rw [sum_range_succ, pow_succ _ (i.a + 1)]; exact q).comp (m' := 1) (c' := .fst)
      fun _ p => ⟨_, _, rfl, p.1, le_rfl⟩).le (by
    have : N.size ≤ 23 := Nat.size_le.2 (l.trans_lt (by decide))
    have := Nat.mul_le_mul_left N (show 3400000 + 2 * N.size + 17 ≤ 2 ^ 22 by omega)
    omega), Sized.out.trans (by decide +kernel)⟩
theorem BigFitSum_made : Made 7500 fun g => ∀ E a b (z : Held (_root_.Cost.both counts (_root_.Cost.both broader cellsT))), z.a.1.1 ≤ a → z.a.1.2 ≤ b →
    max a b ≤ longer → Ev E z.w (ResharingField.fitSum z.a.1 z.a.2.1 z.a.2.2) (short 32) g ((a + b) * 2 ^ 22 + 2 ^ 19) :=
  ⟨_, fun E a b z e e' l => by
    have := BigPowers4.spec E a z e (by omega); have := BigPowers8.spec E b z e' (by omega)
    exact Ev.le (by unfold ResharingField.fitSum; infer_instance) (by omega), Sized.out.trans (by decide +kernel)⟩
instance {r} [h : Ev E v p (_root_.Cost.both (upto a) (upto b)) c m] [e : Le (max a b) longer] [h' : Ev E v y broader c' m'] [h'' : Ev E v x r c'' m'']
    [q : _root_.Cost.Sub r cellsT] : Ev E v (ResharingField.fitSum p y x) (short 32) (.comp BigFitSum_made.code (.pair c (.pair c' c'')))
      (m + (m' + m'' + 1) + 1 + ((a + b) * 2 ^ 22 + 2 ^ 19) + 1) :=
  have ⟨h1, h2, h3⟩ := counts_of h e.out
  (ev_pair h1 (ev_pair h' (h''.as (q.out _)))).comp fun u p => BigFitSum_made.spec E a b ⟨_, u, p⟩ h2 h3 e.out
end
end MoulinMajority.Counted.Programs

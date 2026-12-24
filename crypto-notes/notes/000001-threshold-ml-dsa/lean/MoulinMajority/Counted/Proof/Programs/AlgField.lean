import MoulinMajority.Counted.Proof.Programs.AlgTwin
open Common Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
variable {α β γ : Type} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s D N : ℕ}

section
variable [NeZero n] {x y : ZMod n}
theorem val_add' : (x + y).val = if x.val + y.val < lit n then x.val + y.val else x.val + y.val - lit n := by
  unfold lit; split_ifs with e; exacts [ZMod.val_add_of_lt e, ZMod.val_add_of_le (not_lt.1 e)]
theorem val_sub' : (x - y).val = if x.val < y.val then x.val + lit n - y.val else x.val - y.val := by
  have := ZMod.val_lt x; have := ZMod.val_lt y
  unfold lit; split_ifs with e
  · have : x - y = ((x.val + n - y.val : ℕ) : ZMod n) := by rw [Nat.cast_sub (by omega)]; simp
    rw [this, ZMod.val_cast_of_lt (by omega)]
  · exact ZMod.val_sub (not_lt.1 e)
theorem val_neg' : (-x).val = if x.val = 0 then 0 else lit n - x.val := by simp only [ZMod.neg_val, ZMod.val_eq_zero, lit]
theorem ev_addMod (h : Ev E v x (sized a) c m) (h' : Ev E v y (sized a) c' m') : Ev E v (x + y) (sized (a + 1))
    (.comp (.ite (ap .sub (.num n) .id) .id (ap .sub .id (.num n))) (ap .add c c')) (m + m' + 4 * a + 4 * wd n + 13) := by
  have A : Ev E v (x.val + y.val) (sized _) (ap .add c c') _ := inferInstance
  rw [max_self] at A
  refine ((A.comp (m' := 2 * a + 4 * wd n + 10) fun u p => ?_).zmod val_add').le (by omega)
  have U := ev_id (E := E) p
  refine ((inferInstance : Ev E u (lit n - (x.val + y.val)) (sized _) _ _).branch (p := x.val + y.val < lit n)
    (fun _ q => by rw [(sized_num.1 q).1]; simp; omega) (fun e => U.as fun _ q => by rwa [if_pos e])
    fun e => (inferInstance : Ev E u (x.val + y.val - lit n) (sized _) _ _).as fun _ q => by rwa [if_neg e]).le (by omega)
end
theorem addP_made : Made 128 fun c => ∀ E (z : Held (_root_.Cost.both fp fp)), Ev E z.w (z.a.1 + z.a.2) fp c 400 :=
  ⟨_, fun _ z => (ev_fp (ev_addMod (inferInstance : Ev _ _ z.a.1 fp _ _) inferInstance)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem mulP_made : Made 100 fun c => ∀ E (z : Held (_root_.Cost.both fp fp)), Ev E z.w (z.a.1 * z.a.2) fp c (2 ^ 13) :=
  ⟨_, fun _ _ => (ev_fp inferInstance).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem mulQ_made : Made 100 fun c => ∀ E (z : Held (_root_.Cost.both fq fq)), Ev E z.w (z.a.1 * z.a.2) fq c (2 ^ 11) :=
  ⟨_, fun _ _ => (ev_fq inferInstance).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem oneP : Ev E v (1 : Fp) fp (.num 1) 2 := ⟨_, _, rfl, ⟨rfl, by decide⟩, by decide⟩
theorem oneQ : Ev E v (1 : Fq) fq (.num 1) 2 := ⟨_, _, rfl, ⟨rfl, by decide⟩, by decide⟩
instance : Adds (sized a) fp addP_made.code 400 := ⟨inferInstance, Blank.out, addP_made.spec⟩
instance : Muls (sized a) fp (.num 1) 2 mulP_made.code (2 ^ 13) := ⟨inferInstance, fun _ _ => oneP, mulP_made.spec⟩
instance : Muls (sized a) fq (.num 1) 2 mulQ_made.code (2 ^ 11) := ⟨inferInstance, fun _ _ => oneQ, mulQ_made.spec⟩
theorem inv_pow_card (p : ℕ) [h : Fact p.Prime] (hp : 2 < p) (x : ZMod p) : x⁻¹ = x ^ (p - 2) := by
  rcases eq_or_ne x 0 with rfl | e
  · rw [inv_zero, zero_pow (by omega)]
  · refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_succ', show p - 2 + 1 = p - 1 by omega, ZMod.pow_card_sub_one_eq_one e]
theorem invP_made : Made 400 fun c => ∀ E (z : Held fp), Ev E z.w z.a⁻¹ fp c (2 ^ 20) :=
  ⟨_, fun E z => by
    rw [inv_pow_card Moulin.P (by decide), show Moulin.P - 2 = lit 16476570255359 from rfl]
    exact Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem invQ_made : Made 400 fun c => ∀ E (z : Held fq), Ev E z.w z.a⁻¹ fq c (2 ^ 17) :=
  ⟨_, fun E z => by
    rw [inv_pow_card q (by decide), show q - 2 = lit 8380415 from rfl]
    exact Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x : Fp} [h : Ev E v x (sized a) c m] : Ev E v x⁻¹ fp (.comp invP_made.code c) (m + 2 ^ 20 + 1) :=
  call1 (f := (·⁻¹)) (invP_made.spec E) h
instance {x : Fq} [h : Ev E v x (sized a) c m] : Ev E v x⁻¹ fq (.comp invQ_made.code c) (m + 2 ^ 17 + 1) :=
  call1 (f := (·⁻¹)) (invQ_made.spec E) h
instance {x y : ZMod n} {r} [h : Ev E v (x * y) r c m] : Ev E v (x • y) r c m := h

theorem ev_halves {x : α} {y : β} {r r'} (h : Ev E v x r c m) (h' : Ev E v y r' c' m') : Ev E v (x, y) (_root_.Cost.both r r') (.pair c c') (m + m' + 1) :=
  inferInstance
theorem addT_made : Made 200 fun c => ∀ E (z : Held (_root_.Cost.both twin twin)), Ev E z.w (z.a.1 + z.a.2) twin c 600 :=
  ⟨_, fun _ z => (ev_twin (ev_halves (ev_addMod (x := z.a.1.1) (y := z.a.2.1) (a := 45) inferInstance inferInstance)
    (ev_addMod (x := z.a.1.2) (y := z.a.2.2) (a := 24) inferInstance inferInstance))).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem subT_made : Made 300 fun c => ∀ E (z : Held (_root_.Cost.both twin twin)), Ev E z.w (z.a.1 - z.a.2) twin c 620 :=
  ⟨_, fun _ z => (ev_twin (x := z.a.1.1 - z.a.2.1) (y := z.a.1.2 - z.a.2.2)
    (ev_halves (Ev.wantCode.zmod val_sub') (Ev.wantCode.zmod val_sub'))).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem mulT_made : Made 200 fun c => ∀ E (z : Held (_root_.Cost.both twin twin)), Ev E z.w (z.a.1 * z.a.2) twin c (2 ^ 13) :=
  ⟨_, fun _ z => (ev_twin (x := z.a.1.1 * z.a.2.1) (y := z.a.1.2 * z.a.2.2) inferInstance).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem negT_made : Made 300 fun c => ∀ E (z : Held twin), Ev E z.w (-z.a) twin c 320 :=
  ⟨_, fun _ z => (ev_twin (x := -z.a.1) (y := -z.a.2) (ev_halves (Ev.wantCode.zmod val_neg') (Ev.wantCode.zmod val_neg'))).le
    (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem invT_made : Made 900 fun c => ∀ E (z : Held twin), Ev E z.w z.a⁻¹ twin c (2 ^ 21) :=
  ⟨_, fun _ z => (ev_twin (x := z.a.1⁻¹) (y := z.a.2⁻¹) inferInstance).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem natT_made : Made 200 fun c => ∀ E b (z : Held (sized b : _root_.Cost.Rep ℕ)), Ev E z.w (z.a : Twin) twin c (70 * b + 100) :=
  ⟨_, fun _ _ z => (ev_twin (x := (z.a : Fp)) (y := (z.a : Fq)) inferInstance).le (by
    rw [show wd Moulin.P = 45 by decide +kernel, show wd q = 24 by decide +kernel]; omega), Sized.out.trans (by decide +kernel)⟩
theorem intT_made : Made 600 fun c => ∀ E b (z : Held (sized b : _root_.Cost.Rep ℤ)), Ev E z.w (z.a : Twin) twin c (70 * b + 2 ^ 13) :=
  ⟨_, fun _ _ z => (ev_twin (x := (z.a : Fp)) (y := (z.a : Fq)) inferInstance).le (by
    rw [show wd Moulin.P = 45 by decide +kernel, show wd q = 24 by decide +kernel]; omega), Sized.out.trans (by decide +kernel)⟩
section
variable {x y : Twin} {r r' : _root_.Cost.Rep Twin}
instance : Ev E v (0 : Twin) twin (.num 0) 1 := Ev.blank
instance : Ev E v (1 : Twin) twin (.pair (.num 1) (.num 1)) 5 := (oneP.two oneQ).as fun _ ⟨_, _, e, p⟩ => e ▸ p
instance [h : Ev E v x r c m] [h' : Ev E v y r' c' m'] [_root_.Cost.Sub r twin] [_root_.Cost.Sub r' twin] :
    Ev E v (x + y) twin (.comp addT_made.code (.pair c c')) (m + m' + 1 + 600 + 1) := call2 (f := (· + ·)) (addT_made.spec E) h h'
instance [h : Ev E v x r c m] [h' : Ev E v y r' c' m'] [_root_.Cost.Sub r twin] [_root_.Cost.Sub r' twin] :
    Ev E v (x - y) twin (.comp subT_made.code (.pair c c')) (m + m' + 1 + 620 + 1) := call2 (f := (· - ·)) (subT_made.spec E) h h'
instance [h : Ev E v x r c m] [h' : Ev E v y r' c' m'] [_root_.Cost.Sub r twin] [_root_.Cost.Sub r' twin] :
    Ev E v (x * y) twin (.comp mulT_made.code (.pair c c')) (m + m' + 1 + 2 ^ 13 + 1) := call2 (f := (· * ·)) (mulT_made.spec E) h h'
instance [h : Ev E v x r c m] [_root_.Cost.Sub r twin] : Ev E v (-x) twin (.comp negT_made.code c) (m + 320 + 1) :=
  call1 (f := (-·)) (negT_made.spec E) h
instance [h : Ev E v x r c m] [_root_.Cost.Sub r twin] : Ev E v x⁻¹ twin (.comp invT_made.code c) (m + 2 ^ 21 + 1) :=
  call1 (f := (·⁻¹)) (invT_made.spec E) h
instance [h : Ev E v n (sized b) c m] : Ev E v (n : Twin) twin (.comp natT_made.code c) (m + (70 * b + 100) + 1) :=
  call1 (f := fun x : ℕ => (x : Twin)) (natT_made.spec E b) h
instance {z : ℤ} [h : Ev E v z (sized b) c m] : Ev E v (z : Twin) twin (.comp intT_made.code c) (m + (70 * b + 2 ^ 13) + 1) :=
  call1 (f := fun x : ℤ => (x : Twin)) (intT_made.spec E b) h
instance {z : ℤ} [h : Ev E v ((z : Twin) * y) r c m] : Ev E v (z • y) r c m := zsmul_eq_mul y z ▸ h
instance [s : _root_.Cost.Sub r twin] : Adds r twin addT_made.code 600 := ⟨s, Blank.out, addT_made.spec⟩
instance [s : _root_.Cost.Sub r twin] : Muls r twin (.pair (.num 1) (.num 1)) 5 mulT_made.code (2 ^ 13) :=
  ⟨s, fun _ _ => inferInstance, mulT_made.spec⟩
end
end MoulinMajority.Counted.Programs

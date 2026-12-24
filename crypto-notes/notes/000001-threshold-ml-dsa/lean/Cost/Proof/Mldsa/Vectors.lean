import Cost.Proof.Mldsa.Pack
import Cost.Proof.ShapePick
import Cost.Proof.ShapeMore
import Cost.Proof.FastApp
/-! # SampleInBall, sums of vectors, and the pure parts of the verifier -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
namespace Cost.Mldsa
open Classical Common Val Finset Function
open Data (code)
variable {E : Library} {v : Val} {c c' : Code} {a b k m m' n : ℕ}

instance {x : ℕ} [h : Ev E v (x / 2 ^ k % 2 = 1) (sized a) c m] : Ev E v (x.testBit k) (sized 2) c m :=
  h.bool (by simp [Nat.testBit_eq_decide_div_mod_eq])

/-! ## SampleInBall -/
/-- A value of c. An empty cell holds 0. -/
def trit : Rep ℤ := fun z w => w = num 0 ∧ z = 0 ∨ sized 5 z w
def mark (p : Prop) : ℤ := if p then -1 else 1
instance {p : Prop} [h : Ev E v (if p then (-1 : ℤ) else 1) (sized a) c m] : Ev E v (mark p) trit c m :=
  h.as fun _ t => .inr ⟨t.1, by rw [t.1]; split_ifs <;> decide⟩
/-- The value of a cell, in its own code. -/
def filled (z : ℤ) : ℤ := z
instance {z : ℤ} [h : Ev E v z trit c m] :
    Ev E v (filled z) (sized 5) (.comp (.ite .id .id (.pair (.num 0) (.num 0))) c) (m + 5 + 1) := h.comp fun u p =>
  Ev.branch (p := u ≠ num 0) (t := ()) (rt := fun _ w => w = u) (m := 1) (m' := 1) (m'' := 3) ⟨_, _, rfl, rfl, le_rfl⟩
    (fun _ e => by simp [e]) (fun e => ⟨_, _, rfl, p.resolve_left fun g => e g.1, le_rfl⟩) fun e => ⟨_, _, rfl, by
      rcases p with ⟨-, rfl⟩ | p
      · exact ⟨rfl, by decide⟩
      · exact absurd (p.1.symm.trans (not_not.1 e)) (by simp [code]), le_rfl⟩
/-- One byte of the loop. -/
def ballStep (o : Out) (s : (ℕ → ℤ) × ℕ) (j : Fin 256) : (ℕ → ℤ) × ℕ :=
  if s.2 < 256 ∧ j.val ≤ s.2 then (update (update s.1 s.2 (s.1 j)) j
    (mark ((o (.ofNat _ ((s.2 - 207) / 8))).val.testBit ((s.2 - 207) % 8))), s.2 + 1) else s
theorem ball_eq (o : Out) : sampleInBall o =
    fun k : Fin 256 => filled ((((List.ofFn o).drop 8).foldl (ballStep o) (fun _ => 0, 207)).1 k) := by
  funext k
  refine congrArg (fun f => (((List.ofFn o).drop 8).foldl f ((fun _ : ℕ => (0 : ℤ)), 207)).1 k.val) ?_
  funext s j; simp only [ballStep, mark]; congr
theorem ball_tight : Made 700 fun c => ∀ E (o : Out) w, sized 2050 o w → Ev E w (sampleInBall o) (table (sized 5)) c 2500000 :=
  ⟨_, fun E o w p => by
    have : Has _ o w := ⟨p⟩
    have bytes : Ev E w o (table (sized (wd 256))) _ _ := evTable (f := o)
    have start : Ev E w ((fun _ => 0, 207) : (ℕ → ℤ) × ℕ) (both (table trit) (upto 256)) (.pair (.num 0) (.num 207)) 11 :=
      ⟨_, _, rfl, ⟨fun _ => .inl ⟨get_zero _, rfl⟩, rfl, by decide⟩, by decide +kernel⟩
    have fold := Ev.foldl (f := ballStep o) (l := (List.ofFn o).drop 8) _
      (Want.out (r := many (sized (wd 256)) 256)) start fun z =>
      Ev.branch (p := z.a.1.2 < 256 ∧ z.a.2.val ≤ z.a.1.2) inferInstance (fun _ => test_zero)
        (fun hp => (inferInstance : Want E (pair w z.w) (update (update z.a.1.1 z.a.1.2 (z.a.1.1 z.a.2)) z.a.2 (mark ((o (.ofNat _
          ((z.a.1.2 - 207) / 8))).val.testBit ((z.a.1.2 - 207) % 8))), z.a.1.2 + 1) (both (table trit) (upto (256 + 1))) _ _).out.as
          fun _ t => by rw [ballStep, if_pos hp]; exact ⟨t.1, t.2.1, hp.1⟩)
        fun hp => (inferInstance : Ev E (pair w z.w) z.a.1 _ _ _).as fun _ t => by rw [ballStep, if_neg hp]; exact t
    rw [ball_eq]
    have h := fold.once (f := fun s (k : Fin 256) => filled (s.1 k)) (r' := table (sized 5)) fun _ => inferInstance
    refine h.le ?_
    decide +kernel,
    Sized.out.trans (by decide +kernel)⟩
instance {o : Out} [h : Ev E v o (sized a) c m] :
    Ev E v (sampleInBall o) (table (sized 5)) (.comp ball_tight.code c) (m + 2500000 + 1) :=
  h.comp fun w p => ball_tight.spec E o w ⟨p.1, p.1 ▸ Small.out o⟩

/-! ## Vectors -/
theorem wd_q : wd q ≤ 25 := by decide +kernel
/-- Sums and differences of vectors mod k. -/
theorem addMod (k : ℕ) [NeZero k] (hk : wd k ≤ 25) : Made 250 fun c => ∀ E (x y : Vec 6 (ZMod k)) u w, table (sized (wd k)) x u →
    table (sized (wd k)) y w → Ev E (pair u w) (x + y) (table (sized (wd k))) c 1400000 :=
  ⟨_, fun E x y u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩; have := Nat.mul_le_mul (Nat.succ_le_succ hk) hk
    refine Ev.le inferInstance ?_
    generalize wd k = x at *; simp only [wd_eq, sz, Nat.reduceMul, max_self, Nat.succ_eq_add_one] at *; omega, Sized.out.trans (by rw [wd_eq] at hk; simp only [sz, Nat.reduceMul]; omega)⟩
theorem subMod (k : ℕ) [NeZero k] (hk : wd k ≤ 25) : Made 250 fun c => ∀ E (x y : Vec 6 (ZMod k)) u w, table (sized (wd k)) x u →
    table (sized (wd k)) y w → Ev E (pair u w) (x - y) (table (sized (wd k))) c 2500000 :=
  ⟨_, fun E x y u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩; have := Nat.mul_le_mul (Nat.succ_le_succ hk) hk
    have := Nat.mul_le_mul hk hk
    refine Ev.le inferInstance ?_
    generalize wd k = x at *; simp only [wd_eq, sz, Nat.reduceMul, max_self, Nat.succ_eq_add_one] at *; omega, Sized.out.trans (by rw [wd_eq] at hk; simp only [sz, Nat.reduceMul]; omega)⟩
section
variable {x y : Vec 6 Fq} {r r' : Rep (Vec 6 Fq)} [h : Ev E v x r c m] [s : Sub r (vec 6)] [h' : Ev E v y r' c' m'] [s' : Sub r' (vec 6)]
instance : Ev E v (x + y) (vec 6) (.comp (addMod q wd_q).code (.pair c c')) (m + m' + 1 + 1400000 + 1) :=
  h.via h' fun u w p p' => (addMod q wd_q).spec E x y u w (s.out _ _ p) (s'.out _ _ p')
instance : Ev E v (x - y) (vec 6) (.comp (subMod q wd_q).code (.pair c c')) (m + m' + 1 + 2500000 + 1) :=
  h.via h' fun u w p p' => (subMod q wd_q).spec E x y u w (s.out _ _ p) (s'.out _ _ p')
end
theorem centred5 : Made 200 fun c => ∀ E (x : Vec 5 Fq) w, vec 5 x w → Ev E w (centred x) (table (sized 26)) c 400000 :=
  ⟨_, fun E x w p => have : Has _ x w := ⟨p⟩; Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x : Vec 5 Fq} {r} [h : Ev E v x r c m] [s : Sub r (vec 5)] :
    Ev E v (centred x) (table (sized 26)) (.comp centred5.code c) (m + 400000 + 1) :=
  h.comp fun w p => centred5.spec E x w (s.out _ _ p)
theorem modq5 : Made 260 fun c => ∀ a E (x : Vec 5 ℤ) w, table (sized a) x w → Ev E w (modq x) (vec 5) c (1100000 + 30720 * a) :=
  ⟨_, fun a E x w p => have : Has _ x w := ⟨p⟩
    Ev.mono (r := table (sized _)) inferInstance (fun _ z i => ⟨(z i).1, (z i).2.trans (by omega)⟩)
      (by simp only [wd_eq, sz, Nat.reduceMul]; omega), Sized.out.trans (by decide +kernel)⟩
instance {x : Vec 5 ℤ} [h : Ev E v x (table (sized a)) c m] :
    Ev E v (modq x) (vec 5) (.comp modq5.code c) (m + (1100000 + 30720 * a) + 1) := h.comp (modq5.spec a E x)
theorem centred6 : Made 200 fun c => ∀ E (x : Vec 6 Fq) w, vec 6 x w → Ev E w (centred x) (table (sized 26)) c 480000 :=
  ⟨_, fun E x w p => have : Has _ x w := ⟨p⟩; Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x : Vec 6 Fq} {r} [h : Ev E v x r c m] [s : Sub r (vec 6)] :
    Ev E v (centred x) (table (sized 26)) (.comp centred6.code c) (m + 480000 + 1) :=
  h.comp fun w p => centred6.spec E x w (s.out _ _ p)
theorem modq6 : Made 260 fun c => ∀ a E (x : Vec 6 ℤ) w, table (sized a) x w → Ev E w (modq x) (vec 6) c (1320000 + 36864 * a) :=
  ⟨_, fun a E x w p => have : Has _ x w := ⟨p⟩
    Ev.mono (r := table (sized _)) inferInstance (fun _ z i => ⟨(z i).1, (z i).2.trans (by omega)⟩)
      (by simp only [wd_eq, sz, Nat.reduceMul]; omega), Sized.out.trans (by decide +kernel)⟩
instance {x : Vec 6 ℤ} [h : Ev E v x (table (sized a)) c m] :
    Ev E v (modq x) (vec 6) (.comp modq6.code c) (m + (1320000 + 36864 * a) + 1) := h.comp (modq6.spec a E x)
theorem addFive : Made 250 fun c => ∀ E (x y : Vec 5 Fq) u w, vec 5 x u → vec 5 y w → Ev E (pair u w) (x + y) (vec 5) c 1170000 :=
  ⟨_, fun E x y u w p p' => have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x y : Vec 5 Fq} {r r'} [h : Ev E v x r c m] [s : Sub r (vec 5)] [h' : Ev E v y r' c' m'] [s' : Sub r' (vec 5)] :
    Ev E v (x + y) (vec 5) (.comp addFive.code (.pair c c')) (m + m' + 1 + 1170000 + 1) :=
  h.via h' fun u w p p' => addFive.spec E x y u w (s.out _ _ p) (s'.out _ _ p')
theorem subFive : Made 250 fun c => ∀ E (x y : Vec 5 Fq) u w, vec 5 x u → vec 5 y w → Ev E (pair u w) (x - y) (vec 5) c 2100000 :=
  ⟨_, fun E x y u w p p' => have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x y : Vec 5 Fq} {r r'} [h : Ev E v x r c m] [s : Sub r (vec 5)] [h' : Ev E v y r' c' m'] [s' : Sub r' (vec 5)] :
    Ev E v (x - y) (vec 5) (.comp subFive.code (.pair c c')) (m + m' + 1 + 2100000 + 1) :=
  h.via h' fun u w p p' => subFive.spec E x y u w (s.out _ _ p) (s'.out _ _ p')

/-! ## Hints -/
/-- UseHint on each value. -/
def hinting (h : Vec 6 Bool) (x : Vec 6 Fq) : Vec 6 (ZMod 16) := fun i => useHint (h i) (x i)
theorem hinting_made : Made 1650 fun c => ∀ E h x u w, table (sized 2) h u → vec 6 x w → Ev E (pair u w) (hinting h x) w1vec c 12700000 :=
  ⟨_, fun E h x u w p p' => by
    have : Has _ h u := ⟨p⟩; have : Has _ x w := ⟨p'⟩
    exact Ev.le (by unfold hinting; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {h x r r'} [g : Ev E v h r c m] [s : Sub r (table (sized 2))] [g' : Ev E v x r' c' m'] [s' : Sub r' (vec 6)] :
    Ev E v (hinting h x) w1vec (.comp hinting_made.code (.pair c c')) (m + m' + 1 + 12700000 + 1) :=
  g.via g' fun u w p p' => hinting_made.spec E h x u w (s.out _ _ p) (s'.out _ _ p')
instance (priority := 320) {h x} [g : Ev E v (hinting h x) w1vec c m] : Ev E v (fun i => useHint (h i) (x i)) w1vec c m := g
/-- t1 times 2^13. -/
def raised (t1 : Vec 6 (Fin 1024)) : Vec 6 Fq := fun i => ((t1 i).val * 2 ^ 13 : Fq)
theorem raised_made : Made 170 fun c => ∀ E x w, table (sized (wd 1024)) x w → Ev E w (raised x) (vec 6) c 3960000 :=
  ⟨_, fun E x w p => have : Has _ x w := ⟨p⟩; Ev.le (by unfold raised; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance (priority := 320) {x : Vec 6 (Fin 1024)} {r} [h : Ev E v x r c m] [s : Sub r (table (sized (wd 1024)))] :
    Ev E v (fun i => ((x i).val * 2 ^ 13 : Fq)) (vec 6) (.comp raised_made.code c) (m + 3960000 + 1) :=
  h.comp fun w p => raised_made.spec E x w (s.out _ _ p)
end Cost.Mldsa

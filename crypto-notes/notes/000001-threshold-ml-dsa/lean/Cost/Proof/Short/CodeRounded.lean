import Cost.Proof.Short.CodeDraw
import Cost.Proof.Stock.Attempt
import Cost.Proof.ShapeMore
import Common.Tools.RingRot
import ShortLived.Commit
/-! # The rounded commitment and the steered sum, as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Short
open Classical Common Common.Ladder ShortLived Val Cost.Mldsa Cost.Ladder Finset
open Data (code)
variable {E : Library} {v : Val} {c c' : Code} {a b m m' : ℕ}

/-! ## A rotation is a shift -/
def lowTurn (g : ZMod 512) : Fin 256 := ⟨g.val % 256, Nat.mod_lt _ (by norm_num)⟩
instance {g : ZMod 512} [h : Ev E v (g.val % 256) (sized a) c m] : Ev E v (lowTurn g) (sized a) c m := h.fin rfl
def shifted (g : ZMod 512) (x : Vec 6 Fq) : Vec 6 Fq := fun i =>
  if 256 ≤ g.val ↔ i.modNat - lowTurn g ≤ i.modNat then -x (finProdFinEquiv (i.divNat, i.modNat - lowTurn g))
  else x (finProdFinEquiv (i.divNat, i.modNat - lowTurn g))
theorem rot_made : Made 600 fun k => ∀ E (g : ZMod 512) (x : Vec 6 Fq) u w, sized (wd 512) g u → vec 6 x w →
    Ev E (pair u w) (rot g x) (vec 6) k 4000000 :=
  ⟨_, fun E g x u w p p' => by
    have : Has _ g u := ⟨p⟩; have : Has _ x w := ⟨p'⟩
    have e : rot g x = shifted g x := funext fun i => by
      rw [Negacyclic.rot_apply, Negacyclic.shiftE_apply, shifted]
      refine if_congr ?_ rfl rfl
      by_cases h : 256 ≤ g.val <;> simp [Negacyclic.flip, h, lowTurn]
    rw [e]
    exact Ev.mono (r := table (sized _)) (by unfold shifted; infer_instance) (fun _ z i => ⟨(z i).1, (z i).1 ▸ Small.out _⟩) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance (priority := 1200) {g : ZMod 512} {x : Vec 6 Fq} {r} [h : Ev E v g (sized a) c m] [h' : Ev E v x r c' m'] [s : Sub r (vec 6)] :
    Ev E v (rot g x) (vec 6) (.comp rot_made.code (.pair c c')) (m + m' + 1 + 4000000 + 1) :=
  h.via h' fun u w p p' => rot_made.spec E g x u w ⟨p.1, p.1 ▸ Small.out g⟩ (s.out _ _ p')

/-! ## The steering -/
def scoreNat (R : ℤ) (w : Vec 6 Fq) : ℕ := ∑ i, (R + |(decompose (w i)).2| - 261888).toNat ^ 2
theorem score_eq (R : ℤ) (w : Vec 6 Fq) : score R w = scoreNat R w := by
  simp only [score, scoreNat, Nat.cast_sum, Nat.cast_pow, Int.toNat_eq_max]
theorem score_made : Made 1700 fun k => ∀ E (R : ℤ) (x : Vec 6 Fq) u w, sized 22 R u → vec 6 x w →
    Ev E (pair u w) (scoreNat R x) (sized 90) k 20000000 :=
  ⟨_, fun E R x u w p p' => have : Has _ R u := ⟨p⟩; have : Has _ x w := ⟨p'⟩
    Ev.mono (r := sized _) (by unfold scoreNat; infer_instance) (fun _ => sized_up (by decide +kernel)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance {R : ℤ} {x : Vec 6 Fq} {r r'} [h : Ev E v R r c m] [s : Sub r (sized 22)] [h' : Ev E v x r' c' m'] [s' : Sub r' (vec 6)] :
    Ev E v (scoreNat R x) (sized 90) (.comp score_made.code (.pair c c')) (m + m' + 1 + 20000000 + 1) :=
  h.via h' fun u w p p' => score_made.spec E R x u w (s.out _ _ p) (s'.out _ _ p')
def least (R : ℤ) (A W : Vec 6 Fq) : Fin 16 := ((List.finRange 16).argmin fun κ => scoreNat R (W + rot κ.val A)).getD 0
theorem pick_eq (R : ℤ) (A : Mat) (W : Vec 6 Fq) : ShortLived.pick R A W = least R (column A) W := by
  unfold ShortLived.pick least List.argmin
  congr 3
  funext b c; beta_reduce; rw [score_eq, score_eq, Nat.cast_lt]
theorem least_made : Made 3000 fun k => ∀ E R A W w, both (sized 22) (both (vec 6) (vec 6)) (R, A, W) w →
    Ev E w (least R A W) (sized (wd 16)) k 410000000 :=
  ⟨_, fun E R A W w p => Ev.le (Ev.once (x := (R, A, W)) (f := fun y => least y.1 y.2.1 y.2.2) (r' := sized (wd 16)) (ev_id p)
    fun y => Ev.mono (r := sized _) (by unfold least; infer_instance) (fun _ z => ⟨z.1, z.1 ▸ Small.out _⟩) le_rfl) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance {R A W s} [g : Ev E v (R, A, W) s c m] [e : Sub s (both (sized 22) (both (vec 6) (vec 6)))] :
    Ev E v (least R A W) (sized (wd 16)) (.comp least_made.code c) (m + 410000000 + 1) := g.use e (least_made.spec E R A W)
theorem steer_made : Made 5600 fun k => ∀ E R A W w, both (sized 22) (both (vec 6) (vec 6)) (R, A, W) w →
    Ev E w (highBits (W + rot (least R A W).val A)) w1vec k 428200000 :=
  ⟨_, fun E R A W w p => Ev.le (Ev.once (x := (R, A, W)) (f := fun y => highBits (y.2.2 + rot (least y.1 y.2.1 y.2.2).val y.2.1))
    (r' := w1vec) (ev_id p) fun y => inferInstance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def firstColumn : Fin 5 := 0
instance : Ev E v firstColumn (sized 1) (.num 0) 1 := (ev_num 0 1).fin rfl
theorem column_made : Made 200 fun k => ∀ E (A : Mat) w, mat A w → Ev E w (column A) (vec 6) k 620000 :=
  ⟨_, fun E A w p => have : Has _ A w := ⟨p⟩
    Ev.le (e := fun c : Fin (6 * 256) => A c.divNat firstColumn c.modNat) inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

/-! ## Rounding to b bits and back, with 2^b as an input -/
def encNat (N : ℕ) (w : Vec 6 Fq) : Fin (6 * 256) → ℕ := fun i => asIs ((2 * N * (w i).val + 8380417) / 16760834 % N)
theorem encNat_made : Made 300 fun k => ∀ E N x u w, sized 18 N u → vec 6 x w → Ev E (pair u w) (encNat N x) (table (sized 50)) k 5000000 :=
  ⟨_, fun E N x u w p p' => have : Has _ N u := ⟨p⟩; have : Has _ x w := ⟨p'⟩
    Ev.mono (r := table (sized _)) (by unfold encNat; infer_instance) (fun _ z i => sized_up (by decide +kernel) (z i)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
def decNat (N : ℕ) (o x : Fin (6 * 256) → ℕ) : Vec 6 Fq := fun i => asIs (((16760834 * ((o i + x i) % N) + N) / (2 * N) : ℕ) : Fq)
theorem decNat_made : Made 400 fun k => ∀ E N o x w, both (sized 18) (both (table (sized 18)) (table (sized 18))) (N, o, x) w →
    Ev E w (decNat N o x) (vec 6) k 7000000 :=
  ⟨_, fun E N o x w p => Ev.le (Ev.once (x := (N, o, x)) (f := fun y => decNat y.1 y.2.1 y.2.2) (r' := vec 6) (ev_id p)
    fun y => Ev.mono (r := table (sized _)) (by unfold decNat; infer_instance) (fun _ z i => ⟨(z i).1, (z i).1 ▸ Small.out _⟩) le_rfl)
    (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem load_pad : Made 80 fun k => ∀ E b (x : Pad b), b ≤ 16 → Ev E (code x) (fun i => (x i).val) (table (sized 18)) k 140000 :=
  ⟨_, fun E b x hb => ((ev_id (r := listed (sized 18)) (x := fun i => (x i).val) ⟨_, code_listed x, fun i => ⟨rfl, Nat.succ_le_succ (Nat.size_le.2
    ((ZMod.val_lt _).trans_le (Nat.pow_le_pow_right two_pos (by omega))))⟩⟩).load fun z => ev_id z.ok).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem power_fits (hb : b ≤ 16) : (2 ^ b).size + 1 ≤ 18 := by rw [Nat.size_pow]; omega
/-- The rounding of a commitment, from code to code. -/
theorem enc_made (hb : b ≤ 16) : Made 500 fun k => ∀ E (x : Vec 6 Fq), Ev E (code x) (enc b x) (sized 29185) k 5400000 := by
  have : Sized (.num (2 ^ b)) 18 := ⟨power_fits hb⟩
  apply Exists.intro
  refine ⟨fun E x => ?_, ?_⟩
  · have one (y : Fq) : sized (wd q) y (code y) := ⟨rfl, Small.out y⟩
    have h := ((ev_num (E := E) (2 ^ b) 18 (power_fits hb)).via ((ev_id (listed_code one x)).load fun z => ev_id z.ok)
      (encNat_made.spec E _ x)).as (e' := enc b x) (r' := table (sized 18)) fun _ u i => by
        have e : code (enc b x i) = code (encNat (2 ^ b) x i) := by
          rw [enc, encNat, asIs, ← pow_succ']; exact congrArg num (ZMod.val_natCast ..)
        exact ⟨(u i).1.trans e.symm, (u i).1.trans e.symm ▸ Nat.succ_le_succ (Nat.size_le.2
          ((ZMod.val_lt _).trans_le (Nat.pow_le_pow_right two_pos (by omega))))⟩
    refine (h.store.as fun _ u => ⟨u, ?_⟩).le (by decide +kernel)
    have := (code_of_many (many_code (l := List.ofFn (enc b x)) (r := sized 18) fun y _ => ⟨rfl, Nat.succ_le_succ (Nat.size_le.2
      ((ZMod.val_lt _).trans_le (Nat.pow_le_pow_right two_pos (by omega))))⟩)).2
    rw [List.length_ofFn] at this; rw [u]; exact this
  · exact Sized.out.trans (by decide +kernel)
/-- The high part of the steered sum, from the code of the offset and the commitment to its code. -/
theorem point_made (hb : b ≤ 16) {R : ℤ} (hR : |R| < 2 ^ 18) : Made 6800 fun k => ∀ E (x : (Mat × Pad b) × Pad b),
    Ev E (code x) (steered R x.1.1 (dec (x.1.2 + x.2))) (sized 10753) k 437500000 := by
  have : Sized (.num (2 ^ b)) 18 := ⟨power_fits hb⟩
  have hR' : (code R).size ≤ 22 := code_int (b := 18) (by have := Int.natCast_natAbs R; omega)
  have : Sized (quote (code R)) 22 := ⟨(size_quote _).trans_le hR'⟩
  apply Exists.intro
  refine ⟨fun E x => ?_, ?_⟩
  · have one (y : Fq) : sized (wd q) y (code y) := ⟨rfl, Small.out y⟩
    have hA : Ev E (code x) x.1.1 _ (.comp .fst .fst) 3 := ⟨_, _, rfl, listed_code (listed_code (listed_code one)) x.1.1, le_rfl⟩
    have tA : Ev E (code x) x.1.1 mat _ _ := hA.load fun _ => Ev.load inferInstance fun _ => Ev.load inferInstance fun _ => inferInstance
    have o := evAfter (load_pad.spec E b x.1.2 hb) (v := code x) (c' := .comp .snd .fst) rfl
    have y := evAfter (load_pad.spec E b x.2 hb) (v := code x) (c' := .snd) rfl
    have N := ev_num (E := E) (v := code x) (2 ^ b) 18 (power_fits hb)
    have e : dec (x.1.2 + x.2) = decNat (2 ^ b) (fun i => (x.1.2 i).val) fun i => (x.2 i).val := funext fun i => by
      rw [ShortLived.dec, decNat, asIs, Pi.add_apply, ZMod.val_add, pow_succ']; rfl
    have d := (inferInstance : Ev E (code x) (2 ^ b, (fun i => (x.1.2 i).val), fun i => (x.2 i).val) _ _ _).comp (decNat_made.spec E _ _ _)
    have col := tA.comp (column_made.spec E _)
    have r : Ev E (code x) R (sized 22) (quote (code R)) 22 := ⟨_, _, run_quote _ _ _, ⟨rfl, hR'⟩, hR'⟩
    have s := (inferInstance : Ev E (code x) (R, column x.1.1, decNat (2 ^ b) (fun i => (x.1.2 i).val) fun i => (x.2 i).val) _ _ _).comp
      (steer_made.spec E _ _ _)
    rw [steered, pick_eq, e]
    exact (s.store.as fun _ u => ⟨u, u ▸ (Small.out _).trans (by decide +kernel)⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end Cost.Short

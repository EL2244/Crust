import Cost.Proof.FastNttCode
import Cost.Proof.Sim
import Cost.Proof.Mldsa.Vectors
/-! # The product c v through the transform -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace Cost.Steps.Fast
open Classical Common Val Finset Cost.Mldsa
open Common.Slots (ev rt ev_ringMul rt_pow)
open Data (code)
variable {E : Library} {v : Val} {c c' : Code} {m m' n : ℕ}

def valuesN (T : Twiddles) (x : Vec n Fq) (j : Fin n) : Fin 256 → Fq := transform T fun e => x (finProdFinEquiv (j, e))
def times (X : Fin 256 → Fq) (Y : Fin n → Fin 256 → Fq) (j : Fin n) (k : Fin 256) : Fq := (((X k).val * (Y j k).val : ℕ) : Fq)
def returnedN (T : Twiddles) (Z : Fin n → Fin 256 → Fq) (j : Fin n) : Fin 256 → Fq := transform T (Z j)
def flatN (Z : Fin n → Fin 256 → Fq) : Vec n Fq := fun c => Z c.divNat c.modNat
def residues (k : Fin 256 → ℤ) (e : Fin 256) : Fq := k e
theorem scale_eq (k : Fin 256 → ℤ) (x : Vec n Fq) : flatN (returnedN (backward powers)
    (times (transform (forward powers) (residues k)) (valuesN (forward powers) x))) = scale k x := by
  funext c
  have e (j) : times (transform (forward powers) (residues k)) (valuesN (forward powers) x) j =
      fun i => ev (rt i) fun l => ringMul (residues k) x j l := by
    funext i; rw [ev_ringMul (rt_pow i)]; simp only [times, valuesN, forward_eq, Nat.cast_mul, ZMod.natCast_zmod_val]; rfl
  rw [flatN, returnedN, e, backward_eq]; rfl
theorem residues_made : Made 260 fun c => ∀ E (k : Fin 256 → ℤ) w, ball k w → Ev E w (residues k) (row _) c 300000 :=
  ⟨_, fun E k w p => have : Has _ k w := ⟨p⟩
    Ev.mono (r := table (sized _)) (e := fun e => (k e : Fq)) inferInstance (fun _ z i => ⟨(z i).1, (z i).2.trans (by decide +kernel)⟩)
      (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem scaleFive : Made 4000 fun c => ∀ (E : Library) k (x : Vec 5 Fq) (u w : Val), ball k u → vec 5 x w →
    Ev E (pair u w) (scale k x) (vec 5) c 89000000 :=
  ⟨_, fun E k x u w p p' => by
    have : Has _ k u := ⟨p⟩; have : Has _ x w := ⟨p'⟩
    have T := twiddles_made.spec E (pair u w)
    have K := evAfter (v := pair u w) (c' := .fst) (residues_made.spec E k u p) rfl
    have h := Ev.once (E := E) (v := pair u w) (x := ((forward powers, backward powers), residues k, x))
      (f := fun z => flatN (returnedN z.1.2 (times (transform z.1.1 z.2.1) (valuesN z.1.1 z.2.2)))) (r' := vec 5) inferInstance fun z => by
        have b := Ev.once (E := E) (v := z.w) (x := (z.a.1.1, z.a.2.2)) (f := fun y => valuesN y.1 y.2) (r' := grid _ _)
          inferInstance fun _ => by unfold valuesN; infer_instance
        have d := Ev.once (E := E) (v := z.w) (x := (transform z.a.1.1 z.a.2.1, valuesN z.a.1.1 z.a.2.2)) (f := fun y => times y.1 y.2)
          (r' := grid _ _) inferInstance fun _ => by unfold times; infer_instance
        have e := Ev.once (E := E) (v := z.w) (x := (z.a.1.2, times (transform z.a.1.1 z.a.2.1) (valuesN z.a.1.1 z.a.2.2)))
          (f := fun y => returnedN y.1 y.2) (r' := grid _ _) inferInstance fun _ => by unfold returnedN; infer_instance
        exact e.once (f := flatN) fun _ => by unfold flatN; infer_instance
    dsimp only at h
    rw [scale_eq] at h
    exact h.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem scaleSix : Made 4000 fun c => ∀ (E : Library) k (x : Vec 6 Fq) (u w : Val), ball k u → vec 6 x w →
    Ev E (pair u w) (scale k x) (vec 6) c 104000000 :=
  ⟨_, fun E k x u w p p' => by
    have : Has _ k u := ⟨p⟩; have : Has _ x w := ⟨p'⟩
    have T := twiddles_made.spec E (pair u w)
    have K := evAfter (v := pair u w) (c' := .fst) (residues_made.spec E k u p) rfl
    have h := Ev.once (E := E) (v := pair u w) (x := ((forward powers, backward powers), residues k, x))
      (f := fun z => flatN (returnedN z.1.2 (times (transform z.1.1 z.2.1) (valuesN z.1.1 z.2.2)))) (r' := vec 6) inferInstance fun z => by
        have b := Ev.once (E := E) (v := z.w) (x := (z.a.1.1, z.a.2.2)) (f := fun y => valuesN y.1 y.2) (r' := grid _ _)
          inferInstance fun _ => by unfold valuesN; infer_instance
        have d := Ev.once (E := E) (v := z.w) (x := (transform z.a.1.1 z.a.2.1, valuesN z.a.1.1 z.a.2.2)) (f := fun y => times y.1 y.2)
          (r' := grid _ _) inferInstance fun _ => by unfold times; infer_instance
        have e := Ev.once (E := E) (v := z.w) (x := (z.a.1.2, times (transform z.a.1.1 z.a.2.1) (valuesN z.a.1.1 z.a.2.2)))
          (f := fun y => returnedN y.1 y.2) (r' := grid _ _) inferInstance fun _ => by unfold returnedN; infer_instance
        exact e.once (f := flatN) fun _ => by unfold flatN; infer_instance
    dsimp only at h
    rw [scale_eq] at h
    exact h.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance (priority := 1200) {k x r r'} [h : Ev E v k r c m] [h' : Ev E v x r' c' m'] [s : Sub r ball] [s' : Sub r' (vec 5)] :
    Ev E v (scale k x) (vec 5) (.comp scaleFive.code (.pair c c')) (m + m' + 1 + 89000000 + 1) :=
  h.via h' fun u w p p' => scaleFive.spec E k x u w (s.out _ _ p) (s'.out _ _ p')
instance (priority := 1200) {k x r r'} [h : Ev E v k r c m] [h' : Ev E v x r' c' m'] [s : Sub r ball] [s' : Sub r' (vec 6)] :
    Ev E v (scale k x) (vec 6) (.comp scaleSix.code (.pair c c')) (m + m' + 1 + 104000000 + 1) :=
  h.via h' fun u w p p' => scaleSix.spec E k x u w (s.out _ _ p) (s'.out _ _ p')
end Cost.Steps.Fast

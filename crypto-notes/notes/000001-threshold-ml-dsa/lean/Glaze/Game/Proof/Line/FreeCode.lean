import Glaze.Game.Proof.Line.FreeCodeParts
/-! # Code for a score that reads no key -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open Classical Cost Cost.Val MeasureTheory Real
open Cost.Leak (expNeg squared held_lt fits abs_div_le abs_lt_of weight_sized squared_le exp_made ex_map)
open Cost.Nilas (lib ex_bind')
open Data (code)
variable {Q : Type} {R : Q → Type} {J : Port Q R} {v : Val}
namespace Free

theorem ev_zero {E : Library} {b : ℕ} (h : 3 ≤ b) : Ev E v (0 : ℤ) (int b) (.pair (.num 0) (.num 0)) 3 :=
  (inferInstance : Ev E v (0 : ℤ) (sized 3) _ _).as fun _ => sized_le h
/-- A uniform integer at `P` places in `[-1, 1)`. -/
theorem span_made : Cost.Made 450 fun c => ∀ v, Plays v (evenBy (-2 ^ P) (P + 1))
    (fun z u => int (P + 6) z u ∧ -2 ^ P ≤ z ∧ z < -2 ^ P + 2 ^ (P + 1)) c 2100000 :=
  ⟨_, fun v Q R J => (Ex.from ((ev_num (P + 1) 18).two ((ev_num P 18).comp fun u q => (sized_num.1 q).1 ▸ low_made.spec lib P (by decide)))
      fun _ ⟨u, u', e, p, p'⟩ => e ▸ (sized_num.1 p).1 ▸ even_made.spec _ (P + 1) (P + 5) u' (by decide) le_rfl p' Q R J).mono
      (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem cos_made : Cost.Made 2200 fun c => ∀ v, Plays v cosBy (int (P + 6)) c 50000000000 :=
  ⟨_, fun v Q R J => (ex_retry (n := 2 ^ 12) ((span_made.spec v Q R J).mono (r₁ := int (P + 6)) (fun _ _ h => h.1) le_rfl)
      (fun z => Ex.from (((ev_snd z.ok).comp fun u q => cap_made.spec lib z.a u (sized_le (by omega) q)).two
          (inferInstance : Ev lib (.pair v z.w) (2 ^ 640 : ℕ) (sized _) _ _))
        fun _ ⟨u, u', e, p, p'⟩ => e ▸ chance_made.spec _ _ 642 u u' p p' Q R J)
      (ev_zero (by omega))).mono (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem ceiling_made : Cost.Made 1500 fun c => ∀ E (far : Bool) w, sized 2 far w → Ev E w (ceiling far).toNat (sized 686) c 800 :=
  ⟨_, fun E far w p => by
    have : Has _ far w := ⟨p⟩
    have A := (const_made (ceiling_lt true)).spec E w
    have B := (const_made (ceiling_lt false)).spec E w
    exact ((inferInstance : Ev E w (if far = true then ceiling true else ceiling false).toNat (sized _) _ _).as
      (e' := (ceiling far).toNat) (r' := sized 686) fun _ u => by cases far <;> exact u).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
/-- On (the bit, the radius). -/
theorem test_made : Cost.Made 6200 fun c => ∀ (far : Bool) (r : ℤ) u w, sized 2 far u → int 651 r w →
    Plays (.pair u w) (if far ∧ ¬ Beyond r then pure false else chance (height r) (ceiling far).toNat) (sized 2) c 41100000 :=
  ⟨_, fun far r u w p p' Q R J => by
    have : Has _ far u := ⟨p⟩
    have B := (ev_snd (E := lib) (v := u) p').comp (beyond_made.spec lib r)
    have T := (inferInstance : Ev lib (.pair u w) (far ∧ ¬ Beyond r) (sized _) _ _)
    have no : Ex lib 0 J (.pair u w) (sample (pure false)) (sized 2) _ _ := Ex.alike (.sure _ _) (Ex.pure (h := inferInstance))
    have yes := Ex.from (((ev_snd (E := lib) (v := u) p').comp (height_made.spec lib r)).two
        ((Short.ev_fst (b := w) p).comp (ceiling_made.spec lib far)))
      fun _ ⟨a, a', e, q, q'⟩ => e ▸ chance_made.spec _ _ 686 a a' (sized_le (by decide) q) q' Q R J
    rw [apply_ite sample]
    exact (Ex.ite (h := T) (h' := no) (h'' := yes)).mono (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem radius_made : Cost.Made 6800 fun c => ∀ (far : Bool) u, sized 2 far u → Plays u (radiusBy far) (int 651) c 520000000000000 :=
  ⟨_, fun far u p Q R J => (ex_retry (n := 3 * 2 ^ 22)
      ((Ex.from ((ev_num 646 11).two (ev_zero (b := 650) (by decide))) fun _ ⟨a, a', e, q, q'⟩ =>
        e ▸ (sized_num.1 q).1 ▸ even_made.spec 0 646 650 a' (by decide) le_rfl q' Q R J).mono (r₁ := int 651) (fun _ _ h => h.1) le_rfl)
      (fun z => test_made.spec far z.a u z.w p z.ok Q R J) (ev_zero (by decide))).mono (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
/-- On (the radius, the cosine). -/
theorem centre_made {ρ : Row} (h : ρ ∈ rows) : Cost.Made 3500 fun c => ∀ E (r u : ℤ) a b, int 651 r a → int (P + 6) u b →
    Ev E (.pair a b) (-(r * fix 640 ρ.B * short u / 2 ^ 1280) - fix 640 (ρ.B ^ 2 / 2)) (int 680) c 6000000 :=
  have B := (Prem.rowFacts h).B
  have b₁ : (fix 640 ρ.B).natAbs < 2 ^ 641 := fix_lt (j := 0) (by rw [abs_le]; constructor <;> linarith)
  have b₂ : (fix 640 (ρ.B ^ 2 / 2)).natAbs < 2 ^ 641 := fix_lt (j := 0) (by rw [abs_le]; constructor <;> nlinarith)
  ⟨_, fun E r u a b p p' => by
    have : Has _ r a := ⟨p⟩
    have S := (ev_snd (E := E) (v := a) p').comp fun w q => short_made.spec E 6 u w q (by decide)
    have C₁ := (const_made b₁).spec E (.pair a b)
    have C₂ := (const_made b₂).spec E (.pair a b)
    exact (inferInstance : Ev E (.pair a b) (-(r * fix 640 ρ.B * short u / 2 ^ 1280) - fix 640 (ρ.B ^ 2 / 2)) (sized _) _ _).mono
      (fun _ => sized_le (by decide +kernel)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
end Free
open Free

theorem freeCode (d : DitherCode) : FreeCode := fun ρ h =>
  have d : Cost.Made (2 ^ 14) _ := d
  ⟨_, fun far Q R J => by
    have p : sized 2 far (code far) := ⟨rfl, Cost.Small.out far⟩
    let θ (r u : ℤ) : ℤ := -(r * fix 640 ρ.B * short u / 2 ^ 1280) - fix 640 (ρ.B ^ 2 / 2)
    have last (r : Cost.Held (int 651)) (u : Cost.Held (int (P + 6))) : Ex lib 0 J (.pair (.pair (code far) r.w) u.w)
        (sample ((·, decide (Beyond r.a)) <$> ditherBy (θ r.a u.a))) (both (int 90) (sized 2)) _ _ :=
      Ex.alike (alike_map _ _) (ex_map (f := (·, decide (Beyond r.a))) (r' := both (int 90) (sized 2))
        (Ex.from ((Short.ev_sf r.ok).via (ev_snd u.ok) ((centre_made h).spec lib r.a u.a)) fun w q => d.spec _ w q Q R J)
        fun n => Short.ev_both (ev_snd n.ok) ((((Short.ev_sf r.ok).comp (beyond_made.spec lib r.a)).inRound).bool decide_eq_true_iff))
    have mid (r : Cost.Held (int 651)) : Ex lib 0 J (.pair (code far) r.w)
        (sample (cosBy.bind fun u => (·, decide (Beyond r.a)) <$> ditherBy (θ r.a u))) (both (int 90) (sized 2)) _ _ :=
      Ex.alike (alike_bind _ _) (ex_bind' (k := fun u => sample ((·, decide (Beyond r.a)) <$> ditherBy (θ r.a u))) (cos_made.spec _ Q R J) (last r))
    have all : Ex lib 0 J (code far) (sample ((radiusBy far).bind fun r => cosBy.bind fun u => (·, decide (Beyond r)) <$> ditherBy (θ r u)))
        (both (int 90) (sized 2)) _ _ :=
      Ex.alike (alike_bind _ _) (ex_bind' (k := fun r => sample (cosBy.bind fun u => (·, decide (Beyond r)) <$> ditherBy (θ r u)))
        (radius_made.spec far _ p Q R J) mid)
    exact all.mono (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩

end Glaze.Game.Line

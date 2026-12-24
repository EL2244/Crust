import OneOracle.Law
/-! The forms with one oracle cover the form with two oracles, and the bounds follow the form. -/
namespace Threshold.Moulin.OneOracle
open Skel Skel.Q Skel.Dist Classical
open E2E (Y succSTM)
open E2E.QM (succSTMq)
open Target (zeta)

theorem via_spare {α : Type} (P : Prog Bytes Y α) (τ : Table Bytes Y) : (P.via (Quant.spare some) τ).map (·.1) = P := by
  induction P with
  | ret x => rfl
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun y => ih y)
  | coin d k ih => exact congrArg (Prog.coin d) (funext fun b => ih b)
theorem one_eq (B : QRed) (t t') : succSTMq (B.solve t t') = succSTM (one B t t').den.solve := by
  unfold succSTMq succSTM
  refine E_congr _ fun sb => E_congr _ fun M => E_congr _ fun v => ?_
  have e : (one B t t').den.solve sb M v = (QP.coin E2E.xaLaw fun xa => B.solve t t' ⟨xa, sb⟩ M v).den id :=
    (via_spare _ []).trans (by congr)
  simp only [e, Prog.out, Dist.Pr, E_map, E_bind, Prog.E_run_bind]
  refine E_congr _ fun s => ?_
  rw [run_den_coin]
  simp only [Prog.run, E_bind]
theorem one_bud {s q : Nat} {B : QRed} (h : dualQ.calls s q B) (t t' sb M v) : ((one B t t').solve sb M v).Budget (fun _ => 1) 1 q :=
  fun xa _ => (h t t' ⟨xa, sb⟩ M v).1.2
theorem costless {Q A α : Type} (P : Prog Q A α) : P.Budget (fun _ => 0) 0 := by
  induction P with
  | ret x => trivial
  | ask q k ih => exact ⟨Nat.le_refl _, ih⟩
  | coin d k ih => exact fun b _ => ih b
theorem compile_twice {J X K α : Type} [MM.FinT J] [Nonempty J] {hot : K → Option Target.Pt} {key : X → K} {R : Reg X Y}
    {P : Target.Plan J} {T : QP R X Y α} {s : Nat} (h : T.Budget (fun _ => 0) 1 s) (τ) :
    (Target.compile hot key R P T τ).Budget (fun _ => 0) 1 (2 * s) := by
  induction T generalizing s τ with
  | ret x => trivial
  | ask p k ih =>
    exact ((QP.Budget.ofProg (costless (Target.step hot P τ (key p)))).bind fun r => ih r.1 (h.2 r.1) r.2).mono (by dsimp only; omega)
  | coin d k ih => exact fun b hb => ih b (h b hb) τ
  | meas I k ih => exact fun o => ih o (h o) τ
  | qry u k ih =>
    have := h.1
    exact ⟨by omega, fun _ => ⟨by omega, (ih h.2 τ).mono (by omega)⟩⟩
theorem one_twice {J : Type} [MM.FinT J] [Nonempty J] {s q : Nat} {B : QRed} (h : dualQ.calls s q B) (D : Dist (Target.Maps J)) (t t' A) :
    ((Target.reduceQ D (one B t t')).run A).Budget (fun _ => 0) 1 (2 * s) := fun _ _ τ _ =>
  (compile_twice (T := (one B t t').solve _ _ _) (fun xa _ => (h t t' ⟨xa, _⟩ _ _).2.2) τ).bind fun _ => .ofProg (costless _)
theorem std_covers {T F l q B} (p : reads (3 * q) B) (c : dual.calls q B)
    (h : succSTM B ≤ F * Target.succ zeta (T B) + l q ∧ ∀ A, (T B A).Budget (fun _ => 1) (q + 1)) :
    dual.term q B ≤ (std T F l).term q B ∧ (std T F l).calls q B := ⟨by dsimp only [dual, std]; exact h.1, c, p, h.2⟩
theorem covers (i : Bool) {q B} (p : reads (3 * q) B) (c : dual.calls q B) : dual.term q B ≤ (way i).term q B ∧ (way i).calls q B := by
  cases i
  · unfold way byTables; exact std_covers p c (Target.tight_known B q c)
  · unfold way byInjection; exact std_covers p c (Target.tightU_inj B q _ c p)
theorem coversQ {s q B} (p : ∀ t t', Target.ReadsQ (6 * q) (one B t t')) (c : dualQ.calls s q B) :
    (∀ t t', dualQ.term q B t t' ≤ wayQ.term q B t t') ∧ wayQ.calls s q B := by
  have h := fun t t' => Target.tightQ_known _ q (one_bud c t t')
  dsimp only [dualQ, wayQ, stdQ, byTablesQ]
  exact ⟨fun t t' => one_eq B t t' ▸ (h t t').1, c, fun t t' => ⟨p t t', fun A => ⟨(h t t').2 A, one_twice c _ t t' A⟩⟩⟩

theorem grow {a b c g d s : Rat} (w : Rat) (hg : 0 ≤ g) (hw : 0 ≤ w) (l : b ≤ c) : g * (w * (a + b) + d + s) ≤ g * (w * (a + c) + d + s) := by
  have := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left l hw) hg
  grind
theorem wider {x a b c d : Rat} (l : a ≤ b) (h : x ≤ 21 / 20 * (a + c + d)) : x ≤ 21 / 20 * (b + c + d) := by grind
variable {x γ : Rat} {s q n k r g : Nat} {i : Bool}
theorem Bounded.of {B} (p : reads (3 * (q + 2 ^ 33 * (n + 1))) B.solve) (h : Bounded dual x B γ q n k r g) : Bounded (way i) x B γ q n k r g :=
  have t := covers i p h.2.1
  ⟨wider (grow _ Rat.natCast_nonneg (by decide +kernel) t.1) h.1, t.2, h.2.2⟩
theorem BoundedH.of {B} (p : reads (3 * (q + 2 ^ 33 * (n + 1))) B.solve) (h : BoundedH dual x B γ q n k r g) :
    BoundedH (way i) x B γ q n k r g :=
  have t := covers i p h.2.1
  ⟨wider (Rat.add_le_add_right.2 (grow _ Rat.natCast_nonneg (by decide +kernel) t.1)) h.1, t.2, h.2.2⟩
theorem BoundedQ.of {B} (p : ∀ t t', Target.ReadsQ (3 * (q + 2 ^ 33 * (n + 1))) (one B t t')) (h : BoundedQ dualQ x B γ s q n k r g) :
    BoundedQ wayQ x B γ s q n k r g := by
  have t := coversQ (fun t t' M v => .same (p t t' M v) (by omega) fun _ => ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ b => b⟩) h.2.1
  obtain ⟨⟨z₀, h1⟩, -, h3⟩ := h
  refine ⟨⟨z₀, fun z zn zs => ?_⟩, t.2, h3⟩
  obtain ⟨z₁, h1⟩ := h1 z zn zs
  exact ⟨z₁, fun z' zn' zs' => wider (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_left
    (E_mono _ fun u => E_mono _ fun u' => Rat.add_le_add_left.2 (t.1 u u')) (by decide +kernel)))
    (Rat.mul_nonneg (by decide +kernel) Rat.natCast_nonneg)) (h1 z' zn' zs')⟩
end Threshold.Moulin.OneOracle

import Nunatak.Engine.Keygen.Proof.Completes.Messages
/-! # A control: a false opening of `ρ`

In an honest run, let the party that opens a piece of `ρ` in the clear send another value. The receiver takes it only if the
keyed hash of that value, a new point of the oracle, is the hash that the third party sent. Without that test it takes the
value on all answers, and then holds another `ρ` than the other parties. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Witness
open Classical Function Common Nunatak.Protocol Honest
open scoped ENNReal
variable {G : FieldQ} {κ : Kem}

/-- `PState.takeRho` without the test of the keyed hash. -/
def takeRhoBlind (st : PState G κ) (v : Rho) : PProg G κ Rho := do
  pure (xor (xor v (← st.rhoPiece (fun _ => none) (st.me + 1))) (← st.rhoPiece (fun _ => none) (st.me + 2)))
/-- **A false opening is refused, and the test is what refuses it.** Take a party in a state of an honest run, a false value
`v` for its piece of `ρ`, and the honest keyed hash from the third party. Over the oracle's answer at the keyed hash of `v`, the
party takes `v` with chance `2 ^ -256`. Without the test it takes `v` and holds a false `ρ`. It leaves out the other tests and
the games. -/
def FalseRho : Prop := ∀ (G : FieldQ) (κ : Kem) (Yb : Type) (w : Setup G κ Yb) (st : PState G κ) (b : Role) (n : ℕ) (J : List Role)
  (v : Rho), Knows w st b n J → v ≠ (w.recAt (w.roles b)).rho →
  mean (unif Rho) (fun y => ind (ev (update (w.ans (w.roles b))
    (.oracle (.macRho ((w.recAt (w.roles b + 1)).opening (PState.openIdx (w.roles b) 0)) v)) y)
    (st.takeRho (fun _ => none) v (w.rhoOpen (w.roles b + 2) (w.roles b))) ≠ none)) = (2 ^ 256)⁻¹ ∧
  ∃ x, ev (w.ans (w.roles b)) (takeRhoBlind st v) = some x ∧ x ≠ w.ρ
theorem xor_cancel {x y z : Rho} (h : xor x z = xor y z) : x = y := funext fun i => Fin.ext (by
  have e (a c : Fin 256) : (a ^^^ c).val = a.val ^^^ c.val := Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) a.2 c.2)
  have := congrArg (fun f => (f i).val ^^^ (z i).val) h
  simpa only [xor, e, Nat.xor_xor_cancel_right] using this)
theorem falseRho : FalseRho := by
  intro G κ Yb w st b n J v k hv
  obtain ⟨h1, h2, -⟩ := Honest.near (w.roles b)
  refine ⟨?_, _, by rw [takeRhoBlind, k.me, ev_bind, k.rhoPiece h1, Option.bind_some, ev_bind, k.rhoPiece h2]; rfl, fun e => hv ?_⟩
  · have card : (Fintype.card Rho : ℝ≥0∞) = 2 ^ 256 := by
      have : Fintype.card Rho = 256 ^ 32 := by simp
      rw [this, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
    rw [← card, ← unif_apply (w.rhoOpen (w.roles b + 2) (w.roles b)), ← mean_ind_eq]
    refine mean_congr _ fun y _ => ind_congr ?_
    generalize hh : update (w.ans (w.roles b))
      (.oracle (.macRho ((w.recAt (w.roles b + 1)).opening (PState.openIdx (w.roles b) 0)) v)) y = h
    have vals {p : Party} (hp : p ≠ w.roles b) : ev h (st.valuesAt p) = some (w.recAt p) := by
      rw [← k.valuesAt (i := w.roles b) hp, ← hh]
      exact congrArg some (update_of_ne (by simp) ..)
    have mac : ev h (ask (.macRho ((w.recAt (w.roles b + 1)).opening (PState.openIdx (w.roles b) 0)) v)) = some y := by
      rw [← hh]; exact congrArg some (update_self ..)
    simp only [PState.takeRho, PState.rhoPiece, k.me, ev_bind, vals h1, vals h2, Option.bind_some, need]
    rw [show PState.openIdx st.me 0 = PState.openIdx (w.roles b) 0 by rw [k.me], mac, Option.bind_some]
    by_cases e : w.rhoOpen (w.roles b + 2) (w.roles b) = y
    · simp [e]
    · simp [e, Ne.symm e]
  · exact xor_cancel (xor_cancel (e.trans (xor_three (fun p => (w.recAt p).rho) (w.roles b)).symm))

end Nunatak.Engine.Keygen.Witness

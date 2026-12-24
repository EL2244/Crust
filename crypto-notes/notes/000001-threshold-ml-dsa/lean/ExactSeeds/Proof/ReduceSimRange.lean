import ExactSeeds.Proof.ReduceSimFrame
import ExactSeeds.Proof.ValuesTests
import Common.Tools.Challenge
import Common.Tools.Rounding
/-! # The low part of a clean attempt lies in range -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
variable {X : Ctx} {L : Ledger X} {y : Nonces} {m : Name → Option Gate} {x : Sim X.ρ} {o : Online.State Online.Truth}
  {a g : Name} {msg : Bytes} {w : Tops}

/-- One ask whose answer is a draw through `j`. -/
theorem lawWith_ask_map (e : Rho → Mat) {β γ : Type} {q : Online.Ask} {l : PMF γ}
    {j : γ → q.Reply × Online.State Online.Truth} (h : X.online (.inr q) o = l.map j)
    (f : q.Reply → Asker (LowerBounds.Exact.plainWorld X.H e) β) :
    lawWith X.online (ask (LowerBounds.Exact.plainWorld X.H e) q >>= f) o = l.bind fun v => lawWith X.online (f (j v).1) (j v).2 :=
  (lawWith_ask e q f o).trans ((congrArg (PMF.bind · _) h).trans (PMF.bind_map ..))
/-- One ask whose answer is fixed. -/
theorem lawWith_ask_pure (e : Rho → Mat) {β : Type} {q : Online.Ask} {r : q.Reply} {o' : Online.State Online.Truth}
    (h : X.online (.inr q) o = .pure (r, o')) (f : q.Reply → Asker (LowerBounds.Exact.plainWorld X.H e) β) :
    lawWith X.online (ask (LowerBounds.Exact.plainWorld X.H e) q >>= f) o = lawWith X.online (f r) o' :=
  (lawWith_ask e q f o).trans ((congrArg (PMF.bind · _) h).trans (PMF.pure_bind ..))
theorem chal_shift (ok : X.Ok) (msg : Bytes) (w : Tops) (k) : |scale (X.chal msg w).2 X.s.2 k| ≤ 196 := by
  simp only [Ctx.chal]
  exact abs_scale_challenge _ X.s.2 4 (size_le_iff_abs.1 ok.k2) k
theorem chal_hint (msg : Bytes) (w : Tops) (k) : |X.hint (X.chal msg w).2 k| ≤ 200704 := by
  simp only [Ctx.chal]
  exact abs_scale_challenge _ (low X.pk.2) 4096 (size_le_iff_abs.1 (size_low_le _)) k
/-- A clean low side is clear. -/
theorem SimRel.clear_low (R : SimRel L y m x o) (hs : L.settled a = some (msg, w)) (hc : L.Clean a false) :
    X.Γ.σ.low.Clear (leakW (X.w (y a)) (scale (X.chal msg w).2 X.s.2)) := by
  obtain ⟨msg', w', v, e1, e2, e3⟩ := hc
  rw [hs] at e1; cases e1
  have h := R.marks a false _ _ _ _ e3
  rw [Ledger.markAns, e2] at h
  refine (onSlots_low X.Γ.σ _ _ fun j => ?_).1 h.symm
  simp only [sub_self]
  rfl
/-- Then `u` is a passing value at each place. -/
theorem SimRel.u_range (R : SimRel L y m x o) (ok : X.Ok) (hs : L.settled a = some (msg, w)) (hc : L.Clean a false) (k) :
    197 ≤ X.u (y a) (X.chal msg w).2 k ∧ X.u (y a) (X.chal msg w).2 k ≤ G - 197 :=
  ((lowTest _ _ (chal_shift ok msg w k)).2 ((R.clear_low hs hc).2 k)).2.2.2
theorem lift_cast {v : ℤ} (h0 : 0 ≤ v) (h1 : v < 8380417) : (((v : Fq).val : ℕ) : ℤ) = v := by
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt h0 (by exact_mod_cast h1)
theorem ctx_B : X.B = (X.Γ.f + 1) * 1023 := by simp [Ctx.B, Online.Setting.B, Profile.setting]
/-- Both summands of a gate together lie in `[0, B]`. -/
theorem gate_range (wf : L.Wf) (hg : L.Made .gate g) (mm : Gate) (k) :
    0 ≤ ((mm k).val : ℤ) + L.named g k ∧ ((mm k).val : ℤ) + L.named g k ≤ X.B := by
  have h := wf.named_range hg k
  have := (mm k).2
  rw [ctx_B]
  omega
/-- The opened value is its own residue. -/
theorem SimRel.lift_opened (R : SimRel L y m x o) (ok : X.Ok) (wf : L.Wf) (hs : L.settled a = some (msg, w))
    (hc : L.Clean a false) (hg : L.Made .gate g) (mm : Gate) :
    lift (modq (L.openedV y a g (X.chal msg w).2 mm)) = L.openedV y a g (X.chal msg w).2 mm := by
  funext k
  have h1 := R.u_range ok hs hc k
  have h2 := gate_range wf hg mm k
  have h3 := ok.f
  rw [ctx_B] at h2
  refine lift_cast ?_ ?_ <;> simp only [Ledger.openedV, G] at h1 ⊢ <;> omega
end ExactSeeds.Proof.Reduce

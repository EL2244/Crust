import Quantum.Witness.HideClaims
import Quantum.Proof.BaseMean
import Quantum.Proof.BaseLaw
import Common.OracleGames.Proof.Law
import Common.Prog
import Common.Oracle
/-! # Hosts for the witnesses of Hide: one secret among M values, and answers that it fixes -/
noncomputable section
namespace Quantum.Hiding.Wit
open Classical Common Finset
open scoped ENNReal
variable {Q X α : Type} {M : ℕ} [NeZero M]

/-- The host draws s and answers a call at p in world b by mark b s p. Its set holds the points where the worlds differ. -/
def host (Q : Type) (mark : Bool → Fin M → X → Bool) :
    Hide.Host (fun _ : Q => Bool) (fun _ : X => Bool) (fun _ : Unit => Fin M) where
  σ := Fin M
  ν _ := unif (Fin M)
  start := call ()
  send _ s := pure (false, s)
  read b s p := pure (mark b s p)
  hit s p := pure (mark true s p != mark false s p)
variable (mark : Bool → Fin M → X → Bool)
/-- The answers in world b at the secret s. -/
def ans (b : Bool) (s : Fin M) : (c : Hide.Call Q X) → c.Reply (fun _ : Q => Bool) (fun _ : X => Bool)
  | .send _ => false
  | .ask p => mark b s p
  | .look p => mark b s p
theorem host_ok : (host Q mark).Ok := by
  refine ⟨fun _ _ _ => trivial, fun _ _ => trivial, fun g s p h => ?_⟩
  have e : (mark true s p != mark false s p) = false := by
    have := congrArg (· false) h
    by_contra c
    simp only [Bool.not_eq_false] at c
    simp [host, fixed, pure, c] at this
  have : mark true s p = mark false s p := by simpa using e
  simp only [host, this]
theorem lazy_served (b : Bool) (s : Fin M) (test : α → Fin M → Bool) (D : Hide.Player (fun _ : Q => Bool) (fun _ : X => Bool) α) (T) :
    lazy (host Q mark).ν ((D.serve ((host Q mark).answer b) s).bind fun r => .ret (test r.1 r.2)) T =
      (fixed (ans mark b s) D).map (test · s) := by
  induction D with
  | ret a => exact (PMF.pure_map (fun x => test x s) a).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => cases x <;> exact ih _
theorem chance_host (b : Bool) (test : α → Fin M → Bool) (D : Hide.Player (fun _ : Q => Bool) (fun _ : X => Bool) α) :
    Hide.chance (host Q mark) b D (fun r s => pure (test r s)) =
      (∑ s, ((fixed (ans mark b s) D).map (test · s) true).toReal) / M := by
  have e : lazy (host Q mark).ν (do let r ← D.serve ((host Q mark).answer b) (← (host Q mark).start); pure (test r.1 r.2))
      (fun _ => none) = (unif (Fin M)).bind fun s => (fixed (ans mark b s) D).map (test · s) :=
    congrArg (unif (Fin M)).bind (funext fun s => lazy_served mark b s test D _)
  unfold Hide.chance
  rw [e, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun s _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [unif, div_eq_inv_mul]
theorem names_host (P : Hide.Player (fun _ : Q => Bool) (fun _ : X => Bool) (Option X)) : Hide.names (host Q mark) P =
    (∑ s, ((fixed (ans mark false s) P).map (fun o => o.elim false fun p => mark true s p != mark false s p) true).toReal) / M := by
  rw [← chance_host mark false fun (o : Option X) s => o.elim false fun p => mark true s p != mark false s p]
  unfold Hide.names
  congr 1
  funext o s
  cases o <;> rfl
theorem map_true (p : PMF α) (f : α → Bool) : (p.map f true).toReal = ∑' a, if f a then (p a).toReal else 0 := by
  rw [PMF.map_apply, ENNReal.tsum_toReal_eq fun a => by split_ifs <;> simp [PMF.apply_ne_top]]
  refine tsum_congr fun a => ?_
  cases f a <;> simp
/-- If world false reads no secret and a point lies in the set at one secret at most, the set is hidden at 1/M. -/
theorem hidden_one (h0 : ∀ s p, mark false s p = false) (h1 : ∀ p s s', mark true s p → mark true s' p → s = s') :
    Hide.Hidden (host Q mark) (1 / M) := fun P => by
  rw [names_host]
  have e (s : Fin M) : (ans mark false s : (c : Hide.Call Q X) → _) = ans mark false 0 := by
    funext c; cases c <;> simp [ans, h0]
  simp only [e, h0]
  generalize fixed (ans mark false 0) P = L
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← ENNReal.toReal_sum fun s _ => PMF.apply_ne_top _ _]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  simp only [PMF.map_apply, ENNReal.ofReal_one]
  rw [← tsum_fintype (L := .unconditional _), ENNReal.tsum_comm, ← L.tsum_coe]
  refine ENNReal.tsum_le_tsum fun o => ?_
  rw [tsum_fintype]
  cases o with
  | none => simp
  | some p =>
    by_cases h : ∃ s, mark true s p
    · obtain ⟨s, hs⟩ := h
      refine (Finset.sum_eq_single s (fun s' _ n => if_neg fun c => n (h1 p s' s (by simpa using c) hs)) (by simp)).le.trans ?_
      split_ifs <;> simp
    · exact (Finset.sum_eq_zero fun s _ => if_neg fun c => h ⟨s, by simpa using c⟩).le.trans zero_le
/-- If the set is empty but at the secret 0, it is hidden at 1/M. -/
theorem hidden_flag (h : ∀ s p, s ≠ 0 → mark true s p = mark false s p) : Hide.Hidden (host Q mark) (1 / M) := fun P => by
  rw [names_host]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_eq_single 0 (fun s _ n => ?_) (by simp)]
  · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _)
  · rw [map_true]
    refine (tsum_congr fun o => ?_).trans tsum_zero
    cases o <;> simp [h s _ n]
omit [NeZero M] in
/-- The player of a program reads the marks at its marked calls, and false at its messages. -/
theorem fixed_player (b : Bool) (s : Fin M) (mark : Bool → Fin M → Q → Bool) (o : Q → Bool) (p : Prog Q (fun _ => Bool) α) :
    fixed (ans mark b s) (Hide.playerLaw o p) = fixed (fun x => o x && mark b s x) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask x k ih =>
    cases h : o x
    · simp only [Hide.playerLaw, h, fixed, Bool.false_and]; exact ih _
    · simp only [Hide.playerLaw, h, fixed, Bool.true_and]; exact ih _
end Quantum.Hiding.Wit

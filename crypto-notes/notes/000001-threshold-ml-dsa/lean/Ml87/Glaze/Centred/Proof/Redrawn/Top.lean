import Ml87.Glaze.Centred.Statement.Offered
import Ml87.Glaze.Centred.Proof.Redrawn.Start
import Ml87.Glaze.JointTest.Proof.NonceMatrix
-- A copy of `Glaze.Centred.Proof.Redrawn.Top` at the constants of ML-DSA-87.
/-! # Other draws under a shifted key -/
noncomputable section
namespace Glaze.Game.Generated.Redrawing
open Common hiding Vec
open Common.Threshold Function Classical JointTest Real
open Finset hiding image
open scoped ENNReal
open Fixed Fixed.Factor
variable {Γ : Setting} {D : Draws Γ.Δ Γ.R} {α : Type}

/-! ## After the shift -/
section Settled
variable {O : Type} {RO : O → Type} {S : Scheme (types Γ) O RO}
/-- A second shift is refused. -/
def settled : (x : Late S) → Prog (Move S) Move.Reply (Late.Reply S x) | .inl x => call x | .inr _ => pure none
theorem serve_settled (M : Model S) (C start) (p : Prog (Late S) (Late.Reply S) α) (g) :
    p.serve (shifting M C start) (some g) = (fun r => (r.1, some r.2)) <$> (p.via settled).serve M.answer g := by
  rw [serve_via]
  exact (serve_abs some (fun x g => by cases x; exacts [by rw [settled, serve_call]; rfl, rfl]) p g).symm
end Settled
variable (D) in
def carried : (x : Late D.scheme) → Option (Input (scheme₃ Γ)) × Unit →
    Prog (Late (scheme₃ Γ)) (Late.Reply _) (Late.Reply _ x × Option (Input (scheme₃ Γ)) × Unit) :=
  carry (fun _ x _ => (·, ()) <$> recasting D x) (fun y => (y.1, fun i => (y.2 i).map (·, {}))) fun _ _ => ()
theorem recast_eq (A : Shifter (drawnBy D).scheme α) (e) : recast' A e = Prod.fst <$> (A e).serve (carried D) (none, ()) :=
  congrArg (fun h => Prod.fst <$> (A e).serve (carry h _ _) _) (by funext _ x _; cases x <;> rfl)
theorem carried_settled (y) (p : Prog (Late D.scheme) (Late.Reply _) α) :
    (Prod.fst <$> p.serve (carried D) (some y, ())).via settled = (p.via settled).via (recasting D) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih =>
    rcases x with (z | ⟨i, run, x⟩ | i | ⟨c, x⟩) | w
    exacts [congrArg (Prog.ask _) (funext ih), congrArg (Prog.ask _) (funext ih), ih none, congrArg (Prog.ask _) (funext ih), ih none]

/-! ## Before the shift -/
variable (D) (test : ℕ → Pair → Prop) (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr : ℕ) (x : Drawn Γ.ρ)
  (p : Prog (Late D.scheme) (Late.Reply _) (Forgery (types Γ)))
def withDraws : Prog _ (Hashes₃ Γ) Prop := p.serve (shifting (D.model n.Qa n.Qs Qr) C ((drawnBy D).begun x)) none >>= fun r =>
  (drawnBy D).verdict (D.model n.Qa n.Qs Qr) test C x.2.1 r.1 r.2
def withExact : Prog _ (Hashes₃ Γ) Prop := (Prod.fst <$> p.serve (carried D) (none, ())).serve (shifting (model₃ Γ n.Qa n.Qs Qr) C (begun₃ x)) none >>=
  fun r => verdict test C n Qr x.2.1 r.1 r.2
variable {D test C n Qr x}
theorem jensen {β : Type} (l : PMF β) {f g : β → ℝ≥0∞} {E K : ℝ≥0∞} {θ : ℝ} (θ0 : 0 < θ) (θ1 : θ ≤ 1) (h : ∀ b, f b ≤ E + K * g b ^ θ) :
    mean l f ≤ E + K * mean l g ^ θ := by
  refine (mean_mono _ fun b _ => h b).trans ?_
  rw [mean_add, mean_const, mean_mul]
  exact add_le_add_right (mul_le_mul_right (mean_rpow_le _ _ θ0 θ1) _) _
theorem keyed_shift (rests : Unweighted Γ.Δ) (checks : Checks Γ.Δ test) {d : Deal Γ.ρ} {i} (h : Clear Γ.Δ test d i) (w : Pair) :
    Factor.Keyed i ((shift d w).heldBy i) := fun S r size ls mem => by
  have e : (((shift d w).heldBy i).heldBy i).estimate = update (d.heldBy i).estimate ∅ (d.estimate ∅ + w) := funext fun G => by
    by_cases z : G = ∅
    · subst z; simp [Deal.heldBy, shift]
    · simp +contextual [Deal.heldBy, shift, z]
  have s : (((shift d w).heldBy i).heldBy i).share S i = (d.heldBy i).share S i :=
    sum_congr rfl fun U hU => by simp +contextual [Deal.heldBy, shift]
  rw [Dealer.rest, e, rests, s]
  exact checks _ _ (h S r size ls mem)

variable (w : Pair) (k : Option (Input D.scheme) → Prog (Late D.scheme) (Late.Reply _) (Forgery (types Γ)))
/-- The moves after the shift `w`. -/
def rest : Prog (Move D.scheme) Move.Reply (Forgery (types Γ)) :=
  (k (some ((begun₃ x w).1, fun i => if i ∈ C then some ((begun₃ x w).2.1 i, {}) else none))).via settled
theorem draws_shift : withDraws D test C n Qr x (.ask (.inr w) k) = (· ∧ ∀ i ∉ C, Clear Γ.Δ test x.2.1 i) <$> finish (D.model n.Qa n.Qs Qr)
    (rest (C := C) (x := x) w k) ⟨⟨(begun₃ x w).1, C.toList.map .corrupt⟩, fun i => ((begun₃ x w).2.1 i, {}), {}⟩ := by
  refine .trans (congrArg (· >>= _) (serve_settled ..)) ?_
  rw [finish, bind_map_left, _root_.map_bind]; rfl
theorem exact_shift : withExact D test C n Qr x (.ask (.inr w) k) = (· ∧ ∀ i ∉ C, Clear Γ.Δ test x.2.1 i) <$> finish (model₃ Γ n.Qa n.Qs Qr)
    ((rest (C := C) (x := x) w k).via (recasting D)) ⟨⟨(begun₃ x w).1, C.toList.map .corrupt⟩, (begun₃ x w).2.1, {}⟩ := by
  have hand : (fun i => if i ∈ C then some ((begun₃ x w).2.1 i, ({} : D.Store)) else none) =
      fun i => (if i ∈ C then some ((begun₃ x w).2.1 i) else none).map (·, {}) := funext fun i => by split <;> rfl
  rw [finish, _root_.map_bind, rest, ← carried_settled ((begun₃ x w).1, fun i => if i ∈ C then some ((begun₃ x w).2.1 i) else none), hand]
  exact (congrArg (· >>= _) (serve_settled ..)).trans (bind_map_left ..)
theorem worth_and (q : Prog _ (Hashes₃ Γ) Prop) (P : Prop) (T) : worth ((· ∧ P) <$> q) T = ind P * worth q T := by
  simp only [worth, mean_lawWith_map, ind_and, mean_mul_const, mul_comm (ind P)]

theorem late_le {ε a d : ℝ} (rests : Unweighted Γ.Δ) (checks : Checks Γ.Δ test) (e0 : 0 ≤ ε) (ha : 1 < a) (d0 : 0 ≤ d) (near : D.Near ε a d)
    (even : Smoothing.Even (1 / 2 ^ 110) (√32 * 941) 941 x.1.2) (T : Table Γ) :
    worth (withDraws D test C n Qr x p) T ≤ .ofReal ((n.Qa * honest C : ℕ) * ε) +
      .ofReal (exp ((n.Qa * honest C : ℕ) * d)) * worth (withExact D test C n Qr x p) T ^ (1 - 1 / a) := by
  have θ0 : 0 < 1 - 1 / a := by rw [sub_pos, div_lt_one (by linarith)]; exact ha
  have θ1 : 1 - 1 / a ≤ 1 := sub_le_self _ (by positivity)
  induction p generalizing T with
  | ret f => exact ((mean_pure (False, T) _).trans ind_false).trans_le zero_le
  | draw l k ih => exact (worth_draw l (fun b => withDraws D test C n Qr x (k b)) T).trans_le ((jensen l θ0 θ1 fun b => ih b T).trans_eq
      (by rw [← worth_draw]; rfl))
  | ask y k ih =>
    rcases y with (z | ⟨i, run, y⟩ | i | ⟨c, y⟩) | w
    · exact (worth_ask z (fun r => withDraws D test C n Qr x (k r)) T).trans_le ((jensen (hashes z T) θ0 θ1 fun r => ih r.1 r.2).trans_eq
        (by rw [← worth_ask z fun r => withExact D test C n Qr x (k r)]; rfl))
    iterate 3 exact ih none T
    rw [draws_shift, exact_shift]
    simp only [worth_and]
    by_cases clear : ∀ i ∉ C, Clear Γ.Δ test x.2.1 i
    · simp only [ind_pos clear, one_mul]
      have key (i) : (shift x.2.1 w).heldBy i = ((begun₃ x w).2.1 i).1.1.2.2.key := rfl
      exact start_le (st := (begun₃ x w).2.1) (fun i hi => ⟨rfl, key i ▸ keyed_shift rests checks (clear i hi) w, rfl⟩) e0 ha d0 near even (fun _ => rfl) _ T
    · simp only [ind_neg clear, zero_mul, zero_le]

/-! ## The counts -/
theorem calls_serve {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool} {g : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hg : ∀ x s, (g x s).Calls o' (o x).toNat) {p : Prog Q R α} {m : ℕ} (h : Law.Calls o p m) (s) : Law.Calls o' (Prod.fst <$> p.serve g s) m := by
  induction p generalizing m s with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb) s
  | ask x k ih =>
    have key : ∀ (q : Prog Q' R' (R x × σ)) (a b : ℕ), q.Calls o' a → a ≤ b → (∀ r s, Law.Calls o' (Prod.fst <$> (k r).serve g s) (b - a)) →
        Law.Calls o' (Prod.fst <$> q.bind fun r => (k r.1).serve g r.2) b := fun q => by
      induction q with
      | ret r => exact fun a b _ _ h => Law.calls_mono (h ..) (Nat.sub_le ..)
      | draw p f ih => exact fun a b c l h y _ => ih y a b (c y) l h
      | ask y f ih =>
        exact fun a b c l h => ⟨c.1.trans l, fun r => ih r _ _ (c.2 r) (Nat.sub_le_sub_right l _) fun r s => by
          have := c.1; rw [show b - (o' y).toNat - (a - (o' y).toNat) = b - a by omega]; exact h r s⟩
    exact key _ _ _ (hg x s) h.1 fun r => ih r (h.2 r)

theorem redrawnShifted : RedrawnShifted := by
  intro Γ D test C U n Qr A ε a d rests checks e0 ha d0 near cnt
  refine ⟨?_, fun e => ⟨?_, ?_⟩⟩
  rotate_left
  iterate 2
    rw [recast_eq]
    refine calls_serve (fun x s => ?_) (by first | exact (cnt e).1 | exact (cnt e).2) _
    obtain ⟨_ | y, _⟩ := s <;> rcases x with (_ | _ | _ | _) | _ <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
  have ν : Env.random (OnEngine.glaze Γ).ν = (world₃ Γ).env := congrArg Env.random (funext fun
    | .inl _ | .inr (.inl (.inl _)) | .inr (.inl (.inr _)) | .inr (.inr _) => rfl)
  have θ0 : 0 < 1 - 1 / a := by rw [sub_pos, div_lt_one (by linarith)]; exact ha
  have θ1 : 1 - 1 / a ≤ 1 := sub_le_self _ (by positivity)
  let Good (x : Drawn Γ.ρ) := Smoothing.Even (1 / 2 ^ 110) (√32 * 941) 941 x.1.2
  have pr (p : Drawn Γ.ρ → Prog _ (Hashes₃ Γ) Prop) : (world₃ Γ).env.Pr (sample (drawing (deal Γ.ρ)) >>= p) =
      (mean (drawing (deal Γ.ρ)) fun x => worth (p x) fun _ => none).toReal := by
    rw [Env.pr_eq_mean]; exact congrArg _ ((mean_pure ..).trans (mean_bind ..))
  have e₁ : (drawnBy D).shifted (D.model n.Qa n.Qs Qr) test C U A = _ :=
    (congrArg (Env.Pr · _) ν).trans (pr fun x => withDraws D test C n Qr x (A (early U.1 C x)))
  have e₂ : shifted test C n Qr U (recast' A) = _ :=
    .trans (by simp only [shifted, recast_eq]; rfl) (pr fun x => withExact D test C n Qr x (A (early U.1 C x)))
  have bad : mean (drawing (deal Γ.ρ)) (fun x => ind (¬ Good x)) ≤ .ofReal (2⁻¹ ^ 290) := by
    simp only [drawing, mean_bind', mean_pure', mean_const, Good]
    rw [mean_unif_prod, inv_pow, ← one_div, Smoothing.ofReal_half_pow]
    exact mean_le _ fun _ _ => JointTest.Proof.goodMatrices
  rw [e₁, e₂, redrawn]
  set y := mean (drawing (deal Γ.ρ)) fun x => worth (withExact D test C n Qr x (A (early U.1 C x))) fun _ => none
  have ty : y ≠ ⊤ := mean_ne_top _ fun _ => mean_ind_le_one ..
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((mean_mono _ fun x _ => (Classical.em (Good x)).elim
    (fun g => (late_le _ rests checks e0 ha d0 near g _).trans (le_add_self (b := ind (¬ Good x))))
    fun g => le_add_right ((mean_ind_le_one ..).trans_eq (ind_pos g).symm)).trans ?_)
  rw [mean_add, add_assoc, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg θ0.le, ENNReal.ofReal_toReal ty]
  exact add_le_add bad (jensen _ θ0 θ1 fun _ => le_rfl)

end Glaze.Game.Generated.Redrawing

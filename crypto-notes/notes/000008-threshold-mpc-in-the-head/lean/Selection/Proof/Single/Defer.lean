import Selection.Proof.Single.Defs
/-! Coins may be drawn early or late. -/
namespace Selection.Single
open Faest Scheme
open Faest.Prog hiding pure bind
variable {S : Scheme} {α τ τ' ρ U : Type}

theorem expect_vec_cons (p : P0 τ) (n : Nat) (F : List τ → Rat) :
    (vec p (n + 1)).expect (fun v => F v.toList) = p.expect fun a => (vec p n).expect fun v => F (a :: v.toList) := by
  induction n generalizing F with
  | zero => simp [vec, expect_bind]
  | succ n ih =>
    have := ih fun l => p.expect fun b => F (l ++ [b])
    rw [vec]
    simp only [expect_bind, expect_pure, Vector.toList_push]
    rw [this]
    simp only [vec, expect_bind, expect_pure, Vector.toList_push, List.cons_append]

theorem waiting_aux (G : Signer S τ ρ) (src : P0 τ) (A : Prog S.PreSig α) (n : Nat)
    (h : (fun _ => src) = G.src ∨ A.AtMost PreQ.isPre n) (l : List (Option τ)) (r : ρ) (F : α → ρ → Rat) :
    (vec src n).expect (fun v => (A.simulate G.serve (v.toList, l, r)).expect fun x => F x.1 x.2.2.2) =
      (A.simulate { G with src := fun _ => src }.serve ([], l, r)).expect fun x => F x.1 x.2.2.2 := by
  induction A generalizing n l r with
  | pure a => simp
  | unif m k ih =>
    simp only [simulate_unif, expect_unif]
    rw [expect_avg_comm]
    exact avg_congr fun i => ih i n (h.imp id fun h => h i) l r
  | query q k ih =>
    cases q with
    | fn q =>
      simp only [simulate_query, Signer.serve, expect_bind, expect_pure]
      rw [expect_comm]
      exact congrArg _ (funext fun y => ih y.1 n (h.imp id fun h => h y.1) l y.2)
    | fin j μ =>
      simp only [simulate_query, Signer.serve]
      cases l.getD j none with
      | none => exact ih none n (h.imp id fun h => h none) l r
      | some t =>
        simp only [Option.elim, expect_bind, expect_pure]
        rw [expect_comm]
        exact congrArg _ (funext fun y => ih (some y.1) n (h.imp id fun h => h _) _ y.2)
    | pre o =>
      cases n with
      | zero =>
        rcases h with h | h
        · rw [h]; rfl
        · exact absurd h.1 (by decide)
      | succ n =>
        rw [expect_vec_cons src n fun v => ((Prog.query (S := S.PreSig) (.pre o) k).simulate G.serve (v, l, r)).expect
          fun x => F x.1 x.2.2.2]
        simp only [simulate_query, Signer.serve, expect_bind, expect_pure, List.head?_cons, List.head?_nil,
          Option.elim, List.tail_cons, List.tail_nil]
        exact congrArg _ (funext fun t => ih _ n (h.imp id fun h => h.2 _) _ r)

/-- Sessions drawn in advance. -/
theorem value_waiting (G : Signer S τ ρ) (src : P0 τ) (A : Prog S.PreSig α) (n : Nat)
    (h : (fun _ => src) = G.src ∨ A.AtMost PreQ.isPre n) (r : ρ) (F : α → ρ → Rat) :
    (vec src n).expect (fun v => G.value A v.toList r F) = { G with src := fun _ => src }.value A [] r F :=
  waiting_aux G src A n h [] r F

section
variable (D : τ → P0 τ')

def fill : List (Option τ) → P0 (List (Option τ'))
  | [] => .pure []
  | none :: l => (fill l).bind fun l' => .pure (none :: l')
  | some t :: l => (D t).bind fun t' => (fill l).bind fun l' => .pure (some t' :: l')

theorem fill_append (l : List (Option τ)) (t : τ) (F) : (fill D (l ++ [some t])).expect F =
    (fill D l).expect fun l' => (D t).expect fun t' => F (l' ++ [some t']) := by
  induction l generalizing F with
  | nil => simp only [List.nil_append, fill, expect_bind, expect_pure]
  | cons x l ih => cases x <;> simp only [List.cons_append, fill, expect_bind, expect_pure, ih]

theorem fill_get (l : List (Option τ)) (j : Nat) (G : List (Option τ') → Rat) (F : List (Option τ') → τ' → Rat) :
    (fill D l).expect (fun l' => (l'.getD j none).elim (G l') (F (l'.set j none))) =
      (l.getD j none).elim ((fill D l).expect G) fun t =>
        (fill D (l.set j none)).expect fun l' => (D t).expect (F l') := by
  induction l generalizing j G F with
  | nil => rfl
  | cons x l ih =>
    cases j with
    | zero =>
      cases x <;> simp only [fill, expect_bind, expect_pure, List.getD_cons_zero, List.set_cons_zero, Option.elim]
      exact expect_comm ..
    | succ j =>
      have := fun x => ih j (fun l' => G (x :: l')) fun l' => F (x :: l')
      cases x <;> simp only [fill, expect_bind, expect_pure, List.getD_cons_succ, List.set_cons_succ, this]
      all_goals cases l.getD j none <;> rfl
end

theorem late_aux (f : S.Others) (src : Bool → P0 τ) (pub : τ → S.Pub) (late : τ → P0 S.Session) (src' : Bool → P0 S.Session)
    (hpub : ∀ t, All (fun u => u.2.1 = pub t) (late t)) (hsrc : ∀ k F, (src' k).expect F = ((src k).bind late).expect F)
    (A : Prog S.PreSig α) (l : List (Option τ)) (r : Rest S) (F : α → Rest S → Rat) :
    (fill late l).expect (fun l' => (A.simulate (whole f src').serve ([], l', r)).expect fun x => F x.1 x.2.2.2) =
      (A.simulate (booked f src pub late).serve ([], l, r)).expect fun x => F x.1 x.2.2.2 := by
  induction A generalizing l r with
  | pure a => simp
  | unif m k ih =>
    simp only [simulate_unif, expect_unif]
    rw [expect_avg_comm]
    exact avg_congr fun i => ih i l r
  | query q k ih =>
    cases q with
    | fn q =>
      simp only [simulate_query, Signer.serve, expect_bind, expect_pure]
      rw [expect_comm]
      exact congrArg _ (funext fun y => ih y.1 l y.2)
    | pre o =>
      simp only [simulate_query, Signer.serve, expect_bind, expect_pure, List.head?_nil, Option.elim, List.tail_nil]
      show (fill late l).expect (fun l' => (src' o).expect _) = (src o).expect _
      simp only [hsrc, expect_bind]
      rw [expect_comm]
      refine congrArg _ (funext fun t => Eq.trans ?_ (ih (pub t) (l ++ [some t]) r))
      rw [fill_append]
      refine congrArg _ (funext fun l' => expect_congr_on (hpub t) fun u hu => ?_)
      rw [← hu]; rfl
    | fin j μ =>
      refine Eq.trans ?_ ((fill_get late l j
        (fun l' => ((k none).simulate (whole f src').serve ([], l', r)).expect fun x => F x.1 x.2.2.2)
        fun l' u => (inRom f (S.finBook u μ r.1) r.2).expect fun y =>
          ((k (some y.1)).simulate (whole f src').serve ([], l', y.2)).expect fun x => F x.1 x.2.2.2).trans ?_)
      · congr 1; funext l'
        simp only [simulate_query, Signer.serve]
        cases l'.getD j none with
        | none => rfl
        | some t => simp only [Option.elim, expect_bind, expect_pure]; rfl
      · simp only [simulate_query, Signer.serve]
        cases l.getD j none with
        | none => exact ih none l r
        | some t =>
          simp only [Option.elim, expect_bind, expect_pure]
          rw [expect_comm]
          show _ = ((late t).bind _).expect _
          rw [expect_bind]
          refine congrArg _ (funext fun u => ?_)
          rw [expect_comm]
          exact congrArg _ (funext fun y => ih (some y.1) _ y.2)

/-- Coins that only `Fin` reads. -/
theorem value_late (f : S.Others) (src : Bool → P0 τ) (pub : τ → S.Pub) (late : τ → P0 S.Session) (src' : Bool → P0 S.Session)
    (hpub : ∀ t, All (fun u => u.2.1 = pub t) (late t)) (hsrc : ∀ k F, (src' k).expect F = ((src k).bind late).expect F)
    (A : Prog S.PreSig α) (r : Rest S) (F : α → Rest S → Rat) :
    (whole f src').value A [] r F = (booked f src pub late).value A [] r F :=
  late_aux f src pub late src' hpub hsrc A [] r F

end Selection.Single

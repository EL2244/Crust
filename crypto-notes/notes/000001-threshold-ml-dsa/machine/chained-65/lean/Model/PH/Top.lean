import Model.PH.Ref
import Model.TheoremK
/-! No share of a reported sharing is found. -/
namespace E2E.RO
open Classical Skel Skel.Dist Skel.Prog E2E E2E.SK E2E.SKC E2E.Fig
variable {K : Kem1}

theorem via_unit {Q A Q' A' τ α : Type} (impl : τ → Q → Prog Q' A' (A × τ)) (T : Prog Q A α) (x : τ) (f : τ → Prog Q' A' Bool) :
    (((T.map fun _ => ()).via impl x).bind fun r => f r.2) = (T.via impl x).bind fun r => f r.2 := by
  have assoc : ∀ {β γ δ : Type} (T : Prog Q' A' β) (k : β → Prog Q' A' γ) (l : γ → Prog Q' A' δ),
      (T.bind k).bind l = T.bind fun a => (k a).bind l := fun T k l => by
    induction T with
    | ret a => rfl
    | ask q g ih => exact congrArg _ (funext ih)
    | coin d g ih => exact congrArg _ (funext ih)
  induction T generalizing x with
  | ret a => rfl
  | ask q k ih => simp only [Prog.map, Prog.bind, Prog.via, assoc]; exact congrArg _ (funext fun r => ih r.1 r.2)
  | coin d k ih => simp only [Prog.map, Prog.bind, Prog.via]; exact congrArg _ (funext fun b => ih b x)
theorem out_bind {Q A α : Type} (T : Prog Q A α) (f : α → Prog Q A Bool) (S : Sys Q A) : ((T.bind f).out S).Pr id =
    S.init.E fun s => (T.run S.step s).E fun r => ((f r.1).run S.step r.2).E fun z => ind z.1 := by
  simp only [Dist.Pr, out, E_map, E_bind, E_run_bind, id]
theorem found_split (U : Setup) (cap : Caps) (np : Nat) (pr : RWorld K → Prop) (A : RAdv K ((Party × Nat) × Vec)) (S : Sys (BQ K) (BA K)) :
    rplay U cap np false pr A rfound S ≤
      rplay U cap np false pr A (rfoundC U) S + rplay U cap np false pr (fun E => (A E).map fun _ => ()) (rbroken U) S := by
  unfold rplay
  rw [← E_add]
  refine E_mono _ fun E => ?_
  have e : rprog U cap np false pr (fun E => (A E).map fun _ => ()) (rbroken U) E =
      ((A E).via (rctrl U cap E np false) {}).bind fun r => if pr r.2 then rbroken U E () r.2 else .ret false := by
    exact via_unit _ _ _ fun t => if pr t then rbroken U E () t else .ret false
  rw [e]
  unfold rprog
  rw [out_bind, out_bind, out_bind, ← E_add]
  refine E_mono _ fun v => ?_
  rw [← E_add]
  refine E_mono _ fun r => ?_
  have n := fun b : Bool => ind_nonneg b
  split
  · simp only [rfound, rfoundC, rbroken, Prog.run, E_pure]
    by_cases a : Found r.1.1 r.1.2
    · by_cases b : RConsistent U E r.1.2 ∧ AllStored U r.1.2
      · rw [decide_eq_true a, decide_eq_true (p := _ ∧ _) ⟨a, b⟩]; have := n (decide ¬ (RConsistent U E r.1.2 ∧ AllStored U r.1.2)); grind
      · rw [decide_eq_true a, decide_eq_true (p := ¬ _) b]; have := n (decide (Found r.1.1 r.1.2 ∧ RConsistent U E r.1.2 ∧ AllStored U r.1.2)); grind
    · rw [decide_eq_false a]; exact Rat.add_nonneg (n _) (n _)
  · simp only [Prog.run, E_pure]; exact Rat.add_nonneg (n _) (n _)

attribute [local irreducible] rplay in
theorem found_bound (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) {δ γ : Rat} (g : K.toKem.Good δ γ) {qH qR qM qA : Nat}
    (hn : cap.blk ≤ 2 ^ 62) (hp : c.np ≤ 2 ^ 120) (h1 : qH ≤ 2 ^ 128) (h2 : qM ≤ 2 ^ 82) {A : RAdv K ((Party × Nat) × Vec)}
    (hA : RWithin A qH qR qM qA) :
    rplay U cap c.np false (Borne U) A rfound (boxSys K cd c.nk c.cm) ≤
      cap.kg * (38 / 25 * hard (forger (wide U cap) cap a1025 false (SR.simS K cd U cap c.np c.nk c.cm A) (guessedC (wide U cap))) +
        1 / 2 ^ 195 + seedLoss cap (qH + 600 * qM) (2 ^ 18 * qM)) + cap.run * (1 / 2 ^ 249) + consLoss cap qR qM +
      storeLoss (Borne U) cd U cap c false true A rfound δ γ qR qM qA := by
  have H2 : Hops2 K (simP K) (SR.simS K) := ⟨hopDraw K, hopBox K, hopGood K, hopRL K, SR.hopRef K, SR.hopRefS K⟩
  have w := fun E => (H2.refS cd U cap c.np c.nk c.cm A hp).2 E qH qM (hA E).1 (hA E).2.2.1
  have a := Rat.le_trans (SR.refC K cd U cap c.np c.nk c.cm A hp) (zero_loss hopKL tier62 hn (by omega) (by omega)
    (bounded_of holds1025 fun _ => PG.game_bound hops holds1025 (wide U cap) cap false _ (guessedC (wide U cap))
      (fun E => hopA3 _ cap E _ (hopA1 E cap) _)
      fun j E => PG.both_bud (wide U cap) cap false E j _ _ (guessedC_bud _) (w E).1 (w E).2))
  have b := noGood_le SKC.hopL hopRows (hopLift K) cd U cap c.np c.nk c.cm false hp (fun E => (A E).map fun _ => ())
    (qR := qR) (qM := qM) (fun E => Budget.bind (m := 0) (hA E).2.1 fun _ => trivial) fun E => Budget.bind (m := 0) (hA E).2.2.1 fun _ => trivial
  exact add_left_le (to_store H2 true _ cd U cap c false g A _ (fun _ _ _ => trivial) hA)
    (Rat.le_trans (found_split U cap c.np _ A _) (Rat.le_trans (Rat.add_le_add_right.2 a) (Rat.add_le_add_left.2 b)))
theorem found_asks (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) {qH qR qM qA : Nat} (hp : c.np ≤ 2 ^ 120)
    {A : RAdv K ((Party × Nat) × Vec)} (hA : RWithin A qH qR qM qA) :
    Asks (forger (wide U cap) cap a1025 false (SR.simS K cd U cap c.np c.nk c.cm A) (guessedC (wide U cap))) (qH + 2252341848 * qM + 5) :=
  asks_of (fun E j =>
    have b := (SR.hopRefS K cd U cap c.np c.nk c.cm A hp).2 E qH qM (hA E).1 (hA E).2.2.1
    PG.both_bud (wide U cap) cap false E j _ _ (guessedC_bud _) b.1 b.2) (by omega)
end E2E.RO

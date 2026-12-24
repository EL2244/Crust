import Faest.QProof.Run
import Faest.QProof.QAtMost
/-! A quantum program as a classical program that outputs its weight: a measurement becomes a coin. -/
namespace Faest
open Prog
variable {m d : Nat} {S : Sig} {σ τ α : Type}

noncomputable def cl (ro : Query → Prog S (BitVec m)) : QProg S m d Bool → QState d → Rat → Prog S Rat
  | .pure b, ψ, c => .pure (c * (b2r b * qnorm ψ))
  | .unif n k, ψ, c => .unif n fun i => cl ro (k i) ψ c
  | .query q k, ψ, c => .query q fun r => cl ro (k r) ψ c
  | .gate U _ k, ψ, c => cl ro k (applyGate U ψ) c
  | .measure b k, ψ, c => .unif 1 fun i => cl ro (k (i.val == 0)) (cut b (i.val == 0) ψ) (2 * c)
  | .qquery x put _ k, ψ, c => (mapList (fun w => ro (x w)) (List.finRange d)).bind fun ys =>
      cl ro k (fun w => ψ (put (ys.getD w.val 0) w)) c

theorem avg_fin2 (f : Fin (1 + 1) → Rat) : avg f = (f 0 + f 1) / 2 := by
  simp only [avg, card_fin]
  show lsum (List.finRange 2) f / _ = _
  simp [List.finRange_succ, lsum]

theorem sim_mapList_ro {ro : Query → Prog S (BitVec m)} {h : Handler S (RO m) σ} {H : Fn m}
    (hro : ∀ q s, (ro q).simulate h s = (ask (S := RO m) q).bind fun a => .pure (a, s))
    {ι : Type} (x : ι → Query) (l : List ι) (s : σ) (f) :
    ((mapList (fun w => ro (x w)) l).simulate h s).ev H f = f (l.map (fun w => H (x w)), s) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp only [mapList, simulate_bind, hro, ev_bind, ev_pure, ih, simulate_pure]; rfl

theorem ev_cl {ro : Query → Prog S (BitVec m)} {h : Handler S (RO m) σ} (H : Fn m)
    (hro : ∀ q s, (ro q).simulate h s = (ask (S := RO m) q).bind fun a => .pure (a, s))
    (B : QProg S m d Bool) (ψ c s) :
    ((cl ro B ψ c).simulate h s).ev H (·.1) =
      c * (B.simulate h (fun _ _ => none) s).runK H ψ fun r χ => b2r r.1 * qnorm χ := by
  induction B generalizing ψ c s with
  | pure a => rfl
  | unif n k ih => simp only [cl, simulate_unif, ev_unif, ih, runK_sim_unif, avg_mul_left]
  | query q k ih => simp only [cl, simulate_query, ev_bind, ih, runK_sim_query, ev_mul_left]
  | gate U _ k ih => exact ih _ _ _
  | measure b k ih =>
    simp only [cl, simulate_unif, ev_unif, ih, runK_sim_measure, avg_fin2]
    show (2 * c * QProg.runK H ((k true).simulate h _ s) (cut b true ψ) _ +
      2 * c * QProg.runK H ((k false).simulate h _ s) (cut b false ψ) _) / 2 = _
    grind
  | qquery x put _ k ih =>
    rw [cl, simulate_bind, ev_bind, sim_mapList_ro hro, ih, runK_sim_qquery]
    congr 2; funext w; simp [ovr]

/-- The quantum probability as a classical expectation. -/
theorem probQROM_cl {ro : Query → Prog S (BitVec m)} {h : Handler S (RO m) σ}
    (hro : ∀ q s, (ro q).simulate h s = (ask (S := RO m) q).bind fun a => .pure (a, s))
    (B : QProg S m d Bool) (s : σ) :
    probQROM ((B.simulate h (fun _ _ => none) s).bind fun r => .pure r.1) =
      wp ((cl ro B (qinit d) 1).simulate h s) [] fun r => r.1.1 := by
  obtain ⟨L, _, _, a, b⟩ := exists_list ((B.simulate h (fun _ _ => none) s).bind fun r => .pure r.1)
    (QProg.ofProg (d := d) ((cl ro B (qinit d) 1).simulate h s)) 0
  rw [probQROM_eq a, wp_eq_Es (within_ofProg.1 b) [] (·.1) fun _ => 0]
  refine Es_congr fun H => ?_
  have : ovr (fun q => List.lookup q ([] : Cache m)) H = H := rfl
  rw [this, ev_cl H hro, Rat.one_mul, run_bind]; rfl

theorem qlift_eq {S' : Sig} (g : (q : S.Q) → Prog S' (S.R q)) (B : QProg S m d α) :
    B.lift g = (B.simulate (fun q (_ : Unit) => (g q).bind fun a => .pure (a, ())) (fun _ _ => none) ()).bind
      fun r => .pure r.1 := by
  induction B <;>
    simp [QProg.lift, QProg.simulate, QProg.bind, QProg.bind_assoc, QProg.ofProg_bind, *]

theorem lift_eq_sim {S' : Sig} (g : (q : S.Q) → Prog S' (S.R q)) (p : Prog S α) :
    p.simulate (fun q (_ : Unit) => (g q).bind fun a => .pure (a, ())) () =
      (p.lift g).bind fun a => .pure (a, ()) := by
  induction p <;> simp [*]

theorem probQROM_lift_cl {ro : Query → Prog S (BitVec m)} {g : (q : S.Q) → Prog (RO m) (S.R q)}
    (hro : ∀ q, (ro q).lift g = ask (S := RO m) q) (B : QProg S m d Bool) :
    probQROM (B.lift g) = wp ((cl ro B (qinit d) 1).lift g) [] (·.1) := by
  rw [qlift_eq, probQROM_cl (ro := ro) (fun q s => by rw [lift_eq_sim, hro]), lift_eq_sim, wp_bind]; rfl

theorem cl_atMost {ro : Query → Prog S (BitVec m)} {p : S.Q → Bool} (hro : ∀ q, (ro q).AtMost p 0)
    {B : QProg S m d Bool} {n} (h : B.AtMost p (fun _ => false) n) (ψ c) : (cl ro B ψ c).AtMost p n := by
  induction B generalizing n ψ c with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i (h i) _ _
  | query q k ih =>
    rw [QProg.atMost_query] at h
    exact atMost_query.2 ⟨h.1, fun r => ih r (h.2 r) _ _⟩
  | gate U _ k ih => exact ih h _ _
  | measure b k ih => exact fun i => ih _ (h _) _ _
  | qquery x put _ k ih =>
    rw [QProg.atMost_qquery] at h
    have h2 := h.2
    simp only [QProg.touches_false, Bool.false_eq_true, ite_false] at h2
    have := (atMost_mapList (l := List.finRange d) (n := 0) fun w _ => hro (x w)).bind
      fun ys => ih h2 (fun w => ψ (put (ys.getD w.val 0) w)) c
    simpa [cl] using this

theorem cl_nonneg (ro : Query → Prog S (BitVec m)) (B : QProg S m d Bool) (ψ) {c : Rat} (hc : 0 ≤ c) :
    All (0 ≤ ·) (cl ro B ψ c) := by
  induction B generalizing ψ c with
  | pure a => exact Rat.mul_nonneg hc (Rat.mul_nonneg (b2r_range a).1 (qnorm_nonneg _))
  | unif j k ih => exact fun i => ih i _ hc
  | query q k ih => exact fun r => ih r _ hc
  | gate U _ k ih => exact ih _ hc
  | measure b k ih => exact fun i => ih _ _ (Rat.mul_nonneg (by decide) hc)
  | qquery x put _ k ih => exact all_bind.2 (all_of_forall (fun _ => ih _ hc) _)

theorem qsim_sim {S' S'' : Sig} (h : Handler S S' σ) (g : Handler S' S'' τ) (B : QProg S m d α) (s t) :
    ((B.simulate h (fun _ _ => none) s).simulate g (fun _ _ => none) t) =
      (B.simulate (comp h g) (fun _ _ => none) (s, t)).bind fun r => .pure ((r.1, r.2.1), r.2.2) := by
  induction B generalizing s t <;>
    simp [QProg.simulate, QProg.bind, QProg.bind_assoc, QProg.ofProg_bind, QProg.simulate_bind,
      QProg.simulate_ofProg, comp, *]

/-- Move the lazily sampled oracle into the state of the handler. -/
theorem wp_sim_move {h : Handler S (RO m) σ} {h' : Handler S Sig.empty τ} (e : σ → Cache m → τ)
    (hh : ∀ q s c G, wp (h q s) c (fun r => G (r.1.1, e r.1.2 r.2)) = (h' q (e s c)).expect G)
    (p : Prog S α) (s c) (f : α → Rat) :
    wp (p.simulate h s) c (fun r => f r.1.1) = (p.simulate h' (e s c)).expect fun r => f r.1 := by
  induction p generalizing s c with
  | pure a => rfl
  | unif n k ih => simp only [simulate_unif, wp_unif, expect_unif, ih]
  | query q k ih =>
    simp only [simulate_query, wp_bind, expect_bind, ih]
    exact hh q s c fun r => ((k r.1).simulate h' r.2).expect fun r => f r.1

end Faest

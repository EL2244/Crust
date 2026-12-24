import Faest.Proof.ProbWP
/-! A point of the oracle may be sampled before it is asked. -/
namespace Faest
open Prog
namespace Transfer
variable {m : Nat} {α : Type}

/-- Only the lookups of the cache matter for the output. -/
theorem wp_lookup_congr (p : Prog (RO m) α) (f : α → Rat) {c c' : Cache m}
    (h : ∀ q, c.lookup q = c'.lookup q) : wp p c (fun r => f r.1) = wp p c' fun r => f r.1 := by
  induction p generalizing c c' with
  | pure a => simp only [wp_pure]
  | unif n k ih => simp only [wp_unif]; exact avg_congr fun i => ih i h
  | query q k ih =>
    change wp ((ask (S := RO m) q).bind k) c _ = wp ((ask (S := RO m) q).bind k) c' _
    rw [wp_bind, wp_bind]
    cases hq : c.lookup q with
    | some a => rw [wp_ask_hit hq, wp_ask_hit ((h q).symm.trans hq)]; exact ih a h
    | none =>
      rw [wp_ask_miss hq, wp_ask_miss ((h q).symm.trans hq)]
      exact avg_congr fun a => ih a fun q' => by simp only [List.lookup_cons, h]

/-- A point may be sampled early. -/
theorem wp_early (p : Prog (RO m) α) (f : α → Rat) {x : Query} {c : Cache m} (hx : c.lookup x = none) :
    wp p c (fun r => f r.1) = avg fun b => wp p ((x, b) :: c) fun r => f r.1 := by
  induction p generalizing c with
  | pure a => simp only [wp_pure, avg_const]
  | unif n k ih => simp only [wp_unif]; rw [avg_comm]; exact avg_congr fun i => ih i hx
  | query q k ih =>
    change wp ((ask (S := RO m) q).bind k) c _ = avg fun b => wp ((ask (S := RO m) q).bind k) ((x, b) :: c) _
    simp only [wp_bind]
    by_cases e : q = x
    · subst e
      rw [wp_ask_miss hx]
      exact avg_congr fun b => by rw [wp_ask_hit (lookup_cons_self _ _ _)]
    cases hq : c.lookup q with
    | some a =>
      rw [wp_ask_hit hq, ih a hx]
      exact avg_congr fun b => by rw [wp_ask_hit ((lookup_cons_ne e _ _).trans hq)]
    | none =>
      simp only [wp_ask_miss hq, wp_ask_miss ((lookup_cons_ne e _ _).trans hq)]
      rw [avg_comm]
      refine avg_congr fun a => ?_
      rw [ih a ((lookup_cons_ne (Ne.symm e) _ _).trans hx)]
      refine avg_congr fun b => wp_lookup_congr _ _ fun y => ?_
      simp only [List.lookup_cons]
      grind

end Transfer
end Faest

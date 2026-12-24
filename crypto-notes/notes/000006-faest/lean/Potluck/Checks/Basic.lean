import Potluck.Spec.Sanity
import Faest.Proof.ProbWP
import Faest.Proof.ProbAtMost
/-! Programs without queries; from every cache to every fixed hash function. -/
namespace Faest.Checks
open Prog hiding pure bind
variable {m : Nat} {α β : Type} {S : Sig}

/-- The program makes no query, and its outputs satisfy `P`. -/
def Dice (P : α → Prop) : Prog S α → Prop
  | .pure a => P a
  | .unif _ k => ∀ i, Dice P (k i)
  | .query _ _ => False

abbrev NoQ (p : Prog S α) : Prop := Dice (fun _ => True) p

theorem Dice.bind {P : α → Prop} {Q : β → Prop} {p : Prog S α} {f : α → Prog S β} (h : Dice P p)
    (hf : ∀ a, P a → Dice Q (f a)) : Dice Q (p.bind f) := by
  induction p with
  | pure a => exact hf a h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k _ => exact False.elim h

theorem Dice.of_all {P : α → Prop} {p : Prog S α} (h : NoQ p) (hP : All P p) : Dice P p := by
  induction p with
  | pure a => exact hP
  | unif n k ih => exact fun i => ih i (h i) (hP i)
  | query q k _ => exact False.elim h

theorem noQ_bits (n : Nat) : NoQ (bits n : Prog S _) := fun _ => trivial
theorem noQ_random : NoQ (GF.random : Prog S (GF m)) := (noQ_bits _).bind fun _ _ => trivial
theorem noQ_vec {p : Prog S α} (h : NoQ p) : ∀ n, NoQ (vec p n)
  | 0 => trivial
  | n + 1 => (noQ_vec h n).bind fun _ _ => h.bind fun _ _ => trivial

theorem Dice.wp_eq {P : α → Prop} {p : Prog (RO m) α} (h : Dice P p) {c f x}
    (hf : ∀ a, P a → f (a, c) = x) : wp p c f = x := by
  induction p with
  | pure a => exact hf a h
  | unif n k ih => rw [wp_unif, avg_congr fun i => ih i (h i), avg_const]
  | query q k _ => exact False.elim h

theorem Dice.le_wp {P : α → Prop} {p : Prog (RO m) α} (h : Dice P p) {c f x}
    (hf : ∀ a, P a → x ≤ f (a, c)) : x ≤ wp p c f := by
  induction p with
  | pure a => exact hf a h
  | unif n k ih => rw [wp_unif]; exact le_avg fun i => ih i (h i)
  | query q k _ => exact False.elim h

/-- Every query that the program can make under `H`. -/
def asked (H : Query → BitVec m) : Prog (RO m) α → List Query
  | .pure _ => []
  | .unif n k => (List.finRange (n + 1)).flatMap fun i => asked H (k i)
  | .query q k => q :: asked H (k (H q))

theorem lookup_graph (H : Query → BitVec m) {l : List Query} {q} (h : q ∈ l) :
    (l.map fun q => (q, H q)).lookup q = some (H q) := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    rw [List.map_cons]
    by_cases e : q = x
    · rw [e, lookup_cons_self]
    · rw [lookup_cons_ne e]; exact ih ((List.mem_cons.1 h).resolve_left e)

theorem probWith_eq_wp (H : Query → BitVec m) (p : Prog (RO m) Bool) {l : List Query}
    (h : ∀ q ∈ asked H p, q ∈ l) :
    probWith H p = wp p (l.map fun q => (q, H q)) fun r => ind (r.1 = true) := by
  unfold probWith; rw [prob_eq]
  induction p with
  | pure a => rfl
  | unif n k ih =>
    rw [lift_unif, expect_unif, wp_unif]
    exact avg_congr fun i => ih i fun q hq => h q (List.mem_flatMap.2 ⟨i, List.mem_finRange i, hq⟩)
  | query q k ih =>
    show _ = wp ((ask (S := RO m) q).bind k) _ _
    rw [wp_bind, wp_ask_hit (lookup_graph H (h q List.mem_cons_self))]
    exact ih (H q) fun q' hq => h q' (List.mem_cons_of_mem _ hq)

theorem same_of_wp {p q : Prog (RO m) Bool}
    (h : ∀ c, wp p c (fun r => ind (r.1 = true)) = wp q c fun r => ind (r.1 = true)) : Same p q :=
  ⟨by rw [probROM_eq, probROM_eq, h], fun H => by
    rw [probWith_eq_wp H p (l := asked H p ++ asked H q) fun _ => List.mem_append_left _,
      probWith_eq_wp H q (l := asked H p ++ asked H q) fun _ => List.mem_append_right _, h]⟩

/-- Queries that the handler forwards leave its state alone. -/
theorem simulate_lift_fwd {σ : Type} {g : Query → Prog S (BitVec m)} {h : Handler S (RO m) σ} {s : σ}
    (hg : ∀ q, (g q).simulate h s = (ask (S := RO m) q).bind fun a => .pure (a, s)) (p : Prog (RO m) α) :
    (p.lift (S := RO m) g).simulate h s = p.bind fun a => .pure (a, s) := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [lift_unif, simulate_unif, unif_bind, ih]
  | query q k ih =>
    rw [lift_query, simulate_bind, hg]
    show Prog.query q _ = Prog.query q _
    congr 1; funext r; exact ih r

end Faest.Checks

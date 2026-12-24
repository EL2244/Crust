import Potluck.Spec.QuantumProbe
import Potluck.Quantum.Qubit
import Faest.QProof.QAtMost
/-! The one-qubit test as a pair of runs, and its total over disjoint blocks. -/
namespace Faest.Quantum
open Prog hiding pure bind
variable {m d : Nat} {α : Type}

abbrev dist2 (a b : QState d) : Rat := qnorm (qsub a b)
abbrev answer (H : Fn m) (x : Fin d → Query) (put : BitVec m → Fin d → Fin d) (a : QState d) : QState d :=
  fun w => a (put (H (x w)) w)

noncomputable def pair (B : Query → Bool) (H H' : Fn m) : QProg (RO m) m d Bool → QState d → QState d → Rat
  | .pure b, u, v => if b then 144 / 625 * dist2 u v else 0
  | .unif _ k, u, v => avg fun i => pair B H H' (k i) u v
  | .query q k, u, v => if B q then 9 / 25 * qnorm u + 16 / 25 * qnorm v else pair B H H' (k (H q)) u v
  | .gate U _ k, u, v => pair B H H' k (applyGate U u) (applyGate U v)
  | .measure b k, u, v => pair B H H' (k true) (cut b true u) (cut b true v) + pair B H H' (k false) (cut b false u) (cut b false v)
  | .qquery x put _ k, u, v => pair B H H' k (answer H x put u) (answer H' x put v)

theorem run_probe (B) (H : Fn m) (p : QProg (RO m) m d Bool) (ψ) (u v : QState d)
    (h0 : half false ψ = fun w => 3 / 5 * u w) (h1 : half true ψ = fun w => 4 / 5 * v w) :
    (probe B p).run H ψ b2r = pair B (fun q => H (route B false q)) (fun q => H (route B true q)) p u v := by
  induction p generalizing ψ u v with
  | pure b =>
    cases b
    · simp [probe, pair, QProg.run, b2r]
    · simp only [probe, pair, QProg.run, QProg.runK, b2r, ite_true, Bool.false_eq_true, ite_false, Rat.zero_mul, Rat.one_mul,
        Rat.add_zero, dist2, qnorm_eq]
      rw [sum_join, ← lsum_mul_left]
      refine lsum_congr fun w _ => ?_
      have a := congrFun h0 w; have b := congrFun h1 w
      simp only [half] at a b
      simp only [cut, qubit_join, reflect_join, a, b, qsub, Bool.false_eq_true, ite_false, ite_true]; grind
  | unif n k ih => exact avg_congr fun i => ih i ψ u v h0 h1
  | query q k ih =>
    simp only [probe, pair]
    split
    · simp only [QProg.run, QProg.runK, b2r, ite_true]; rw [qnorm_half, h0, h1, qnorm_smul, qnorm_smul]; grind
    · rename_i hq
      rw [show route B false q = q from ite_eq_right hq]; exact ih _ ψ u v h0 h1
  | gate U hU k ih => exact ih _ _ _ (by rw [half_onRest, h0, applyGate_smul]) (by rw [half_onRest, h1, applyGate_smul])
  | measure b k ih =>
    have e : ∀ s r, half s (cut (fun w => b (rest w)) r ψ) = cut b r (half s ψ) := fun s r => by
      funext w; simp [half, cut]
    have := fun r => ih r (cut (fun w => b (rest w)) r ψ) (cut b r u) (cut b r v) (by rw [e, h0, cut_smul]) (by rw [e, h1, cut_smul])
    rw [pair, ← this, ← this]; rfl
  | qquery x put hk k ih =>
    refine ih _ _ _ (funext fun w => ?_) (funext fun w => ?_)
    · simp only [half, qubit_join, rest_join]; exact congrFun h0 _
    · simp only [half, qubit_join, rest_join]; exact congrFun h1 _

theorem qinit_join (b) (v : Fin d) : qinit (d + d) (join b v) = if b then 0 else qinit d v := by
  have := v.isLt
  cases b <;> simp [qinit, join]; omega

theorem qnorm_qinit2 : qnorm (qinit (d + d)) = qnorm (qinit d) := by
  simp only [qnorm_eq]; rw [sum_join]
  exact lsum_congr fun v _ => by simp [qinit_join]

theorem run_probe0 (B) (H : Fn m) (p : QProg (RO m) m d Bool) :
    (QProg.gate reflect reflect_short (probe B p)).run H (qinit _) b2r =
      pair B (fun q => H (route B false q)) (fun q => H (route B true q)) p (qinit d) (qinit d) := by
  refine run_probe B H p _ _ _ (funext fun w => ?_) (funext fun w => ?_) <;>
    simp [half, reflect_join, qinit_join] <;> grind

theorem pair_within {L B} {p : QProg (RO m) m d Bool} (hp : p.Within L) {H H' G G' : Fn m}
    (h : ∀ q ∈ L, H q = G q) (h' : ∀ q ∈ L, H' q = G' q) (u v) : pair B H H' p u v = pair B G G' p u v := by
  induction p generalizing u v with
  | pure b => rfl
  | unif n k ih => exact avg_congr fun i => ih i (hp i) u v
  | query q k ih => simp only [pair, h q hp.1, ih _ (hp.2 _)]
  | gate U hU k ih => exact ih hp _ _
  | measure b k ih => simp only [pair, ih _ (hp _)]
  | qquery x put hk k ih =>
    simp only [pair, ih hp.2]; unfold answer; simp only [h _ (hp.1 _), h' _ (hp.1 _)]

theorem pair_ofProg {B} {p : Prog (RO m) α} (hp : p.AtMost B 0) (H H' : Fn m) (f) (u v : QState d) :
    pair B H H' ((QProg.ofProg p).bind f) u v = p.ev H fun a => pair B H H' (f a) u v := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact avg_congr fun i => ih i (hp i)
  | query q k ih =>
    obtain ⟨a, b⟩ := Prog.atMost_query.1 hp
    have hq : ¬ B q = true := fun h => by have := a h; omega
    simp only [QProg.ofProg, QProg.bind, pair, ite_eq_right hq] at b ⊢
    exact ih _ (b _)

theorem dist_gate {U : Fin d → Fin d → Rat} (h : ∀ ψ, qnorm (applyGate U ψ) ≤ qnorm ψ) (u v) :
    dist2 (applyGate U u) (applyGate U v) ≤ dist2 u v := by
  have e := applyGate_add U v (qsub u v)
  rw [qadd_qsub] at e
  have : qsub (applyGate U u) (applyGate U v) = applyGate U (qsub u v) := by
    rw [e]; funext w; simp only [qsub, qadd]; grind
  rw [dist2, this]; exact h _

theorem dist_cut (b) (u v : QState d) : dist2 (cut b true u) (cut b true v) + dist2 (cut b false u) (cut b false v) = dist2 u v := by
  simp only [dist2, qnorm_eq, ← lsum_add]
  exact lsum_congr fun w _ => by simp only [qsub, cut]; cases b w <;> simp <;> grind

theorem dist_answer {x : Fin d → Query} {put : BitVec m → Fin d → Fin d}
    (hk : ∀ y w, x (put y w) = x w ∧ put y (put y w) = w) (H : Fn m) (u v) :
    dist2 (answer H x put u) (answer H x put v) = dist2 u v := qnorm_put hk H (qsub u v)

theorem dist_self (u : QState d) : dist2 u u = 0 := by
  rw [dist2, qnorm_eq, ← lsum_zero (List.finRange d)]; exact lsum_congr fun w _ => by simp only [qsub]; grind

/-- The total query magnitude on `B`. -/
noncomputable def mass (B : Query → Bool) (H : Fn m) : QProg (RO m) m d Bool → QState d → Rat
  | .pure _, _ => 0
  | .unif _ k, u => avg fun i => mass B H (k i) u
  | .query q k, u => ind (B q = true) * qnorm u + mass B H (k (H q)) u
  | .gate U _ k, u => mass B H k (applyGate U u)
  | .measure b k, u => mass B H (k true) (cut b true u) + mass B H (k false) (cut b false u)
  | .qquery x put _ k, u => qnorm (cut (fun w => B (x w)) true u) + mass B H k (answer H x put u)

theorem mass_nonneg (B) (H : Fn m) (p : QProg (RO m) m d Bool) (u) : 0 ≤ mass B H p u := by
  induction p generalizing u with
  | pure b => exact Rat.le_refl
  | unif n k ih => exact avg_nonneg fun i => ih i u
  | query q k ih => exact Rat.add_nonneg (Rat.mul_nonneg (ind_nonneg _) (qnorm_nonneg _)) (ih _ _)
  | gate U hU k ih => exact ih _
  | measure b k ih => exact Rat.add_nonneg (ih _ _) (ih _ _)
  | qquery x put hk k ih => exact Rat.add_nonneg (qnorm_nonneg _) (ih _)

theorem untouched {T : Query → Bool} {x : Fin d → Query} (h : ¬ QProg.touches T x = true) (w) : T (x w) = false := by
  simp only [QProg.touches, List.any_eq_true, not_exists, not_and] at h
  simpa using h w (List.mem_finRange w)

theorem mass_sum {ι : Type} {l : List ι} {B : ι → Query → Bool} {T : Query → Bool}
    (hB : ∀ q, lsum l (fun i => ind (B i q = true)) ≤ ind (T q = true)) (H : Fn m) {p : QProg (RO m) m d Bool} {n}
    (hp : p.AtMost T T n) (u) : lsum l (fun i => mass (B i) H p u) ≤ n * qnorm u := by
  have step : ∀ (t : Bool) (n : Nat) (a b z : Rat), (t = true → 1 ≤ n) → a ≤ ind (t = true) * z →
      b ≤ (if t = true then n - 1 else n : Nat) * z → a + b ≤ n * z := by
    intro t n a b z h1 h2 h3
    cases t
    · rw [ind_false (by simp)] at h2; simp at h3; grind
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := h1 rfl; omega⟩
      rw [ind_true rfl] at h2; simp at h3 ⊢; grind
  induction p generalizing u n with
  | pure b => simp only [mass, lsum_zero]; exact Rat.mul_nonneg Rat.natCast_nonneg (qnorm_nonneg _)
  | unif n k ih => simp only [mass]; rw [← avg_lsum]; exact avg_le fun i => ih i (hp i) u
  | query q k ih =>
    obtain ⟨a, b⟩ := QProg.atMost_query.1 hp
    simp only [mass, lsum_add, lsum_mul_right]
    exact step _ _ _ _ _ a (Rat.mul_le_mul_of_nonneg_right (hB q) (qnorm_nonneg _)) (ih _ (b _) u)
  | gate U hU k ih => exact Rat.le_trans (ih hp _) (Rat.mul_le_mul_of_nonneg_left (hU u) Rat.natCast_nonneg)
  | measure b k ih =>
    simp only [mass, lsum_add]
    have := ih true (hp _) (cut b true u); have := ih false (hp _) (cut b false u)
    rw [← qnorm_cut b u]; grind
  | qquery x put hk k ih =>
    obtain ⟨a, b⟩ := QProg.atMost_qquery.1 hp
    simp only [mass, lsum_add]
    refine step _ _ _ _ _ a ?_ (by rw [← qnorm_put hk H u]; exact ih b _)
    simp only [qnorm_eq]; rw [lsum_comm, ← lsum_mul_left]
    refine lsum_mono fun w _ => Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (hB (x w))
      (ind_mono fun h => List.any_eq_true.2 ⟨w, List.mem_finRange w, h⟩)) (sq_pos _))
    rw [← lsum_mul_right]
    refine lsum_mono fun i _ => ?_
    by_cases h : B i (x w) = true
    · rw [ind_true h]; simp [cut, h]
    · rw [ind_false h]; simp [cut, h]

theorem dist_step {B : Query → Bool} {H G : Fn m} (hG : ∀ q, B q = false → G q = H q) {x : Fin d → Query} {put}
    (hk : ∀ y w, x (put y w) = x w ∧ put y (put y w) = w) (u v : QState d) {r : Rat} (hr : 0 ≤ r) :
    r * dist2 (answer G x put v) (answer H x put u) ≤
      (r + 1) * dist2 v u + r * (r + 1) * (4 * qnorm (cut (fun w => B (x w)) true u)) := by
  have h1 : dist2 (answer G x put u) (answer H x put u) ≤ 2 * qnorm (answer G x put (cut (fun w => B (x w)) true u))
      + 2 * qnorm (answer H x put (cut (fun w => B (x w)) true u)) := by
    simp only [dist2, qnorm_eq, ← lsum_mul_left, ← lsum_add]
    refine lsum_mono fun w _ => ?_
    simp only [qsub, answer, cut, (hk _ w).1]
    cases h : B (x w)
    · rw [hG _ h]; simp; grind
    · have := sq_pos (u (put (G (x w)) w) + u (put (H (x w)) w)); simp; grind
  rw [qnorm_put hk G, qnorm_put hk H] at h1
  have h2 : ∀ a b c : QState d, r * dist2 a c ≤ (r + 1) * dist2 a b + r * (r + 1) * dist2 b c := fun a b c => by
    simp only [dist2, qnorm_eq, ← lsum_mul_left, ← lsum_add]
    refine lsum_mono fun w _ => ?_
    have := sq_pos (a w - b w - r * (b w - c w)); simp only [qsub]; grind
  have h3 := h2 (answer G x put v) (answer G x put u) (answer H x put u)
  rw [dist_answer hk] at h3
  have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.mul_nonneg hr (show 0 ≤ r + 1 by grind))
  grind

theorem pair_le_mass {B T : Query → Bool} (hT : ∀ q, T q = false → B q = false) {H H0 H1 : Fn m}
    (h0 : ∀ q, B q = false → H0 q = H q) (h1 : ∀ q, B q = false → H1 q = H q) {c : Rat}
    {p : QProg (RO m) m d Bool} {n : Nat} (hp : p.AtMost T T n) (hc : 8 * ((n + 2) * (n + 2)) ≤ c) (u v w) :
    pair B H0 H1 p v w ≤ (n + 2) * (dist2 v u + dist2 w u) + c * mass B H p u := by
  have nn : ∀ (n : Nat) (u v w : QState d), 0 ≤ (n : Rat) * (dist2 v u + dist2 w u) := fun n u v w =>
    Rat.mul_nonneg Rat.natCast_nonneg (Rat.add_nonneg (qnorm_nonneg _) (qnorm_nonneg _))
  have c2 : 2 ≤ c := by have := sq_pos (n : Rat); have : (0 : Rat) ≤ n := Rat.natCast_nonneg; grind
  have c0 : 0 ≤ c := by grind
  induction p generalizing u v w n with
  | pure b =>
    have : dist2 v w ≤ 2 * (dist2 v u + dist2 w u) := by
      simp only [dist2, qnorm_eq, ← lsum_mul_left, ← lsum_add]
      exact lsum_mono fun i _ => by have := sq_pos (v i + w i - 2 * u i); simp only [qsub]; grind
    have := nn n u v w; have : 0 ≤ dist2 v w := qnorm_nonneg _
    simp only [pair, mass]; split <;> grind
  | unif j k ih =>
    simp only [pair, mass]
    rw [← avg_mul_left, ← avg_const (α := Fin (j + 1)) ((n + 2 : Rat) * _), ← avg_add]
    exact avg_mono fun i => ih i (hp i) hc u v w
  | query q k ih =>
    simp only [pair, mass]
    split <;> rename_i hq
    · have e : ∀ v, qnorm v ≤ 2 * dist2 v u + 2 * qnorm u := fun v => by
        simp only [dist2, qnorm_eq, ← lsum_mul_left, ← lsum_add]
        exact lsum_mono fun i _ => by have := sq_pos (v i - 2 * u i); simp only [qsub]; grind
      have := e v; have := e w; have := nn n u v w
      have : 0 ≤ dist2 v u := qnorm_nonneg _
      have : 0 ≤ dist2 w u := qnorm_nonneg _
      have := Rat.mul_le_mul_of_nonneg_right c2 (qnorm_nonneg u)
      have := Rat.mul_nonneg c0 (mass_nonneg B H (k (H q)) u)
      rw [ind_true hq]; clear ih e nn; grind
    · rw [ind_false hq, Rat.zero_mul, Rat.zero_add, h0 q (by simpa using hq)]
      exact ih _ (((QProg.atMost_query.1 hp).2 _).mono (by split <;> omega)) hc u v w
  | gate U hU k ih =>
    refine Rat.le_trans (ih hp hc (applyGate U u) _ _) (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_left ?_ ?_))
    · have := dist_gate hU v u; have := dist_gate hU w u; clear ih; grind
    · exact Rat.add_nonneg Rat.natCast_nonneg (by decide)
  | measure b k ih =>
    have a := ih true (hp _) hc (cut b true u) (cut b true v) (cut b true w)
    have a' := ih false (hp _) hc (cut b false u) (cut b false v) (cut b false w)
    simp only [pair, mass]; rw [← dist_cut b v, ← dist_cut b w]; clear ih nn; grind
  | qquery x put hk k ih =>
    obtain ⟨a, b⟩ := QProg.atMost_qquery.1 hp
    have z := qnorm_nonneg (cut (fun w => B (x w)) true u)
    simp only [pair, mass]
    by_cases ht : QProg.touches T x = true
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have := a ht; omega⟩
      rw [ite_eq_left ht] at b
      have j0 : (0 : Rat) ≤ j := Rat.natCast_nonneg
      rw [Rat.natCast_add] at hc ⊢
      have i := ih (n := j) b (by clear ih; grind) (answer H x put u) (answer H0 x put v) (answer H1 x put w)
      clear ih nn
      have s0 := dist_step h0 hk u v (r := j + 2) (by grind)
      have s1 := dist_step h1 hk u w (r := j + 2) (by grind)
      have := Rat.mul_le_mul_of_nonneg_right (show 8 * (((j : Rat) + 2) * (j + 3)) ≤ c by grind) z
      grind
    · rw [ite_eq_right ht] at b
      have e : ∀ G : Fn m, (∀ q, B q = false → G q = H q) → ∀ v, answer G x put v = answer H x put v :=
        fun G h v => funext fun i => by simp only [answer, h _ (hT _ (untouched ht i))]
      have i := ih b hc (answer H x put u) (answer H x put v) (answer H x put w)
      rw [dist_answer hk, dist_answer hk] at i
      rw [e H0 h0, e H1 h1]; have := Rat.mul_nonneg c0 z; clear ih nn e; grind

/-- Over disjoint blocks the test accepts with total weight at most `8 (n + 2)² n`. -/
theorem probe_sum {ι : Type} {l : List ι} {B : ι → Query → Bool} {T : Query → Bool}
    (hT : ∀ i q, T q = false → B i q = false) (hB : ∀ q, lsum l (fun i => ind (B i q = true)) ≤ ind (T q = true))
    (H : Fn m) {p : QProg (RO m) m d Bool} {n : Nat} (hp : p.AtMost T T n) :
    lsum l (fun i => (QProg.gate reflect reflect_short (probe (B i) p)).run H (qinit _) b2r) ≤ 8 * ((n + 2) * (n + 2)) * n := by
  have c0 : (0 : Rat) ≤ 8 * ((n + 2) * (n + 2)) := Rat.mul_nonneg (by decide) (sq_pos _)
  have h := Rat.le_trans (mass_sum hB H hp (qinit d)) (Rat.mul_le_mul_of_nonneg_left (qnorm_init_le d) Rat.natCast_nonneg)
  rw [Rat.mul_one] at h
  refine Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_left h c0)
  rw [← lsum_mul_left]
  refine lsum_mono fun i _ => ?_
  rw [run_probe0]
  refine Rat.le_trans (pair_le_mass (H := H) (hT i) (fun q h => by simp [route, h]) (fun q h => by simp [route, h])
    hp Rat.le_refl (qinit d) _ _) ?_
  rw [dist_self]; grind

end Faest.Quantum

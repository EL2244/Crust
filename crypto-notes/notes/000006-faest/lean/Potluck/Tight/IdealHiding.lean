import Potluck.Tight.Defs
/-! One-way to hiding for the tests: rerouting a query that is hard to guess changes little. -/
namespace Faest.Tight.Ideal
open Prog hiding pure bind
open Quantum
variable {C : Ctx} {m d : Nat} {α β : Type}

/-- The square roots of `a` and `b` differ by at most `c √e`. -/
def Near (a b c e : Rat) : Prop := Tri a b c e ∧ Tri b a c e

theorem Near.add {a b a' b' c e e'} (h : Near a b c e) (k : Near a' b' c e') : Near (a + a') (b + b') c (e + e') :=
  ⟨h.1.add k.1, h.2.add k.2⟩

theorem Near.ev (H : Fn m) (p : Prog (RO m) α) {f g e : α → Rat} {c} (h : ∀ a, Near (f a) (g a) c (e a)) :
    Near (p.ev H f) (p.ev H g) c (p.ev H e) := ⟨ev_tri H p fun a => (h a).1, ev_tri H p fun a => (h a).2⟩

theorem Near.mono {a b c e e'} (h : Near a b c e) (k : e ≤ e') : Near a b c e' :=
  have := Rat.mul_le_mul_of_nonneg_left k (sq_pos c)
  ⟨h.1.scale this, h.2.scale this⟩

theorem Near.step {a b z e} {n : Nat} (hn : 1 ≤ n) (h : Near a b 2 e) (k : Near b z (2 * (n - 1 : Nat) + 1) e) (he : 0 ≤ e) :
    Near a z (2 * n + 1) e := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at k
  have j0 : (0 : Rat) ≤ j := Rat.natCast_nonneg
  have p : (0 : Rat) < 2 * j + 1 := by grind
  rw [show (2 * ((j + 1 : Nat) : Rat) + 1) = 2 + (2 * j + 1) by rw [Rat.natCast_add]; grind]
  exact ⟨h.1.trans k.1 (by decide) p he, by rw [Rat.add_comm]; exact k.2.trans h.2 p (by decide) he⟩

theorem near_perm {K : QState d → Rat} (hK : QF K) {σ τ : Fin d → Fin d} {B : Fin d → Prop} (hσ : ∀ w, σ (σ w) = w)
    (hτ : ∀ w, τ (τ w) = w) (bσ : ∀ w, B (σ w) ↔ B w) (bτ : ∀ w, B (τ w) ↔ B w) (e : ∀ w, ¬ B w → σ w = τ w) (ψ : QState d) :
    Near (K fun w => ψ (σ w)) (K fun w => ψ (τ w)) 2 (lsum (List.finRange d) fun w => ind (B w) * (ψ w * ψ w)) := by
  have h : qnorm (qsub (fun w => ψ (σ w)) fun w => ψ (τ w)) ≤ 2 * 2 * lsum (List.finRange d) fun w => ind (B w) * (ψ w * ψ w) := by
    have a := lsum_invol hσ fun w => ind (B w) * (ψ w * ψ w)
    have b := lsum_invol hτ fun w => ind (B w) * (ψ w * ψ w)
    have four : ∀ {x y z : Rat}, x = z → y = z → 2 * 2 * z = 2 * x + 2 * y := by clear a b e bσ bτ hσ hτ; grind
    rw [four a b]
    simp only [qnorm_eq, ← lsum_mul_left, ← lsum_add, bσ, bτ, qsub]
    refine lsum_mono fun w _ => ?_
    by_cases hb : B w
    · rw [ind_true hb]; have := sq_pos (ψ (σ w) + ψ (τ w)); clear a b e bσ bτ hσ hτ four; grind
    · rw [ind_false hb, e w hb]; clear a b e bσ bτ hσ hτ four; grind
  exact ⟨(hK.close _ _).of_one h, (hK.close _ _).of_one (by rwa [qnorm_qsub_comm])⟩

abbrev Route := List Nat → Bool → Query → Query

def serve (pk : PK C.P) (ss : List (Session C)) (q : C.PreQ) (s : Live C) : Prog C.O (C.PreSig.R q × Live C) :=
  (oracles C pk ss q s).lift (S := C.O) fun x => ask (S := C.O) (prefixed false false x)

/-- `watch` with any routing. -/
def routed (pk : PK C.P) (ss : List (Session C)) (rt : Route) : QProg C.PreSig C.P.M d α → Live C → QProg C.O C.P.M (d + d) Bool
  | .pure _, _ => .gate reflect reflect_short (.measure qubit .pure)
  | .unif n k, s => .unif n fun i => routed pk ss rt (k i) s
  | .gate U h k, s => .gate (onRest U) (onRest_short h) (routed pk ss rt k s)
  | .measure b k, s => .measure (fun w => b (rest w)) fun r => routed pk ss rt (k r) s
  | .qquery x put h k, s => .qquery (fun w => rt s.used (qubit w) (x (rest w)))
      (fun y w => join (qubit w) (put ((s.prog.lookup (x (rest w))).getD y) (rest w)))
      (fun y w => by simp [h _ (rest w)]) (routed pk ss rt k s)
  | .query (.ro q) k, s => .query (rt s.used false q) fun y0 => .query (rt s.used true q) fun y1 =>
      let y (c : Bool) : C.Ans := (s.prog.lookup q).getD (if c then y1 else y0)
      if y false = y true then routed pk ss rt (k (y false)) s else .measure qubit fun c => routed pk ss rt (k (y c)) s
  | .query q k, s => (QProg.ofProg (serve pk ss q s)).bind fun r => routed pk ss rt (k r.1) r.2

theorem watch_eq (od pk cs) (p : QProg C.PreSig C.P.M d α) (s) :
    watch C od pk cs p s = routed pk (cs.map (·.ses)) (fun u => divert C od (pending C cs u)) p s := by
  induction p generalizing s with
  | query q k ih => cases q <;> simp only [watch, routed, ih, serve] <;> rfl
  | _ => simp only [watch, routed, *]

variable (H : Fn C.P.M) (pk : PK C.P) (ss : List (Session C))

noncomputable def V (rt : Route) (p : QProg C.PreSig C.P.M d α) (s : Live C) (ψ : QState (d + d)) : Rat :=
  (routed pk ss rt p s).run H ψ b2r

theorem V_QF (rt) (p : QProg C.PreSig C.P.M d α) (s) : QF (V H pk ss rt p s) := run_QF H _ b2r_range

def reply (rt : Route) (s : Live C) (q : Query) (c : Bool) : C.Ans := (s.prog.lookup q).getD (H (rt s.used c q))

def read (y : Bool → BitVec m) (K : BitVec m → QState (d + d) → Rat) (ψ : QState (d + d)) : Rat :=
  if y false = y true then K (y false) ψ else K (y true) (cut qubit true ψ) + K (y false) (cut qubit false ψ)

theorem read_range (y : Bool → BitVec m) {K : BitVec m → QState (d + d) → Rat} (h : ∀ y, QF (K y)) (ψ) :
    0 ≤ read y K ψ ∧ read y K ψ ≤ qnorm ψ := by
  unfold read; split
  · exact ⟨(h _).nonneg _, (h _).le _⟩
  · rw [← qnorm_cut qubit ψ]
    exact ⟨Rat.add_nonneg ((h _).nonneg _) ((h _).nonneg _),
      Rat.le_trans (Rat.add_le_add_right.2 ((h _).le _)) (Rat.add_le_add_left.2 ((h _).le _))⟩

def move (rt : Route) (s : Live C) (x : Fin d → Query) (put : C.Ans → Fin d → Fin d) (w : Fin (d + d)) : Fin (d + d) :=
  join (qubit w) (put (reply H rt s (x (rest w)) (qubit w)) (rest w))

section
variable (rt : Route) (s : Live C) (ψ : QState (d + d))
theorem V_pure (a : α) : V H pk ss rt (.pure a) s ψ = qnorm (cut qubit true (applyGate reflect ψ)) := by
  simp [V, routed, QProg.run, QProg.runK, b2r, Rat.add_zero]
theorem V_unif (n) (k : _ → QProg C.PreSig C.P.M d α) : V H pk ss rt (.unif n k) s ψ = avg fun i => V H pk ss rt (k i) s ψ := rfl
theorem V_measure (b) (k : _ → QProg C.PreSig C.P.M d α) : V H pk ss rt (.measure b k) s ψ =
    V H pk ss rt (k true) s (cut (fun w => b (rest w)) true ψ) + V H pk ss rt (k false) s (cut (fun w => b (rest w)) false ψ) := rfl
theorem V_qquery (x put h) (k : QProg C.PreSig C.P.M d α) :
    V H pk ss rt (.qquery x put h k) s ψ = V H pk ss rt k s fun w => ψ (move H rt s x put w) := rfl
theorem V_ro (q) (k : C.Ans → QProg C.PreSig C.P.M d α) :
    V H pk ss rt (.query (.ro q) k) s ψ = read (reply H rt s q) (fun y => V H pk ss rt (k y) s) ψ :=
  apply_ite (fun p : QProg C.O C.P.M (d + d) Bool => p.run H ψ b2r) (reply H rt s q false = reply H rt s q true)
    (routed pk ss rt (k (reply H rt s q false)) s)
    (.measure qubit fun c => routed pk ss rt (k ((s.prog.lookup q).getD (if c then H (rt s.used true q) else H (rt s.used false q)))) s)
theorem V_other {q : C.PreQ} (h : ¬ ∃ x, q = .ro x) (k : _ → QProg C.PreSig C.P.M d α) :
    V H pk ss rt (.query q k) s ψ = (serve pk ss q s).ev H fun r => V H pk ss rt (k r.1) r.2 ψ := by
  cases q with
  | ro x => exact (h ⟨x, rfl⟩).elim
  | _ => simp only [V, routed]; exact Sim.run_first ..
end

theorem hides (Ω : Prog C.O β) {rt : β → Route} {r0 : Route} {B : β → Query → Prop} {ε : Rat} (h0 : 0 ≤ ε)
    (same : ∀ ω q, ¬ B ω q → ∀ u c, rt ω u c q = r0 u c q) (tag : ∀ ω q, B ω q → q.tag = .H23)
    (rare : ∀ q, Ω.ev H (fun ω => ind (B ω q)) ≤ ε) {p : QProg C.PreSig C.P.M d α} {n : Nat}
    (hp : p.AtMost (Ctx.PreQ.isRO .H23) (·.tag = .H23) n) (s ψ) :
    Near (Ω.ev H fun ω => V H pk ss (rt ω) p s ψ) (V H pk ss r0 p s ψ) (2 * n + 1) (ε * qnorm ψ) := by
  have nn (ψ : QState (d + d)) := Rat.mul_nonneg h0 (qnorm_nonneg ψ)
  have rep {ω q} (h : ¬ B ω q) (s) : reply H (rt ω) s q = reply H r0 s q := funext fun c => by simp only [reply, same ω q h]
  induction p generalizing n s ψ with
  | pure a => simp only [V_pure, ev_const]; exact ⟨.refl (qnorm_nonneg _) (nn _), .refl (qnorm_nonneg _) (nn _)⟩
  | unif j k ih =>
    simp only [V_unif, ev_avg]; rw [← avg_const (α := Fin (j + 1)) (ε * _)]
    exact ⟨.avg fun i => (ih i (hp i) s ψ).1, .avg fun i => (ih i (hp i) s ψ).2⟩
  | gate U h k ih => exact (ih hp s _).mono (Rat.mul_le_mul_of_nonneg_left (onRest_short h ψ) h0)
  | measure b k ih =>
    simp only [V_measure, ev_add]; rw [← qnorm_cut (fun w => b (rest w)) ψ, Rat.mul_add]
    exact (ih _ (hp _) s _).add (ih _ (hp _) s _)
  | query q k ih =>
    obtain ⟨a, b⟩ := QProg.atMost_query.1 hp
    by_cases hq : ∃ x, q = .ro x
    case neg =>
      simp only [V_other H pk ss _ _ _ hq]; rw [ev_comm, ← ev_const H (serve pk ss q s) (ε * _)]
      exact .ev _ _ fun r => ih _ ((b _).mono (by split <;> omega)) _ _
    obtain ⟨q, rfl⟩ := hq
    have next {n : Nat} (b : ∀ y, (k y).AtMost (Ctx.PreQ.isRO .H23) (·.tag = .H23) n) :
        Near (Ω.ev H fun ω => read (reply H r0 s q) (fun y => V H pk ss (rt ω) (k y) s) ψ)
          (read (reply H r0 s q) (fun y => V H pk ss r0 (k y) s) ψ) (2 * n + 1) (ε * qnorm ψ) := by
      unfold read; split
      · exact ih _ (b _) _ _
      · rw [ev_add, ← qnorm_cut qubit ψ, Rat.mul_add]; exact (ih _ (b _) s _).add (ih _ (b _) s _)
    simp only [fun rt => V_ro H pk ss rt s ψ q k]
    by_cases ht : Ctx.PreQ.isRO (C := C) .H23 (.ro q) = true
    · rw [ite_eq_left ht] at b
      refine .step (a ht) (.mono ?_ (Rat.mul_le_mul_of_nonneg_right (rare q) (qnorm_nonneg ψ))) (next b) (nn _)
      rw [← ev_mul_right]
      refine .ev _ _ fun ω => ?_
      have R y := read_range y (fun y => V_QF H pk ss (rt ω) (k y) s) ψ
      by_cases hb : B ω q
      · rw [ind_true hb, Rat.one_mul]
        have t {x y z : Rat} (hx : 0 ≤ x ∧ x ≤ z) (hy : 0 ≤ y ∧ y ≤ z) : Tri x y 2 z :=
          .of_le (by clear R next ih b a rep nn rare same tag; grind) hy.1 (Rat.le_trans hx.1 hx.2)
        exact ⟨t (R _) (R _), t (R _) (R _)⟩
      · rw [rep hb, ind_false hb, Rat.zero_mul]; exact ⟨.refl (R _).1 Rat.le_refl, .refl (R _).1 Rat.le_refl⟩
    · rw [ite_eq_right ht] at b
      simp only [fun ω => rep (ω := ω) (q := q) fun h => ht (decide_eq_true (tag ω q h))]; exact next b
  | qquery x put h k ih =>
    obtain ⟨a, b⟩ := QProg.atMost_qquery.1 hp
    have inv (rt w) : move H rt s x put (move H rt s x put w) = w := by simp [move, h _ (rest w)]
    have inp (rt w) : x (rest (move H rt s x put w)) = x (rest w) := by simp [move, h _ (rest w)]
    have next := ih b s fun w => ψ (move H r0 s x put w)
    rw [qnorm_eq, lsum_invol (inv r0) fun w => ψ w * ψ w, ← qnorm_eq] at next
    simp only [V_qquery]
    by_cases ht : QProg.touches (fun q => decide (q.tag = .H23)) x = true
    · rw [ite_eq_left ht] at next
      refine .step (a ht) (.mono (.ev H Ω fun ω => near_perm (V_QF H pk ss (rt ω) k s) (B := fun w => B ω (x (rest w)))
        (inv (rt ω)) (inv r0) (fun w => by rw [inp]) (fun w => by rw [inp]) (fun w hb => by simp only [move, rep hb]) ψ) ?_) next (nn _)
      rw [ev_lsum, qnorm_eq, ← lsum_mul_left]
      exact lsum_mono fun w _ => by rw [ev_mul_right]; exact Rat.mul_le_mul_of_nonneg_right (rare _) (sq_pos _)
    · rw [ite_eq_right ht] at next
      have e (ω w) : move H (rt ω) s x put w = move H r0 s x put w := by
        simp only [move, rep (ω := ω) fun hb => of_decide_eq_false (untouched ht (rest w)) (tag ω _ hb)]
      simp only [e]; exact next

/-- A test that never reads its qubit never accepts. -/
theorem V_idle {rt : Route} (hr : ∀ u q, rt u true q = rt u false q) (p : QProg C.PreSig C.P.M d α) (s) {ψ : QState (d + d)}
    (h : half true ψ = fun v => 4 / 3 * half false ψ v) : V H pk ss rt p s ψ = 0 := by
  have rep (s q) : reply H rt s q true = reply H rt s q false := by simp only [reply, hr]
  induction p generalizing s ψ with
  | pure a =>
    rw [V_pure, qnorm_eq, sum_join, ← lsum_zero (List.finRange d)]
    refine lsum_congr fun v _ => ?_
    have := congrFun h v
    simp only [half] at this
    simp [cut, reflect_join, this]; clear h rep hr; grind
  | unif j k ih => simp only [V_unif, ih _ _ h, avg_const]
  | gate U _ k ih => exact ih s (by rw [half_onRest, half_onRest, h, applyGate_smul])
  | measure b k ih =>
    have e (c r) : half c (cut (fun w => b (rest w)) r ψ) = cut b r (half c ψ) := funext fun v => by simp [half, cut]
    rw [V_measure, ih _ _ (by rw [e, e, h, cut_smul]), ih _ _ (by rw [e, e, h, cut_smul]), Rat.add_zero]
  | query q k ih =>
    by_cases hq : ∃ x, q = .ro x
    · obtain ⟨q, rfl⟩ := hq
      rw [V_ro H pk ss rt s ψ q k, read, ite_eq_left (rep s q).symm]; exact ih _ _ h
    · simp only [V_other H pk ss _ _ _ hq, ih _ _ h, ev_const]
  | qquery x put _ k ih =>
    rw [V_qquery]
    exact ih s (funext fun v => by simp only [half, move, qubit_join, rest_join, rep]; exact congrFun h _)

end Faest.Tight.Ideal

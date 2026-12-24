import Quantum.Phases.Proof.Base
import Quantum.Weak.Proof.LuckTwo
/-! # Phases: when the run with the bit equals the run with no phases, and how a phase with one host keeps the gap -/
noncomputable section
namespace Quantum.Phases
open Classical Common Matrix Puncture
open Textbook (M M_op M_shift)
open scoped ENNReal
variable {Q G α β σ ε : Type} {R : Q → Type} {RG : G → Type} {S : Regs}
variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V)
  (cut touch : Q → Prop)

theorem read_leaf (u v : S.Basis → ℂ) :
    ∑ o : Fin 2, Textbook.ind (· = true) (decide (o = 1)) * M (readBit o *ᵥ pair u v) = M (u - v) * .ofReal (1 / 4) := by
  rw [Fin.sum_univ_two]; simp [Textbook.ind, read_pair]
theorem M_sub_ops {m : ℕ} {op : Fin (m + 1) → Matrix S.Basis S.Basis ℂ} (h : ∑ i, (op i)ᴴ * op i = 1) (u v : S.Basis → ℂ) :
    ∑ o, M (op o *ᵥ u - op o *ᵥ v) = M (u - v) := by
  simp only [← mulVec_sub]; exact M_op h _

/-- With the same hosts in the phases that can be reached, no quit, and fewer cuts than phases left, the phased run is
the run with the bit. -/
theorem phased_dual (h : Bool → (x : Q) → σ → Prog G RG (R x × σ)) (halt : σ → Q → Prop) (ans : ℕ → Bool → (x : Q) → σ → Prog G RG (R x × σ))
    (halts : ℕ → σ → Q → Prop) (P : ℕ) (ha : ∀ m ≤ P, ans m = h) (hl : ∀ m ≤ P, halts m = halt) {t : Tree S Q R α} :
    ∀ {fr : Bool} {F n : ℕ}, Tree.Cuts cut touch t fr F → n + F ≤ P → ∀ s ψ e,
      fm (S := twin S) E val (phased ans halts cut touch (fun _ => False) P t s n fr) (Textbook.ind (· = true)) ψ e =
        fm (S := twin S) E val (dual h halt t s) (Textbook.ind (· = true)) ψ e := by
  induction t with
  | ret a => intro fr F n _ _ s ψ e; rfl
  | draw p k ih =>
    intro fr F n hc hn s ψ e
    simp only [phased, dual, fm_draw]
    refine tsum_congr fun b => ?_
    by_cases hb : p b = 0
    · simp [hb]
    · rw [ih b (hc b ((PMF.mem_support_iff p b).2 hb)) hn]
  | ask x k ih =>
    intro fr F n hc hn s ψ e
    rw [phased, dual, hl n (by omega), ha n (by omega)]
    by_cases c : cut x ∧ fr = true
    · have hc' := hc; simp only [Tree.Cuts, if_pos c] at hc'
      have np : ¬ (cut x ∧ fr = true ∧ n = P) := fun w => by omega
      rw [if_neg np, if_neg not_false]
      by_cases hh : halt s x
      · rw [if_pos hh, if_pos hh]
      · rw [if_neg hh, if_neg hh, fm_after, fm_after]
        refine tsum_congr fun r => ?_
        simp only [if_pos c]
        rw [ih r.1.1 (hc'.2 r.1.1) (by omega)]
    · have hc' := hc; simp only [Tree.Cuts, if_neg c] at hc'
      have np : ¬ (cut x ∧ fr = true ∧ n = P) := fun w => c ⟨w.1, w.2.1⟩
      rw [if_neg np, if_neg not_false]
      by_cases hh : halt s x
      · rw [if_pos hh, if_pos hh]
      · rw [if_neg hh, if_neg hh, fm_after, fm_after]
        refine tsum_congr fun r => ?_
        simp only [if_neg c]
        rw [ih r.1.1 (hc' r.1.1) hn]
  | act m op k ih =>
    intro fr F n hc hn s ψ e
    simp only [phased, dual, fm_act]
    exact Finset.sum_congr rfl fun o _ => ih o (hc o) hn s _ e
  | layer l f k ih =>
    intro fr F n hc hn s ψ e
    simp only [phased, dual, fm_layer]
    rw [ha n (by omega)]
    exact ih hc hn s _ e

/-- A phase in which both halves have one host and no call reads the bit keeps the gap of its start until it is read. -/
theorem one_host (ans : ℕ → Bool → (x : Q) → σ → Prog G RG (R x × σ)) (halt : ℕ → σ → Q → Prop) (P : ℕ)
    (hP : ans P false = ans P true) (hh : ∀ s x, ¬ halt P s x) {t : Tree S Q R α} {o ok q d n} (ht : t.Caps o ok q d n) :
    ∀ fr s u v e, fm (S := twin S) E val (phased ans halt cut touch (fun _ => False) P t s P fr) (Textbook.ind (· = true))
      (pair u v) e = M (u - v) * .ofReal (1 / 4) := by
  induction t generalizing q d n with
  | ret a =>
    intro fr s u v e
    rw [phased]
    simp only [fm_act, fm_ret]
    exact read_leaf u v
  | draw p k ih =>
    intro fr s u v e
    rw [phased, fm_draw]
    rw [show ∑' b, p b * fm (S := twin S) E val (phased ans halt cut touch (fun _ => False) P (k b) s P fr) (Textbook.ind (· = true)) (pair u v) e
        = ∑' b, p b * (M (u - v) * .ofReal (1 / 4)) from tsum_congr fun b => by
          by_cases hb : p b = 0
          · simp [hb]
          · rw [ih b (ht b ((PMF.mem_support_iff p b).2 hb))]]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | ask x k ih =>
    intro fr s u v e
    rw [phased]
    by_cases c : cut x ∧ fr = true ∧ P = P
    · rw [if_pos c]; simp only [fm_act, fm_ret]; exact read_leaf u v
    · rw [if_neg c, if_neg not_false, if_neg (hh s x), fm_after]
      rw [show ∑' r, lawWith E (ans P false x s) e r * fm (S := twin S) E val (phased ans halt cut touch (fun _ => False) P (k r.1.1) r.1.2
          (if cut x ∧ fr = true then P + 1 else P) (if cut x ∧ fr = true then false else fr || decide (touch x))) (Textbook.ind (· = true)) (pair u v) r.2
          = ∑' r, lawWith E (ans P false x s) e r * (M (u - v) * .ofReal (1 / 4)) from tsum_congr fun r => by
            have nc : ¬ (cut x ∧ fr = true) := fun w => c ⟨w.1, w.2, rfl⟩
            simp only [if_neg nc]
            rw [ih r.1.1 (ht.2 r.1.1)]]
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | act m op k ih =>
    intro fr s u v e
    rw [phased, fm_act]
    have w (o) : Unrolled.widen apart (op o) *ᵥ pair u v = pair (op o *ᵥ u) (op o *ᵥ v) := widen_pair (m := m) (op o) u v
    simp only [w, fun o => ih o (ht.2 o), ← Finset.sum_mul, M_sub_ops ht.1]
  | layer l f k ih =>
    intro fr s u v e
    rw [phased, fm_layer, shift_pair]
    rw [ih ht.2.2.2]
    congr 1
    have w : (fun x => val e (Prod.fst <$> Prog.serve (ans P (tag x false).2) (f (tag x false).1) s)) =
        (fun x => val e (Prod.fst <$> Prog.serve (ans P (tag x true).2) (f (tag x true).1) s)) := by
      funext x; show val e (Prod.fst <$> Prog.serve (ans P false) (f x) s) = val e (Prod.fst <$> Prog.serve (ans P true) (f x) s); rw [hP]
    rw [w]
    rw [show ∀ (g : S.X → S.V), shift l g u - shift l g v = shift l g (u - v) from fun g => rfl]
    exact M_shift l _ (u - v)

/-- A run that reads the bit at the end of phase P equals a run whose phase P + 1 has one host and no reading call. -/
theorem next_phase (ans ans' : ℕ → Bool → (x : Q) → σ → Prog G RG (R x × σ)) (halt halt' : ℕ → σ → Q → Prop) (P : ℕ)
    (ha : ∀ n < P + 1, ans' n = ans n) (hl : ∀ n < P + 1, halt' n = halt n) (hP : ans' (P + 1) false = ans' (P + 1) true)
    (hh : ∀ s x, ¬ halt' (P + 1) s x) {t : Tree S Q R α} {o ok q d n} (ht : t.Caps o ok q d n) :
    ∀ m < P + 1, ∀ fr s u v e,
      fm (S := twin S) E val (phased ans halt cut touch (fun _ => False) P t s m fr) (Textbook.ind (· = true)) (pair u v) e =
      fm (S := twin S) E val (phased ans' halt' cut touch (fun _ => False) (P + 1) t s m fr) (Textbook.ind (· = true)) (pair u v) e := by
  induction t generalizing q d n with
  | ret a => intro m _ fr s u v e; rfl
  | draw p k ih =>
    intro m hm fr s u v e
    simp only [phased, fm_draw]
    refine tsum_congr fun b => ?_
    by_cases hb : p b = 0
    · simp [hb]
    · rw [ih b (ht b ((PMF.mem_support_iff p b).2 hb)) m hm]
  | ask x k ih =>
    intro m hm fr s u v e
    rw [phased, phased, ha m hm, hl m hm]
    have np : ¬ (cut x ∧ fr = true ∧ m = P + 1) := fun w => by omega
    rw [if_neg np, if_neg not_false, if_neg not_false]
    by_cases c : cut x ∧ fr = true ∧ m = P
    · rw [if_pos c]
      by_cases hh' : halt P s x
      · rw [← c.2.2] at hh'; rw [if_pos hh']
      · rw [← c.2.2] at hh'; rw [if_neg hh', fm_after]
        have cc : cut x ∧ fr = true := ⟨c.1, c.2.1⟩
        simp only [if_pos cc, c.2.2]
        rw [show ∑' r, lawWith E (ans P false x s) e r * fm (S := twin S) E val (phased ans' halt' cut touch (fun _ => False) (P + 1)
            (k r.1.1) r.1.2 (P + 1) false) (Textbook.ind (· = true)) (pair u v) r.2 = ∑' r, lawWith E (ans P false x s) e r * (M (u - v) * .ofReal (1 / 4))
            from tsum_congr fun r => by rw [one_host E val cut touch ans' halt' (P + 1) hP hh (ht.2 r.1.1)]]
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        simp only [fm_act, fm_ret]; exact read_leaf u v
    · rw [if_neg c]
      by_cases hh' : halt m s x
      · rw [if_pos hh', if_pos hh']
      · rw [if_neg hh', if_neg hh', fm_after, fm_after]
        refine tsum_congr fun r => ?_
        by_cases cc : cut x ∧ fr = true
        · have : m + 1 < P + 1 := by have : m ≠ P := fun w => c ⟨cc.1, cc.2, w⟩; omega
          simp only [if_pos cc]; rw [ih r.1.1 (ht.2 r.1.1) (m + 1) this]
        · simp only [if_neg cc]; rw [ih r.1.1 (ht.2 r.1.1) m hm]
  | act m' op k ih =>
    intro m hm fr s u v e
    rw [phased, phased, fm_act, fm_act]
    have w (o) : Unrolled.widen apart (op o) *ᵥ pair u v = pair (op o *ᵥ u) (op o *ᵥ v) := widen_pair (m := m') (op o) u v
    simp only [w]
    exact Finset.sum_congr rfl fun o _ => ih o (ht.2 o) m hm fr s _ _ e
  | layer l f k ih =>
    intro m hm fr s u v e
    rw [phased, phased, fm_layer, fm_layer, shift_pair, shift_pair, ha m hm]
    exact ih ht.2.2.2 m hm true s _ _ e

theorem bind_leaves' {Q β γ : Type} {R : Q → Type} {P : β → Prop} {p : Prog Q R β} (hp : Leaves P p) {f f' : β → Prog Q R γ}
    (h : ∀ b, P b → f b = f' b) : p.bind f = p.bind f' := by
  induction p with
  | ret a => exact h a hp
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b (hp b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (hp b))
theorem serve_dead {dead : σ → Prop} {h h' : (x : Q) → σ → Prog G RG (R x × σ)} (hh : ∀ x s, dead s → h x s = h' x s)
    (keep : ∀ x s, dead s → Leaves (fun r => dead r.2) (h x s)) (p : Prog Q R β) :
    ∀ s, dead s → p.serve h s = p.serve h' s := by
  induction p with
  | ret a => intro s _; rfl
  | draw p k ih => intro s d; exact congrArg (Prog.draw p) (funext fun b => ih b s d)
  | ask x k ih =>
    intro s d
    simp only [Prog.serve]
    rw [← hh x s d]
    exact bind_leaves' (keep x s d) fun r hr => ih r.1 r.2 hr
/-- On states where the two hosts agree, equal halves stay equal. -/
theorem gap_zero {h : Bool → (x : Q) → σ → Prog G RG (R x × σ)} (halt : σ → Q → Prop) {I : σ → Prop}
    (ag : ∀ x s, I s → h false x s = h true x s) (keep : ∀ x s, I s → Leaves (fun r => I r.2) (h false x s)) (t : Tree S Q R α) :
    ∀ s u e, I s → gap E val h halt t s u u e = 0 := by
  have z (u : S.Basis → ℂ) : M (u - u) = 0 := by simp [M, mass]
  induction t with
  | ret a => intro s u e _; exact z u
  | draw p k ih => intro s u e i; simp [gap, ih _ s u e i]
  | ask x k ih =>
    intro s u e i
    rw [gap]; split_ifs
    · exact z u
    · refine ENNReal.tsum_eq_zero.2 fun r => ?_
      by_cases hr : lawWith E (h false x s) e r = 0
      · rw [hr, zero_mul]
      · rw [ih r.1.1 r.1.2 u r.2 (Weak.of_leaves' (keep x s i) E e r hr), mul_zero]
  | act m op k ih => intro s u e i; simp [gap, ih _ s _ e i]
  | layer l f k ih =>
    intro s u e i
    rw [gap, show adds val (h true) f s e = adds val (h false) f s e from funext fun x => by
      simp only [adds, serve_dead ag keep (f x) s i]]
    exact ih s _ e i
section swap
variable (ansV ansW : ℕ → Bool → (x : Q) → σ → Prog G RG (R x × σ)) (haltV haltW : ℕ → σ → Q → Prop) (P : ℕ)
  (quit : Q → Prop) (dead : σ → Prop)
/-- Lemma A: once the last phase has begun, no call quits before the bit is read. -/
theorem no_quit (ans : ℕ → Bool → (x : Q) → σ → Prog G RG (R x × σ)) (halt : ℕ → σ → Q → Prop) (hq : ∀ x, quit x → cut x)
    (t : Tree S Q R α) : ∀ s ψ e, fm (S := twin S) E val (phased ans halt cut touch (fun _ => False) P t s P true) (Textbook.ind (· = true)) ψ e =
      fm (S := twin S) E val (phased ans halt cut touch quit P t s P true) (Textbook.ind (· = true)) ψ e := by
  induction t with
  | ret a => intro s ψ e; rfl
  | draw p k ih => intro s ψ e; simp only [phased, fm_draw, ih]
  | ask x k ih =>
    intro s ψ e
    rw [phased, phased]
    by_cases c : cut x
    · rw [if_pos ⟨c, rfl, rfl⟩, if_pos ⟨c, rfl, rfl⟩]
    · have nq : ¬ quit x := fun w => c (hq x w)
      have nc : ¬ (cut x ∧ true = true ∧ P = P) := fun w => c w.1
      rw [if_neg nc, if_neg nc, if_neg not_false, if_neg nq]
      by_cases hh : halt P s x
      · rw [if_pos hh, if_pos hh]
      · rw [if_neg hh, if_neg hh, fm_after, fm_after]
        refine tsum_congr fun r => ?_
        have : ¬ (cut x ∧ True) := fun w => c w.1
        simp only [Bool.true_or, if_neg this]
        rw [ih]
  | act m op k ih => intro s ψ e; simp only [phased, fm_act, ih]
  | layer l f k ih => intro s ψ e; simp only [phased, fm_layer, ih]
variable {quit dead}
/-- Lemma B: after e is dead, the runs with and without e on agree. -/
theorem dead_same (q : Q → Prop) (e2 : ∀ n b s x, dead s → ansV n b x s = ansW n b x s) (e2' : ∀ n s x, dead s → (haltV n s x ↔ haltW n s x))
    (e3 : ∀ n b x s, dead s → Leaves (fun r => dead r.2) (ansV n b x s)) (t : Tree S Q R α) :
    ∀ s n fr ψ e, dead s → fm (S := twin S) E val (phased ansV haltV cut touch q P t s n fr) (Textbook.ind (· = true)) ψ e =
      fm (S := twin S) E val (phased ansW haltW cut touch q P t s n fr) (Textbook.ind (· = true)) ψ e := by
  induction t with
  | ret a => intro s n fr ψ e _; rfl
  | draw p k ih => intro s n fr ψ e d; simp only [phased, fm_draw]; exact tsum_congr fun b => by rw [ih b s n fr ψ e d]
  | ask x k ih =>
    intro s n fr ψ e d
    rw [phased, phased]
    by_cases c1 : cut x ∧ fr = true ∧ n = P
    · rw [if_pos c1, if_pos c1]
    rw [if_neg c1, if_neg c1]
    by_cases c2 : q x
    · rw [if_pos c2, if_pos c2]
    rw [if_neg c2, if_neg c2]
    by_cases c3 : haltV n s x
    · rw [if_pos c3, if_pos ((e2' n s x d).1 c3)]
    rw [if_neg c3, if_neg (fun w => c3 ((e2' n s x d).2 w)), ← e2 n false s x d, fm_after, fm_after]
    refine tsum_congr fun r => ?_
    by_cases hr : lawWith E (ansV n false x s) e r = 0
    · simp [hr]
    · rw [ih r.1.1 r.1.2 _ _ ψ r.2 (Weak.of_leaves' (e3 n false x s d) E e r hr)]
  | act m op k ih => intro s n fr ψ e d; simp only [phased, fm_act]; exact Finset.sum_congr rfl fun o _ => ih o s n fr _ e d
  | layer l f k ih =>
    intro s n fr ψ e d
    rw [phased, phased, fm_layer, fm_layer]
    have : (fun xb : S.X × Bool => val e (Prod.fst <$> (f xb.1).serve (ansV n xb.2) s)) =
        (fun xb => val e (Prod.fst <$> (f xb.1).serve (ansW n xb.2) s)) := by
      funext xb
      congr 2
      exact serve_dead (fun x s d => e2 n xb.2 s x d) (fun x s d => e3 n xb.2 x s d) (f xb.1) s d
    rw [this]
    exact ih s n true _ e d
/-- For the run with e on and with e off in phase P, quitting at the exposure of e changes both by the same amount. -/
theorem swap_quit (hq : ∀ x, quit x → cut x) (e1 : ∀ n, n ≠ P → ansV n = ansW n ∧ haltV n = haltW n)
    (e2 : ∀ n b s x, dead s → ansV n b x s = ansW n b x s) (e2' : ∀ n s x, dead s → (haltV n s x ↔ haltW n s x))
    (e3 : ∀ n b x s, dead s → Leaves (fun r => dead r.2) (ansV n b x s))
    (e4 : ∀ n s x, quit x → Leaves (fun r => dead r.2) (ansV n false x s))
    (e4' : ∀ n s x, cut x → ansV n false x s = ansW n false x s)
    (e5 : ∀ s x, haltV P s x ∨ haltW P s x → touch x)
    (e6 : ∀ s x, ¬ haltV P s x → ¬ haltW P s x → ansV P false x s = ansW P false x s)
    (e7 : ∀ n s x, quit x → ¬ haltV n s x ∧ ¬ haltW n s x) (t : Tree S Q R α) :
    ∀ s n fr ψ e, n < P ∨ (n = P ∧ fr = false) →
      let X (a : ℕ → Bool → (x : Q) → σ → Prog G RG (R x × σ)) (hl : ℕ → σ → Q → Prop) (q : Q → Prop) :=
        fm (S := twin S) E val (phased a hl cut touch q P t s n fr) (Textbook.ind (· = true)) ψ e
      X ansV haltV (fun _ => False) + X ansW haltW quit = X ansW haltW (fun _ => False) + X ansV haltV quit := by
  have A (a hl) (t : Tree S Q R α) (s : σ) (ψ e) := no_quit E val cut touch P quit a hl hq t s ψ e
  have B (q) (t : Tree S Q R α) (s n fr ψ e) (d : dead s) := dead_same E val cut touch ansV ansW haltV haltW P q e2 e2' e3 t s n fr ψ e d
  induction t with
  | ret a => intro s n fr ψ e _; rfl
  | draw p k ih =>
    intro s n fr ψ e hn
    simp only [phased, fm_draw, ← ENNReal.tsum_add]
    exact tsum_congr fun b => by rw [← mul_add, ← mul_add, ih b s n fr ψ e hn]
  | ask x k ih =>
    intro s n fr ψ e hn
    simp only [phased]
    have nr : ¬ (cut x ∧ fr = true ∧ n = P) := fun w => by rcases hn with h | h <;> simp_all
    rw [if_neg nr, if_neg nr, if_neg nr, if_neg nr, if_neg not_false, if_neg not_false]
    by_cases qx : quit x
    · have cx := hq x qx
      rw [if_pos qx, if_pos qx]
      simp only [fm_ret, Textbook.ind, Bool.false_eq_true, if_false, zero_mul, add_zero]
      rw [if_neg (e7 n s x qx).1, if_neg (e7 n s x qx).2, ← e4' n s x cx, fm_after, fm_after]
      refine tsum_congr fun r => ?_
      by_cases hr : lawWith E (ansV n false x s) e r = 0
      · simp [hr]
      · rw [B _ _ r.1.2 _ _ ψ r.2 (Weak.of_leaves' (e4 n s x qx) E e r hr)]
    rw [if_neg qx, if_neg qx]
    rcases hn with hlt | ⟨rfl, rfl⟩
    · obtain ⟨ea, eh⟩ := e1 n hlt.ne
      rw [ea, eh]
      by_cases hx : haltW n s x
      · rw [if_pos hx, if_pos hx, if_pos hx, if_pos hx]
      rw [if_neg hx, if_neg hx, if_neg hx, if_neg hx]
      simp only [fm_after, ← ENNReal.tsum_add]
      refine tsum_congr fun r => ?_
      rw [← mul_add, ← mul_add]
      congr 1
      by_cases cc : cut x ∧ fr = true
      · simp only [if_pos cc]
        have : n + 1 < P ∨ (n + 1 = P ∧ false = false) := by
          rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with h | h
          exacts [.inl h, .inr ⟨h, rfl⟩]
        exact ih r.1.1 r.1.2 (n + 1) false ψ r.2 this
      · simp only [if_neg cc]
        exact ih r.1.1 r.1.2 n _ ψ r.2 (.inl hlt)
    · by_cases h1 : haltV n s x <;> by_cases h2 : haltW n s x
      · rw [if_pos h1, if_pos h2, if_pos h1, if_pos h2]
      · rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2, fm_after, fm_after]
        have tx := e5 s x (.inl h1)
        have nc : ¬ (cut x ∧ false = true) := fun w => by simp at w
        simp only [if_neg nc, Bool.false_or, decide_eq_true tx]
        rw [show ∑' r, lawWith E (ansW n false x s) e r * fm (S := twin S) E val (phased ansW haltW cut touch quit n (k r.1.1) r.1.2 n true)
            (Textbook.ind (· = true)) ψ r.2 = ∑' r, lawWith E (ansW n false x s) e r * fm (S := twin S) E val (phased ansW haltW cut touch
            (fun _ => False) n (k r.1.1) r.1.2 n true) (Textbook.ind (· = true)) ψ r.2 from tsum_congr fun r => by rw [A]]
        rw [add_comm]
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, fm_after, fm_after]
        have tx := e5 s x (.inr h2)
        have nc : ¬ (cut x ∧ false = true) := fun w => by simp at w
        simp only [if_neg nc, Bool.false_or, decide_eq_true tx]
        rw [show ∑' r, lawWith E (ansV n false x s) e r * fm (S := twin S) E val (phased ansV haltV cut touch quit n (k r.1.1) r.1.2 n true)
            (Textbook.ind (· = true)) ψ r.2 = ∑' r, lawWith E (ansV n false x s) e r * fm (S := twin S) E val (phased ansV haltV cut touch
            (fun _ => False) n (k r.1.1) r.1.2 n true) (Textbook.ind (· = true)) ψ r.2 from tsum_congr fun r => by rw [A]]
        rw [add_comm]
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, ← e6 s x h1 h2]
        simp only [fm_after, ← ENNReal.tsum_add]
        refine tsum_congr fun r => ?_
        rw [← mul_add, ← mul_add]
        congr 1
        have nc : ¬ (cut x ∧ false = true) := fun w => by simp at w
        simp only [if_neg nc, Bool.false_or]
        by_cases tx : touch x
        · simp only [decide_eq_true tx]
          rw [← A ansV haltV, ← A ansW haltW, add_comm]
        · simp only [decide_eq_false tx]
          exact ih r.1.1 r.1.2 n false ψ r.2 (.inr ⟨rfl, rfl⟩)
  | act m op k ih =>
    intro s n fr ψ e hn
    simp only [phased, fm_act, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun o _ => ih o s n fr _ e hn
  | layer l f k ih =>
    intro s n fr ψ e hn
    simp only [phased, fm_layer]
    rcases hn with h | ⟨rfl, -⟩
    · rw [(e1 n h.ne).1]
      exact ih s n true _ e (.inl h)
    · rw [A ansV haltV k s _ e, A ansW haltW k s _ e, add_comm]
end swap
end Quantum.Phases

import OracleKit.Views
/-! The commitment of K3. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]

namespace Prog
variable {q : Cfg X Y M C n T → Op X Y M C n T → Prop}
/-- Open steps leave Cl, Rel and the budget of the coined Closes as they are. -/
theorem open_next {o : Op X Y M C n T} (h : o.Open) (c : Cfg X Y M C n T) (e : o.Out) :
    (c.next o e).cl = c.cl ∧ (c.next o e).rel = c.rel ∧ (c.next o e).coined = c.coined := by
  cases o with
  | coin => exact ⟨by simp [Cfg.next, h.1], rfl, by simp [Cfg.next, h.2]⟩
  | close | release | call => exact h.elim
  | _ => exact ⟨rfl, rfl, rfl⟩
theorem open_kraus {o : Op X Y M C n T} (h : o.Open) (e : o.Out) (H H' G : X → Y) (v) : o.kraus H H' e v = o.kraus H G e v := by
  cases o <;> first | rfl | exact h.elim | (cases e <;> rfl)
theorem all_andThen_open {K : Prog X Y M C n T} (R : Finset X → Finset X → ℝ → Prop)
    (h : ∀ c o, o.Open → R c.cl c.rel c.coined → q c o) (hK : ∀ c, R c.cl c.rel c.coined → K.All q c) :
    ∀ (P : Prog X Y M C n T) c₀ c, P.All (fun _ o => o.Open) c₀ → R c.cl c.rel c.coined → (P.andThen K).All q c
  | stop, _, c, _, r => hK c r
  | step o k, _, c, a, r => ⟨h c o a.1 r, fun e => all_andThen_open R h hK (k e) _ _ (a.2 e) (by
      obtain ⟨x, y, z⟩ := open_next a.1 c e; rwa [x, y, z])⟩
theorem andThen_stop : ∀ P : Prog X Y M C n T, P.andThen stop = P
  | stop => rfl
  | step o k => congrArg _ (funext fun e => andThen_stop (k e))
theorem all_open (R : Finset X → Finset X → ℝ → Prop) (h : ∀ c o, o.Open → R c.cl c.rel c.coined → q c o)
    (P : Prog X Y M C n T) (c₀ c) (a : P.All (fun _ o => o.Open) c₀) (r : R c.cl c.rel c.coined) : P.All q c :=
  andThen_stop P ▸ all_andThen_open (K := stop) R h (fun _ _ => trivial) P c₀ c a r

/-- The sum over the nodes of an open run, which depends only on the views and the states. -/
def trace (F : View X Y M C n T → Op X Y M C n T → ((X → Y) → St Y M n T → ℂ) → ℝ) :
    Prog X Y M C n T → View X Y M C n T → ((X → Y) → St Y M n T → ℂ) → ℝ
  | stop, _, _ => 0
  | step o k, V, v => F V o v + ∑ e, trace F (k e) (if o.Seen then ⟨o, e, ∅, 0⟩ :: V else V) fun H => o.kraus H 0 e (v H)
theorem views_trace {H' : X → Y} {K : Prog X Y M C n T} {f F} {U : Finset X} {σ t : ℝ}
    (h : ∀ V c o, c.cl = U → c.rel = ∅ → f V c o = t * F V o (c.ψ · H'))
    (hK : ∀ V c, c.cl = U → c.rel = ∅ → σ * K.views H' f V c ≤ 0) :
    ∀ (P : Prog X Y M C n T) c₀ V c, P.All (fun _ o => o.Open) c₀ → c.cl = U → c.rel = ∅ →
      σ * (P.andThen K).views H' f V c ≤ σ * (t * P.trace F V (c.ψ · H'))
  | stop, _, V, c, _, a, b => by simpa [trace, andThen] using hK V c a b
  | step o k, _, V, c, p, a, b => by
    simp only [andThen, views, trace, mul_add, mul_sum, h V c o a b]
    refine add_le_add le_rfl (sum_le_sum fun e _ => ?_)
    obtain ⟨x, y, -⟩ := open_next p.1 c e
    refine (views_trace h hK (k e) _ _ _ (p.2 e) (x.trans a) (y.trans b)).trans_eq ?_
    simp only [Cfg.next, b, merge_empty, fun H => open_kraus p.1 e H H' 0]
/-- An open run that ends with one quiet step depends only on the label and the state. -/
theorem open_leaves {H H' G : X → Y} (Z Z' : Finset X) (E : C → St Y M n T → Prop) :
    ∀ (P : Prog X Y M C n T) c₀ c c', P.All (fun _ o => o.Open) c₀ → c.rel = ∅ → c'.rel = ∅ → c.lab = c'.lab →
      c.ψ H H' = c'.ψ H G →
      (P.andThen (step (.release Z) fun _ => stop)).sum (fun _ _ => 0) (fun c => wt (E c.lab) (c.ψ H H')) c
        = (P.andThen (step (.release Z') fun _ => stop)).sum (fun _ _ => 0) (fun c => wt (E c.lab) (c.ψ H G)) c'
  | stop, _, c, c', _, _, _, l, s => by simp [andThen, Prog.sum, Cfg.next, Op.kraus, l, s]
  | step o k, _, c, c', p, a, b, l, s => congrArg (0 + ·) (sum_congr rfl fun e _ => open_leaves Z Z' E (k e) _ _ _ (p.2 e)
      ((open_next p.1 c e).2.1.trans a) ((open_next p.1 c' e).2.1.trans b) (by cases o <;> first | exact l | rfl)
      (by simp only [Cfg.next, a, b, merge_empty, s, open_kraus p.1 e H H' G]))
/-- The Close that follows an open run is reached with a weight that depends only on the views and the states. -/
theorem open_close {H' : X → Y} (Z Z' : Finset X) {t : ℝ} {f f'}
    (h : ∀ V c o, o.Open → f V c o = 0 ∧ f' V c o = 0)
    (k : ∀ V c c', c.closes = 0 → c'.closes = 0 → c.ψ = c'.ψ → f V c (.close Z) = t * f' V c' (.close Z')) :
    ∀ (P : Prog X Y M C n T) c₀ V c c', P.All (fun _ o => o.Open) c₀ → c.closes = 0 → c'.closes = 0 → c.rel = c'.rel → c.ψ = c'.ψ →
      (P.andThen (step (.close Z) fun _ => stop)).views H' f V c = t * (P.andThen (step (.close Z') fun _ => stop)).views H' f' V c'
  | stop, _, V, c, c', _, a, b, _, s => by simp [andThen, views, k V c c' a b s]
  | step o K, _, V, c, c', q, a, b, r, s => by
    simp only [andThen, views, (h V c o q.1).1, (h V c' o q.1).2, zero_add, mul_sum, r]
    have z : ∀ (c : Cfg X Y M C n T) e, (c.next o e).closes = c.closes := fun c e => by
      cases o <;> first | rfl | exact q.1.elim
    exact sum_congr rfl fun e _ => open_close Z Z' h k (K e) _ _ _ _ (q.2 e) ((z c e).trans a) ((z c' e).trans b)
      ((open_next q.1 c e).2.1.trans (r.trans (open_next q.1 c' e).2.1.symm)) (by simp only [Cfg.next, r, s])
end Prog

variable [Inhabited M] [Inhabited C] {S : Type} [Fintype S] [Nonempty S] (pt : S ↪ X) {Q : Y → Prog X Y M C n T}
  {O : S → Y → Prog X Y M C n T} (hQ : ∀ y, (Q y).Open) (hO : ∀ s y, (O s y).Open)
include hQ hO
theorem commit_all {q : Cfg X Y M C n T → Op X Y M C n T → Prop} (s y) (c : Cfg X Y M C n T) (a : c.cl = {pt s})
    (b : c.coined = 1 / Fintype.card S) (h : ∀ (c : Cfg X Y M C n T) o, o.Open → c.coined = 1 / Fintype.card S → q c o)
    (h' : ∀ c : Cfg X Y M C n T, c.cl = {pt s} → c.coined = 1 / Fintype.card S → q c (.release {pt s})) :
    ((Q y).andThen (.step (.release {pt s}) fun _ => O s y)).All q c :=
  Prog.all_andThen_open (K := .step (.release {pt s}) fun _ => O s y) (fun U _ p => U = {pt s} ∧ p = 1 / Fintype.card S) (fun c o k r => h c o k r.2)
    (fun c r => ⟨h' c r.1 r.2, fun _ => Prog.all_open (fun _ _ p => p = 1 / Fintype.card S) h _ _ _ (hO s y) r.2⟩)
    _ _ c (hQ y) ⟨a, b⟩
theorem commit_legal : (commit pt Q O).Legal ∧ (commit pt Q O).Closes 0 ∧ (commit pt Q O).Coined (1 / Fintype.card S) :=
  ⟨⟨⟨nofun, nofun⟩, fun s => ⟨⟨fun _ k => by cases k; simp [Cfg.next, salt], nofun⟩, fun y =>
      commit_all pt hQ hO s y _ (empty_union _) (zero_add _)
        (fun _ _ k _ => ⟨fun _ e => by subst e; exact k.elim, fun _ e => by subst e; exact k.elim⟩)
        fun _ k _ => ⟨nofun, fun _ e => by cases e; exact k.ge⟩⟩⟩,
    ⟨nofun, fun s => ⟨nofun, fun y => commit_all pt hQ hO s y _ (empty_union _) (zero_add _)
      (fun _ _ k _ _ e => by subst e; exact k.elim) fun _ _ _ => nofun⟩⟩,
    ⟨fun _ => (zero_add _).le, fun s => ⟨fun _ => (zero_add _).le, fun y => commit_all pt hQ hO s y _ (empty_union _) (zero_add _)
      (fun c _ k b e => ((Prog.open_next k c e).2.2.trans b).le) fun _ _ b _ => b.le⟩⟩⟩

theorem commit_hidden : (commit pt Q O).Hidden (fun _ _ => ()) (1 / Fintype.card S) := by
  intro V inp a x
  let F : View X Y M C n T → Op X Y M C n T → ((X → Y) → St Y M n T → ℂ) → ℝ := fun V' o v =>
    if V' = V ∧ o = .round inp then mass v else 0
  let v : Prop → (X → Y) → St Y M n T → ℂ := fun p H =>
    if p then (√(1 / Fintype.card S : ℝ) : ℂ) • (Cfg.start : Cfg X Y M C n T).ψ H H else 0
  let c : S → Y → Cfg X Y M C n T := fun s y => ((Cfg.start : Cfg X Y M C n T).next (salt pt) s).next (.call (pt s)) y
  have cv : ∀ s y H', (fun H => (c s y).ψ H H') = v (H' (pt s) = y) := fun s y H' => funext fun H => by
    by_cases k : H' (pt s) = y <;> simp [c, v, k, Cfg.next, Op.kraus, salt, unif, Cfg.start]
  have top : ∀ B : View X Y M C n T → Cfg X Y M C n T → Op X Y M C n T → Prop, (∀ V c o, B V c o → o = .round inp) →
      (commit pt Q O).passes (fun V c o _ => B V c o) = 𝔼 H', ∑ s, ∑ y, ((Q y).andThen (.step (.release {pt s}) fun _ => O s y)).views H'
        (fun V c o => @ite _ (B V c o) (propDecidable _) (mass (c.ψ · H')) 0) [] (c s y) := fun B h =>
    expect_congr rfl fun H' _ => by
      simp only [commit, Prog.views]
      rw [if_neg fun k => by cases h _ _ _ k]
      refine (zero_add _).trans (sum_congr rfl fun s _ => ?_)
      rw [if_neg fun k => by cases h _ _ _ k]
      exact (zero_add _).trans <| sum_congr rfl fun y _ => by rw [if_neg (show ¬ Op.Seen (.call (pt s)) from id), if_neg (show ¬ Op.Seen (salt pt) from id)]; rfl
  let A : S → ℝ := fun s => 𝔼 H' : X → Y, ∑ y, (Q y).trace F [] (v (H' (pt s) = y))
  have A0 : ∀ s, 0 ≤ A s := fun s => expect_nonneg fun _ _ => sum_nonneg fun y _ => by
    generalize v _ = u
    generalize ([] : View X Y M C n T) = l
    generalize Q y = P
    induction P generalizing l u with
    | stop => exact le_rfl
    | step o k ih => exact add_nonneg (by simp only [F]; split_ifs; exacts [mass_nonneg _, le_rfl]) (sum_nonneg fun e _ => ih e _ _)
  have same : ∀ s s', A s = A s' := fun s s' =>
    Fintype.expect_equiv ((Equiv.swap (pt s) (pt s')).arrowCongr (Equiv.refl Y)) _ _ fun H' => by simp
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have low : ∑ s, A s ≤ (commit pt Q O).passes fun V' c o H' => V' = V ∧ o = .round inp ∧ () = a := by
    rw [top _ fun _ _ _ k => k.2.1]
    simp only [A, ← expect_sum_comm]
    refine expect_le_expect fun H' _ => ?_
    refine sum_le_sum fun s _ => sum_le_sum fun y _ => ?_
    have := Prog.views_trace (H' := H') (K := .step (.release {pt s}) fun _ => O s y) (F := F) (U := {pt s}) (σ := -1) (t := 1)
      (f := fun V' c o => @ite _ (V' = V ∧ o = .round inp ∧ () = a) (propDecidable _) (mass (c.ψ · H')) 0)
      (fun V' c o _ _ => by simp [F, mass]) (fun V' c _ _ => by
        have := Prog.views_mono (H' := H') (f := fun _ _ _ => 0)
          (f' := fun V' c o => @ite _ (V' = V ∧ o = .round inp ∧ () = a) (propDecidable _) (mass (c.ψ · H')) 0) (fun _ _ => True)
          (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => by split_ifs; exacts [mass_nonneg _, le_rfl])
          (.step (.release {pt s}) fun _ => O s y) V' c (Prog.all_true _ _) trivial
        rw [show Prog.views H' (fun _ _ _ => 0) _ V' c = 0 by simpa using Prog.views_sum (H' := H') (∅ : Finset Unit) 0 0 _ _ _] at this
        linarith) (Q y) _ [] (c s y) (hQ y) (empty_union _) rfl
    rw [neg_one_mul, neg_one_mul, one_mul, neg_le_neg_iff, cv] at this
    simpa only [← expect_sum_comm] using this
  have up : (commit pt Q O).passes (fun V' c o H' => (V' = V ∧ o = .round inp ∧ () = a) ∧ x ∈ c.cl \ c.rel)
      ≤ ∑ s, (if x ∈ ({pt s} : Finset X) then 1 else 0) * A s := by
    rw [top _ fun _ _ _ k => k.1.2.1]
    simp only [A, mul_expect, ← expect_sum_comm, mul_sum]
    refine expect_le_expect fun H' _ => ?_
    refine sum_le_sum fun s _ => sum_le_sum fun y _ => ?_
    have := Prog.views_trace (H' := H') (K := .step (.release {pt s}) fun _ => O s y) (F := F) (U := {pt s}) (σ := 1)
      (t := if x ∈ ({pt s} : Finset X) then 1 else 0)
      (f := fun V' c o => @ite _ ((V' = V ∧ o = .round inp ∧ () = a) ∧ x ∈ c.cl \ c.rel) (propDecidable _) (mass (c.ψ · H')) 0)
      (fun V' c o k r => by by_cases m : x = pt s <;> simp [F, mass, k, r, m]) (fun V' c k r => by
        have := Prog.views_mono (H' := H') (f' := fun _ _ _ => 0) (q := fun c _ => c.cl = c.rel)
          (f := fun V' c o => @ite _ ((V' = V ∧ o = .round inp ∧ () = a) ∧ x ∈ c.cl \ c.rel) (propDecidable _) (mass (c.ψ · H')) 0)
          (fun _ _ => True) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ k _ => by simp [k]) (O s y) V' (c.next (.release {pt s}) ())
          (Prog.all_open (fun a b _ => a = b) (fun _ _ _ k => k) _ _ _ (hO s y) (by simp [Cfg.next, k, r])) trivial
        rw [show Prog.views H' (fun _ _ _ => 0) _ V' _ = 0 by simpa using Prog.views_sum (H' := H') (∅ : Finset Unit) 0 0 _ _ _] at this
        simpa [Prog.views, Op.Seen] using this) (Q y) _ [] (c s y) (hQ y) (empty_union _) rfl
    rw [one_mul, one_mul, cv] at this
    simpa only [← expect_sum_comm] using this
  refine up.trans (le_trans ?_ (mul_le_mul_of_nonneg_left low (by positivity)))
  simp only [fun s => same s s₀, ite_mul, one_mul, zero_mul]
  refine (one_salt pt x _ (A0 s₀)).trans_eq ?_
  simp

/-- The commitment is fresh until it is opened. -/
theorem commit_bound {D : ℕ} (depth : (commit pt Q O).Depth D) (E : C → St Y M n T → (X → Y) → Prop) :
    Near ((commit pt Q O).prL E) ((commit pt Q O).prR E)
      (2 * √(min D T * T / Fintype.card S) + 2 * √(T / Fintype.card S)) := by
  obtain ⟨a, b, c⟩ := commit_legal pt hQ hO
  have k := k3 _ a depth b c (by positivity) E
  have al := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (alpha_le _ _ (by positivity) (commit_hidden pt hQ hO))
    (Nat.cast_nonneg (min D T)))
  rw [mul_one_div, ← mul_div_assoc] at al
  rw [range_zero, sum_empty, add_zero, mul_one_div] at k
  exact ⟨k.1.trans (by linarith), k.2.trans (by linarith)⟩

omit hO in
/-- Unopened, commitments at two families of points, as for two messages, look alike. -/
theorem commit_hides (pt' : S ↪ X) {D : ℕ} (depth : (commit pt Q fun _ _ => .stop).Depth D)
    (depth' : (commit pt' Q fun _ _ => .stop).Depth D) (E : C → St Y M n T → Prop) :
    |((commit pt Q fun _ _ => .stop).prL fun l w _ => E l w) - (commit pt' Q fun _ _ => .stop).prL fun l w _ => E l w|
      ≤ 2 * (2 * √(min D T * T / Fintype.card S) + 2 * √(T / Fintype.card S)) := by
  have a := (commit_bound pt (O := fun _ _ => .stop) hQ (fun _ _ => trivial) depth fun l w _ => E l w).1
  have b := (commit_bound pt' (O := fun _ _ => .stop) hQ (fun _ _ => trivial) depth' fun l w _ => E l w).1
  have e : ((commit pt Q fun _ _ => .stop).prR fun l w _ => E l w) = (commit pt' Q fun _ _ => .stop).prR fun l w _ => E l w := by
    refine expect_congr rfl fun H _ => ?_
    simp only [Prog.leaves, commit, Prog.sum, zero_add]
    refine (expect_sum_comm ..).trans ((sum_congr rfl fun s _ => ?_).trans (expect_sum_comm ..).symm)
    refine Fintype.expect_equiv ((Equiv.swap (pt s) (pt' s)).arrowCongr (Equiv.refl Y)) _ _ fun H' => sum_congr rfl fun y _ =>
      Prog.open_leaves _ _ E _ _ _ _ (hQ y) rfl rfl rfl ?_
    simp [Cfg.next, Op.kraus, salt, Cfg.start]
  linarith [abs_le.1 a, abs_le.1 b, abs_sub_le ((commit pt Q fun _ _ => .stop).prL fun l w _ => E l w)
    ((commit pt Q fun _ _ => .stop).prR fun l w _ => E l w) ((commit pt' Q fun _ _ => .stop).prL fun l w _ => E l w),
    abs_sub_comm ((commit pt' Q fun _ _ => .stop).prL fun l w _ => E l w) ((commit pt' Q fun _ _ => .stop).prR fun l w _ => E l w),
    congrArg (fun t => |t - (commit pt' Q fun _ _ => .stop).prL fun l w _ => E l w|) e]
omit hQ hO
theorem commit_numbers : 2 * √((min (2 ^ 64) (2 ^ 64) : ℕ) * (2 ^ 64 : ℕ) / (2 ^ 256 : ℕ)) + 2 * √((2 ^ 64 : ℕ) / (2 ^ 256 : ℕ))
    ≤ (1 / 2 ^ 62 : ℝ) := by
  have a : √((min (2 ^ 64) (2 ^ 64) : ℕ) * (2 ^ 64 : ℕ) / (2 ^ 256 : ℕ)) ≤ (1 / 2 ^ 64 : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
  have b : √((2 ^ 64 : ℕ) / (2 ^ 256 : ℕ)) ≤ (1 / 2 ^ 64 : ℝ) := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
  linarith

/-- A salt drawn at the start, whose point is closed after the attacker has run, is not guessed. -/
theorem late_unguessed {A : Prog X Y M C n T} (hA : A.Open) :
    (late pt A).Unguessed (fun _ _ => ()) 0 (1 / Fintype.card S) := by
  intro V a x
  obtain ⟨s₀⟩ := ‹Nonempty S›
  simp only [Prog.passes, mul_expect]
  refine expect_le_expect fun H' _ => ?_
  have nc : ∀ Z, (draw S : Op X Y M C n T) ≠ .close Z := nofun
  simp only [late, Prog.views, nc, false_and, exists_false, and_false, if_false, zero_add,
    show ¬ Op.Seen (draw S : Op X Y M C n T) from id]
  set g : View X Y M C n T → Cfg X Y M C n T → Op X Y M C n T → ℝ := fun V' c o =>
    @ite _ (V' = V ∧ True ∧ c.closes = 0 ∧ ∃ Z, o = .close Z) (propDecidable _) (𝔼 H, nm (c.ψ H H') ^ 2) 0 with hg
  let c : S → Cfg X Y M C n T := fun s => Cfg.start.next (draw S) s
  let B := (A.andThen (.step (.close {pt s₀}) fun _ => .stop)).views H' g [] (c s₀)
  have B0 : 0 ≤ B := by
    have := Prog.views_mono (H' := H') (f := fun _ _ _ => 0) (f' := g) (fun _ _ => True) (fun _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ => by simp only [g]; split_ifs; exacts [mass_nonneg _, le_rfl]) _ [] (c s₀)
      (Prog.all_true (A.andThen (.step (.close {pt s₀}) fun _ => .stop)) _) trivial
    rwa [show Prog.views H' (fun _ _ _ => 0) _ [] _ = 0 by
      simpa using Prog.views_sum (H' := H') (∅ : Finset Unit) 0 0 _ _ _] at this
  have no : ∀ o : Op X Y M C n T, o.Open → ∀ Z, o ≠ .close Z := fun o k Z e => by subst e; exact k
  refine le_trans (le_of_eq (sum_congr rfl fun s _ => Prog.open_close {pt s} {pt s₀}
    (t := if x ∈ ({pt s} : Finset X) then 1 else 0) (f' := g) (fun V c o k => by simp [g, no o k])
    (fun V c c' a b e => by by_cases m : x = pt s <;> simp [g, a, b, e, m]) A _ [] (c s) (c s₀) hA rfl rfl rfl rfl)) ?_
  have den : ∑ s : S, (A.andThen (.step (.close {pt s}) fun _ => .stop)).views H' g [] (c s) = ∑ _s : S, 1 * B :=
    sum_congr rfl fun s _ => Prog.open_close {pt s} {pt s₀} (t := 1) (f := g) (f' := g)
      (fun V c o k => by simp [g, no o k]) (fun V c c' a b e => by simp [g, a, b, e]) A _ [] (c s) (c s₀) hA rfl rfl rfl rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (den.ge.trans_eq (sum_congr rfl fun s _ => by simp only [g, c]; congr!)) (by positivity))
  simp only [ite_mul, one_mul, zero_mul]
  exact (one_salt pt x _ B0).trans_eq (by simp)

/-- If the round after the Close asks the closed point, then α = 1. -/
theorem shown_alpha : (Prog.step (salt pt) fun s => .step (.round fun _ _ => some (pt s)) fun _ => .stop :
    Prog X Y M C 1 (T + 1)).alpha = 1 := by
  simp [Prog.alpha, Prog.nodes, Prog.sum, wt, Op.Hits, Fits, wid, Cfg.next, Cfg.start, salt, Op.kraus, unif,
    apply_ite (‖·‖ ^ 2), ite_and]
  rw [Fintype.sum_eq_single (0, default, 0) fun _ k => by simp [k]]
  simp
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := S))

end OracleKit

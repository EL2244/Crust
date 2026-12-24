import Model.SB.Prob
/-! Guesses at values that are drawn later. -/
namespace E2E.SK.Ea
open Skel Skel.Dist Skel.Prog E2E.SB E2E.PF
variable {X V T σ Q A : Type} [DecidableEq X] [DecidableEq T] (u : List V) (tk : V → T)

/-- The table after the guesses G, none of which has hit. -/
def miss : List (X × T) → Dist (Table X V)
  | [] => .pure []
  | g :: G => (miss G).bind fun e => (lazy u e g.1).bind fun r => if g.2 = tk r.1 then .zero else .pure r.2
def off {β : Type} (k : X) (l : List (X × β)) : List (X × β) := l.filter (·.1 ≠ k)
theorem off_same {β : Type} (k : X) (b : β) (l : List (X × β)) : off k ((k, b) :: l) = off k l := by simp [off]
theorem off_ne {β : Type} {k k' : X} (h : k' ≠ k) (b : β) (l : List (X × β)) : off k ((k', b) :: l) = (k', b) :: off k l := by simp [off, h]
theorem look_off {k k' : X} (h : k' ≠ k) (e : Table X V) : look (off k e) k' = look e k' := by
  induction e with
  | nil => rfl
  | cons x e ih =>
    obtain ⟨a, b⟩ := x
    by_cases c : a = k
    · subst c; rw [off_same, ih, look, if_neg (Ne.symm h)]
    · rw [off_ne c, look, look, ih]
theorem miss_cons (g : X × T) (G) (F : Table X V → Rat) :
    (miss u tk (g :: G)).E F = (miss u tk G).E fun e => (lazy u e g.1).E fun r => if g.2 = tk r.1 then 0 else F r.2 := by
  simp only [miss, E_bind]
  exact E_congr _ fun e => E_congr _ fun r => by split <;> simp
theorem fst_law {e e' : Table X V} {k : X} (h : look e k = look e' k) (f : V → Rat) :
    (lazy u e k).E (fun r => f r.1) = (lazy u e' k).E fun r => f r.1 := by
  cases c : look e' k with
  | none => rw [E_lazy_none c, E_lazy_none (h.trans c)]
  | some y => rw [E_lazy_some c, E_lazy_some (h.trans c)]
theorem split (k : X) (G : List (X × T)) (F : V → Table X V → Rat) :
    (miss u tk G).E (fun e => (lazy u e k).E fun r => F r.1 (off k e)) =
      (unif u).E fun v => if (k, tk v) ∈ G then 0 else (miss u tk (off k G)).E (F v) := by
  induction G generalizing F with
  | nil => simp only [miss, off, List.filter_nil, E_pure, List.not_mem_nil, if_false]; rw [E_lazy_none rfl]
  | cons g G ih =>
    obtain ⟨k', t⟩ := g
    rw [miss_cons]
    by_cases c : k' = k
    · subst c
      refine Eq.trans (E_congr _ fun e => ?_) ((ih fun v e => if t = tk v then 0 else F v e).trans (E_congr _ fun v => ?_))
      · cases h : look e k' with
        | some y => simp only [E_lazy_some h]
        | none =>
          simp only [E_lazy_none h]
          exact E_congr _ fun y => by rw [E_lazy_some (y := y) (by simp [look]), off_same]
      · rw [off_same]
        by_cases a : t = tk v
        · simp [a, E_zero]
        · simp [a, Ne.symm a]
    · refine Eq.trans (E_congr _ fun e => ?_) ((ih fun v e => (lazy u e k').E fun r => if t = tk r.1 then 0 else F v r.2).trans
        (E_congr _ fun v => ?_))
      · rw [E_comm]
        have z : ∀ (y : V) (e' : Table X V), look e' k = look e k → (if t = tk y then 0 else (lazy u e' k).E fun r => F r.1 (off k e')) =
            (lazy u e k).E fun r => if t = tk y then 0 else F r.1 (off k e') := fun y e' h => by
          split
          · exact (E_zero _).symm
          · exact fst_law u h fun v => F v (off k e')
        cases h : look e k' with
        | some y => rw [E_lazy_some h, E_lazy_some ((look_off c e).trans h)]; exact z y e rfl
        | none =>
          rw [E_lazy_none h, E_lazy_none ((look_off c e).trans h)]
          exact E_congr _ fun y => by rw [← off_ne c]; exact z y _ (by rw [look, if_neg c])
      · rw [off_ne c, miss_cons]
        simp [Ne.symm c]

variable {u tk} {ε : Rat} (hm : (unif u).mass = 1) (hp : ∀ t, P (unif u) (fun v => tk v = t) ≤ ε)
include hp in
theorem split_le (k : X) (G : List (X × T)) (F : V → Table X V → Rat) (h1 : ∀ v e, F v e ≤ 1) :
    (unif u).E (fun v => (miss u tk (off k G)).E (F v)) + (off k G).length * ε ≤
      (miss u tk G).E (fun e => (lazy u e k).E fun r => F r.1 (off k e)) + G.length * ε := by
  have a := P_exists (unif u) (G.filter fun g => !decide (g.1 ≠ k)) (fun g v => tk v = g.2) fun g _ => hp g.2
  have b : G.length = (off k G).length + (G.filter fun g => !decide (g.1 ≠ k)).length := by
    clear a; unfold off; induction G with
    | nil => rfl
    | cons g G ih => by_cases e : g.1 = k <;> simp [e] at ih ⊢ <;> omega
  have c : (unif u).E (fun v => (miss u tk (off k G)).E (F v)) ≤
      (unif u).E (fun v => if (k, tk v) ∈ G then 0 else (miss u tk (off k G)).E (F v)) +
        P (unif u) fun v => ∃ g ∈ G.filter fun g => !decide (g.1 ≠ k), tk v = g.2 := by
    unfold P; rw [← E_add]
    refine E_mono _ fun v => ?_
    split
    · rename_i m
      rw [I_pos ⟨_, List.mem_filter.2 ⟨m, by simp⟩, rfl⟩, Rat.zero_add]
      exact E_le_const _ (by decide) fun e _ => h1 v e
    · have := I_nonneg (∃ g ∈ G.filter fun g => !decide (g.1 ≠ k), tk v = g.2); grind
  rw [split, b, Rat.natCast_add]; grind
include hm hp in
theorem miss_mass (n : Nat) (G : List (X × T)) (hn : G.length ≤ n) : 1 ≤ (miss u tk G).E (fun _ => 1) + G.length * ε := by
  induction n generalizing G with
  | zero => cases G with
    | nil => simp [miss]
    | cons g G => cases hn
  | succ n ih => cases G with
    | nil => simp [miss]
    | cons g G =>
      have a := split_le hp g.1 (g :: G) (fun _ _ => 1) fun _ _ => Rat.le_refl
      have b := ih (off g.1 (g :: G)) (by
        rw [show g = (g.1, g.2) from rfl, off_same]; exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ hn))
      have c : (miss u tk (g :: G)).E (fun e => (lazy u e g.1).E fun _ => 1) ≤ (miss u tk (g :: G)).E fun _ => 1 :=
        E_mono _ fun e => mass_le_one _
      rw [E_one hm] at a
      grind

variable (u tk) in
/-- A step of st' on the state with the table e: as st; a test that st refuses; or a draw. -/
def Three (c : Q → Nat) (set : σ → Table X V → σ) (st st' : Step σ Q A) (s : σ) (q : Q) : Prop :=
  (∀ e g, (st' (set s e) q).E g = (st s q).E fun r => g (r.1, set r.2 e)) ∨
  (1 ≤ c q ∧ ∃ k t a, (∀ g, (st s q).E g = g (a, s)) ∧
    ∀ e g, (st' (set s e) q).E g = (lazy u e k).E fun r => if t = tk r.1 then 0 else g (a, set s r.2)) ∨
  ∃ (k : X) (a : V → A) (w : V → σ), (∀ g, (st s q).E g = (unif u).E fun v => g (a v, w v)) ∧
    ∀ e g, (st' (set s e) q).E g = (lazy u e k).E fun r => g (a r.1, set (w r.1) (off k e))
theorem le_add {β : Type} (d : Dist β) {f g : β → Rat} {x : Rat} (hx : 0 ≤ x) (h : ∀ b, d.Supp b → f b ≤ g b + x) : d.E f ≤ d.E g + x := by
  refine Rat.le_trans (E_mono_supp h) ?_
  rw [E_add]
  exact Rat.add_le_add_left.2 (E_le_const _ hx fun _ _ => Rat.le_refl)
include hm hp in
theorem run_le (hε : 0 ≤ ε) {c : Q → Nat} {set : σ → Table X V → σ} {st st' : Step σ Q A} (h : ∀ s q, Three u tk c set st st' s q)
    (B : Prog Q A Bool) (n : Nat) (hB : Budget c B n) (s : σ) (G : List (X × T)) :
    (B.run st s).E (fun r => ind r.1) ≤
      (miss u tk G).E (fun e => (B.run st' (set s e)).E fun r => ind r.1) + (G.length * ε + n * ε) := by
  have nn : ∀ a : Nat, 0 ≤ a * ε := fun a => Rat.mul_nonneg Rat.natCast_nonneg hε
  induction B generalizing n s G with
  | ret b =>
    have := nn n; have := nn G.length; have := miss_mass hm hp _ G (Nat.le_refl _)
    cases b <;> simp only [run, E_pure, ind_true, ind_false, E_zero] <;> grind
  | coin d k ih =>
    simp only [run, E_bind]
    rw [E_comm]
    exact le_add d (Rat.add_nonneg (nn _) (nn _)) fun b hb => ih b n (hB b hb) s G
  | ask q k ih =>
    have m := fun a => (hB.2 a).mono (Nat.sub_le _ _)
    simp only [run, E_bind]
    rcases h s q with h | ⟨c1, x, t, a, h1, h2⟩ | ⟨x, a, w, h1, h2⟩
    · simp only [h]
      rw [E_comm]
      exact le_add _ (Rat.add_nonneg (nn _) (nn _)) fun r _ => ih r.1 n (m _) r.2 G
    · obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := hB.1; omega⟩
      have := ih a n ((hB.2 a).mono (by omega)) s ((x, t) :: G)
      rw [miss_cons, List.length_cons] at this
      simp only [h1, h2, Rat.natCast_add] at this ⊢
      grind
    · have y := split_le hp x G (fun v e => ((k (a v)).run st' (set (w v) e)).E fun r => ind r.1)
        fun _ _ => E_le_const _ (by decide) fun _ _ => ind_le_one _
      have z := le_add (unif u) (Rat.add_nonneg (nn _) (nn _)) fun v _ => ih (a v) n (m _) (w v) (off x G)
      simp only [h1, h2]
      grind

end E2E.SK.Ea

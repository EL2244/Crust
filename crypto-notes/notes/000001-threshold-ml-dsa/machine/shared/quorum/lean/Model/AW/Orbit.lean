import Model.AW.Couple
/-! A hidden table that is seen through observations only. -/
namespace E2E.AW
open Skel Skel.Prog Skel.Dist Classical
variable {U A α : Type} (D : Dist U)

/-- s keeps the law and all observations in L. -/
def Valid (L : List (U → A)) (s : U → U) : Prop := Pres D s ∧ ∀ o ∈ L, ∀ u, o (s u) = o u
def Even (L : List (U → A)) (w : U → Rat) : Prop := ∀ s, Valid D L s → ∀ u, w (s u) = w u
/-- A call names a move and an observation. The move is made if mv is set. -/
noncomputable def peep (mv : Bool) : Step (U × List (U → A)) ((U → U) × (U → A)) A := fun x q =>
  if Valid D x.2 q.1 then (let u := if mv then q.1 x.1 else x.1; .pure (q.2 u, u, q.2 :: x.2)) else .zero
theorem split_on (o : U → A) : ∃ cov : List A, ∀ (w : U → Rat) (F : U → A → Rat),
    D.E (fun u => w u * F u (o u)) = Skel.lsum cov fun a => D.E fun u => w u * (Dist.pure (o u)).pmf a * F u a := by
  obtain ⟨cov, e⟩ := E_split D fun u => Dist.pure (o u)
  exact ⟨cov, fun w F => by rw [← e]; simp only [E_pure]⟩
theorem Even.cons {L : List (U → A)} {w : U → Rat} (h : Even D L w) (o : U → A) (a : A) :
    Even D (o :: L) fun u => w u * (Dist.pure (o u)).pmf a := fun s hs u => by
  show w (s u) * _ = _
  rw [h s ⟨hs.1, fun x hx => hs.2 x (List.mem_cons_of_mem _ hx)⟩, hs.2 o List.mem_cons_self]
theorem pull (d : Dist α) (w : U → Rat) (F : U → α → Rat) : D.E (fun u => w u * d.E (F u)) = d.E fun b => D.E fun u => w u * F u b := by
  rw [E_congr D fun u => (E_mul_left d (w u) _).symm, E_comm]
/-- Valid moves are hidden. -/
theorem moves_hidden (g : α → Rat) (T : Prog ((U → U) × (U → A)) A α) : ∀ (L : List (U → A)) (w : U → Rat), Even D L w →
    D.E (fun u => w u * (T.run (peep D true) (u, L)).E fun r => g r.1) = D.E fun u => w u * (T.run (peep D false) (u, L)).E fun r => g r.1 := by
  induction T with
  | ret x => intro L w _; simp only [run, E_pure]
  | coin d k ih => intro L w hw; simp only [run, E_bind]; rw [pull, pull]; exact E_congr _ fun b => ih b L w hw
  | ask q k ih =>
    intro L w hw
    simp only [run, E_bind, peep]
    by_cases c : Valid D L q.1
    · simp only [c, if_true, E_pure, Bool.false_eq_true, if_false]
      obtain ⟨cov, e⟩ := split_on D q.2
      rw [E_congr D fun u => by rw [← hw q.1 c u],
        c.1 fun u => w u * ((k (q.2 u)).run (peep D true) (u, q.2 :: L)).E fun r => g r.1,
        e w fun u a => ((k a).run (peep D true) (u, q.2 :: L)).E fun r => g r.1,
        e w fun u a => ((k a).run (peep D false) (u, q.2 :: L)).E fun r => g r.1]
      exact Skel.lsum_congr fun a _ => ih a _ _ (hw.cons D q.2 a)
    · simp only [c, if_false, E_zero_dist]

/-- The event h has chance at most x on each orbit of a family of valid moves. -/
def Rare (L : List (U → A)) (h : U → Bool) (x : Rat) : Prop :=
  ∀ w : U → Rat, (∀ u, 0 ≤ w u) → Even D L w → D.E (fun u => w u * ind (h u)) ≤ x * D.E w
theorem Rare.orbit {L : List (U → A)} {h : U → Bool} {x : Rat} {β : Type} (d : Dist β) (hd : d.mass = 1) (s : β → U → U)
    (hs : ∀ b, Valid D L (s b)) (hx : ∀ u, d.E (fun b => ind (h (s b u))) ≤ x) : Rare D L h x := fun w h0 hw => by
  have e : ∀ b, D.E (fun u => w u * ind (h u)) = D.E fun u => w u * ind (h (s b u)) := fun b => by
    rw [← (hs b).1 fun u => w u * ind (h u)]; exact E_congr _ fun u => by rw [hw _ (hs b)]
  have a : D.E (fun u => w u * ind (h u)) = d.E fun b => D.E fun u => w u * ind (h (s b u)) := by
    rw [← E_congr d e, E_const, hd, Rat.one_mul]
  rw [a, ← pull, ← E_mul_left]
  exact E_mono _ fun u => by rw [Rat.mul_comm x]; exact Rat.mul_le_mul_of_nonneg_left (hx u) (h0 u)
theorem ar_le {a b c x y : Rat} (h : a ≤ b + c) (h1 : b ≤ x) (h2 : c ≤ y) : a ≤ x + y := by grind
theorem ind_or (w : U → Rat) (h0 : ∀ u, 0 ≤ w u) (h h' : U → Bool) :
    D.E (fun u => w u * ind (h u || h' u)) ≤ D.E (fun u => w u * ind (h u)) + D.E fun u => w u * ind (h' u) := by
  rw [← E_add]
  refine E_mono _ fun u => ?_
  have := h0 u
  cases h u <;> cases h' u <;> simp [ind] <;> grind
theorem Rare.or {L : List (U → A)} {h h' : U → Bool} {x y : Rat} (a : Rare D L h x) (b : Rare D L h' y) :
    Rare D L (fun u => h u || h' u) (x + y) := fun w h0 hw => by
  rw [Rat.add_mul]
  exact ar_le (ind_or D w h0 h h') (a w h0 hw) (b w h0 hw)
theorem Rare.any {β : Type} {L : List (U → A)} {x : Rat} {h : β → U → Prop} : ∀ {l : List β}, (∀ e ∈ l, Rare D L (fun u => decide (h e u)) x) →
    Rare D L (fun u => decide (∃ e ∈ l, h e u)) (l.length * x)
  | [], _ => fun w _ _ => by simp [ind, E_zero]
  | a :: l, c => by
    have := (c a List.mem_cons_self).or D (Rare.any fun e m => c e (List.mem_cons_of_mem _ m))
    simp only [List.mem_cons, exists_eq_or_imp, Bool.decide_or, List.length_cons, Rat.natCast_add, Rat.add_mul]
    rwa [Rat.add_comm, show ((1 : Nat) : Rat) * x = x from Rat.one_mul x]
/-- A call names an event with its weight, and an observation. The chance that an event ever holds. -/
noncomputable def ever (u : U) : Prog (((U → Bool) × Nat) × (U → A)) A α → Rat
  | .ret _ => 0
  | .ask q k => if q.1.1 u then 1 else ever u (k (q.2 u))
  | .coin d k => d.E fun b => ever u (k b)
def Safe (ε : Rat) : Prog (((U → Bool) × Nat) × (U → A)) A α → List (U → A) → Nat → Prop
  | .ret _, _, _ => True
  | .ask q k, L, M => Rare D L q.1.1 (q.1.2 * ε) ∧ q.1.2 ≤ M ∧ ∀ a, Safe ε (k a) (q.2 :: L) (M - q.1.2)
  | .coin d k, L, M => ∀ b, d.Supp b → Safe ε (k b) L M
theorem ever_nonneg (u : U) (T : Prog (((U → Bool) × Nat) × (U → A)) A α) : 0 ≤ ever u T := by
  induction T with
  | ret x => exact Rat.le_refl
  | ask q k ih => unfold ever; split; decide; exact ih _
  | coin d k ih => exact E_nonneg _ ih
theorem ever_le {ε : Rat} (h0 : 0 ≤ ε) (T : Prog (((U → Bool) × Nat) × (U → A)) A α) : ∀ (L : List (U → A)) (M : Nat) (w : U → Rat),
    Safe D ε T L M → (∀ u, 0 ≤ w u) → Even D L w → D.E (fun u => w u * ever u T) ≤ M * ε * D.E w := by
  have nn : ∀ (M : Nat) (w : U → Rat), (∀ u, 0 ≤ w u) → 0 ≤ M * ε * D.E w := fun M w hw =>
    Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg h0) (E_nonneg _ hw)
  induction T with
  | ret x => intro L M w _ hw _; simp only [ever, Rat.mul_zero, E_zero]; exact nn M w hw
  | coin d k ih => intro L M w c hw he; simp only [ever]; rw [pull]; exact E_le_const _ (nn M w hw) fun b hb => ih b L M w (c b hb) hw he
  | ask q k ih =>
    intro L M w c hw he
    obtain ⟨cov, e⟩ := split_on D q.2
    have a : D.E (fun u => w u * ever u (.ask q k)) ≤ D.E (fun u => w u * ind (q.1.1 u)) + D.E fun u => w u * ever u (k (q.2 u)) := by
      rw [← E_add]
      refine E_mono _ fun u => ?_
      have := Rat.mul_nonneg (hw u) (ever_nonneg u (k (q.2 u)))
      simp only [ever]; cases q.1.1 u <;> simp [ind] <;> grind
    have e2 := e w fun _ _ => 1
    simp only [Rat.mul_one] at e2
    have b := Skel.lsum_le (u := cov) fun a _ => ih a _ _ _ (c.2.2 a) (fun u => Rat.mul_nonneg (hw u) (pmf_nonneg _ _)) (he.cons D q.2 a)
    rw [← e w fun u a => ever u (k a), Skel.lsum_mul_left, ← e2] at b
    have m : (M : Rat) = q.1.2 + (M - q.1.2 : Nat) := by rw [← Rat.natCast_add, Nat.add_sub_cancel' c.2.1]
    rw [m, Rat.add_mul, Rat.add_mul]
    exact ar_le a (c.1 w hw he) b

end E2E.AW

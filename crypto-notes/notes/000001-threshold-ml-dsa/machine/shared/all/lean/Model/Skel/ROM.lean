import Model.Skel.Vec
namespace Skel
open Dist Prog

variable {X Y α β : Type} [DecidableEq X]

theorem look_append (l τ : Table X Y) (x : X) : look (l ++ τ) x = (look l x).or (look τ x) := by
  induction l with
  | nil => simp [look]
  | cons e l ih => obtain ⟨x', y⟩ := e; simp only [List.cons_append, look]; split <;> simp [ih]

theorem look_ne_none {τ : Table X Y} {x : X} (h : look τ x ≠ none) : ∃ e ∈ τ, e.1 = x := by
  induction τ with
  | nil => simp [look] at h
  | cons e τ ih =>
    obtain ⟨x', y⟩ := e
    by_cases hx : x' = x
    · exact ⟨(x', y), by simp, hx⟩
    · simp only [look, hx, if_false] at h
      obtain ⟨e, he, hx⟩ := ih h
      exact ⟨e, by simp [he], hx⟩

/-- Sample every point of a list. -/
def fill (uY : List Y) : List X → Table X Y → Dist (Table X Y)
  | [], τ => Dist.pure τ
  | x :: xs, τ => (lazy uY τ x).bind (fun r => fill uY xs r.2)

theorem lazy_eq_eager {uY : List Y} (hY : uY ≠ []) (T : Prog X Y α) (xs : List X) (τ : Table X Y)
    (g : α → Rat) :
    (T.run (lazy uY) τ).E (fun r => g r.1)
      = (fill uY xs τ).E (fun τ' => (T.run (lazy uY) τ').E (fun r => g r.1)) := by
  induction xs generalizing τ with
  | nil => simp [fill]
  | cons x xs ih =>
    rw [run_lazy_presample hY T τ x]; simp only [fill, E_bind]
    exact E_congr _ (fun r => ih r.2)

theorem lazy_look {uY : List Y} {τ : Table X Y} {x : X} {r : Y × Table X Y}
    (h : (lazy uY τ x).Supp r) : look r.2 x ≠ none ∧ ∀ z, look τ z ≠ none → look r.2 z ≠ none := by
  unfold lazy at h
  split at h
  · rename_i y hy; rw [supp_pure h]; exact ⟨by simp [hy], fun _ h => h⟩
  · obtain ⟨y, _, e⟩ := supp_map h
    rw [e]; exact ⟨by simp [look], fun z hz => by simp only [look]; split <;> simp [hz]⟩

theorem fill_total {uY : List Y} (xs : List X) (τ : Table X Y) {τ' : Table X Y}
    (h : (fill uY xs τ).Supp τ') :
    (∀ x ∈ xs, look τ' x ≠ none) ∧ ∀ z, look τ z ≠ none → look τ' z ≠ none := by
  induction xs generalizing τ with
  | nil => rw [supp_pure h]; exact ⟨by simp, fun _ h => h⟩
  | cons x xs ih =>
    obtain ⟨r, hr, h⟩ := supp_bind h
    have a := lazy_look hr
    have b := ih r.2 h
    refine ⟨fun z hz => ?_, fun z hz => b.2 z (a.2 z hz)⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact b.2 _ a.1
    · exact b.1 z hz

def Asks (P : X → Prop) : Prog X Y α → Prop
  | .ret _ => True
  | .ask x k => P x ∧ ∀ y, Asks P (k y)
  | .coin _ k => ∀ b, Asks P (k b)

omit [DecidableEq X] in
theorem Asks.mono {P P' : X → Prop} (h : ∀ x, P x → P' x) {T : Prog X Y α} (hT : Asks P T) :
    Asks P' T := by
  induction T with
  | ret x => trivial
  | ask x k ih => exact ⟨h x hT.1, fun y => ih y (hT.2 y)⟩
  | coin d k ih => exact fun b => ih b (hT b)

theorem run_local (uY : List Y) (τ : Table X Y) (T : Prog X Y α)
    (hT : Asks (fun x => look τ x = none) T) (loc : Table X Y) (g : α × Table X Y → Rat) :
    (T.run (lazy uY) (loc ++ τ)).E g = (T.run (lazy uY) loc).E (fun r => g (r.1, r.2 ++ τ)) := by
  induction T generalizing loc with
  | ret x => simp [run]
  | ask x k ih =>
    simp only [run, E_bind]
    have hl : look (loc ++ τ) x = look loc x := by rw [look_append, hT.1]; simp
    cases hx : look loc x with
    | some y => rw [E_lazy_some hx, E_lazy_some (hl.trans hx)]; exact ih y (hT.2 y) loc
    | none =>
      rw [E_lazy_none hx, E_lazy_none (hl.trans hx)]
      exact E_congr _ (fun y => ih y (hT.2 y) ((x, y) :: loc))
  | coin d k ih => simp only [run, E_bind]; exact E_congr _ (fun b => ih b (hT b) loc)

theorem lazy_length {uY : List Y} {τ : Table X Y} {x : X} {r : Y × Table X Y}
    (h : (lazy uY τ x).Supp r) : r.2.length ≤ τ.length + 1 := by
  unfold lazy at h
  split at h
  · rw [supp_pure h]; simp
  · obtain ⟨y, _, e⟩ := supp_map h; rw [e]; simp

theorem run_lazy_length {uY : List Y} (T : Prog X Y α) (n : Nat) (hT : Budget (fun _ => 1) T n)
    (τ : Table X Y) {r : α × Table X Y} (h : (T.run (lazy uY) τ).Supp r) :
    r.2.length ≤ τ.length + n := by
  induction T generalizing n τ with
  | ret x => rw [supp_pure h]; simp
  | ask x k ih =>
    obtain ⟨s, hs, hr⟩ := supp_bind h
    have h1 := lazy_length hs
    have h2 := ih s.1 (n - 1) (hT.2 s.1) s.2 hr
    have := hT.1
    simp at this; omega
  | coin d k ih => obtain ⟨b, hb, hr⟩ := supp_bind h; exact ih b n (hT b hb) τ hr

theorem reprog_step {W : Type} (uY : List Y) (D : Dist W) (pts : W → List X)
    (use : W → Prog X Y β) (huse : ∀ w, Asks (fun x => x ∈ pts w) (use w)) {p : Rat}
    (hp : ∀ x, D.Pr (fun w => decide (x ∈ pts w)) ≤ p) (τ : Table X Y) :
    Close (τ.length * p)
      (D.bind (fun w => ((use w).run (lazy uY) τ).map (fun r => (w, r))))
      (D.bind (fun w => ((use w).run (lazy uY) []).map (fun r => (w, (r.1, r.2 ++ τ))))) := by
  intro g hg
  simp only [E_bind, E_map]
  have h1 : D.E (fun w => ((use w).run (lazy uY) τ).E (fun r => g (w, r)))
      ≤ D.E (fun w => ((use w).run (lazy uY) []).E (fun r => g (w, (r.1, r.2 ++ τ)))
          + lsum τ (fun e => ind (decide (e.1 ∈ pts w)))) := by
    apply E_mono; intro w
    have hs : 0 ≤ lsum τ (fun e => ind (decide (e.1 ∈ pts w))) :=
      lsum_nonneg (fun _ _ => ind_nonneg _)
    by_cases hb : ∀ x ∈ pts w, look τ x = none
    · have := run_local uY τ (use w) ((huse w).mono hb) [] (fun r => g (w, r))
      simp only [List.nil_append] at this
      rw [this]; grind
    · have ⟨x, hx⟩ := Classical.not_forall.mp hb
      have ⟨hx1, hx2⟩ := Classical.not_imp.mp hx
      obtain ⟨e, he, rfl⟩ := look_ne_none hx2
      have h2 := le_lsum_of_mem (f := fun e => ind (decide (e.1 ∈ pts w)))
        (fun _ _ => ind_nonneg _) he
      simp only [hx1, decide_true, ind_true] at h2
      have h3 := ((use w).run (lazy uY) τ).E_test_le_one (g := fun r => g (w, r)) (fun r => hg _)
      have h4 := ((use w).run (lazy uY) []).E_test_nonneg
        (g := fun r => g (w, (r.1, r.2 ++ τ))) (fun r => hg _)
      grind
  rw [E_add, E_lsum] at h1
  have h2 : lsum τ (fun e => D.E (fun w => ind (decide (e.1 ∈ pts w)))) ≤ lsum τ (fun _ => p) :=
    lsum_le (fun e _ => hp e.1)
  rw [lsum_const] at h2
  grind

end Skel

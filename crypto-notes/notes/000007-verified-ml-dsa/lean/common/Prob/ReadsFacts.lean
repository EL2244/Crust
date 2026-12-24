import Prob.Reads
import Orc.GenBaseA
/-! A table that is drawn as it is read has the law of the table drawn in full. -/
namespace Skel
open Dist Prog MlDsa MlDsa.Orc MlDsa.Cover
variable {Q A Q' A' Q'' A'' J C α β τ σ : Type}

theorem via_bind' (f : τ → Q → Prog Q' A' (A × τ)) (T : Prog Q A α) (k : α → Prog Q A β) (t : τ) :
    (T.bind k).via f t = (T.via f t).bind fun r => (k r.1).via f r.2 := by
  induction T generalizing t with
  | ret a => rfl
  | ask q k ih => simp only [Prog.bind, via, bind_bind, ih]
  | coin d k ih => simp only [Prog.bind, via, ih]
theorem via_map' (f : τ → Q → Prog Q' A' (A × τ)) (T : Prog Q A α) (g : α → β) (t : τ) :
    (T.map g).via f t = (T.via f t).map fun r => (g r.1, r.2) := via_bind' ..
theorem via_over (V : Wrapper Q A Q' A') (W : Wrapper Q' A' Q'' A'') (T : Prog Q A α) (s : V.σ × W.σ) :
    T.via (V.over W).step s = ((T.via V.step s.1).via W.step s.2).map fun r => (r.1.1, r.1.2, r.2) := by
  induction T generalizing s with
  | ret a => rfl
  | ask q k ih =>
    simp only [via, via_bind', bind_map', Wrapper.over, map_bind']
    exact congrArg _ (funext fun r => ih r.1.1 (r.1.2, r.2))
  | coin d k ih => exact congrArg _ (funext fun b => ih b s)
theorem run_over (V : Wrapper Q A Q' A') (W : Wrapper Q' A' Q'' A'') (T : Prog Q A α) :
    (V.over W).run T = (W.run (V.run T)).map fun r => (r.1.1, r.1.2, r.2) := via_over ..
theorem budget_bindK {c : Q → Nat} {n m : Nat} {p : α → Prop} {P : Prog Q A α} {k : α → Prog Q A β}
    (hP : Budget c P n) (hp : Rets p P) (hk : ∀ a, p a → Budget c (k a) m) : Budget c (P.bind k) (n + m) := by
  induction P generalizing n with
  | ret x => exact (hk x hp).mono (by omega)
  | ask q k' ih => have := hP.1; exact ⟨by omega, fun a => (ih a (hP.2 a) (hp a)).mono (by omega)⟩
  | coin d k' ih => exact fun b hb => ih b (hP b hb) (hp b hb)
theorem budget_viaK {c : Q → Nat} {c' : Q' → Nat} {f : τ → Q → Prog Q' A' (A × τ)} {I : τ → Prop}
    (hf : ∀ t q, I t → Budget c' (f t q) (c q)) (hI : ∀ t q, I t → Rets (fun r => I r.2) (f t q))
    {T : Prog Q A α} {n : Nat} (h : Budget c T n) {t : τ} (ht : I t) : Budget c' (T.via f t) n := by
  induction T generalizing n t with
  | ret x => trivial
  | ask q k ih => have := h.1; exact (budget_bindK (hf t q ht) (hI t q ht) fun r hr => ih r.1 (h.2 r.1) hr).mono (by omega)
  | coin d k ih => exact fun b hb => ih b (h b hb) ht

theorem Prog.Alike.via {T T' : Prog Q A α} (h : T.Alike T') (f : τ → Q → Prog Q' A' (A × τ)) (t : τ) :
    (T.via f t).Alike (T'.via f t) := fun _ st s g => by
  have a := fun U : Prog Q A α => E_run_via f st U t s fun r => g ((r.1, r.2.1), r.2.2)
  exact (a T).trans ((h _ _ _ _).trans (a T').symm)
theorem Prog.Alike.map {T T' : Prog Q A α} (h : T.Alike T') (f : α → β) : (T.map f).Alike (T'.map f) := fun _ st s g => by
  rw [E_run_map, E_run_map]; exact h _ _ _ _
theorem Prog.Alike.coin (d : Dist β) {k k' : β → Prog Q A α} (h : ∀ b, (k b).Alike (k' b)) :
    (Prog.coin d k).Alike (.coin d k') := fun _ st s => bind_congr (Eqv.refl d) fun b => h b _ st s
theorem Prog.Alike.out {T T' : Prog Q A α} (h : T.Alike T') (S : Sys Q A) : Eqv (T.out S) (T'.out S) := fun g => by
  simp only [Prog.out, E_map, E_bind]; exact E_congr _ fun s => h _ _ _ _

namespace Reads
/-- The program on the table e. -/
def fix (e : J → C) : Reads J C Q A α → Prog Q A α
  | .ret x => .ret x
  | .ask (.inl q) k => .ask q fun a => fix e (k (.inl a))
  | .ask (.inr j) k => fix e (k (.inr (e j)))
  | .coin d k => .coin d fun b => fix e (k b)
variable (e : J → C)
theorem fix_bind (T : Reads J C Q A α) (k : α → Reads J C Q A β) : fix e (T.bind k) = (fix e T).bind fun a => fix e (k a) := by
  induction T with
  | ret a => rfl
  | ask q g ih => cases q <;> simp only [Prog.bind, fix, ih]
  | coin d g ih => simp only [Prog.bind, fix, ih]
theorem fix_map (T : Reads J C Q A α) (g : α → β) : fix e (T.map g) = (fix e T).map g := fix_bind ..
theorem fix_up (T : Prog Q A α) : fix e (up T) = T := by
  induction T with
  | ret a => rfl
  | ask q g ih => simp only [up, fix, ih]
  | coin d g ih => simp only [up, fix, ih]
theorem fix_read (j : J) : fix e (read j : Reads J C Q A C) = .ret (e j) := rfl
theorem fix_fail : fix e (Prog.fail : Reads J C Q A α) = Prog.fail := congrArg (Prog.coin _) (funext fun b => b.elim)
theorem fix_via (f : τ → Q' → Reads J C Q A (A' × τ)) (T : Prog Q' A' α) (t : τ) :
    fix e (T.via f t) = T.via (fun t q => fix e (f t q)) t := by
  induction T generalizing t with
  | ret a => rfl
  | ask q g ih => simp only [via, fix_bind, ih]
  | coin d g ih => simp only [via, fix, ih]
/-- A wrapper that passes reads on. -/
theorem fix_pass {f : τ → Q' ⊕ J → Reads J C Q A ((A' ⊕ C) × τ)} {g : τ → Q' → Prog Q A (A' × τ)}
    (h : ∀ t q, fix e (f t (.inl q)) = (g t q).map fun r => (.inl r.1, r.2)) (h' : ∀ t j, fix e (f t (.inr j)) = .ret (.inr (e j), t))
    (T : Reads J C Q' A' α) (t : τ) : fix e (T.via f t) = (fix e T).via g t := by
  induction T generalizing t with
  | ret a => rfl
  | ask q k ih => cases q <;> simp only [via, fix, fix_bind, h, h', map_bind', Prog.bind, ih]
  | coin d k ih => simp only [via, fix, ih]
theorem up_budget {c : Q ⊕ J → Nat} {c' : Q → Nat} (h : ∀ q, c (.inl q) ≤ c' q) {T : Prog Q A α} {n : Nat} (b : Budget c' T n) :
    Budget c (up T : Reads J C Q A α) n := by
  induction T generalizing n with
  | ret a => trivial
  | ask q k ih =>
    have := h q
    unfold up
    refine ⟨Nat.le_trans this b.1, fun a => ?_⟩
    cases a with
    | inl a => exact (ih a (b.2 a)).mono (by omega)
    | inr x => exact budget_fail _ _
  | coin d k ih => exact fun x hx => ih x (b x hx)
theorem up_free {c : Q ⊕ J → Nat} (T : Prog Q A α) (h : ∀ q, c (.inl q) = 0) : Budget c (up T : Reads J C Q A α) 0 :=
  up_budget (c' := fun _ => 0) (fun q => Nat.le_of_eq (h q)) (by
    induction T with
    | ret a => trivial
    | ask q k ih => exact ⟨Nat.le_refl _, ih⟩
    | coin d k ih => exact fun b _ => ih b)
theorem read_budget {c : Q ⊕ J → Nat} {n : Nat} (j : J) (h : c (.inr j) ≤ n) : Budget c (read j : Reads J C Q A C) n :=
  ⟨h, fun a => by cases a <;> first | exact budget_fail _ _ | trivial⟩
theorem up_rets {p : α → Prop} {T : Prog Q A α} (h : Rets p T) : Rets p (up T : Reads J C Q A α) := by
  induction T with
  | ret a => exact h
  | ask q k ih => unfold up; exact fun a => by cases a <;> first | exact ih _ (h _) | exact rets_fail _
  | coin d k ih => exact fun b hb => ih b (h b hb)

variable [DecidableEq J]
def over (τ : Table J C) (e : J → C) (j : J) : C := (look τ j).getD (e j)
theorem over_set {τ : Table J C} {j : J} (h : look τ j = none) (x : C) : over τ (setAt e j x) = over ((j, x) :: τ) e :=
  funext fun i => by
    unfold over setAt
    by_cases a : i = j
    · subst a; simp [look, h]
    · simp [look, a, Ne.symm a]
variable {law : J → Dist C}
theorem draw_eq {D : Dist (J → C)} (hm : D.mass = 1) (hr : ∀ j G, D.E G = (law j).E fun x => D.E fun e => G (setAt e j x))
    (T : Reads J C Q A α) (t : Table J C) (st : Step σ Q A) (s : σ) (g : α × σ → Rat) :
    ((T.via (draw law) t).run st s).E (fun r => g (r.1.1, r.2)) = D.E fun e => ((fix (over t e) T).run st s).E g := by
  induction T generalizing t s with
  | ret a => simp only [via, fix, run, E_pure]; rw [E_const, hm, Rat.one_mul]
  | ask q k ih =>
    cases q with
    | inl q => simp only [via, draw, Prog.bind, fix, run, E_bind, ih]; exact E_comm ..
    | inr j =>
      simp only [via, draw, fix]
      cases h : look t j with
      | some x => simp only [Prog.bind, ih, over, h, Option.getD_some]
      | none =>
        simp only [Prog.bind, run, E_bind, ih]
        rw [hr j]
        refine E_congr _ fun x => E_congr _ fun e => ?_
        rw [over_set e h, show over ((j, x) :: t) e j = x by simp [over, look]]
  | coin d k ih => simp only [via, fix, run, E_bind, ih]; exact E_comm ..
/-- **Lazy and eager drawing.** -/
theorem drawn_eq {D : Dist (J → C)} (hm : D.mass = 1) (hr : ∀ j G, D.E G = (law j).E fun x => D.E fun e => G (setAt e j x))
    (T : Reads J C Q A α) : (drawn law T).Alike (.coin D fun e => fix e T) := fun _ st s g => by
  unfold drawn
  rw [E_run_map, draw_eq hm hr]
  simp only [run, E_bind]; rfl
theorem draw_budget {c : Q → Nat} (e₀ : J → C) (T : Reads J C Q A α) (t : Table J C) {n : Nat}
    (h : ∀ e, Budget c (fix (over t e) T) n) : Budget c (T.via (draw law) t) n := by
  induction T generalizing t n with
  | ret a => trivial
  | ask q k ih =>
    cases q with
    | inl q => exact ⟨(h e₀).1, fun a => ih _ t fun e => (h e).2 a⟩
    | inr j =>
      simp only [via, draw]
      cases z : look t j with
      | some x => exact ih _ t fun e => by have := h e; simp only [fix, over, z, Option.getD_some] at this; exact this
      | none =>
        exact fun x _ => ih _ _ fun e => by
          have := h (setAt e j x)
          rw [fix, over_set e z, show over ((j, x) :: t) e j = x by simp [over, look]] at this
          exact this
  | coin d k ih => exact fun b hb => ih b t fun e => h e b hb
theorem drawn_budget {c : Q → Nat} (e₀ : J → C) {T : Reads J C Q A α} {n : Nat} (h : ∀ e, Budget c (fix e T) n) :
    Budget c (drawn law T) n := budget_map (draw_budget e₀ T [] fun _ => h _) _
theorem prodF_resample (d : Dist C) (hd : d.mass = 1) (e₀ : J → C) {u : List J} (hn : u.Nodup) {j : J} (hj : j ∈ u)
    (G : (J → C) → Rat) : (prodF (fun _ => d) e₀ u).E G = d.E fun x => (prodF (fun _ => d) e₀ u).E fun e => G (setAt e j x) := by
  rw [prodF_extract _ e₀ hn hj (e₀ j)]
  refine E_congr _ fun x => ?_
  rw [prodF_extract (fun _ => d) e₀ hn hj (e₀ j) fun e => G (setAt e j x)]
  simp only [setAt_setAt]
  rw [E_const, hd, Rat.one_mul]
end Reads
end Skel

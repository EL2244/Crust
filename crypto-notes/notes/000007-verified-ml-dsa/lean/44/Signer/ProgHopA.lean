import Signer.Mid
import Signer.Lattice
import Quant.Fresh
import Quant.Tools
/-! Tools for the hop to simulated attempts, and the hybrid systems. -/
namespace MlDsa.Signer.Hop
open Skel Skel.Q Skel.Dist Classical Spec
open Problems (Y Mat tOf unifT)
open Modular (Fq)
variable {G : Reg XQ Y} {α β : Type}

theorem full_uY : Full uY := ⟨FinSum.nodup_univ, FinSum.mem_univ⟩
theorem pv_read (h : XQ → Y) (g : Y → Rat) (l : Book) (p : XQ) : pv h g (l.read p) = g (over l.ov h p) := by
  unfold Book.read over
  cases look l.ov p <;> rfl
theorem pv_read_map (h : XQ → Y) (g : β → Rat) (l : Book) (p : XQ) (f : Y → β) :
    pv h g ((l.read p).map f) = g (f (over l.ov h p)) := by
  rw [Prog.map, pv_bind, pv_read]; rfl
theorem pv_subst_read (h : XQ → Y) (g : β → Rat) (l : Book) (P : Orc β) : pv h g (Cover.subst l.read P) = pv (over l.ov h) g P := by
  induction P with
  | ret a => rfl
  | ask p k ih => rw [Cover.subst, pv_bind, pv_read, ih]; rfl
  | coin d k ih => exact E_congr _ ih
theorem budget_read (l : Book) (p : XQ) (f : Y → β) : Prog.Budget (fun _ => 1) ((l.read p).map f) 1 := by
  unfold Book.read
  cases look l.ov p
  · exact ⟨Nat.le_refl 1, fun _ => trivial⟩
  · trivial

/-- As ev_via_le, with a relation that reads the rest of a budget. -/
theorem ev_via_le_bud {X Y Q A τ σ : Type} [DecidableEq X] {R : Reg X Y} {f : τ → Q → Prog X Y (A × τ)}
    {f' : σ → Q → Prog X Y (A × σ)} {u : τ → Table X Y} {u' : σ → Table X Y} (h h' : X → Y) (c : Q → Nat) (Rel : Nat → τ → σ → Prop)
    (ho : ∀ n t s, Rel n t s → over (u t) h = over (u' s) h')
    (hs : ∀ n t s q g g', c q ≤ n → Rel n t s → (∀ a t' s', Rel (n - c q) t' s' → g (a, t') ≤ g' (a, s')) →
      pv h g (f t q) ≤ pv h' g' (f' s q))
    {g : α × τ → Rat} {g' : α × σ → Rat} (hg : ∀ n a t s, Rel n t s → g (a, t) ≤ g' (a, s))
    (T : QP R Q A α) {n : Nat} (hT : T.Budget c 0 n) {t : τ} {s : σ} (hr : Rel n t s) (v : R.V) :
    ev h g (T.via f u t) v ≤ ev h' g' (T.via f' u' s) v := by
  induction T generalizing n t s v with
  | ret x => exact Rat.mul_le_mul_of_nonneg_left (hg n x t s hr) (R.nrm_nonneg v)
  | ask q k ih =>
    simp only [QP.via, ev_ofProg_bind]
    exact hs n t s q _ _ hT.1 hr fun a t' s' r => ih a (hT.2 a) r v
  | coin d k ih => exact E_mono_supp fun b hb => ih b (hT b hb) hr v
  | meas I k ih => exact lsum_le fun o _ => ih o (hT o) hr _
  | qry x k ih =>
    show ev h g _ (R.orc (over (x ++ u t) h) v) ≤ ev h' g' _ (R.orc (over (x ++ u' s) h') v)
    rw [over_append, over_append, ho n t s hr]
    exact ih hT.2 hr _

theorem close_scale {P Q : Skel.Dist β} {δ c : Rat} (h : Close δ P Q) (hc : 0 ≤ c) (F : β → Rat) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ c) :
    P.E F ≤ Q.E F + δ * c := by
  by_cases z : c = 0
  · subst z
    have e : F = fun _ => 0 := funext fun x => Rat.le_antisymm (hF x).2 (hF x).1
    rw [e, E_zero, E_zero, Rat.mul_zero, Rat.add_zero]
  · have i := inv_nonneg' hc
    have a := h (fun x => c⁻¹ * F x) fun x => ⟨Rat.mul_nonneg i (hF x).1, by
      have := Rat.mul_le_mul_of_nonneg_left (hF x).2 i
      rwa [Rat.inv_mul_cancel _ z] at this⟩
    rw [E_mul_left, E_mul_left] at a
    have b := Rat.mul_le_mul_of_nonneg_left a hc
    rw [Rat.mul_add, ← Rat.mul_assoc, ← Rat.mul_assoc, Rat.mul_inv_cancel _ z, Rat.one_mul, Rat.one_mul, Rat.mul_comm c δ] at b
    exact b
theorem look_cons' {X Y : Type} [DecidableEq X] (x z : X) (y : Y) (τ : Table X Y) :
    look ((x, y) :: τ) z = if x = z then some y else look τ z := rfl
theorem hit_le {X Y γ : Type} [DecidableEq X] (S : Skel.Dist γ) (pt : γ → X) {π : Rat} (h : ∀ x, S.Pr (fun m => decide (pt m = x)) ≤ π)
    (τ : Table X Y) : S.E (fun m => ind (look τ (pt m)).isSome) ≤ τ.length * π := by
  induction τ with
  | nil =>
    rw [show (fun m => ind (look ([] : Table X Y) (pt m)).isSome) = fun _ => 0 from rfl, E_zero]
    exact le_of_eq' (by simp)
  | cons e τ ih =>
    obtain ⟨x, y⟩ := e
    have a : S.E (fun m => ind (look ((x, y) :: τ) (pt m)).isSome) ≤
        S.E fun m => ind (decide (pt m = x)) + ind (look τ (pt m)).isSome := E_mono _ fun m => by
      rw [look_cons']
      by_cases c : x = pt m
      · rw [if_pos c, decide_eq_true c.symm]
        have := ind_nonneg (look τ (pt m)).isSome
        show (1 : Rat) ≤ 1 + _
        grind
      · rw [if_neg c, decide_eq_false fun z => c z.symm, ind_false, Rat.zero_add]
    rw [E_add] at a
    have b := h x
    unfold Dist.Pr at b
    rw [List.length_cons, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
    grind

variable (A : Mat) (chal : Y → Sig.NP Int) (s : Nat → Int) (t : List Fq)
/-- The point of an attempt with the mask m. -/
def maskPt (r : Req) (m : Nat → Int) : XQ := hpt (r.μ ++ high (commitment A r m))
theorem maskPt_le {δ : Rat} (hδ : Spread δ A) (r : Req) (x : XQ) :
    maskLaw.Pr (fun m => decide (maskPt A r m = x)) ≤ (1 + δ) / 2 ^ 5589 := by
  refine Rat.le_trans (E_mono _ fun m => ?_) (hδ.entropy r (x.2.1.drop r.μ.length))
  dsimp only
  by_cases c : maskPt A r m = x
  · rw [decide_eq_true c, decide_eq_true (by rw [← c]; exact (List.drop_left ..).symm)]
  · rw [decide_eq_false c]; exact ind_nonneg _

/-- The simulated attempts, and the real ones after them. -/
abbrev HSt := Book × List (Req × View)
/-- The first i attempts are simulated. -/
noncomputable def hyb (i : Nat) (w : HSt) : Low → Orc (LowAns × HSt)
  | .inl p => (w.1.read p).map fun y => (.inl y, w)
  | .inr r => if w.1.length < i then .coin (unifT Y) fun Y => .coin (simView A chal t r Y) fun v => .ret (.inr v.1, ((r, v.1), v.2) :: w.1, w.2)
    else .coin maskLaw fun m => (w.1.read (maskPt A r m)).map fun Y =>
      (.inr (realView A chal s r m Y), w.1, (r, realView A chal s r m Y) :: w.2)
variable (fin : α → List (Req × View) → Orc Bool)
noncomputable def hybGame (i : Nat) (B : QP G Low LowAns α) (w : HSt) : QP G XQ Y Bool :=
  (B.via (hyb A chal s t i) (·.1.ov) w).bind fun r => .ofProg (Cover.subst r.2.1.read (fin r.1 (r.2.2 ++ r.2.1.map (·.1))))

/-- An entry in the table is an entry in the book. -/
theorem shift_le (l : Book) (e : Req × View) (z : List Int) (hx : look l.ov (hpt (e.1.μ ++ e.2.w1)) = none) (h : XQ → Y)
    (B : QP G Low LowAns α) (v : G.V) :
    ev (over [(hpt (e.1.μ ++ e.2.w1), e.2.y)] h) ind (hybGame A chal s t fin l.length B (l, [e])) v ≤
      ev h ind (hybGame A chal s t fin (l.length + 1) B ((e, z) :: l, [])) v := by
  have o : over l.ov (over [(hpt (e.1.μ ++ e.2.w1), e.2.y)] h) = over (Book.ov ((e, z) :: l)) h := by
    funext p
    show over l.ov _ p = over ((hpt (e.1.μ ++ e.2.w1), e.2.y) :: l.ov) h p
    unfold over
    rw [look_cons', look_cons']
    by_cases c : hpt (e.1.μ ++ e.2.w1) = p
    · rw [if_pos c, if_pos c, ← c, hx]; rfl
    · rw [if_neg c, if_neg c]; rfl
  unfold hybGame
  rw [ev_bind_ofProg, ev_bind_ofProg]
  refine Quant.ev_via_le _ _ (fun w w' : HSt => w.1 = l ∧ w'.1 = (e, z) :: l ∧ w.2 = w'.2 ++ [e]) (fun w w' k => by rw [k.1, k.2.1, o])
    (fun w w' q g g' k _ hg => ?_) (fun _ => (pv_test _ (test_ind id) _).1) (fun a w w' k => ?_) B ⟨rfl, rfl, rfl⟩ v
  · obtain ⟨l₁, m₁⟩ := w
    obtain ⟨l₂, m₂⟩ := w'
    obtain ⟨rfl, rfl, rfl⟩ : l₁ = l ∧ l₂ = (e, z) :: l ∧ m₁ = m₂ ++ [e] := k
    cases q with
    | inl p =>
      simp only [hyb, pv_read_map, o]
      exact hg _ _ _ ⟨rfl, rfl, rfl⟩
    | inr r =>
      simp only [hyb, List.length_cons, Nat.lt_irrefl, if_false]
      refine E_mono _ fun m => ?_
      simp only [pv_read_map, o]
      exact hg _ _ _ ⟨rfl, rfl, rfl⟩
  · obtain ⟨l₁, m₁⟩ := w
    obtain ⟨l₂, m₂⟩ := w'
    obtain ⟨rfl, rfl, rfl⟩ : l₁ = l ∧ l₂ = (e, z) :: l ∧ m₁ = m₂ ++ [e] := k
    simp only [pv_subst_read, o, List.append_assoc, List.map_cons, List.cons_append, List.nil_append]
    exact Rat.le_refl

theorem real_le_hyb (B : QP G Low LowAns α) (h : XQ → Y) (v : G.V) :
    ev h ind ((B.via (realStep A chal s) (fun _ => []) []).bind fun r => .ofProg (fin r.1 r.2)) v ≤
      ev h ind (hybGame A chal s t fin 0 B ([], [])) v := by
  have o : over (Book.ov []) h = h := rfl
  unfold hybGame
  rw [ev_bind_ofProg, ev_bind_ofProg]
  refine Quant.ev_via_le _ _ (fun l (w : HSt) => w = ([], l)) (fun l w k => by rw [k]; rfl)
    (fun l w q g g' k _ hg => ?_) (fun _ => (pv_test _ (test_ind id) _).1) (fun a l w k => ?_) B rfl v
  · subst k
    cases q with
    | inl p =>
      simp only [hyb, pv_read_map, o]
      exact hg _ _ _ rfl
    | inr r =>
      simp only [hyb, Nat.not_lt_zero, if_false]
      refine E_mono _ fun m => ?_
      simp only [pv_read_map, o]
      exact hg _ _ _ rfl
  · subst k
    simp only [pv_subst_read, o, List.map_nil, List.append_nil]
    exact Rat.le_refl
theorem hyb_le_sim (B : QP G Low LowAns α) {N : Nat} (hN : B.Budget Low.isReq 0 N) (h : XQ → Y) (v : G.V) :
    ev h ind (hybGame A chal s t fin N B ([], [])) v ≤ ev h ind ((B.via (simStep A chal t) Book.ov []).bind fun r =>
      .ofProg (Cover.subst r.2.read (fin r.1 (r.2.map (·.1))))) v := by
  unfold hybGame
  rw [ev_bind_ofProg, ev_bind_ofProg]
  refine ev_via_le_bud _ _ Low.isReq (fun n (w : HSt) l => w = (l, []) ∧ l.length + n ≤ N) (fun n w l k => by rw [k.1])
    (fun n w l q g g' c k hg => ?_) (fun n a w l k => ?_) B hN ⟨rfl, by simp⟩ v
  · obtain ⟨rfl, k⟩ := k
    cases q with
    | inl p =>
      simp only [hyb, simStep, pv_read_map]
      exact hg _ _ _ ⟨rfl, k⟩
    | inr r =>
      have c' : 1 ≤ n := c
      simp only [hyb, simStep, if_pos (show l.length < N by omega)]
      exact E_mono _ fun y => E_mono _ fun x => hg _ _ _ ⟨rfl, by show l.length + 1 + (n - 1) ≤ N; omega⟩
  · obtain ⟨rfl, -⟩ := k
    exact Rat.le_refl
end MlDsa.Signer.Hop

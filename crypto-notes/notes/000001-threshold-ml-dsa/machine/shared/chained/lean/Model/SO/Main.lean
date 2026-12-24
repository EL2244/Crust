import Model.SO.Step
import Model.RO.Stmt2
namespace E2E.RO.Open
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.SK
variable {K : Kem1}

theorem budget_filt (W : Nat → Cmt) {α : Type} (c : RCmd K → Nat) (T : Prog (RCmd K) (RAns K) α) (n : Nat) (h : Budget c T n) :
    Budget c (filt W T) n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih =>
    unfold filt; split
    · exact ⟨h.1, fun a => ih a _ (h.2 a)⟩
    · exact (ih _ _ (h.2 _)).mono (Nat.sub_le _ _)
  | coin d k ih => exact fun b hb => ih b n (h b hb)
theorem wake_stop {W : Nat → Cmt} (s : RWorld K) {q : RCmd K} (h : ¬ Pass W q) : s.wake q = s := by
  cases q <;> first | rfl | exact absurd trivial h

attribute [local irreducible] xstep rstep in
theorem filt_le {W : Nat → Cmt} (cap : Caps) (np : Nat) (named : Bool) (E : Env) {α σ : Type} (st : Step σ (BQ K) (BA K))
    (T : Prog (RCmd K) (RAns K) α) (s : RWorld K) (v : σ) (I : WInv W s) {g g' : (α × RWorld K) × σ → Rat}
    (h : ∀ x s v, WInv W s → g ((x, s), v) ≤ g' ((x, s), v)) (h0 : ∀ r, 0 ≤ g' r) :
    ((T.via (xctrl W cap E np named) s).run st v).E g ≤ (((filt W T).via (rctrl (fitted W) cap E np named) s).run st v).E g' := by
  induction T generalizing s v with
  | ret x => simp only [filt, via, run, E_pure]; exact h x s v I
  | ask q k ih =>
    have z : ∀ (f : RAns K × RWorld K → BP K (α × RWorld K)) (T : BP K (α × RWorld K)),
        (((Prog.fail : RP K).bind f).run st v).E g ≤ (T.run st v).E g' := fun f T => by
      simp only [Prog.fail, Prog.bind, run, E_bind, E_zero_dist]; exact E_nonneg _ h0
    unfold filt
    by_cases b : Pass W q
    · rw [if_pos b]
      rcases pass_eq cap E np named (I.wake q) q b with e | ⟨e, x⟩
      · rw [via, xctrl, e]; exact z _ _
      · simp only [via, E_run_bind]
        have kp := kp_step cap E np named (I.wake q) q b x
        rw [xctrl, e, rctrl]
        exact kp.E_le _ _ fun x t J => ih x.1 x.2 t J
    · rw [if_neg b, via, xctrl, wake_stop s b]
      rcases stop_eq cap E np named I q b with e | e <;> rw [e]
      · exact ih _ s v I
      · exact z _ _
  | coin d k ih => simp only [filt, via, run, E_bind]; exact E_mono _ fun b => ih b s v I

theorem wplay_le {W : Nat → Cmt} (cap : Caps) (np : Nat) (named : Bool) (S : Sys (BQ K) (BA K)) {α : Type} (A : RAdv K α)
    {pr pr' : RWorld K → Prop} (hp : ∀ s, WInv W s → pr s → pr' s) (fin fin' : Env → α → RWorld K → BP K Bool)
    (h : ∀ E x s, WInv W s → fin E x s = fin' E x s ∨ fin E x s = .ret false) :
    wplay W cap np named pr A fin S ≤ rplay (fitted W) cap np named pr' (filtered W A) fin' S := by
  unfold wplay rplay rprog filtered
  refine E_mono _ fun E => ?_
  rw [Pr_out_bind, Pr_out_bind]
  refine E_mono _ fun v => filt_le cap np named E _ (A E) {} v WInv.init (fun x s v I => ?_) fun _ => E_nonneg _ fun _ => ind_nonneg _
  dsimp only
  have no : ∀ T : BP K Bool, (((.ret false : BP K Bool).run S.step v).E fun z => ind z.1) ≤ (T.run S.step v).E fun z => ind z.1 :=
    fun T => by simp only [run, E_pure, ind_false]; exact E_nonneg _ fun _ => ind_nonneg _
  by_cases c : pr s
  · rw [if_pos c, if_pos (hp s I c)]
    rcases h E x s I with e | e <;> rw [e]
    · exact Rat.le_refl
    · exact no _
  · rw [if_neg c]; exact no _
theorem forged_cases {exc exc' : RWorld K → Key → Bytes → Prop} (E : Env) (o : Key × Bytes × Bytes) (s : RWorld K)
    (h : exc' s o.1 o.2.1 → exc s o.1 o.2.1) : rforged exc E o s = rforged exc' E o s ∨ rforged exc E o s = .ret false := by
  unfold rforged
  by_cases b : RBorn s o.1 ∧ ¬ exc s o.1 o.2.1
  · exact .inl (by rw [if_pos b, if_pos ⟨b.1, fun e => b.2 (h e)⟩])
  · exact .inr (if_neg b)

section
variable {W : Nat → Cmt} {s : RWorld K} (I : WInv W s) {k : Key} {M : Bytes}
include I
theorem signed_back (h : RSigned (fitted W) s k M) : WSigned W s k M := by
  obtain ⟨hd, rid, k', th, J, a, b, c, ne, all⟩ := h
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ ne
  have f : FitTask W hd := I.log _ (all i hi)
  refine ⟨hd, rid, k', th, J, a, b, c, f.1.1, f.2 a, fun j hj hc => all _ (List.mem_filter.2 ⟨List.mem_map_of_mem hj, ?_⟩)⟩
  have x : ((fitted W).par hd).C (oldId j) = ((fitted W).com hd.desc).bad j := dif_pos j.isLt
  rw [x, fitted_com f.1.1]; simp [Cmt.bad, hc]
theorem quorum_fit {d : Nat} {L : List (Fin 128)} (q : Quorum (fitted W) d L)
    (h : ∀ i ∈ L, ((fitted W).com d).cor i = true ∨ ∃ x, x ∈ s.disk (d, i)) : (W d).Fit2 := by
  refine Classical.byContradiction fun c => ?_
  have e : (fitted W).com d = dummy := if_neg c
  have l := q.2.2
  rw [e] at l h
  cases L with
  | nil => exact absurd l (by decide)
  | cons i L =>
    rcases h i List.mem_cons_self with x | ⟨x, hx⟩
    · cases x
    · exact c (I.disk _ x hx)
theorem level1_back (h : RLevel1 (fitted W) s k M) : WLevel1 W s k M := by
  obtain ⟨d, L, q, all⟩ := h
  have f := quorum_fit I q fun i m => (all i m).imp_right fun ⟨_, _, x, a, _⟩ => ⟨x, a⟩
  unfold Quorum at q
  rw [fitted_com f] at q all
  exact ⟨d, L, f, q, all⟩
theorem level4_back (h : RLevel4 (fitted W) s k M) : WLevel4 W s k M := by
  obtain ⟨d, L, name, q, all⟩ := h
  have f := quorum_fit I q fun i m => (all i m).imp_right fun ⟨x, a, _⟩ => ⟨x, a⟩
  unfold Quorum at q
  rw [fitted_com f] at q all
  exact ⟨d, L, name, f, q, all⟩
end

end E2E.RO.Open

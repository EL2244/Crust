import Frm.MacInst
namespace Frm.Mut
open Skel Skel.Prog Skel.Dist Comp Classical
variable {H B A C A' C' K S Pt : Type}

/-- All records hold one value x, uniform on u, which is also their public data. The adversary has no call. -/
noncomputable def secret (Pt : Type) (u : List K) : Src Pt K K Empty Empty :=
  ⟨K, unif u, fun x _ => .pure (some (x, x), x), fun _ e => e.elim⟩
/-- Honest calls, a guess by the adversary's calls alone, and honest calls that give the value. -/
noncomputable def guessIn (pre : Prog H B Unit) (P : Prog A C K) (post : Prog H B (Option K)) : Prog (H ⊕ A) (B ⊕ C) Bool :=
  (inL pre).bind fun _ => (inR P).bind fun y => (inL post).map fun o => decide (o = some y)

theorem run_guess (R : Res H B A C) (pre : Prog H B Unit) (P : Prog A C K) (post : Prog H B (Option K)) (z : R.σ) :
    ((guessIn pre P post).run R.sys.step z).E (fun r => ind r.1) = (pre.run R.hon z).E fun r => (P.run R.adv r.2).E fun y =>
      (post.run R.hon y.2).E fun o => ind (decide (o.1 = some y.1)) := by
  rw [guessIn, E_run_bind, run_inL]
  refine E_congr _ fun r => ?_
  rw [E_run_bind, run_inR]
  refine E_congr _ fun y => ?_
  rw [E_run_map, run_inL]
theorem E_guess (R : Res H B A C) (pre : Prog H B Unit) (P : Prog A C K) (post : Prog H B (Option K)) :
    ((guessIn pre P post).out R.sys).E ind = R.init.E fun z => (pre.run R.hon z).E fun r => (P.run R.adv r.2).E fun y =>
      (post.run R.hon y.2).E fun o => ind (decide (o.1 = some y.1)) := (E_out _ _ _).trans (E_congr _ (run_guess R pre P post))
theorem E_after (R : Res H B A C) (a : A) (pre : Prog H B Unit) (P : Prog A C K) (post : Prog H B (Option K)) :
    ((Prog.ask (.inr a) fun _ => guessIn pre P post).out R.sys).E ind = R.init.E fun z => (R.adv z a).E fun w =>
      (pre.run R.hon w.2).E fun r => (P.run R.adv r.2).E fun y => (post.run R.hon y.2).E fun o => ind (decide (o.1 = some y.1)) :=
  (E_out _ _ _).trans (E_congr _ fun z => (E_ask _ _ _ _ _).trans ((sys_inr R z a _).trans (E_congr _ fun w => run_guess R pre P post w.2)))
theorem on_hon {α : Type} (σ : Simu A' C' A C) (I : Res H B A C) (P : Prog H B α) (t : σ.τ) (z : I.σ) (G) :
    (P.run (σ.on I).hon (t, z)).E G = (P.run I.hon z).E fun r => G (r.1, (t, r.2)) :=
  Prog.run_map (st := I.hon) (st' := (σ.on I).hon) (fun z => (t, z)) (fun _ _ _ => E_map _ _ _) P z G
/-- If the answers of I to the adversary follow a rule k that does not read x, no simulator guesses x with probability above 1/|u|. -/
theorem unguessed (σ : Simu A' C' A C) (I : Res H B A C) {u : List K} (hn : u.Nodup) (Good : K → S → I.σ → Prop) (k : S → A → C × S) (s0 : S)
    {pre : Prog H B Unit} {post : Prog H B (Option K)}
    (h0 : ∀ (F : I.σ → Rat) (g : K → Rat), (∀ x z, Good x s0 z → F z ≤ g x) →
      I.init.E (fun z => (pre.run I.hon z).E fun r => F r.2) ≤ (unif u).E g)
    (hA : ∀ x s z a, Good x s z → ∃ z', Good x (k s a).2 z' ∧ ∀ G, (I.adv z a).E G = G ((k s a).1, z'))
    (hP : ∀ x s z y, Good x s z → (post.run I.hon z).E (fun o => ind (decide (o.1 = some y))) ≤ ind (decide (x = y)))
    (P : Prog A' C' K) : ((guessIn pre P post).out (σ.on I).sys).E ind ≤ (u.length : Rat)⁻¹ := by
  let st : Step S A C := fun s a => .pure (k s a)
  have inner : ∀ x z s a, Good x s z → ∀ (f : C × I.σ → Rat) (f' : C × S → Rat),
      (∀ c t t', Good x t' t → f (c, t) ≤ f' (c, t')) → (∀ r, 0 ≤ f' r) → (I.adv z a).E f ≤ (st s a).E f' := fun x z s a h f f' hf _ => by
    obtain ⟨z', g, e⟩ := hA x s z a h
    rw [e]; exact Rat.le_trans (hf _ _ _ g) (le_of_eq' (E_pure _ _).symm)
  rw [E_guess]
  refine Rat.le_trans (le_of_eq' ((E_map _ _ _).trans (E_congr _ fun z => on_hon σ I pre σ.t0 z _))) ?_
  refine Rat.le_trans (h0 (fun z => (P.run (wrap σ.step I.adv) (σ.t0, z)).E fun y => (post.run (σ.on I).hon y.2).E fun o =>
      ind (decide (o.1 = some y.1))) (fun x => (P.run (wrap σ.step st) (σ.t0, s0)).E fun y => ind (decide (x = y.1))) fun x z h => ?_) ?_
  · refine run_sim (fun (a : σ.τ × I.σ) (b : σ.τ × S) => a.1 = b.1 ∧ Good x b.2 a.2) (fun a b q h f f' hf h0 => ?_) P _ _ ⟨rfl, h⟩ _ _
      (fun y a b h => ?_) fun _ => ind_nonneg _
    · obtain ⟨t, z⟩ := a
      obtain ⟨_, s⟩ := b
      obtain ⟨⟨⟩, h⟩ := h
      rw [E_wrap, E_wrap]
      exact run_sim (fun z s => Good x s z) (fun z s a h => inner x z s a h) _ _ _ h _ _ (fun _ _ _ h => hf _ _ _ ⟨rfl, h⟩) fun _ => h0 _
    · obtain ⟨t, z⟩ := a
      rw [on_hon]; exact hP x _ z y h.2
  · rw [E_comm]
    refine E_le_const _ (natInv_nonneg _) fun y _ => ?_
    have := Rat.mul_le_mul_of_nonneg_left (Mac.point_le hn y.1) (natInv_nonneg u.length)
    rw [E_unif]; rwa [Rat.mul_one] at this
theorem secret_one {u : List K} (hu : u ≠ []) {G : (secret Pt u).σ → Rat} (h : ∀ x, G x = 1) : (secret Pt u).init.E G = 1 :=
  (E_congr _ h).trans (mass_unif hu)
theorem keep0 {Pb X : Type} (v : Pb × X) : Cache.keep (fun _ => none) 0 v 0 = some v := Lss.keep_new v nofun
theorem keep00 {Pb X : Type} (v w : Pb × X) : (Cache.keep (fun _ => none) 0 v).keep 0 w = Cache.keep (fun _ => none) 0 v := by
  rw [Cache.keep, if_pos (keep_some _ _ _)]
theorem leak {δ : Rat} {R : Res H B A' C'} {σ : Simu A' C' A C} {I : Res H B A C} (h : Realizes δ R σ I) {T : Prog _ _ Bool} {ε : Rat}
    (real : (T.out R.sys).E ind = 1) (ideal : (T.out (σ.on I).sys).E ind ≤ ε) : 1 - ε ≤ δ := by
  have := h Bool T ind fun b => by cases b <;> decide
  rw [real] at this; grind

end Frm.Mut

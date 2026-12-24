import Frm.MacDefs
import Frm.LssRun
namespace Frm.Mac
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss
variable {Pt R K Pb L X O σ : Type} [CommRing K] [Mod K X] [Mod K O] {S : Par Pt R K}

theorem Fix.fix_at (v : Fix Pt R K X) (k k' : Nat × Nat) : (v.fix k).at k' = v.at k' := by
  by_cases e : k' = k
  · subst e; simp only [Fix.fix, Fix.at, put_self]; rfl
  · simp only [Fix.fix, Fix.at, put_ne _ _ e]
theorem Fix.fix_keys (v : Fix Pt R K X) (k : Nat × Nat) : (v.fix k).keys = v.keys := rfl
theorem Fix.fix_ext (v : Fix Pt R K X) (k : Nat × Nat) : Ext v.1 (v.fix k).1 := fun k' hk => by
  by_cases e : k' = k
  · subst e; simp only [Fix.fix, Fix.at, put_self]; cases hh : v.1 k' with
    | none => rw [hh] at hk; contradiction
    | some w => rfl
  · exact put_ne _ _ e
theorem Fix.fix_none {v : Fix Pt R K X} {k k' : Nat × Nat} (h : (v.fix k).1 k' = none) : v.1 k' = none := by
  by_cases e : k' = k
  · subst e; simp [Fix.fix, put_self] at h
  · exact (put_ne _ _ e).symm.trans h

structure Core (S : Par Pt R K) (cor : Pt → Bool) (ω : Keys Pt K) (sh : Pt → Cache Pb (Hold Pt R X)) (c : Cache Pb X)
    (v sv : Fix Pt R K X) : Prop where
  link : ∀ k, v.at k = sv.at k
  linkK : v.keys = sv.keys
  unset : ∀ k, v.1 k = none → sv.1 k = none
  unsetK : v.2 = none → sv.2 = none
  held : ∀ i g, (sh i g).isSome → (c g).isSome ∧ (v.1 (g, S.com i)).isSome ∧ v.2.isSome ∧
    sh i g = (c g).map fun y => (y.1, hold S cor (v.at (g, S.com i)) v.keys ω y.2 i)

variable {cor : Pt → Bool} {ω : Keys Pt K} {x0 : X} {sh : Pt → Cache Pb (Hold Pt R X)} {c : Cache Pb X} {v sv : Fix Pt R K X}
theorem Core.read (h : Core S cor ω sh c v sv) (i : Pt) (g : Nat) (x : Pb × X) {p : Pb} (hp : (c.keep g x g).map (·.1) = some p) :
    Core S cor ω (put sh i ((sh i).keep g (p, hold S cor (v.at (g, S.com i)) v.keys ω ((c.keep g x).val x0 g) i))) (c.keep g x)
      (v.fix (g, S.com i)) sv := by
  have ev := v.fix_ext (g, S.com i)
  have ec := keep_ext c g x
  refine ⟨fun k => (v.fix_at _ k).trans (h.link k), h.linkK, fun k hk => h.unset k (Fix.fix_none hk), fun e => (nomatch e),
    fun j a ha => ?_⟩
  rw [Fix.fix_at, Fix.fix_keys]
  have old : (sh j a).isSome → ((c.keep g x) a).isSome ∧ ((v.fix (g, S.com i)).1 (a, S.com j)).isSome ∧
      (v.fix (g, S.com i)).2.isSome ∧
      sh j a = ((c.keep g x) a).map fun y => (y.1, hold S cor (v.at (a, S.com j)) v.keys ω y.2 j) := fun ho => by
    obtain ⟨h1, h2, -, h3⟩ := h.held j a ho
    exact ⟨ec.some h1, ev.some h2, rfl, by rw [ec a h1]; exact h3⟩
  by_cases e : j = i
  · subst e
    rw [put_self] at ha ⊢
    by_cases ho : (sh j a).isSome
    · rw [keep_ext (sh j) g _ a ho]; exact old ho
    · by_cases e' : a = g
      · subst e'
        refine ⟨keep_some c a x, by simp [Fix.fix, put_self], rfl, ?_⟩
        rw [keep_new _ ho]
        cases hy : c.keep a x a with
        | none => rw [hy] at hp; cases hp
        | some y => rw [hy] at hp; cases hp; simp only [Cache.val, hy, Option.map_some, Option.getD_some]
      · rw [keep_ne _ _ e'] at ha; exact absurd ha ho
  · rw [put_ne _ _ e] at ha ⊢; exact old ha

abbrev DS (Pt R K Pb X σ : Type) := (Keys Pt K × Cache Pb X × Fix Pt R K X) × σ
noncomputable def rdH (S : Par Pt R K) (cor : Pt → Bool) (x0 : X) (st : SS σ Pt Pb X) :
    Step (DS Pt R K Pb X σ) (Pt × Nat) (Option (Pb × Hold Pt R X)) := fun s q =>
  ((read1 s.1.2.1 q.1 q.2).run st s.2).map fun x => match x.1.1 with
    | none => (none, ((s.1.1, x.1.2, s.1.2.2), x.2))
    | some p => (some (p, hold S cor (s.1.2.2.at (q.2, S.com q.1)) s.1.2.2.keys s.1.1 (x.1.2.val x0 q.2) q.1),
        ((s.1.1, x.1.2, s.1.2.2.fix (q.2, S.com q.1)), x.2))
section
variable {A C α : Type} (Ω : Dist (Keys Pt K)) (v0 : Fix Pt R K X) (Z : Src Pt Pb X A C)
noncomputable def dH (S : Par Pt R K) (cor : Pt → Bool) (x0 : X) (Ω : Dist (Keys Pt K)) (v0 : Fix Pt R K X) (Z : Src Pt Pb X A C) :
    Step (DS Pt R K Pb X Z.σ) ((Pt × Nat) ⊕ Pt) (Option (Pb × Hold Pt R X) ⊕ (Pt → Nat → K)) := (dealM S cor x0 Ω v0 Z).hon
theorem dH_inl (s : DS Pt R K Pb X Z.σ) (q) : dH S cor x0 Ω v0 Z s (.inl q) =
    ((read1 s.1.2.1 q.1 q.2).run Z.hon s.2).map fun x => match x.1.1 with
      | none => (.inl none, ((s.1.1, x.1.2, s.1.2.2), x.2))
      | some p => (.inl (some (p, hold S cor (s.1.2.2.at (q.2, S.com q.1)) s.1.2.2.keys s.1.1 (x.1.2.val x0 q.2) q.1)),
          ((s.1.1, x.1.2, s.1.2.2.fix (q.2, S.com q.1)), x.2)) := rfl
theorem E_dL (P : Prog (Pt × Nat) (Option (Pb × Hold Pt R X)) α) (s) (G) :
    ((inL P).run (dH S cor x0 Ω v0 Z) s).E G = (P.run (rdH S cor x0 Z.hon) s).E G :=
  E_inL (st := dH S cor x0 Ω v0 Z) (s1 := rdH S cor x0 Z.hon) id (fun s q G => by
    simp only [id, dH_inl, rdH, E_map]
    exact E_congr _ fun x => by rcases x with ⟨⟨_ | p, c⟩, z⟩ <;> rfl) P s G
theorem E_dK (j : Pt) (s) (G) : ((inR (call j)).run (dH S cor x0 Ω v0 Z) s).E G = G (s.1.1 j, s) := by
  have : dH S cor x0 Ω v0 Z s (.inr j) = .pure (.inr (s.1.1 j), s) := rfl
  simp only [call, inR, run, E_bind, this, E_pure]
end
variable (st : SS σ Pt Pb X)

theorem read_sim (h : Core S cor ω sh c v sv) (s : σ) (i : Pt) (g : Nat)
    (f : (Option Pb × Cache Pb (Hold Pt R X)) × DS Pt R K Pb X σ → Rat) (f' : (Option Pb × Cache Pb X) × σ → Rat)
    (hf : ∀ o a c' v' s', Core S cor ω (put sh i a) c' v' sv → Ext c c' → Ext (sh i) a → (o.isSome → (a g).isSome) →
      f ((o, a), ((ω, c', v'), s')) ≤ f' ((o, c'), s')) :
    ((read1 (sh i) i g).run (rdH S cor x0 st) ((ω, c, v), s)).E f ≤ ((read1 c i g).run st s).E f' := by
  simp only [read1, run, E_bind, rdH, E_map, E_run_map]
  refine E_mono _ fun r => ?_
  rcases r with ⟨_ | x, t⟩
  · simp only [run, E_pure]
    exact hf none _ c v t (by rw [put_id]; exact h) (Ext.refl _) (Ext.refl _) (fun h => by cases h)
  · simp only [run, E_pure]
    cases hp : (c.keep g x g).map (·.1) with
    | none => have := keep_some c g x; rw [Option.map_eq_none_iff] at hp; rw [hp] at this; cases this
    | some p =>
      simp only [run, E_pure]
      have hc := h.read (x0 := x0) i g x hp
      have h3 := (hc.held i g (by rw [put_self]; exact keep_some _ _ _)).2.2.2
      rw [put_self] at h3
      rw [h3, Option.map_map, show ((fun x : Pb × Hold Pt R X => x.1) ∘ fun y : Pb × X =>
        (y.1, hold S cor ((v.fix (g, S.com i)).at (g, S.com i)) (v.fix (g, S.com i)).keys ω y.2 i)) = (·.1) from rfl, hp]
      exact hf (some p) _ _ _ t hc (keep_ext _ _ _) (keep_ext _ _ _) fun _ => keep_some _ _ _

theorem readAll_sim (i : Pt) (l : List Nat) : ∀ {sh : Pt → Cache Pb (Hold Pt R X)} {c : Cache Pb X} {v : Fix Pt R K X}
    (_ : Core S cor ω sh c v sv) (s : σ) (f : (Bool × Cache Pb (Hold Pt R X)) × DS Pt R K Pb X σ → Rat)
    (f' : (Bool × Cache Pb X) × σ → Rat),
    (∀ b a c' v' s', Core S cor ω (put sh i a) c' v' sv → Ext c c' → Ext (sh i) a →
      (b = true → ∀ g ∈ l, (a g).isSome) → f ((b, a), ((ω, c', v'), s')) ≤ f' ((b, c'), s')) →
    ((readAll i l (sh i)).run (rdH S cor x0 st) ((ω, c, v), s)).E f ≤ ((readAll i l c).run st s).E f' := by
  induction l with
  | nil =>
    intro sh c v h s f f' hf
    simp only [readAll, run, E_pure]
    exact hf true _ c v s (by rw [put_id]; exact h) (Ext.refl _) (Ext.refl _) fun _ _ hg => by cases hg
  | cons g l ih =>
    intro sh c v h s f f' hf
    simp only [readAll, E_run_bind]
    refine read_sim st h s i g _ _ fun o a c' v' s' hc e1 e3 ho => ?_
    cases o with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, if_false, run, E_pure]
      exact hf false a c' v' s' hc e1 e3 fun hb => by cases hb
    | some p =>
      simp only [Option.isSome_some, if_true]
      have := ih hc s' f f' fun b a' c'' v'' s'' hc' d1 d3 hb => by
        rw [put_twice] at hc'; rw [put_self] at d3
        refine hf b a' c'' v'' s'' hc' (e1.trans d1) (e3.trans d3) fun hb' x hx => ?_
        rcases List.mem_cons.1 hx with rfl | hx
        · exact d3.some (ho rfl)
        · exact hb hb' x hx
      rwa [put_self] at this

section forms
variable (h : Core S cor ω sh c v sv) {i : Pt} {r : Req Pt L X O} (hr : Lin K r.G r.fn) (hg : ∀ g ∈ r.G, (sh i g).isSome)
include h hr hg
theorem Core.form (φ : Hold Pt R X → X) : r.fn (fun g => φ ((sh i).val (hold0 K) g)) =
    r.fn fun g => φ (hold S cor (sv.at (g, S.com i)) sv.keys ω (c.val x0 g) i) :=
  hr.reads _ _ fun g x => by
    obtain ⟨h1, -, -, h3⟩ := h.held i g (hg g x)
    cases hy : c g with
    | none => rw [hy] at h1; cases h1
    | some y => simp only [Cache.val, h3, hy, Option.map_some, Option.getD_some, h.link, h.linkK]
omit h hg in
theorem full_form (c' : Nat) (x : Nat → X) (k : R) : r.fn (fun g => full S c' (sv.at (g, c')).1 (x g) k) =
    visE S sv c' r k + Mod.smul (S.ell c' k) (r.fn x) := hr.lin _ _ _
theorem Core.beta (j : Pt) (k : R) (t : Nat) : onB r ((sh i).val (hold0 K)) j k t = visM sv (S.com i) r j i k t +
    Mod.smul (-ω i j t) (visE S sv (S.com i) r k + Mod.smul (S.ell (S.com i) k) (r.fn (c.val x0))) := by
  rw [onB, h.form (x0 := x0) hr hg fun y => y.2.2 j k t, ← full_form hr]; exact hr.lin _ _ _
theorem Core.sent : sent S cor sv (i, r, r.fn (c.val x0)) =
    [(i, r, S.ent i r fun g => ((sh i).val (hold0 K) g).1, some (onM r ((sh i).val (hold0 K)))),
     (i, r, S.ent i r fun g => ((sh i).val (hold0 K) g).1, none)] := by
  have e : (fun k => if k ∈ S.rows i then visE S sv (S.com i) r k + Mod.smul (S.ell (S.com i) k) (r.fn (c.val x0)) else 0) =
      S.ent i r fun g => ((sh i).val (hold0 K) g).1 := funext fun k => by
    by_cases hk : k ∈ S.rows i
    · simp only [Par.ent, hk, if_true]
      rw [h.form (x0 := x0) hr hg fun y => y.1 k, ← full_form hr]; simp only [hold, Par.share, hk, if_true, full]
    · simp only [Par.ent, hk, if_false]
  simp only [Mac.sent, e, List.cons.injEq, Prod.mk.injEq, true_and, and_true, Option.some.injEq]
  funext j k t
  rw [onM, h.form (x0 := x0) hr hg fun y => y.2.1 j k t]
  by_cases hk : k ∈ S.rows i
  · by_cases hj : cor j = true
    · simp only [hold, hk, hj, if_true]; rw [← full_form hr]; exact (hr.lin _ _ _).symm
    · simp only [hold, hk, hj, if_true, if_false, Bool.false_eq_true, visM]
  · simp only [hold, hk, if_false]; exact hr.zero.symm
end forms

end Frm.Mac

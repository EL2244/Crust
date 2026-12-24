import Frm.DlDef
namespace Frm.Dl
open Skel Skel.Prog Skel.Dist Classical Lean.Grind Frm.Lss Frm.Std
variable {Pt R K Pb X : Type} [CommRing K] [Mod K X]

abbrev IS (Pt Pb X : Type) := List Nat × ((Cache Pb X × Vis X) × SSt Pt X)
def entry (pub : X → Pb) (mk : List Pt → Pb) (s : SSt Pt X) : Nat → Option (Pb × X)
  | 0 => some (pub s.k, s.k) | g + 1 => (s.slot g).map fun z => (mk z.1, z.2)
structure Rel (S : Par Pt R K) (pub : X → Pb) (mk : List Pt → Pb) (t : DSt Pt X) (u : IS Pt Pb X) : Prop where
  src : t.s = u.2.2
  cache : ∀ g z, u.2.1.1 g = some z → entry pub mk t.s g = some z
  unset : ∀ g, g ∉ u.1 → t.co g = none ∧ u.2.1.2 (g, 0) = none
  set : ∀ g ∈ u.1, ∃ z ρ ρ', entry pub mk t.s g = some z ∧ t.co g = some ρ ∧ u.2.1.2 (g, 0) = some ρ' ∧ Agree S z.2 ρ ρ'
  given : t.s.given ≠ [] → 0 ∈ u.1
  slot : ∀ g, (t.s.slot g).isSome → g + 1 ∈ u.1

variable {S : Par Pt R K} {cor : Pt → Bool} {U : Dist (Nat → X)} {gen : Dist X} {pub : X → Pb} {D : X → Dist X}
  {mk : List Pt → Pb} {n : Nat}
theorem Rel.add {t : DSt Pt X} {l c v s} (h : Rel S pub mk t (l, (c, v), s)) {g : Nat} {z ρ ρ'} {s' : SSt Pt X}
    (ez : entry pub mk s' g = some z) (a : Agree S z.2 ρ ρ') (keep : ∀ g' y, entry pub mk t.s g' = some y → entry pub mk s' g' = some y)
    (gv : s'.given ≠ [] → 0 = g ∨ t.s.given ≠ []) (sl : ∀ g', (s'.slot g').isSome → g' + 1 = g ∨ (t.s.slot g').isSome) :
    Rel S pub mk ⟨s', put t.co g (some ρ)⟩ (g :: l, (c, put v (g, 0) (some ρ')), s') where
  src := rfl
  cache g' y e := keep _ _ (h.cache g' y e)
  unset g' m := by
    have ne : g' ≠ g := fun e => m (e ▸ List.mem_cons_self ..)
    have := h.unset g' fun x => m (List.mem_cons_of_mem _ x)
    exact ⟨(put_ne _ _ ne).trans this.1, (put_ne _ _ fun e => ne (congrArg Prod.fst e)).trans this.2⟩
  set g' m := by
    by_cases e : g' = g
    · subst e; exact ⟨z, ρ, ρ', ez, put_self .., put_self .., a⟩
    · obtain ⟨y, r, r', e1, e2, e3, e4⟩ := h.set g' ((List.mem_cons.1 m).resolve_left e)
      exact ⟨y, r, r', keep _ _ e1, (put_ne _ _ e).trans e2, (put_ne _ _ fun x => e (congrArg Prod.fst x)).trans e3, e4⟩
  given x := (gv x).elim (fun e => e ▸ List.mem_cons_self ..) fun x => List.mem_cons_of_mem _ (h.given x)
  slot g' x := (sl g' x).elim (fun e => e ▸ List.mem_cons_self ..) fun x => List.mem_cons_of_mem _ (h.slot g' x)

section steps
variable (S cor U gen pub D mk n)
noncomputable def sH : Step (SSt Pt X) (Pt × Nat) (Option (Pb × X)) := (stdSrc gen pub D mk n).hon
noncomputable def sA : Step (SSt Pt X) (SA Pt) (Pb ⊕ Bool) := (stdSrc gen pub D mk n).adv
noncomputable def dA : Step (DSt Pt X) ((Nat × Pt) ⊕ SA Pt) (Option (R → X) ⊕ (Pb ⊕ Bool)) := (dealer S cor U gen pub D mk n).adv
noncomputable def dlH' : Cache Pb X × Vis X → Pt × Nat → SP Pt Pb X (Option (Pb × (R → X)) × (Cache Pb X × Vis X)) := (deal S cor 0).hon
noncomputable def st' : List Nat → (Nat × Pt) ⊕ SA Pt → SP' Pt R Pb X ((Option (R → X) ⊕ (Pb ⊕ Bool)) × List Nat) := (simD cor U).step
noncomputable def ad : Step ((Cache Pb X × Vis X) × SSt Pt X) (DN Pt X ⊕ SA Pt) (Option (R → X) ⊕ (Pb ⊕ Bool)) :=
  onAdv (dlN Pb S cor 0) (sH gen pub D mk n) (sA gen pub D mk n)
end steps
theorem sH_eq (s : SSt Pt X) (i g) : sH gen pub D mk n s (i, g) = .pure (match g with
    | 0 => if i ∈ s.given then entry pub mk s 0 else none
    | g + 1 => if (g, i) ∈ s.handed then entry pub mk s (g + 1) else none, s) := by cases g <;> rfl
theorem sA_pub (s : SSt Pt X) : sA gen pub D mk n s .pub = .pure (.inl (pub s.k), s) := rfl
theorem sA_give (s : SSt Pt X) (i) : sA gen pub D mk n s (.give i) = .pure (.inr true, { s with given := i :: s.given }) := rfl
theorem sA_new (s : SSt Pt X) (g W) : sA gen pub D mk n s (.new g W) = if g < n ∧ s.slot g = none then
    (D s.k).map fun x => (.inr true, { s with slot := put s.slot g (some (W, x)) }) else .pure (.inr false, s) := rfl
theorem sA_hand (s : SSt Pt X) (g i) : sA gen pub D mk n s (.hand g i) = if ∃ z, s.slot g = some z ∧ i ∈ z.1 then
    .pure (.inr true, { s with handed := (g, i) :: s.handed }) else .pure (.inr false, s) := rfl
theorem dlH_eq (c : Cache Pb X) (v : Vis X) (i g) : dlH' S cor (c, v) (i, g) = (read1 c i g).map fun x => match x.1 with
    | none => (none, (x.2, v))
    | some p => (some (p, S.share (v.at K (g, S.com i)) (x.2.val 0 g) i), (x.2, v.fix K (g, S.com i))) := rfl
theorem ad_set {c v s g ρ} (h : v (g, 0) = none) (G) : (ad S cor gen pub D mk n ((c, v), s) (.inl (.set g 0 ρ))).E G =
    G (.inl none, (c, put v (g, 0) (some ρ)), s) := by
  simp only [ad, onAdv, wrap, dlN_set, h, if_true, Prog.run, E_map, E_pure]
theorem ad_peek (hc : ∀ i, S.com i = 0) {c v s g j ρ} (hj : cor j = true) (h : v (g, 0) = some ρ) (G) :
    (ad S cor gen pub D mk n ((c, v), s) (.inl (.peek g j))).E G = G (.inl (some (S.share ρ (c.val 0 g) j)), (c, v), s) := by
  have e : Vis.fix K v (g, 0) = v := by unfold Vis.fix Vis.at; rw [h, Option.getD_some, ← h, put_id]
  simp only [ad, onAdv, wrap, dlN_peek, hj, if_true, Prog.run, E_map, E_pure, hc, e, Vis.at, h, Option.getD_some]
theorem ad_src {c v s a} (G) : (ad S cor gen pub D mk n ((c, v), s) (.inr a)).E G =
    (sA gen pub D mk n s a).E fun r => G (.inr r.1, (c, v), r.2) := by simp only [ad, onAdv, E_map]

theorem ensure_key (hU : Fair S U) {t : DSt Pt X} {l c v s} (h : Rel S pub mk t (l, (c, v), s))
    (f : (Nat → Option (Nat → X)) → Rat) (f' : List Nat × ((Cache Pb X × Vis X) × SSt Pt X) → Rat)
    (hf : ∀ co l' v', Rel S pub mk ⟨t.s, co⟩ (l', (c, v'), s) → 0 ∈ l' → f co ≤ f' (l', (c, v'), s)) :
    (ensure U t.co 0).E f ≤ ((setUp U l 0).run (ad S cor gen pub D mk n) ((c, v), s)).E f' := by
  unfold ensure setUp
  by_cases m : 0 ∈ l
  · obtain ⟨_, _, _, _, e, _⟩ := h.set 0 m
    rw [if_neg (by rw [e]; nofun), if_pos m]
    simp only [Prog.run, E_pure]; exact hf _ _ _ h m
  · have u := h.unset 0 m
    rw [if_pos u.1, if_neg m, E_map, hU t.s.k]
    simp only [Prog.run, E_bind, E_pure]
    refine E_mono _ fun ρ => ?_
    rw [ad_set u.2]
    have e := h.src
    dsimp only at e; subst e
    exact hf _ _ _ (h.add (z := (pub t.s.k, t.s.k)) rfl (agree_shift S _ ρ) (fun _ _ x => x) .inr fun _ => .inr) (List.mem_cons_self ..)

theorem read_ok (hc : ∀ i, S.com i = 0) {t : DSt Pt X} {l c v s} (h : Rel S pub mk t (l, (c, v), s)) (i : Pt) {g : Nat} {z}
    (ez : entry pub mk t.s g = some z) (m : g ∈ l) :
    c.keep g z g = some z ∧ plain S z.2 ((t.co g).getD fun _ => 0) i = S.share (Vis.at K v (g, S.com i)) ((c.keep g z).val 0 g) i ∧
      Vis.fix K v (g, S.com i) = v ∧ Rel S pub mk t (l, (c.keep g z, v), s) := by
  obtain ⟨y, ρ, ρ', e1, e2, e3, e4⟩ := h.set g m
  obtain rfl : y = z := Option.some.inj (e1.symm.trans ez)
  dsimp only at e3
  have k : c.keep g y g = some y := by
    by_cases x : (c g).isSome
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 x
      rw [keep_ext c g y g x, hw]; exact ((h.cache g w hw).symm.trans ez)
    · exact keep_new y x
  refine ⟨k, ?_, ?_, h.src, fun g' w e => ?_, h.unset, h.set, h.given, h.slot⟩
  · unfold Vis.at Cache.val; rw [hc, e2, e3, k]; exact e4.share hc i
  · unfold Vis.fix Vis.at; rw [hc, e3, Option.getD_some, ← e3, put_id]
  · by_cases x : g' = g
    · subst x; dsimp only at e; rw [k] at e; exact ez.trans e
    · exact h.cache g' w ((keep_ne c y x).symm.trans e)

theorem sim_hon (hc : ∀ i, S.com i = 0) {t : DSt Pt X} {l c v} (h : Rel S pub mk t (l, (c, v), t.s)) (i : Pt) (g : Nat)
    (f : Option (Pb × (R → X)) × DSt Pt X → Rat) (f' : Option (Pb × (R → X)) × IS Pt Pb X → Rat)
    (hf : ∀ a t u, Rel S pub mk t u → f (a, t) ≤ f' (a, u)) :
    ((sH gen pub D mk n t.s (i, g)).map fun r => (r.1.map fun z => (z.1, plain S z.2 ((t.co g).getD fun _ => 0) i), t)).E f ≤
      ((wrap (dlH' S cor) (sH gen pub D mk n) ((c, v), t.s) (i, g)).map fun r => (r.1, (l, r.2))).E f' := by
  have fin : ∀ o : Option (Pb × X), (∀ z, o = some z → entry pub mk t.s g = some z ∧ g ∈ l) → sH gen pub D mk n t.s (i, g) = .pure (o, t.s) →
      ((sH gen pub D mk n t.s (i, g)).map fun r => (r.1.map fun z => (z.1, plain S z.2 ((t.co g).getD fun _ => 0) i), t)).E f ≤
      ((wrap (dlH' S cor) (sH gen pub D mk n) ((c, v), t.s) (i, g)).map fun r => (r.1, (l, r.2))).E f' := fun o ho e => by
    simp only [wrap, dlH_eq, read1, E_map, E_run_map, Prog.run, E_bind, e, E_pure]
    cases o with
    | none => simp only [Option.map_none, Prog.run, E_pure]; exact hf _ _ _ h
    | some z =>
      obtain ⟨a, b, d, r⟩ := read_ok hc h i (ho z rfl).1 (ho z rfl).2
      simp only [Prog.run, E_pure, a, Option.map_some, ← b, d]
      exact hf _ _ _ r
  refine fin _ (fun z e => ?_) (sH_eq t.s i g)
  cases g with
  | zero =>
    dsimp only at e
    split at e
    · rename_i x; exact ⟨e, h.given (List.ne_nil_of_mem x)⟩
    · cases e
  | succ g =>
    dsimp only at e
    split at e
    · exact ⟨e, h.slot g (by obtain ⟨w, hw, _⟩ := Option.map_eq_some_iff.1 e; rw [hw]; rfl)⟩
    · cases e

end Frm.Dl

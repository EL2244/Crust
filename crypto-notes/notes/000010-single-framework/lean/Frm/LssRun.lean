import Frm.LssDefs
namespace Frm.Lss
open Skel.Prog Skel.Dist Classical Lean.Grind
variable {Pt R K Pb X O M σ : Type} [CommRing K] {S : Par Pt R K}

section alg
variable [Mod K M]
theorem Par.Recovers.row {c : Nat} {B : List (Pt × R)} {a : Pt × R → K} (h : S.Recovers c B a) (x : M) (ρ : Nat → M) :
    msum K B (fun b => Mod.smul (a b) (S.row c x ρ b.2)) = x := by
  simp only [Par.row, Mod.smul_add, smul_msum, ← Mod.mul_smul, msum_add]
  rw [← ksum_smul, h.1, Mod.one_smul, msum_swap, msum_congr (g := fun _ => 0) fun j hj => by
    rw [← ksum_smul, h.2 j (List.mem_range.1 hj), Mod.zero_smul], msum_zero, madd_zero]
theorem row_ell (c : Nat) (x : M) (ρ : Nat → M) (k : R) :
    S.row c 0 ρ k + Mod.smul (S.ell c k) x = S.row c x (fun j => ρ j + Mod.smul (S.κ c j) x) k := by
  simp only [Par.row, Par.ell, smul_zero, Mod.zero_add (K := K), Mod.add_smul, Mod.smul_add, ksum_smul, msum_add, Mod.mul_smul]
  rw [← Mod.add_assoc (K := K), Mod.add_comm (K := K) _ (Mod.smul (S.one c k) x), Mod.add_assoc (K := K)]
end alg

variable [Mod K X] [Mod K O]
theorem lin_row {G : List Nat} {φ : (Nat → X) → O} (h : Lin K G φ) (c : Nat) (x : Nat → X) (ρ : Nat → Nat → X) (k : R) :
    φ (fun g => S.row c (x g) (ρ g) k) = S.row c (φ x) (fun j => φ fun g => ρ g j) k := by
  simp only [Par.row]; rw [h.add, h.smul, h.msum _ _ fun j g => ρ g j]
theorem value_true {G : List Nat} {φ : (Nat → X) → O} (h : Lin K G φ) {c : Nat} {W : List Pt} {B : List (Pt × R)} {a}
    (hB : ∀ b ∈ B, b.1 ∈ W ∧ b.2 ∈ S.rows b.1) (ha : S.Recovers c B a) {ρ : Nat → Nat → X} {x : Nat → X} {e : Pt → R → O}
    (he : ∀ b ∈ B, e b.1 b.2 = φ fun g => S.row c 0 (ρ g) b.2 + Mod.smul (S.ell c b.2) (x g)) (hc : ∃ v, S.Code c W e v) :
    S.value c W e = φ x := by
  obtain ⟨ρ', h'⟩ := choose_spec hc
  simp only [Par.value, hc, dite_true]
  rw [← ha.row (choose hc) ρ', ← ha.row (φ x) fun j => φ fun g => ρ g j + Mod.smul (S.κ c j) (x g)]
  exact msum_congr fun b hb => by
    rw [← h' b.1 (hB b hb).1 b.2 (hB b hb).2, he b hb, ← lin_row h]; simp only [row_ell]

theorem Vis.fix_at (v : Vis X) (k k' : Nat × Nat) : (v.fix K k).at K k' = v.at K k' := by
  by_cases e : k' = k
  · subst e; simp only [Vis.fix, Vis.at, put_self]; rfl
  · simp only [Vis.fix, Vis.at, put_ne _ _ e]
theorem Vis.fix_ext (v : Vis X) (k : Nat × Nat) : Ext v (v.fix K k) := fun k' hk => by
  by_cases e : k' = k
  · subst e; simp only [Vis.fix, Vis.at, put_self]; cases hh : v k' with
    | none => rw [hh] at hk; contradiction
    | some w => rfl
  · exact put_ne _ _ e
theorem Vis.fix_none {v : Vis X} {k k' : Nat × Nat} (h : (v.fix K k) k' = none) : k' ≠ k ∧ v k' = none := by
  by_cases e : k' = k
  · subst e; simp [Vis.fix, put_self] at h
  · exact ⟨e, by rwa [Vis.fix, put_ne _ _ e] at h⟩

structure Core (S : Par Pt R K) (x0 : X) (sh : Pt → Cache Pb (R → X)) (c : Cache Pb X) (v sv : Vis X) : Prop where
  link : ∀ k, v.at K k = sv.at K k
  unset : ∀ k, v k = none → sv k = none
  held : ∀ i g, (sh i g).isSome → (c g).isSome ∧ (v (g, S.com i)).isSome ∧
    sh i g = (c g).map fun y => (y.1, S.share (v.at K (g, S.com i)) y.2 i)

variable {x0 : X} {sh : Pt → Cache Pb (R → X)} {c : Cache Pb X} {v sv : Vis X}
theorem Core.read (h : Core S x0 sh c v sv) (i : Pt) (g : Nat) (x : Pb × X) {p : Pb} (hp : (c.keep g x g).map (·.1) = some p) :
    Core S x0 (put sh i ((sh i).keep g (p, S.share (v.at K (g, S.com i)) ((c.keep g x).val x0 g) i))) (c.keep g x)
      (v.fix K (g, S.com i)) sv := by
  have ev := v.fix_ext (K := K) (g, S.com i)
  have ec := keep_ext c g x
  refine ⟨fun k => (v.fix_at _ k).trans (h.link k), fun k hk => h.unset k (Vis.fix_none hk).2, fun j a ha => ?_⟩
  rw [Vis.fix_at]
  have old : (sh j a).isSome → ((c.keep g x) a).isSome ∧ ((v.fix K (g, S.com i)) (a, S.com j)).isSome ∧
      sh j a = ((c.keep g x) a).map fun y => (y.1, S.share (v.at K (a, S.com j)) y.2 j) := fun ho => by
    obtain ⟨h1, h2, h3⟩ := h.held j a ho
    exact ⟨ec.some h1, ev.some h2, by rw [ec a h1]; exact h3⟩
  by_cases e : j = i
  · subst e
    rw [put_self] at ha ⊢
    by_cases ho : (sh j a).isSome
    · rw [keep_ext (sh j) g _ a ho]; exact old ho
    · by_cases e' : a = g
      · subst e'
        refine ⟨keep_some c a x, by simp [Vis.fix, put_self], ?_⟩
        rw [keep_new _ ho]
        cases hy : c.keep a x a with
        | none => rw [hy] at hp; cases hp
        | some y => rw [hy] at hp; cases hp; simp only [Cache.val, hy, Option.map_some, Option.getD_some]
      · rw [keep_ne _ _ e'] at ha; exact absurd ha ho
  · rw [put_ne _ _ e] at ha ⊢; exact old ha

noncomputable def dlH (S : Par Pt R K) (cor : Pt → Bool) (x0 : X) :
    Cache Pb X × Vis X → Pt × Nat → SP Pt Pb X (Option (Pb × (R → X)) × (Cache Pb X × Vis X)) := (deal S cor x0).hon
theorem dlH_eq (cor : Pt → Bool) (i : Pt) (g : Nat) : dlH S cor x0 (c, v) (i, g) = (read1 c i g).map fun x => match x.1 with
    | none => (none, (x.2, v))
    | some p => (some (p, S.share (v.at K (g, S.com i)) (x.2.val x0 g) i), (x.2, v.fix K (g, S.com i))) := rfl
variable (cor : Pt → Bool) (st : SS σ Pt Pb X)

theorem read_sim (h : Core S x0 sh c v sv) (s : σ) (i : Pt) (g : Nat)
    (f : (Option Pb × Cache Pb (R → X)) × ((Cache Pb X × Vis X) × σ) → Rat) (f' : (Option Pb × Cache Pb X) × σ → Rat)
    (hf : ∀ o a c' v' s', Core S x0 (put sh i a) c' v' sv → Ext c c' → Ext (sh i) a → (o.isSome → (a g).isSome) →
      f ((o, a), ((c', v'), s')) ≤ f' ((o, c'), s')) :
    ((read1 (sh i) i g).run (wrap (dlH S cor x0) st) ((c, v), s)).E f ≤ ((read1 c i g).run st s).E f' := by
  simp only [read1, run, E_bind, wrap, E_map, dlH_eq, E_run_map]
  refine E_mono _ fun r => ?_
  rcases r with ⟨_ | x, t⟩
  · simp only [run, E_pure]
    exact hf none _ c v t (by rw [put_id]; exact h) (Ext.refl _) (Ext.refl _) (fun h => by cases h)
  · simp only [run, E_pure]
    cases hp : (c.keep g x g).map (·.1) with
    | none => have := keep_some c g x; rw [Option.map_eq_none_iff] at hp; rw [hp] at this; cases this
    | some p =>
      simp only [run, E_pure]
      have hc := h.read i g x hp
      have h3 := (hc.held i g (by rw [put_self]; exact keep_some _ _ _)).2.2
      rw [put_self] at h3
      rw [h3, Option.map_map, show ((fun x : Pb × (R → X) => x.1) ∘ fun y : Pb × X =>
        (y.1, S.share ((v.fix K (g, S.com i)).at K (g, S.com i)) y.2 i)) = (·.1) from rfl, hp]
      exact hf (some p) _ _ _ t hc (keep_ext _ _ _) (keep_ext _ _ _) fun _ => keep_some _ _ _

theorem readAll_sim (i : Pt) (l : List Nat) : ∀ {sh : Pt → Cache Pb (R → X)} {c : Cache Pb X} {v : Vis X}
    (_ : Core S x0 sh c v sv) (s : σ) (f : (Bool × Cache Pb (R → X)) × ((Cache Pb X × Vis X) × σ) → Rat)
    (f' : (Bool × Cache Pb X) × σ → Rat),
    (∀ b a c' v' s', Core S x0 (put sh i a) c' v' sv → Ext c c' → Ext (sh i) a →
      (b = true → ∀ g ∈ l, (a g).isSome) → f ((b, a), ((c', v'), s')) ≤ f' ((b, c'), s')) →
    ((readAll i l (sh i)).run (wrap (dlH S cor x0) st) ((c, v), s)).E f ≤ ((readAll i l c).run st s).E f' := by
  induction l with
  | nil =>
    intro sh c v h s f f' hf
    simp only [readAll, run, E_pure]
    exact hf true _ c v s (by rw [put_id]; exact h) (Ext.refl _) (Ext.refl _) fun _ _ hg => by cases hg
  | cons g l ih =>
    intro sh c v h s f f' hf
    simp only [readAll, E_run_bind]
    refine read_sim cor st h s i g _ _ fun o a c' v' s' hc e1 e3 ho => ?_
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

end Frm.Lss

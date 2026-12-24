import Frm.ArrFair
import Frm.DlMain
import Frm.DlGen
namespace Frm.Lss
open Skel Skel.Prog Skel.Dist Comp Lean.Grind
variable {Pt R K Pb X A C : Type} [CommRing K] [Mod K X]

/-- Y deals true shares of the records of Z: J links a state of Y to values c, sharings v of 0 and a state of Z. Reads give the
shares of Sh, calls of the source pass, and a corrupt member can read its share of a record that its committee has read. -/
structure Deals (S : Par Pt R K) (cor : Pt → Bool) (x0 : X) (Z : Src Pt Pb X A C)
    (Y : Src Pt Pb (R → X) ((Nat × Pt) ⊕ A) (Option (R → X) ⊕ C)) where
  J : (Cache Pb X × Vis X) × Z.σ → Y.σ → Prop
  init : ∀ (f : Z.σ → Rat) f', (∀ v s y, J ((fun _ => none, v), s) y → f s ≤ f' y) → (∀ y, 0 ≤ f' y) → Z.init.E f ≤ Y.init.E f'
  hon : ∀ t y q, J t y → ∀ f f', (∀ a t y, J t y → f (a, t) ≤ f' (a, y)) → (∀ r, 0 ≤ f' r) →
    (wrap (dlH S cor x0) Z.hon t q).E f ≤ (Y.hon y q).E f'
  adv : ∀ c v s y a, J ((c, v), s) y → ∀ (f : C × Z.σ → Rat) f',
    (∀ b v' s y, Ext v v' → J ((c, v'), s) y → f (b, s) ≤ f' (.inr b, y)) → (∀ r, 0 ≤ f' r) →
    (Z.adv s a).E f ≤ (Y.adv y (.inr a)).E f'
  peek : ∀ c v s y g j, J ((c, v), s) y → cor j = true → (c g).isSome → (v (g, S.com j)).isSome → ∀ G,
    (Y.adv y (.inl (g, j))).E G = G (.inl (some (S.share (v.at K (g, S.com j)) (c.val x0 g) j)), y)

theorem neg_le {α β : Type} {d : Dist α} {e : Dist β} {f : α → Rat} {g : β → Rat}
    (h : d.E (fun x => -1 * f x) ≤ e.E fun y => -1 * g y) : e.E g ≤ d.E f := by
  rw [E_mul_left, E_mul_left] at h; grind
theorem neg_of {a b : Rat} (h : a ≤ b) : -1 * b ≤ -1 * a := by grind
theorem le_E {α : Type} {d : Dist α} (h : d.mass = 1) {c : Rat} {f : α → Rat} (hf : ∀ x, c ≤ f x) : c ≤ d.E f := by
  have := d.E_mono (f := fun _ => c) hf
  rwa [E_const, h, Rat.one_mul] at this
theorem Vis.fix_some {v : Vis X} {k} (h : (v k).isSome) : v.fix K k = v := by
  obtain ⟨w, e⟩ := Option.isSome_iff_exists.1 h
  unfold Vis.fix Vis.at; rw [e, Option.getD_some, ← e, put_id]

variable (S : Par Pt R K) (cor : Pt → Bool) (x0 : X) (Z : Src Pt Pb X A C)
/-- The dealer in the form of Sh deals true shares. -/
noncomputable def dealtDeals {D : Dist (Vis X)} (hD : D.mass = 1) : Deals S cor x0 Z (dealt S cor x0 D Z) where
  J t y := t = y
  init f f' h _ := by
    refine Rat.le_trans (le_E hD fun v => Rat.le_trans (E_mono _ fun s => h v s _ rfl) (le_of_eq' (E_map _ Z.init f').symm))
      (le_of_eq' (E_bind D (fun v => Z.init.map fun s => (((fun _ => none, v) : Cache Pb X × Vis X), s)) f').symm)
  hon t y q e f f' h _ := by subst e; exact E_mono _ fun r => h _ _ _ rfl
  adv c v s y a e f f' h _ := by
    subst e; exact Rat.le_trans (E_mono _ fun r => h r.1 v r.2 _ (Ext.refl _) rfl) (le_of_eq' (E_map _ _ _).symm)
  peek c v s y g j e hj _ hv G := by
    subst e
    show ((wrap (dlN Pb S cor x0) Z.hon ((c, v), s) (.peek g j)).map fun r => (Sum.inl r.1, r.2)).E G = _
    simp only [wrap, dlN_peek, hj, if_true, E_map, Vis.fix_some hv]
    exact E_ret _ _ _ _

/-- The adversary of Sh that chooses no sharing and only reads corrupt shares. -/
def reading (Pt R X A C : Type) : Simu ((Nat × Pt) ⊕ A) (Option (R → X) ⊕ C) (DN Pt X ⊕ A) (Option (R → X) ⊕ C) :=
  ⟨Unit, (), fun _ q => (call (match q with | .inl x => .inl (.peek x.1 x.2) | .inr a => .inr a)).map fun c => (c, ())⟩
theorem dealt_reading : Realizes 0 (dealt S cor x0 (.pure fun _ => none) Z) (reading Pt R X A C) ((deal S cor x0).on Z) :=
  Le.of_map (R := dealt S cor x0 (.pure fun _ => none) Z) (R' := (reading Pt R X A C).on ((deal S cor x0).on Z)) (fun s => ((), s))
    (fun G => by simp only [dealt, E_map, E_bind, E_pure]; rfl) (fun s q G => E_map _ _ _)
    fun s q G => (E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans (E_call _ _ _ _))

section peeks
variable {Q B : Type} (ask : Nat × Pt → Q) (ans : B → Option (R → X))
/-- Read the listed shares of corrupt parties. -/
noncomputable def peeks : List (Nat × Pt) → Prog Q B (Nat × Pt → R → X)
  | [] => .ret fun _ _ => (0 : X)
  | q :: l => .ask (ask q) fun b => (peeks l).map fun y => put y q ((ans b).getD fun _ => (0 : X))
theorem E_peeks {σ : Type} {st : Step σ Q B} {s : σ} (a : Nat × Pt → R → X) : ∀ l : List (Nat × Pt),
    (∀ q ∈ l, ∃ b, ans b = some (a q) ∧ ∀ G, (st s (ask q)).E G = G (b, s)) →
    ∃ y, (∀ q ∈ l, y q = a q) ∧ ∀ G, ((peeks (K := K) ask ans l).run st s).E G = G (y, s)
  | [], _ => ⟨_, nofun, fun G => E_ret _ _ _ _⟩
  | q :: l, h => by
    obtain ⟨y, h1, h2⟩ := E_peeks a l fun q m => h q (List.mem_cons_of_mem _ m)
    obtain ⟨b, e, hb⟩ := h q (List.mem_cons_self ..)
    refine ⟨put y q (a q), fun q' m => ?_, fun G => by simp only [peeks, E_ask, hb, E_run_map, h2, e, Option.getD_some]⟩
    by_cases x : q' = q
    · rw [x, put_self]
    · rw [put_ne _ _ x, h1 q' ((List.mem_cons.1 m).resolve_left x)]
end peeks
/-- The records G of the corrupt members of V. -/
def corShares (cor : Pt → Bool) (G : List Nat) (V : List Pt) : List (Nat × Pt) := (V.filter cor).flatMap fun j => G.map (·, j)
theorem mem_corShares {cor : Pt → Bool} {G : List Nat} {V : List Pt} {g j} :
    (g, j) ∈ corShares cor G V ↔ g ∈ G ∧ j ∈ V ∧ cor j = true := by
  simp only [corShares, List.mem_flatMap, List.mem_filter, List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨_, ⟨a, b⟩, _, c, d, e⟩ => by subst d e; exact ⟨c, a, b⟩, fun ⟨a, b, c⟩ => ⟨j, ⟨b, c⟩, g, a, rfl, rfl⟩⟩
end Frm.Lss

namespace Frm.Dl
open Skel Skel.Dist Lean.Grind Frm.Lss
variable {Pt R K Pb X A C : Type} [CommRing K] [Mod K X] {S : Par Pt R K}
theorem agree_back (S : Par Pt R K) (x : X) (ρ : Nat → X) :
    Agree S x ρ fun j => ρ j + Mod.smul (-1 : K) (Mod.smul (S.κ 0 j) x) := fun k => by
  rw [row_ell]
  refine congrArg (fun ρ => S.row 0 x ρ k) (funext fun j => ?_)
  rw [Mod.add_assoc (K := K), Mod.add_comm (K := K) _ (Mod.smul (S.κ 0 j) x), add_neg, madd_zero]
/-- **The ordinary dealer deals true shares**, for coins from any distributions of mass 1. -/
noncomputable def dealsAt {U : Nat → Dist (Nat → X)} (cor : Pt → Bool) (x0 : X) (Y : Src Pt Pb X A C) (Z : Born Y.init Y.hon Y.adv)
    (hc : ∀ i, S.com i = 0) (hU : ∀ g, (U g).mass = 1) : Deals S cor x0 Y (dealerAt S cor U Z) where
  J t y := y.1 = t.2 ∧ ∃ l, RelG S Z y.1 y.2 l t.1.1 t.1.2
  init f f' h _ := Rat.le_trans (E_mono_supp fun s hs => h (fun _ => none) s (s, fun _ => none)
      ⟨rfl, [], nofun, fun _ _ => ⟨rfl, rfl⟩, nofun, fun g x => absurd x (Z.start s g hs), Z.ok0 s hs⟩) (le_of_eq' (E_map _ _ _).symm)
  hon := fun ⟨⟨c, v⟩, t⟩ ⟨s, co⟩ q ⟨e, l, h⟩ f f' hf _ => by
    dsimp only at e h; subst e
    have := gen_hon (cor := cor) (x0 := x0) hc h q.1 q.2 (fun r => -1 * f' r) (fun r => -1 * f (r.1, r.2.2))
      fun a c' r => neg_of (hf _ _ _ ⟨rfl, l, r⟩)
    rw [E_map] at this
    exact neg_le this
  adv := fun c v t ⟨s, co⟩ a ⟨e, l, h⟩ f f' hf _ => by
    dsimp only at e h; subst e
    change _ × (Y.σ × Co X) → Rat at f'
    show _ ≤ (gA S cor U Z (s, co) (.inr a)).E f'
    simp only [gA, E_bind]
    refine E_mono_supp fun r hr => ?_
    have mv : (∀ g, Z.born a r.1 = some g → g ∈ l) → RelG S Z r.2 co l c v := fun k =>
      ⟨fun g z e => Z.keep s a r g z hr (h.cache g z e), h.unset, fun g m => by
        obtain ⟨z, ρ, ρ', e1, e2⟩ := h.set g m; exact ⟨z, ρ, ρ', Z.stay s a r g z hr e1, e2⟩,
        fun g x => (Z.live s a r g hr x).elim (h.live g) (k g), Z.okS s a r hr h.ok⟩
    cases e : Z.born a r.1 with
    | none => simp only [E_pure]; exact hf _ v _ _ (Ext.refl _) ⟨rfl, l, mv fun g x => by rw [e] at x; cases x⟩
    | some g =>
      by_cases m : g ∈ l
      · obtain ⟨_, _, _, _, e2, _⟩ := h.set g m
        simp only [ensure, e2, reduceCtorEq, if_false, E_pure, E_map]
        exact hf _ v _ _ (Ext.refl _) ⟨rfl, l, mv fun g' x => by rw [e] at x; cases x; exact m⟩
      · have u := h.unset g m
        obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 (Z.fixed s a r g hr e)
        simp only [ensure, u.1, if_true, E_map]
        refine le_E (hU g) fun ρ => hf r.1 (put v (g, 0) (some fun j => ρ j + Mod.smul (-1 : K) (Mod.smul (S.κ 0 j) z))) r.2 _
          (fun k' h' => put_ne _ _ fun e => by rw [e, u.2] at h'; contradiction) ⟨rfl, g :: l,
          fun g z e => Z.keep s a r g z hr (h.cache g z e), fun g' k => ?_, fun g' k => ?_, fun g' x => ?_, Z.okS s a r hr h.ok⟩
        · have ne : g' ≠ g := fun e => k (e ▸ List.mem_cons_self ..)
          have := h.unset g' fun x => k (List.mem_cons_of_mem _ x)
          exact ⟨(put_ne _ _ ne).trans this.1, (put_ne _ _ fun e => ne (congrArg Prod.fst e)).trans this.2⟩
        · by_cases x : g' = g
          · subst x; exact ⟨z, ρ, _, ez, put_self .., put_self .., agree_back S _ ρ⟩
          · obtain ⟨y, p, p', e1, e2, e3, e4⟩ := h.set g' ((List.mem_cons.1 k).resolve_left x)
            exact ⟨y, p, p', Z.stay s a r g' y hr e1, (put_ne _ _ x).trans e2, (put_ne _ _ fun w => x (congrArg Prod.fst w)).trans e3, e4⟩
        · exact (Z.live s a r g' hr x).elim (fun w => List.mem_cons_of_mem _ (h.live g' w)) fun w => by
            rw [e] at w; cases w; exact List.mem_cons_self ..
  peek := fun c v t ⟨s, co⟩ g j ⟨e, l, h⟩ hj hg hv G => by
    dsimp only at e h; subst e
    have m : g ∈ l := Classical.byContradiction fun m => by rw [hc, (h.unset g m).2] at hv; cases hv
    obtain ⟨x, ρ, ρ', e1, e2, e3, e4⟩ := h.set g m
    obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 hg
    obtain rfl : z.2 = x := Option.some.inj ((Z.link s g z (h.cache g z ez)).symm.trans e1)
    change _ × (Y.σ × Co X) → Rat at G
    show (gA S cor U Z (s, co) (.inl (g, j))).E G = _
    simp only [gA, hj, if_true, e1, e2, E_pure, Option.bind_some, Option.map_some, e4.share hc, hc, Vis.at, e3, Option.getD_some,
      Cache.val, ez]
    rfl
noncomputable def dealerDeals {U : Dist (Nat → X)} (cor : Pt → Bool) (x0 : X) (Y : Src Pt Pb X A C) (Z : Born Y.init Y.hon Y.adv)
    (hc : ∀ i, S.com i = 0) (hU : U.mass = 1) : Deals S cor x0 Y (dealerG S cor U Z) := dealsAt cor x0 Y Z hc fun _ => hU
end Frm.Dl

import Frm.DlDef
namespace Frm.Dl
open Skel Skel.Prog Skel.Dist Comp Lean.Grind Frm.Lss
variable {Pt R K Pb X A C σ : Type} [CommRing K] [Mod K X]

/-- entry gives the record in a state, and val its value, which may be fixed earlier. A read changes nothing and succeeds only on a record that has been created, and a record is created by
a call a of the adversary with answer c for which born a c names it. -/
structure Born (ini : Dist σ) (hon : Step σ (Pt × Nat) (Option (Pb × X))) (adv : Step σ A C) where
  entry : σ → Nat → Option (Pb × X)
  val : σ → Nat → Option X
  Live : σ → Nat → Prop
  born : A → C → Option Nat
  /-- an invariant of the states -/
  Ok : σ → Prop
  ok0 : ∀ s, ini.Supp s → Ok s
  okS : ∀ s a r, (adv s a).Supp r → Ok s → Ok r.2
  start : ∀ s g, ini.Supp s → ¬ Live s g
  read : ∀ s i g, Ok s → ∃ o, hon s (i, g) = .pure (o, s) ∧ ∀ z, o = some z → entry s g = some z ∧ Live s g
  keep : ∀ s a r g z, (adv s a).Supp r → entry s g = some z → entry r.2 g = some z
  live : ∀ s a r g, (adv s a).Supp r → Live r.2 g → Live s g ∨ born a r.1 = some g
  link : ∀ s g z, entry s g = some z → val s g = some z.2
  stay : ∀ s a r g x, (adv s a).Supp r → val s g = some x → val r.2 g = some x
  fixed : ∀ s a r g, (adv s a).Supp r → born a r.1 = some g → (val r.2 g).isSome
variable {ini : Dist σ} {hon : Step σ (Pt × Nat) (Option (Pb × X))} {adv : Step σ A C}
abbrev Co (X : Type) := Nat → Option (Nat → X)
noncomputable def gH (S : Par Pt R K) (hon : Step σ (Pt × Nat) (Option (Pb × X))) : Step (σ × Co X) (Pt × Nat) (Option (Pb × (R → X))) :=
  fun t q => (hon t.1 q).map fun r => (r.1.map fun z => (z.1, plain S z.2 ((t.2 q.2).getD fun _ => 0) q.1), (r.2, t.2))
noncomputable def gA (S : Par Pt R K) (cor : Pt → Bool) (U : Nat → Dist (Nat → X)) (Z : Born ini hon adv) :
    Step (σ × Co X) ((Nat × Pt) ⊕ A) (Option (R → X) ⊕ C)
  | t, .inl (g, j) => .pure (.inl (if cor j then (t.2 g).bind fun ρ => (Z.val t.1 g).map fun x => plain S x ρ j else none), t)
  | t, .inr a => (adv t.1 a).bind fun r => match Z.born a r.1 with
    | some g => (ensure (U g) t.2 g).map fun co => (.inr r.1, (r.2, co))
    | none => .pure (.inr r.1, (r.2, t.2))
/-- **The dealer**: it shares record g with fresh coins from U g when the record is created by a call of the adversary. Only the view of a corrupt party reads cor. -/
noncomputable def dealerAt (S : Par Pt R K) (cor : Pt → Bool) (U : Nat → Dist (Nat → X)) (Z : Born ini hon adv) :
    Src Pt Pb (R → X) ((Nat × Pt) ⊕ A) (Option (R → X) ⊕ C) :=
  ⟨σ × Co X, ini.map fun s => (s, fun _ => none), gH S hon, gA S cor U Z⟩
/-- The dealer with one distribution of coins for all records. -/
noncomputable def dealerG (S : Par Pt R K) (cor : Pt → Bool) (U : Dist (Nat → X)) (Z : Born ini hon adv) :
    Src Pt Pb (R → X) ((Nat × Pt) ⊕ A) (Option (R → X) ⊕ C) := dealerAt S cor (fun _ => U) Z
noncomputable def gS (R : Type) (cor : Pt → Bool) (U : Nat → Dist (Nat → X)) (born : A → C → Option Nat) (l : List Nat) :
    (Nat × Pt) ⊕ A → Prog (DN Pt X ⊕ A) (Option (R → X) ⊕ C) ((Option (R → X) ⊕ C) × List Nat)
  | .inl (g, j) => if cor j = true ∧ g ∈ l then .ask (.inl (.peek g j)) fun a => .ret (a, l) else .ret (.inl none, l)
  | .inr a => .ask (.inr a) fun c => match c with
    | .inr c => (match born a c with
      | some g => if g ∈ l then .ret (.inr c, l) else .coin (U g) fun ρ => .ask (.inl (.set g 0 ρ)) fun _ => .ret (.inr c, g :: l)
      | none => .ret (.inr c, l))
    | _ => Prog.fail
noncomputable def simAt (R : Type) (cor : Pt → Bool) (U : Nat → Dist (Nat → X)) (born : A → C → Option Nat) :
    Simu ((Nat × Pt) ⊕ A) (Option (R → X) ⊕ C) (DN Pt X ⊕ A) (Option (R → X) ⊕ C) := ⟨List Nat, [], gS R cor U born⟩
noncomputable def simG (R : Type) (cor : Pt → Bool) (U : Dist (Nat → X)) (born : A → C → Option Nat) :
    Simu ((Nat × Pt) ⊕ A) (Option (R → X) ⊕ C) (DN Pt X ⊕ A) (Option (R → X) ⊕ C) := simAt R cor (fun _ => U) born
/-- If record g is created with the value x, a shift by κ x keeps the distribution U g of its coins. -/
def FairAt (S : Par Pt R K) (U : Nat → Dist (Nat → X)) (Z : Born ini hon adv) : Prop :=
  ∀ s a r g x, (adv s a).Supp r → Z.born a r.1 = some g → Z.val r.2 g = some x → ∀ G,
    (U g).E G = (U g).E fun ρ => G (shift K (S.dim 0) (fun j => Mod.smul (S.κ 0 j) x) ρ)

structure RelG (S : Par Pt R K) (Z : Born ini hon adv) (s : σ) (co : Co X) (l : List Nat) (c : Cache Pb X) (v : Vis X) : Prop where
  cache : ∀ g z, c g = some z → Z.entry s g = some z
  unset : ∀ g, g ∉ l → co g = none ∧ v (g, 0) = none
  set : ∀ g ∈ l, ∃ x ρ ρ', Z.val s g = some x ∧ co g = some ρ ∧ v (g, 0) = some ρ' ∧ Agree S x ρ ρ'
  live : ∀ g, Z.Live s g → g ∈ l
  ok : Z.Ok s
variable {S : Par Pt R K} {cor : Pt → Bool} {U : Nat → Dist (Nat → X)} {Z : Born ini hon adv} {x0 : X}
theorem dH_eq (c : Cache Pb X) (v : Vis X) (i g) : Lss.dlH S cor x0 (c, v) (i, g) = (read1 c i g).map fun x => match x.1 with
    | none => (none, (x.2, v))
    | some p => (some (p, S.share (v.at K (g, S.com i)) (x.2.val x0 g) i), (x.2, v.fix K (g, S.com i))) := rfl

theorem gen_hon (hc : ∀ i, S.com i = 0) {s co l c v} (h : RelG S Z s co l c v) (i : Pt) (g : Nat) (f f')
    (hf : ∀ a c', RelG S Z s co l c' v → f (a, (s, co)) ≤ f' (a, (l, (c', v), s))) :
    (gH S hon (s, co) (i, g)).E f ≤ ((wrap (Lss.dlH S cor x0) hon ((c, v), s) (i, g)).map fun r => (r.1, (l, r.2))).E f' := by
  obtain ⟨o, e, ho⟩ := Z.read s i g h.ok
  simp only [gH, wrap, dH_eq, read1, E_map, E_run_map, Prog.run, E_bind, e, E_pure]
  cases o with
  | none => simp only [Option.map_none, Prog.run, E_pure]; exact hf _ _ h
  | some z =>
    obtain ⟨ez, lv⟩ := ho z rfl
    obtain ⟨x, ρ, ρ', e1, e2, e3, e4⟩ := h.set g (h.live g lv)
    obtain rfl : z.2 = x := Option.some.inj ((Z.link s g z ez).symm.trans e1)
    generalize z = y at *
    have k : c.keep g y g = some y := by
      by_cases x : (c g).isSome
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 x
        rw [keep_ext c g y g x, hw]; exact ((h.cache g w hw).symm.trans ez)
      · exact keep_new y x
    have d : Vis.fix K v (g, S.com i) = v := by unfold Vis.fix Vis.at; rw [hc, e3, Option.getD_some, ← e3, put_id]
    have b : S.share (Vis.at K v (g, S.com i)) ((c.keep g y).val x0 g) i = plain S y.2 ρ i := by
      unfold Vis.at Cache.val; rw [hc, e3, k]; exact (e4.share hc i).symm
    simp only [Prog.run, E_pure, k, Option.map_some, b, d, e2, Option.getD_some]
    refine hf _ _ ⟨fun g' w e => ?_, h.unset, h.set, h.live, h.ok⟩
    by_cases x : g' = g
    · subst x; rw [k] at e; exact ez.trans e
    · exact h.cache g' w ((keep_ne c y x).symm.trans e)

theorem gen_adv (hc : ∀ i, S.com i = 0) (hS : S.Hides cor) (hU : FairAt S U Z) {s co l c v} (h : RelG S Z s co l c v) (q) (f f')
    (hf : ∀ a s' co' l' v', RelG S Z s' co' l' c v' → f (a, (s', co')) ≤ f' (a, (l', (c, v'), s'))) :
    (gA S cor U Z (s, co) q).E f ≤ (wrap (gS R cor U Z.born) (onAdv (dlN Pb S cor x0) hon adv) (l, (c, v), s) q).E f' := by
  rcases q with ⟨g, j⟩ | a
  · by_cases x : cor j = true ∧ g ∈ l
    · obtain ⟨z, ρ, ρ', e1, e2, e3, e4⟩ := h.set _ x.2
      have e : Vis.fix K v (g, 0) = v := by unfold Vis.fix Vis.at; rw [e3, Option.getD_some, ← e3, put_id]
      simp only [gA, gS, wrap, onAdv, dlN_peek, x, and_self, if_true, E_map, Prog.run, E_bind, E_pure, e1, e2, Option.bind_some,
        Option.map_some, hc, e, Vis.at, e3, Option.getD_some, e4.peek hc hS x.1 (c.val x0 g)]
      exact hf _ _ _ _ _ h
    · have y : (if cor j = true then (co g).bind fun ρ => (Z.val s g).map fun x => plain S x ρ j else none) = none := by
        split
        · rename_i hj; rw [(h.unset g fun m => x ⟨hj, m⟩).1]; rfl
        · rfl
      simp only [gA, gS, wrap, x, if_false, E_map, Prog.run, E_pure, y]; exact hf _ _ _ _ _ h
  · simp only [gA, gS, wrap, onAdv, E_map, Prog.run, E_bind]
    refine E_mono_supp fun r hr => ?_
    have mv : (∀ g, Z.born a r.1 = some g → g ∈ l) → RelG S Z r.2 co l c v := fun k =>
      ⟨fun g z e => Z.keep s a r g z hr (h.cache g z e), h.unset, fun g m => by
        obtain ⟨z, ρ, ρ', e1, e2⟩ := h.set g m; exact ⟨z, ρ, ρ', Z.stay s a r g z hr e1, e2⟩,
        fun g x => (Z.live s a r g hr x).elim (h.live g) (k g), Z.okS s a r hr h.ok⟩
    cases e : Z.born a r.1 with
    | none => simp only [Prog.run, E_pure]; exact hf _ _ _ _ _ (mv fun g x => by rw [e] at x; cases x)
    | some g =>
      by_cases m : g ∈ l
      · obtain ⟨_, _, _, _, e2, _⟩ := h.set g m
        simp only [ensure, e2, m, if_true, reduceCtorEq, if_false, Prog.run, E_pure, E_map]
        exact hf _ _ _ _ _ (mv fun g' x => by rw [e] at x; cases x; exact m)
      · have u := h.unset g m
        obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 (Z.fixed s a r g hr e)
        simp only [ensure, u.1, m, if_true, if_false, Prog.run, E_pure, E_map, E_bind, wrap, dlN_set, u.2]
        rw [hU s a r g z hr e ez]
        refine E_mono _ fun ρ => ?_
        simp only [onAdv, wrap, dlN_set, u.2, if_true, Prog.run, E_map, E_pure]
        refine hf (.inr r.1) r.2 (put co g (some (shift K (S.dim 0) (fun j => Mod.smul (S.κ 0 j) z) ρ))) (g :: l) (put v (g, 0) (some ρ))
          ⟨fun g z e => Z.keep s a r g z hr (h.cache g z e), fun g' k => ?_, fun g' k => ?_, fun g' x => ?_, Z.okS s a r hr h.ok⟩
        · have ne : g' ≠ g := fun e => k (e ▸ List.mem_cons_self ..)
          have := h.unset g' fun x => k (List.mem_cons_of_mem _ x)
          exact ⟨(put_ne _ _ ne).trans this.1, (put_ne _ _ fun e => ne (congrArg Prod.fst e)).trans this.2⟩
        · by_cases x : g' = g
          · subst x; exact ⟨z, _, ρ, ez, put_self .., put_self .., agree_shift S _ ρ⟩
          · obtain ⟨y, p, p', e1, e2, e3, e4⟩ := h.set g' ((List.mem_cons.1 k).resolve_left x)
            exact ⟨y, p, p', Z.stay s a r g' y hr e1, (put_ne _ _ x).trans e2, (put_ne _ _ fun w => x (congrArg Prod.fst w)).trans e3, e4⟩
        · exact (Z.live s a r g' hr x).elim (fun w => List.mem_cons_of_mem _ (h.live g' w)) fun w => by
            rw [e] at w; cases w; exact List.mem_cons_self ..

/-- **The dealer realizes the dealing** on each such source, when every party is in committee 0. -/
theorem dealerAt_realizes (Y : Src Pt Pb X A C) (Z : Born Y.init Y.hon Y.adv) (hc : ∀ i, S.com i = 0) (hS : S.Hides cor)
    (hU : FairAt S U Z) : Realizes 0 (dealerAt S cor U Z) (simAt R cor U Z.born) ((deal S cor x0).on Y) := by
  refine Le.of_sim (R := dealerAt S cor U Z) (R' := (simAt R cor U Z.born).on ((deal S cor x0).on Y))
    (fun t u => t.1 = u.2.2 ∧ RelG S Z t.1 t.2 u.1 u.2.1.1 u.2.1.2) (fun f f' hf _ => ?_) (fun t u q h f f' hf _ => ?_)
    fun t u q h f f' hf _ => ?_
  · refine Rat.le_trans (le_of_eq' (E_map _ _ _)) (Rat.le_trans ?_ (le_of_eq' ((E_map _ _ _).trans (E_map _ _ _)).symm))
    exact E_mono_supp fun s hs => hf _ _ ⟨rfl, nofun, fun _ _ => ⟨rfl, rfl⟩, nofun, fun g x => absurd x (Z.start s g hs), Z.ok0 s hs⟩
  · obtain ⟨s, co⟩ := t
    obtain ⟨l, ⟨c, v⟩, s'⟩ := u
    obtain ⟨rfl, h⟩ : s = s' ∧ _ := h
    exact gen_hon hc h q.1 q.2 f f' fun a c' r => hf a _ _ ⟨rfl, r⟩
  · obtain ⟨s, co⟩ := t
    obtain ⟨l, ⟨c, v⟩, s'⟩ := u
    obtain ⟨rfl, h⟩ : s = s' ∧ _ := h
    have e : ((deal S cor x0).on Y).adv = onAdv (dlN Pb S cor x0) Y.hon Y.adv := on_adv _ _
    exact Rat.le_trans (gen_adv hc hS hU h q f f' fun a s' co' l' v' r => hf a _ _ ⟨rfl, r⟩) (le_of_eq' (by rw [← e]; rfl))
theorem dealerG_realizes {U : Dist (Nat → X)} (Y : Src Pt Pb X A C) (Z : Born Y.init Y.hon Y.adv) (hc : ∀ i, S.com i = 0)
    (hS : S.Hides cor) (hU : Fair S U) : Realizes 0 (dealerG S cor U Z) (simG R cor U Z.born) ((deal S cor x0).on Y) :=
  dealerAt_realizes Y Z hc hS fun _ _ _ _ x _ _ _ => hU x

end Frm.Dl

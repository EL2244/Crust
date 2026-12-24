import Frm.DlStd
import Frm.EvGuard
namespace Frm.Dl
open Skel Skel.Prog Skel.Dist Comp Lean.Grind Frm.Lss
variable {Pt R K Pb X Y A C σ : Type} [CommRing K] [Mod K X]

theorem le_of_pot {H B : Type} {P P' : Res H B A C} {δ : Rat} (Rel : P.σ → P'.σ → Prop) (pot : P'.σ → Rat) (p0 : ∀ s, 0 ≤ pot s)
    (init : ∀ (f : P.σ → Rat) (f' : P'.σ → Rat), (∀ s t, Rel s t → f s ≤ f' t + pot t) → P.init.E f ≤ P'.init.E f' + δ)
    (step : ∀ s t q (f : (B ⊕ C) × P.σ → Rat) (f' : (B ⊕ C) × P'.σ → Rat), Rel s t → Test f →
      (∀ a s t, Rel s t → f (a, s) ≤ f' (a, t) + pot t) → (P.sys.step s q).E f ≤ (P'.sys.step t q).E f' + pot t) : Le δ P P' := by
  intro α T g hg
  rw [E_out, E_out]
  refine init _ _ fun s t h => ?_
  induction T generalizing s t with
  | ret x => simp only [Prog.run, E_pure]; have := p0 t; grind
  | ask q k ih =>
    simp only [Prog.run, E_bind]
    exact step s t q _ _ h (fun r => ⟨E_nonneg _ fun y => (hg y.1).1, E_le_const _ (by decide) fun y _ => (hg y.1).2⟩) fun a s t h => ih a s t h
  | coin d k ih => simp only [Prog.run, E_bind]; exact Ev.E_le_add _ (p0 t) fun b _ => ih b s t h

/-- A shift of the coins by κ x moves their distribution by at most ε. -/
def Near (S : Par Pt R K) (U : Dist (Nat → X)) (ε : Rat) (x : X) : Prop :=
  Close ε U (U.map (shift K (S.dim 0) fun j => Mod.smul (S.κ 0 j) x))
/-- On the states J, each record that is created has a number below n and a value in V. -/
structure Bounded {ini : Dist σ} {hon : Step σ (Pt × Nat) (Option (Pb × X))} {adv : Step σ A C} (Z : Born ini hon adv) (n : Nat)
    (V : X → Prop) (J : σ → Prop) : Prop where
  init : ∀ s, ini.Supp s → J s
  step : ∀ s a r, (adv s a).Supp r → J s → J r.2
  born : ∀ s a r g x, (adv s a).Supp r → J s → Z.born a r.1 = some g → Z.val r.2 g = some x → g < n ∧ V x

variable {ini : Dist σ} {hon : Step σ (Pt × Nat) (Option (Pb × X))} {adv : Step σ A C} {S : Par Pt R K} {cor : Pt → Bool}
  {U : Dist (Nat → X)} {Z : Born ini hon adv} {x0 : X} {ε : Rat} {n : Nat} {J : σ → Prop}
noncomputable def owed (n : Nat) (ε : Rat) (l : List Nat) : Rat := Std.pot n ε fun g => decide (g ∈ l)
theorem owed_cons {g : Nat} {l : List Nat} (hg : g < n) (h : g ∉ l) : owed n ε l = owed n ε (g :: l) + ε := by
  unfold owed
  rw [Std.pot_put ε hg (decide_eq_false h)]
  congr 2; funext x; by_cases c : x = g <;> simp [put, c]
theorem near_adv (hc : ∀ i, S.com i = 0) (hS : S.Hides cor) (hε : 0 ≤ ε) (hB : Bounded Z n (Near S U ε) J) {s co l c v}
    (h : RelG S Z s co l c v) (j : J s) (q) (f f') (tf : Test f)
    (hf : ∀ a s' co' l' v', RelG S Z s' co' l' c v' → J s' → f (a, (s', co')) ≤ f' (a, (l', (c, v'), s')) + owed n ε l') :
    (gA S cor (fun _ => U) Z (s, co) q).E f ≤
      (wrap (gS R cor (fun _ => U) Z.born) (onAdv (dlN Pb S cor x0) hon adv) (l, (c, v), s) q).E f' + owed n ε l := by
  have p0 : ∀ l, 0 ≤ owed n ε l := fun _ => Std.pot_nonneg n hε _
  rcases q with ⟨g, i⟩ | a
  · by_cases x : cor i = true ∧ g ∈ l
    · obtain ⟨z, ρ, ρ', e1, e2, e3, e4⟩ := h.set _ x.2
      have e : Vis.fix K v (g, 0) = v := by unfold Vis.fix Vis.at; rw [e3, Option.getD_some, ← e3, put_id]
      simp only [gA, gS, wrap, onAdv, dlN_peek, x, and_self, if_true, E_map, Prog.run, E_bind, E_pure, e1, e2, Option.bind_some,
        Option.map_some, hc, e, Vis.at, e3, Option.getD_some, e4.peek hc hS x.1 (c.val x0 g)]
      exact hf _ _ _ _ _ h j
    · have y : (if cor i = true then (co g).bind fun ρ => (Z.val s g).map fun x => plain S x ρ i else none) = none := by
        split
        · rename_i hj; rw [(h.unset g fun m => x ⟨hj, m⟩).1]; rfl
        · rfl
      simp only [gA, gS, wrap, x, if_false, E_map, Prog.run, E_pure, y]; exact hf _ _ _ _ _ h j
  · simp only [gA, gS, wrap, onAdv, E_map, Prog.run, E_bind]
    refine Ev.E_le_add _ (p0 l) fun r hr => ?_
    have j' := hB.step s a r hr j
    have mv : (∀ g, Z.born a r.1 = some g → g ∈ l) → RelG S Z r.2 co l c v := fun k =>
      ⟨fun g z e => Z.keep s a r g z hr (h.cache g z e), h.unset, fun g m => by
        obtain ⟨z, ρ, ρ', e1, e2⟩ := h.set g m; exact ⟨z, ρ, ρ', Z.stay s a r g z hr e1, e2⟩,
        fun g x => (Z.live s a r g hr x).elim (h.live g) (k g), Z.okS s a r hr h.ok⟩
    cases e : Z.born a r.1 with
    | none => simp only [Prog.run, E_pure]; exact hf _ _ _ _ _ (mv fun g x => by rw [e] at x; cases x) j'
    | some g =>
      by_cases m : g ∈ l
      · obtain ⟨_, _, _, _, e2, _⟩ := h.set g m
        simp only [ensure, e2, m, if_true, reduceCtorEq, if_false, Prog.run, E_pure, E_map]
        exact hf _ _ _ _ _ (mv fun g' x => by rw [e] at x; cases x; exact m) j'
      · have u := h.unset g m
        obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 (Z.fixed s a r g hr e)
        obtain ⟨lt, nr⟩ := hB.born s a r g z hr j e ez
        simp only [ensure, u.1, m, if_true, if_false, Prog.run, E_pure, E_map, E_bind, wrap, dlN_set, u.2]
        rw [owed_cons lt m, ← Rat.add_assoc]
        refine Rat.le_trans (nr _ fun ρ => tf _) (Rat.add_le_add_right.2 ?_)
        rw [E_map]
        refine Ev.E_le_add _ (p0 _) fun ρ _ => ?_
        simp only [onAdv, wrap, dlN_set, u.2, if_true, Prog.run, E_map, E_pure]
        refine hf (.inr r.1) r.2 (put co g (some (shift K (S.dim 0) (fun j => Mod.smul (S.κ 0 j) z) ρ))) (g :: l) (put v (g, 0) (some ρ))
          ⟨fun g z e => Z.keep s a r g z hr (h.cache g z e), fun g' k => ?_, fun g' k => ?_, fun g' x => ?_, Z.okS s a r hr h.ok⟩ j'
        · have ne : g' ≠ g := fun e => k (e ▸ List.mem_cons_self ..)
          have := h.unset g' fun x => k (List.mem_cons_of_mem _ x)
          exact ⟨(put_ne _ _ ne).trans this.1, (put_ne _ _ fun e => ne (congrArg Prod.fst e)).trans this.2⟩
        · by_cases x : g' = g
          · subst x; exact ⟨z, _, ρ, ez, put_self .., put_self .., agree_shift S _ ρ⟩
          · obtain ⟨y, p, p', e1, e2, e3, e4⟩ := h.set g' ((List.mem_cons.1 k).resolve_left x)
            exact ⟨y, p, p', Z.stay s a r g' y hr e1, (put_ne _ _ x).trans e2, (put_ne _ _ fun w => x (congrArg Prod.fst w)).trans e3, e4⟩
        · exact (Z.live s a r g' hr x).elim (fun w => List.mem_cons_of_mem _ (h.live g' w)) fun w => by
            rw [e] at w; cases w; exact List.mem_cons_self ..

/-- **The dealer with coins that hide a shift up to ε realizes the dealing with error n ε**, on a source with n records. -/
theorem dealer_near (Y : Src Pt Pb X A C) (Z : Born Y.init Y.hon Y.adv) (hc : ∀ i, S.com i = 0) (hS : S.Hides cor) (hε : 0 ≤ ε)
    {J} (hB : Bounded Z n (Near S U ε) J) :
    Realizes (n * ε) (dealerG S cor U Z) (simG R cor U Z.born) ((deal S cor x0).on Y) := by
  have p0 : ∀ l, 0 ≤ owed n ε l := fun _ => Std.pot_nonneg n hε _
  refine le_of_pot (P := dealerG S cor U Z) (P' := (simG R cor U Z.born).on ((deal S cor x0).on Y))
    (fun t u => t.1 = u.2.2 ∧ RelG S Z t.1 t.2 u.1 u.2.1.1 u.2.1.2 ∧ J t.1) (fun u => owed n ε u.1) (fun _ => p0 _) (fun f f' hf => ?_)
    fun ⟨s, co⟩ ⟨l, ⟨c, v⟩, s'⟩ q f f' ⟨e, h, j⟩ tf hf => ?_
  · have o : owed n ε [] = n * ε := by
      simp only [owed, Std.pot, List.not_mem_nil, decide_false, Bool.false_eq_true, if_false]; rw [lsum_const, List.length_range]
    refine Rat.le_trans (le_of_eq' (E_map _ _ _)) (Rat.le_trans ?_ (le_of_eq' (congrArg (· + _) ((E_map _ _ _).trans (E_map _ _ _))).symm))
    rw [← o]
    exact Ev.E_le_add _ (p0 _) fun s hs => hf _ _
      ⟨rfl, ⟨nofun, fun _ _ => ⟨rfl, rfl⟩, nofun, fun g x => absurd x (Z.start s g hs), Z.ok0 s hs⟩, hB.init s hs⟩
  · cases e
    cases q with
    | inl q =>
      refine le2 (E_map ..) (congrArg (· + _) (E_map ..)) (Rat.le_trans (gen_hon (cor := cor) (x0 := x0) hc h q.1 q.2 _
        (fun r => f' (.inl r.1, r.2) + owed n ε l) fun a c' r => hf _ _ _ ⟨rfl, r, j⟩) ?_)
      exact Ev.E_le_add _ (p0 _) fun _ _ => Rat.le_refl
    | inr q =>
      have e : ((deal S cor x0).on Y).adv = onAdv (dlN Pb S cor x0) Y.hon Y.adv := on_adv _ _
      refine le2 (E_map ..) (congrArg (· + _) (E_map ..)) (Rat.le_trans (near_adv (x0 := x0) hc hS hε hB h j q _ (fun r => f' (.inr r.1, r.2))
        (fun r => tf _) fun a s' co' l' v' r j' => hf _ _ _ ⟨rfl, r, j'⟩) (le_of_eq' (by rw [← e]; rfl)))

/-- Adding a moves d by at most ε. -/
def Slides (K : Type) [CommRing K] [Mod K X] (ε : Rat) (d : Dist X) (a : X) : Prop := Close ε d (d.map (· + a))
theorem coins_near {d : Dist X} (hε : 0 ≤ ε) (a : Nat → X) : ∀ n, (∀ j, j < n → Slides K ε d (a j)) →
    Close (n * ε) (coins K d n) ((coins K d n).map (shift K n a))
  | 0, _ => fun g _ => by simp only [coins, E_map, E_pure]; exact le_of_eq' (by rw [show shift K 0 a (fun _ => 0) = fun _ => 0 from rfl]; grind)
  | n + 1, h => fun F hF => by
    simp only [coins, E_bind, E_map]
    have a1 := coins_near hε a n (fun j k => h j (by omega)) (fun ρ => d.E fun y => F (put ρ n y)) fun ρ =>
      ⟨E_nonneg _ fun _ => (hF _).1, E_test_le_one _ fun _ => hF _⟩
    rw [E_map] at a1
    have a2 := Ev.E_le_add (coins K d n) (f := fun ρ => d.E fun y => F (put (shift K n a ρ) n y))
      (g := fun ρ => d.E fun y => F (shift K (n + 1) a (put ρ n y))) hε fun ρ _ => by
      refine Rat.le_trans (h n (Nat.lt_succ_self n) _ fun _ => hF _) (le_of_eq' (congrArg (· + ε) ((E_map ..).trans
        (E_congr _ fun y => congrArg F (funext fun j => ?_)))))
      unfold shift
      by_cases x : j = n
      · rw [x, put_self, put_self, if_pos (Nat.lt_succ_self n)]
      · rw [put_ne _ _ x, put_ne _ _ x]
        by_cases h : j < n
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
    rw [Rat.natCast_add]; grind
/-- Two independent draws. -/
noncomputable def both (d : Dist X) (e : Dist Y) : Dist (X × Y) := d.bind fun x => e.map (x, ·)
theorem Slides.both [Mod K Y] {d : Dist X} {e : Dist Y} {ε ε' : Rat} {a b} (hε : 0 ≤ ε') (h : Slides K ε d a) (k : Slides K ε' e b) :
    Slides K (ε + ε') (both d e) (a, b) := fun F hF => by
  simp only [Dl.both, E_bind, E_map]
  have a1 := h (fun x => e.E fun y => F (x, y)) fun _ => ⟨E_nonneg _ fun _ => (hF _).1, E_test_le_one _ fun _ => hF _⟩
  rw [E_map] at a1
  have a2 := Ev.E_le_add d (f := fun x => e.E fun y => F (x + a, y)) (g := fun x => e.E fun y => F ((x, y) + (a, b))) hε fun x _ =>
    Rat.le_trans (k _ fun _ => hF _) (le_of_eq' (congrArg (· + ε') (E_map ..)))
  grind
theorem slides_ival (B b : Nat) {z : Int} (hz : z.natAbs ≤ b) : Slides Int (b / B) (Ev.ival 0 B) z := fun g hg => by
  have := Ev.flood_ival z (-z) B b (by omega) g hg
  rw [show z + -z = 0 by omega] at this
  refine Rat.le_trans this (le_of_eq' (congrArg (· + _) ?_))
  rw [E_map, Ev.E_ival, Ev.E_ival]
  exact congrArg _ (lsum_congr fun u _ => congrArg g (show z + (u : Int) = 0 + (u : Int) + z by omega))

end Frm.Dl

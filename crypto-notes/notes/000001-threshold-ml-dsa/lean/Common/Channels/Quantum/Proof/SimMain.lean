import Common.Channels.Quantum.Proof.SimOps
/-! # The joins on the hosts of the channels, and the cap on steps -/
noncomputable section
namespace Common.Channels.Quantum
open Classical Finset Function Common.Threshold Suite Prog Fixed
set_option linter.unusedSectionVars false
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ}

theorem u_self {X Y : Type} {_ : DecidableEq X} (f : X → Y) (x v) : update f x v x = v := update_self ..
theorem u_ne {X Y : Type} {_ : DecidableEq X} (f : X → Y) {x x'} (h : x' ≠ x) (v) : update f x v x' = f x' := update_of_ne h ..

/-! ## The real parties and world A' -/
/-- The tables of `G` agree, a cell of an opening is read only in a used context, and it holds the stored opening. -/
def RelA (g : Gh Γ) (G : GTab Γ) (k : Unit × Unit × Tab (nameBox Γ).V) : Prop := (∀ x, k.2.2 (.inl x) = G x) ∧
  (∀ c i, ¬ g.used i c → k.2.2 (.inr (c, i)) = none) ∧
  ∀ i a r, g.own i a = some r → k.2.2 (.inr (ρ.ctx a.1, i)) = some r ∧ G (ρ.ctx a.1, i, r) ≠ none
theorem base_update {_ : DecidableEq (Pt Γ)} {G : GTab Γ} {T : Tab (nameBox Γ).V} (h : ∀ x, T (.inl x) = G x) (x y x') :
    update T (.inl x) (some y) (.inl x') = update G x (some y) x' := by
  by_cases e : x' = x
  · subst e; rw [update_self]; exact upd_self ..
  · rw [update_of_ne e]; exact (upd_ne _ (fun c => e (Sum.inl.inj c)) _).trans (h x')
theorem kept_update {X Y : Type} {_ : DecidableEq X} {G : X → Option Y} {x x' : X} (y) (h : G x' ≠ none) : update G x (some y) x' ≠ none := by
  by_cases e : x' = x
  · subst e; simp
  · rwa [update_of_ne e]
theorem simsA : Sims dmReal (onBox (nameBox Γ) meetsA) RelA where
  get g G k x h := by
    obtain ⟨⟨⟩, ⟨⟩, T⟩ := k
    erw [getA, show T (.inl x) = G x from h.1 x]
    simp only [dmReal, lookup_pick]
    exact .maps _ fun y => ⟨rfl, fun x' => by dsimp only; exact base_update h.1 x y x', fun c i n => (upd_ne _ Sum.inr_ne_inl _).trans (h.2.1 c i n),
      fun i a r o => ⟨(upd_ne _ Sum.inr_ne_inl _).trans (h.2.2 i a r o).1, by dsimp only; exact kept_update _ (h.2.2 i a r o).2⟩⟩
  commit g G k a i w h n := by
    obtain ⟨⟨⟩, ⟨⟩, T⟩ := k
    erw [commitA, show T (.inr (ρ.ctx a.1, i)) = none from h.2.1 _ _ n]
    simp only [dmReal, lookup_pick, Functor.map_map]
    refine .both (sample (unif Γ.Rnd)) fun r => ?_
    erw [show T (.inl (ρ.ctx a.1, i, r)) = G _ from h.1 _]
    refine .maps _ fun y => ⟨rfl, fun x' => by dsimp only; exact base_update (fun x => (upd_ne T Sum.inl_ne_inr _).trans (h.1 x)) _ y x', fun c j u => ?_, fun j b r' o => ?_⟩
    · simp only [Gh.commit, not_or, not_and] at u
      refine (upd_ne _ Sum.inr_ne_inl _).trans ((upd_ne _ (fun e => ?_) _).trans (h.2.1 c j u.1))
      cases e; exact u.2 rfl rfl
    · simp only [Gh.commit] at o
      split_ifs at o with e
      · obtain ⟨rfl, rfl⟩ := e
        cases o
        exact ⟨(upd_ne _ Sum.inr_ne_inl _).trans (upd_self ..), by simp⟩
      · refine ⟨(upd_ne _ Sum.inr_ne_inl _).trans ((upd_ne _ (fun e' => ?_) _).trans (h.2.2 j b r' o).1),
          by dsimp only; exact kept_update _ (h.2.2 j b r' o).2⟩
        obtain ⟨e₁, rfl⟩ := Prod.mk.inj (Sum.inr.inj e')
        exact n (e₁ ▸ w.used j b (by simp [o]))
  release g G k a i r₀ r₀' w h o _ := by
    obtain ⟨⟨⟩, ⟨⟩, T⟩ := k
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (h.2.2 i a r₀ o).2
    erw [releaseA T a i r₀' (h.2.2 i a r₀ o).1 ((h.1 _).trans hy)]
    refine .ret ⟨rfl, h.1, h.2.1, fun j b r o' => h.2.2 j b r ?_⟩
    simp only [Gh.release] at o'
    split_ifs at o' with e
    · obtain ⟨rfl, rfl⟩ := e; exact o.trans o'
    · exact o'
theorem simA1 : SimA1 Γ := fun bad Z => by
  rw [win_real, winOver_core]
  refine Eq.le ?_
  refine core_sim bad simsA ?_ Z
  exact ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ o => by simp [ghost, Local.init] at o⟩

/-! ## World false of the hiding host, and the layer that draws pairs and openings -/
def RelH (_ : Gh Γ) (k : Unit × (ρ.Cx × τ.Id → Prop) × Tab (HCell.Ans (Γ := Γ))) (k' : FSt Γ × Unit × Tab (pairBox Γ false).V) : Prop :=
  (∀ x, k.2.2 (.base x) = k'.2.2 x) ∧ (∀ c i, k.2.2 (.own c i) = k'.1.own (c, i)) ∧ (∀ c i, k.2.2 (.name c i) = k'.1.name (c, i)) ∧
  (∀ h, k.2.1 h ↔ k'.1.name h ≠ none) ∧ ∀ h, k'.1.name h ≠ none → k'.1.own h ≠ none
theorem own_update {T : Tab (HCell.Ans (Γ := Γ))} {f : ρ.Cx × τ.Id → Option Γ.Com} (h : ∀ c i, T (.own c i) = f (c, i)) (c i y c' i') :
    update T (.own c i) (some y) (.own c' i') = update f (c, i) (some y) (c', i') := by
  by_cases e : (c', i') = (c, i)
  · cases e; rw [update_self, update_self]
  · rw [update_of_ne e, update_of_ne (fun q => e (by cases q; rfl)), h]
theorem name_update {T : Tab (HCell.Ans (Γ := Γ))} {f : ρ.Cx × τ.Id → Option Γ.Rnd} (h : ∀ c i, T (.name c i) = f (c, i)) (c i y c' i') :
    update T (.name c i) (some y) (.name c' i') = update f (c, i) (some y) (c', i') := by
  by_cases e : (c', i') = (c, i)
  · cases e; rw [update_self, update_self]
  · rw [update_of_ne e, update_of_ne (fun q => e (by cases q; rfl)), h]
theorem simsH : Sims (onBox (hideBox Γ false) meetsH) (onBox (pairBox Γ false) meetsF) RelH where
  get g k k' x h := by
    obtain ⟨⟨⟩, s, T⟩ := k
    obtain ⟨f, ⟨⟩, T'⟩ := k'
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    dsimp only at h1 h2 h3 h4 h5
    change Tab HCell.Ans at T
    have miss (hm : f.name (stem x) ≠ some x.2.2) : Leafwise (fun r r' => r.1 = r'.1 ∧ RelH g r.2 r'.2)
        ((fun r => (r.1, (), s, r.2)) <$> (hcell (.base x)).serve (lazyHost HCell.law) T)
        ((onBox (pairBox Γ false) meetsF).get (f, (), T') x) := by
      erw [getF_miss _ _ _ (.inl hm), thru_pairs, serve_hcell, lazyHost_pick, h1, Functor.map_map, Functor.map_map]
      refine .maps _ fun y => ⟨rfl, fun x' => ?_, fun c i => (update_of_ne (by simp) ..).trans (h2 c i),
        fun c i => (update_of_ne (by simp) ..).trans (h3 c i), h4, h5⟩
      by_cases e : x' = x
      · subst e; exact (upd_self T (.base x') (some y)).trans (upd_self T' x' (some y)).symm
      · exact (update_of_ne (by simpa using e) ..).trans ((h1 x').trans (upd_ne T' e _).symm)
    erw [getH]
    simp only [hideHost, Bool.false_eq_true, false_or]
    split_ifs with sh
    swap
    · exact miss fun e => sh ((h4 _).2 (by simp [e]))
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 ((h4 _).1 sh)
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (h5 _ ((h4 _).1 sh))
    have e1 : lazyHost HCell.law (.name x.1 x.2.1) T = pure (r, T) := by unfold lazyHost; erw [h3, hr]
    erw [serve_seq, serve_hcell, e1, pure_bind]
    dsimp only
    split_ifs with e
    · have e2 : lazyHost HCell.law (.own x.1 x.2.1) T = pure (y, T) := by unfold lazyHost; erw [h2, hy]
      erw [serve_hcell, e2, getF_hit _ _ _ (e ▸ hr) hy]
      exact .ret ⟨rfl, h1, h2, h3, h4, h5⟩
    · exact miss fun q => e (Option.some.inj (hr.symm.trans q))
  commit g k k' a i _ h _ := by
    obtain ⟨⟨⟩, s, T⟩ := k
    obtain ⟨f, ⟨⟩, T'⟩ := k'
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    dsimp only at h1 h2 h3 h4 h5
    change Tab HCell.Ans at T
    erw [commitH, commitF, h2]
    exact .maps _ fun y => ⟨rfl, fun x => (update_of_ne (by simp) ..).trans (h1 x), own_update h2 _ _ y,
      fun c i => (update_of_ne (by simp) ..).trans (h3 c i), h4, fun h n => kept_update _ (h5 h n)⟩
  release g k k' a i r₀ r₀' _ h _ _ := by
    obtain ⟨⟨⟩, s, T⟩ := k
    obtain ⟨f, ⟨⟩, T'⟩ := k'
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    dsimp only at h1 h2 h3 h4 h5
    change Tab HCell.Ans at T
    erw [releaseH, releaseF, h2, h3]
    refine .both _ fun y => .maps _ fun r => ⟨rfl,
      fun x => (update_of_ne (by simp) ..).trans ((update_of_ne (by simp) ..).trans (h1 x)),
      fun c j => (update_of_ne (by simp) ..).trans (own_update h2 _ _ y c j),
      name_update (fun c j => (update_of_ne (by simp) ..).trans (h3 c j)) _ _ r, fun h => ?_, fun h n => ?_⟩
    · by_cases e : h = (ρ.ctx a.1, i)
      · subst e; simp
      · simp only [e, or_false, update_of_ne e]; exact h4 h
    · by_cases e : h = (ρ.ctx a.1, i)
      · subst e; simp
      · simp only [update_of_ne e] at n ⊢; exact h5 h n
theorem simHF : SimHF Γ := fun bad Z => by
  rw [winOver_core, winOver_core]
  exact (core_sim bad simsH ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => by simp [hideBox, FSt.init],
    fun _ n => (n rfl).elim⟩ Z).le

/-! ## Factored pairs and the last real world -/
structure RelD (g : Gh Γ) (k : FSt Γ × Unit × Tab (pairBox Γ true).V) (k' : DTab Γ) : Prop where
  fp : ∀ x, k.2.2 (.inl x) = k'.2.2.1 x
  pad : ∀ c i f, k.2.2 (.inr ((c, i), f)) = k'.2.2.2 (c, i, f)
  free : ∀ c i, ¬ g.used i c → k.1.own (c, i) = none
  late : ∀ i a, g.own i a ≠ none → k'.2.1 a i = k.1.own (ρ.ctx a.1, i) ∧ k.1.own (ρ.ctx a.1, i) ≠ none
  shown : ∀ c i, k.1.name (c, i) ≠ none → ∃ a, g.done i a ∧ ρ.ctx a.1 = c
  written : ∀ x, (k.1.name (stem x) = some x.2.2 → k'.1 x = k.1.own (stem x)) ∧ (k.1.name (stem x) ≠ some x.2.2 → k'.1 x = none)
theorem simsD : Sims (onBox (pairBox Γ true) meetsF) dmLast RelD where
  get g k k' x h := by
    obtain ⟨f, ⟨⟩, T⟩ := k
    obtain ⟨W, late, fp, pad⟩ := k'
    have hw : (f.name (stem x) = some x.2.2 → W x = f.own (stem x)) ∧ (f.name (stem x) ≠ some x.2.2 → W x = none) := h.written x
    simp only [dmLast]
    cases e : W x with
    | some y =>
      have n : f.name (stem x) = some x.2.2 := by by_contra c; simp [hw.2 c] at e
      erw [getF_hit _ _ _ n ((hw.1 n).symm.trans e)]
      exact .ret ⟨rfl, h⟩
    | none =>
      have m : f.name (stem x) ≠ some x.2.2 ∨ f.own (stem x) = none := by
        by_cases n : f.name (stem x) = some x.2.2
        exacts [.inr ((hw.1 n).symm.trans e), .inl n]
      erw [getF_miss _ _ _ m, thru_factored, show T (.inl x) = fp x from h.fp x, _root_.map_bind]
      simp only [lookup_pick, bind_map_left, Functor.map_map]
      refine .both _ fun y => ?_
      erw [show T (.inr (stem x, y)) = pad (x.1, x.2.1, y) from h.pad x.1 x.2.1 y, Functor.map_map]
      refine .maps _ fun z => ⟨rfl, fun x' => ?_, fun c i y' => ?_, h.free, h.late, h.shown, h.written⟩
      · refine (upd_ne _ Sum.inl_ne_inr _).trans ?_
        dsimp only
        by_cases e : x' = x
        · subst e; exact (upd_self T _ _).trans (u_self fp _ _).symm
        · exact (upd_ne T (fun c => e (Sum.inl.inj c)) _).trans ((h.fp x').trans (u_ne fp e _).symm)
      · dsimp only
        by_cases e : (c, i, y') = (x.1, x.2.1, y)
        · cases e; exact (upd_self _ _ _).trans (u_self pad _ _).symm
        · refine (upd_ne _ (fun q => e ?_) _).trans ((upd_ne T Sum.inr_ne_inl _).trans ((h.pad c i y').trans (u_ne pad e _).symm))
          cases q; rfl
  commit g k k' a i w h n := by
    obtain ⟨f, ⟨⟩, T⟩ := k
    obtain ⟨W, late, fp, pad⟩ := k'
    have nn : f.name (ρ.ctx a.1, i) = none := by
      by_contra c
      obtain ⟨b, d, e⟩ := h.shown _ _ c
      exact n (e ▸ w.used i b (w.done i b d))
    erw [commitF, show f.own (ρ.ctx a.1, i) = none from h.free _ _ n]
    refine .maps (sample (unif Γ.Com)) fun y => ⟨rfl, h.fp, h.pad, fun c j u => ?_, fun j b o => ?_, h.shown, fun x => ?_⟩
    · simp only [Gh.commit, not_or, not_and] at u
      exact (update_of_ne (fun e => by cases e; exact u.2 rfl rfl) ..).trans (h.free c j u.1)
    · simp only [Gh.commit] at o
      by_cases e : j = i ∧ b = a
      · obtain ⟨rfl, rfl⟩ := e
        simp [put]
      · rw [if_neg e] at o
        have ne : (ρ.ctx b.1, j) ≠ (ρ.ctx a.1, i) := fun q => by
          obtain ⟨e₁, rfl⟩ := Prod.mk.inj q
          exact n (e₁ ▸ w.used j b o)
        have p : put late a i y b j = late b j := by
          unfold put
          by_cases eb : b = a
          · subst eb; rw [u_self, u_ne _ fun q => e ⟨q, rfl⟩]
          · rw [u_ne _ eb]
        dsimp only
        rw [p, update_of_ne ne]
        exact h.late j b o
    · have := h.written x
      dsimp only at this ⊢
      by_cases e : stem x = (ρ.ctx a.1, i)
      · exact ⟨fun q => by simp [e, nn] at q, this.2⟩
      · rwa [update_of_ne e]
  release g k k' a i r₀ r₀' w h o d := by
    obtain ⟨f, ⟨⟩, T⟩ := k
    obtain ⟨W, late, fp, pad⟩ := k'
    have ho : g.own i a ≠ none := by simp [o]
    obtain ⟨y, hy⟩ : ∃ y, f.own (ρ.ctx a.1, i) = some y := Option.ne_none_iff_exists'.1 (h.late i a ho).2
    have hl : late a i = some y := (h.late i a ho).1.trans hy
    have nn : f.name (ρ.ctx a.1, i) = none := by
      by_contra c
      obtain ⟨b, d', e⟩ := h.shown _ _ c
      exact d (w.one i b a (w.done i b d') ho e ▸ d')
    have same : update f.own (ρ.ctx a.1, i) (some y) = f.own := by rw [← hy]; exact update_eq_self ..
    erw [releaseF, hy, nn, pure_bind, same]
    simp only [dmLast, hl, Option.elim]
    refine .maps (sample (unif Γ.Rnd)) fun r => ⟨rfl, h.fp, h.pad, h.free, fun j b o' => h.late j b ?_, fun c j n => ?_, fun x => ?_⟩
    · simp only [Gh.release] at o'
      split_ifs at o' with e
      · rw [e.1, e.2]; exact ho
      · exact o'
    · by_cases e : (c, j) = (ρ.ctx a.1, i)
      · cases e; exact ⟨a, .inr ⟨rfl, rfl⟩, rfl⟩
      · obtain ⟨b, d', e'⟩ := h.shown c j (by simpa only [update_of_ne e] using n)
        exact ⟨b, .inl d', e'⟩
    · have := h.written x
      dsimp only at this ⊢
      by_cases e : x = (ρ.ctx a.1, i, r)
      · subst e; simp [stem, show f.own (ρ.ctx a.1, i) = some y from hy]
      · rw [update_of_ne e]
        by_cases e' : stem x = (ρ.ctx a.1, i)
        · rw [e', update_self]
          refine ⟨fun q => absurd ?_ e, fun _ => this.2 (by simp [e', nn])⟩
          obtain ⟨c, j, r'⟩ := x
          cases e'; cases q; rfl
        · rwa [update_of_ne e']
theorem simFD : SimFD Γ := fun bad Z => by
  rw [win_last, winOver_core]
  exact (core_sim bad simsD ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ o => (o rfl).elim,
    fun _ _ n => (n rfl).elim, fun _ => by simp [FSt.init]⟩ Z).le

/-! ## The cap -/
theorem eq_of_leafwise {Q α : Type} {R : Q → Type} {p p' : Prog Q R α} (h : Leafwise Eq p p') : p = p' := by
  induction h with
  | ret h => rw [h]
  | draw p _ ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x _ ih => exact congrArg (Prog.ask x) (funext ih)
theorem serve_capped {O α : Type} {RO : O → Type} {P : Protocol τ O RO ρ} (M : Model P.onBoard) (bad : τ.Id → Prop) (cap : ℕ)
    (p : Prog (Move (Real P Γ)) Move.Reply α) {m : ℕ} (hp : p.Calls (· matches .step ..) m) (g : Outer P) {c : ℕ} (hc : c + m ≤ cap) :
    Leafwise (fun r r' => r.1 = r'.1 ∧ r.2.1 = r'.2) (p.serve (outerCap P M bad cap) (g, c)) (p.serve (outer bad M) g) := by
  induction p generalizing m g c with
  | ret a => exact .ret ⟨rfl, rfl⟩
  | draw p k ih => exact .draw p fun b => ih b (hp b) g hc
  | ask x k ih =>
    rw [serve_ask, serve_ask]
    have free (e : outerCap P M bad cap x (g, c) = (fun r => (r.1, r.2, c)) <$> outer bad M x g) :
        Leafwise (fun r r' => r.1 = r'.1 ∧ r.2.1 = r'.2) (outerCap P M bad cap x (g, c) >>= fun r => (k r.1).serve (outerCap P M bad cap) r.2)
          (outer bad M x g >>= fun r => (k r.1).serve (outer bad M) r.2) := by
      rw [e, bind_map_left]
      exact .both _ fun r => ih r.1 (hp.2 r.1) r.2 (by omega)
    cases x with
    | step i n y =>
      have h1 : 1 ≤ m := hp.1
      simp only [outerCap, if_pos (show c < cap by omega), bind_map_left]
      exact .both _ fun r => ih r.1 (hp.2 r.1) r.2 (show c + 1 + (m - 1) ≤ cap by omega)
    | _ => exact free rfl
theorem capped : Capped Γ := fun O α σ RO P M C win E h s A n hA => by
  refine congrArg (chance E h s) (eq_of_leafwise (.both _ fun w => ?_))
  exact (serve_capped M _ n _ (hA _) _ (by omega)).bind fun r r' e => by
    obtain ⟨a, g, c⟩ := r
    obtain ⟨a', g'⟩ := r'
    obtain ⟨rfl, rfl⟩ := e
    exact .same _
end Common.Channels.Quantum

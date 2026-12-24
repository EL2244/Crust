import Ml87.Glaze.Centred.Proof.Plants.NamesTie
-- A copy of `Glaze.Centred.Proof.Plants.NamesReads` at the constants of ML-DSA-87.
/-! # The name of a key: reads side by side, public calls, sessions and stores -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Naming
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type} {C : Finset (Party Γ.ρ)}
variable {σ : Type} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {H : (x : Ext D R) → σ → PMF (x.Ans × σ)} {test : ℕ → Pair → Prop} {U : PieceSet Γ.ρ} {n₀ : Numbers}
  {Qr Q n : ℕ} {X : Fin R → Full Γ} {κ : Fin R → PairKeys Γ.ρ} {m m' : Mach π D R} {b b' : Notes π Γ.ρ} {TL TR TL' TR' : Table π Γ R₀}
variable {a aL aR aL' aR' : Extra D R} {o : σ} {e : ℝ≥0∞} {W : Safe π Γ R₀ × σ → ℝ≥0∞}

/-! ## Single calls of the safe -/
theorem val_pub (y : Ora₅ π Γ.ρ) (F) (T : Table π Γ R₀) : val (world C 5 z u H) early₁ (pub y : Code π D R _) F ((b, T), o) =
    mean (ro Low.law (.pub y) T) fun r => F (r.1, (b, r.2), o) := 
  (val_call _).trans (by simp only [world, Notes.Open, if_true, step, code, low, lawWith_map, lawWith_call, mean_map, Sum.elim_inr])
theorem val_root {i cm G sid} (hs : (b.sec (i, cm)).sid = some sid) (F) (T : Table π Γ R₀) : val (world C 5 z u H) early₁ (safe (.root i cm G) : Code π D R _) F ((b, T), o) =
    if i ∉ C ∧ ¬ Disjoint G C then mean (ro Low.law (.pub (.root sid G (among (b.sec (i, cm)).seeds G))) T) fun r => F (r.1, (b, r.2), o) else 0 := by
  refine (val_call _).trans ?_
  simp only [world, Notes.Open, hs, ne_eq, reduceCtorEq, not_false_eq_true, true_and]; split
  · simp only [step, code, low, lawWith_map, lawWith_call, mean_map, Sum.elim_inr]; rw [hs]; rfl
  · simp [early₁, ind]
theorem val_use {i cm y sid} (hs : (b.sec (i, cm)).sid = some sid) (F) (T : Table π Γ R₀) : val (world C 5 z u H) early₁ (safe (.use i cm y) : Code π D R _) F ((b, T), o) ≤
    mean (ro Low.law (.cell sid y) T) fun r => F (r.1, (b, r.2), o) := by
  refine (val_call _).trans_le ?_
  simp only [world]; split
  · simp only [step, code, low, le_refl, if_true, lawWith_map, lawWith_call, mean_map, Sum.elim_inr]; rw [hs]; rfl
  · simp [early₁, ind]
theorem val_put {k w} (h : b.Open C R₀ (.put k w)) (F) (T : Table π Γ R₀) :
    val (world C 5 z u H) early₁ (safe (.put k w) : Code π D R _) F ((b, T), o) = F ((), (b, written w T), o) :=
  (val_call _).trans (by simp only [world, if_pos h, step, PMF.pure_map, mean_pure, Sum.elim_inr])
theorem val_stopIf (P : Prop) (v F s) : val (world C 5 z u H) early₁ (stopIf P v : Code π D R _) F s = if P then early₁ v else F ((), s) := by
  unfold stopIf; split
  exacts [(val_map ..).trans ((val_call _).trans (mean_pure ..)), val_pure _]

/-! ## Reads on both sides -/
/-- The tables grow, at points of records and pair keys only where `K` holds. -/
structure Read (K : Low π Γ R₀ → Prop) (p p' : Table π Γ R₀ × Table π Γ R₀) : Prop where
  (twin : Twin p'.1 p'.2) (left : Grows p.1 p'.1) (right : Grows p.2 p'.2)
  (hot : ∀ y, Hot y → p'.2 y ≠ none → p.2 y ≠ none ∨ K y) (apart : ∀ y, Apart y → p'.1 y ≠ none → p.1 y ≠ none ∨ K y)
variable {K : Low π Γ R₀ → Prop} {p p' p'' : Table π Γ R₀ × Table π Γ R₀}
theorem Read.refl (h : Twin p.1 p.2) : Read K p p := ⟨h, .refl _, .refl _, fun _ _ c => .inl c, fun _ _ c => .inl c⟩
theorem Read.trans (h : Read K p p') (h' : Read K p' p'') : Read K p p'' := ⟨h'.twin, h.left.trans h'.left, h.right.trans h'.right,
  fun y c d => (h'.hot y c d).elim (h.hot y c) .inr, fun y c d => (h'.apart y c d).elim (h.apart y c) .inr⟩
theorem new_update {T : Table π Γ R₀} {y v x} (h : update T y (some v) x ≠ none) : T x ≠ none ∨ x = y := by
  by_cases d : x = y
  exacts [.inr d, .inl (by rwa [update_of_ne d] at h)]
theorem ro_both {y : Low π Γ R₀} (tw : Twin TL TR) (hy : ¬ Apart y) (hk : Hot y → K y) {F F' : y.Ans × Table π Γ R₀ → ℝ≥0∞}
    (h : ∀ v TL' TR', Read K (TL, TR) (TL', TR') → TR' y = some v → F (v, TL') ≤ F' (v, TR')) : mean (ro Low.law y TL) F ≤ mean (ro Low.law y TR) F' := by
  rcases c : TR y with _ | v
  · rw [ro_none _ c, ro_none _ ((tw y hy).trans c), mean_map, mean_map]
    refine mean_mono _ fun v _ => h v _ _ ⟨fun x d => ?_, grows_update (by simp [tw y hy, c]), grows_update (by simp [c]),
      fun x d f => (new_update f).imp_right fun g : x = y => g ▸ hk (g ▸ d), fun x d f => (new_update f).imp_right fun g : x = y => (hy (g ▸ d)).elim⟩ (update_self ..)
    by_cases f : x = y
    · subst f; simp
    · simp [update_of_ne f, tw x d]
  · rw [ro_some _ c, ro_some _ ((tw y hy).trans c), mean_pure, mean_pure]; exact h v _ _ (.refl tw) c
theorem ro_left {y : Low π Γ R₀} (tw : Twin TL TR) (hy : Apart y) (hk : K y) {F : y.Ans × Table π Γ R₀ → ℝ≥0∞}
    (h : ∀ v TL', Read K (TL, TR) (TL', TR) → TL' y = some v → F (v, TL') ≤ e) : mean (ro Low.law y TL) F ≤ e := mean_le _ fun r hr => by
  obtain ⟨c, d⟩ := mem_ro _ hr
  refine h r.1 r.2 ⟨fun x f => ?_, c ▸ grows_update d, .refl _, fun _ _ c => .inl c, fun x _ f => (new_update (c ▸ f)).imp_right fun g : x = y => g ▸ hk⟩ (by simp [c])
  exact c ▸ (update_of_ne (fun g : x = y => f (g ▸ hy)) ..).trans (tw x f)
theorem pub_both {ι : Type} {l : PMF ι} {y : Ora₅ π Γ.ρ} (tw : Twin TL TR) (hk : Hot (R₀ := R₀) (.pub y) → K (.pub y)) {F} {F' : ι → y.Ans × Safe π Γ R₀ × σ → ℝ≥0∞}
    (h : ∀ v TL' TR', Read K (TL, TR) (TL', TR') → TR' (.pub y) = some v → F (v, (b, TL'), o) ≤ mean l (F' · (v, (b, TR'), o)) + e) :
    val (world C 5 z u H) early₁ (pub y : Code π D R _) F ((b, TL), o) ≤ mean l (fun k => val (world C 5 z u H) early₁ (pub y : Code π D R _) (F' k) ((b, TR), o)) + e := by
  simp only [val_pub]
  rw [mean_comm, ← mean_add_const]
  exact ro_both tw id hk h
theorem stop_both {ι : Type} {l : PMF ι} {P : Prop} {F} {F' : ι → Unit × Safe π Γ R₀ × σ → ℝ≥0∞} {s s'} (h : ¬ P → F ((), s) ≤ mean l (F' · ((), s')) + e) :
    val (world C 5 z u H) early₁ (stopIf P false : Code π D R _) F s ≤ mean l (fun k => val (world C 5 z u H) early₁ (stopIf P false : Code π D R _) (F' k) s') + e := by
  simp only [val_stopIf]; split
  exacts [by simp [early₁, ind], h ‹_›]
theorem Tie.read {n' : ℕ} (h : Tie C X Q n κ m aL aR b TL TR) (nx : Next X m m') (ech : Echoed m) (fine : b.Fine C 5) (rd : Read K (TL, TR) (TL', TR'))
    (stored : ∀ i kid, (i, kid) ∈ m'.kept → aL'.stored i kid = aR'.stored i kid) (pairs : ∀ kid G x, K (.pub (.pair kid G x)) → kid ∈ aR'.named)
    (cells : ∀ sid kid G, K (.cell sid (.pair kid G)) → kid ∈ aR'.named) (ids : ∀ x, K (.pub (.id x)) → x ∈ aR'.asked) (named : aR.named ⊆ aR'.named)
    (asked : aR.asked ⊆ aR'.asked) (room : aR'.named.encard + n' ≤ Q) : Tie C X Q n' κ m' aL' aR' b TL' TR' :=
  h.grow nx ech fine rd.twin (fun f => ⟨f, fun y v _ => rd.right y v, fun _ _ c => ⟨c, rfl⟩⟩) (fun _ _ _ _ => rd.right _ _) (fun _ _ _ _ => rd.left _ _) stored
    (fun _ _ _ c => (rd.hot _ (by trivial) c).imp_right (pairs _ _ _)) (fun _ _ _ c => (rd.apart _ (by trivial) c).imp_right (cells _ _ _))
    (fun _ c => (rd.hot _ (by trivial) c).imp_right (ids _)) named asked room
/-- A loop at level 4 beside early reads at level 5, and the other way round. -/
theorem each_side {k : ℕ} {Φ : Fin k → α → Table π Γ R₀ → Prop} {f : Fin k → Code π D R α} (keep : ∀ l a T T', Grows T T' → Φ l a T → Φ l a T')
    {Le : {β : Type} → Code π D R β → Table π Γ R₀ × Table π Γ R₀ → (β → Table π Γ R₀ × Table π Γ R₀ → Prop) → Prop}
    (ret : ∀ {β} (v : β) p P, P v p → Le (pure v) p P) (seq : ∀ {β γ} (q : Code π D R β) (g : β → Code π D R γ) p P, Le q p (fun a p' => Le (g a) p' P) → Le (q >>= g) p P)
    {p₀} (one : ∀ l p P, Read K p₀ p → (∀ a p', Read K p p' → Φ l a p'.2 → P a p') → Le (f l) p P) {P} (tw : Read K p₀ p)
    (h : ∀ v p', Read K p p' → (∀ l, Φ l (v l) p'.2) → P v p') : Le (each k f) p P := by
  induction k generalizing p with
  | zero => exact ret _ _ _ (h _ _ (.refl tw.twin) fun l => l.elim0)
  | succ k ih =>
    refine seq _ _ _ _ (one 0 _ _ tw fun a p₁ r₁ c => seq _ _ _ _ (ih (fun l => keep l.succ) (fun l => one l.succ) (tw.trans r₁) fun v p₂ r₂ d =>
      ret _ _ _ (h _ _ (r₁.trans r₂) fun l => ?_)))
    cases l using Fin.cases
    exacts [keep _ _ _ _ r₂.right c, d _]

/-! ## Public calls -/
def note (a : Extra D R) : Ora₅ π Γ.ρ → Extra D R
  | .id x => { a with asked := insert x a.asked } | .pair kid .. => { a with named := insert kid a.named } | _ => a
theorem step_ora {y : Inner π Γ} {x} (hy : y = .ora x ∨ ∃ i run, y = .act i run (.ora x)) : Step C z u H test U n₀ Qr X y := by
  intro Q n κ m aL aR b TL TR o FL FR e le tie tidy fine fit ah
  have g (a : Extra D R) : (tweak m a).note x = tweak m (note a x) := by cases x <;> rfl
  have main {FL FR} (le : 1 ≤ n) (ah : Ahead (β := x.Ans) (σ := σ) C X Q (n - 1) FL FR e) :
      val (world C 5 z u H) early₁ ((fun v => (v, (tweak m aL).note x)) <$> pub x : Code π D R _) FL ((b, TL), o) ≤ mean (Common.unif _) (fun κ' =>
        val (world C 5 z u H) early₁ ((fun v => (v, (tweak m aR).note x)) <$> pub x : Code π D R _) (FR (mix m κ κ')) ((b, TR), o)) + e := by
    simp only [val_map, g]
    refine pub_both (K := (· = .pub x)) tie.twin (fun _ => rfl) fun v TL' TR' rd _ => ah.le _ _ _ _ _ _ _ _ _ ?_
    refine tie.read (.same rfl rfl rfl rfl) (echoed tidy) fine rd (fun i kid c => ?_) ?_ ?_ ?_ ?_ ?_ (room_le tie.room le ?_)
    · cases x <;> exact tie.stored i kid c
    · rintro _ _ _ ⟨⟩; exact .inl rfl
    · rintro _ _ _ ⟨⟩
    · rintro _ ⟨⟩; exact .inl rfl
    · cases x <;> first | exact le_rfl | exact Set.subset_insert ..
    · cases x <;> first | exact le_rfl | exact Set.subset_insert ..
    · cases x <;> first | exact .inl rfl | exact .inr ⟨le_rfl, _, rfl⟩
  obtain rfl | ⟨i, run, rfl⟩ := hy <;> simp only [go, answer, acting, Functor.map_map] <;> exact (main le ah).trans (add_le_add_right le_self_add _)

/-! ## Sessions -/
theorem step_session (i run kid y) : Step C z u H test U n₀ Qr X (.act i run (.session kid y)) := by
  intro Q n κ m aL aR b TL TR o FL FR e le tie tidy fine fit ah
  have same := tie.stored i kid ((tidy.loaded i kid fit.2.1).2 i fit.1)
  rw [show e + _ = e by simp [cost]]
  have nx {m' : Mach π D R} (al : Alike m m') (v) : Next X m (m'.after C (.act i run (.session kid y)) v) ∧ m'.kept = m.kept := by rw [al]; exact ⟨.same rfl rfl rfl rfl, rfl⟩
  rcases c : aR.stored i kid with _ | s
  · refine both_le (κ := κ) (p := pure ()) (v := fun _ => .installed none) (mm := fun _ => m.after C (.act i run (.session kid y)) (.installed none))
      (f := fun _ => aL) (g := fun _ => aR) trivial tie.twin ah ?_ (fun _ => ?_) fun r hr hot st => ?_
    · simp only [go, answer, acting, show 4 ≤ 5 by omega, if_true, show (tweak m aL).stored i kid = none from same.trans c]; rfl
    · simp only [go, answer, acting, le_refl, if_true, show (tweak m aR).stored i kid = none from c]; rfl
    · exact ⟨(nx (.refl m) _).1.mix (echoed tidy), tie.calm (nx (.refl m) _).1 (echoed tidy) fine hot st tie.stored le_rfl le_rfl tie.room⟩
  let host (j) : (x : Hash₇ Γ ⊕ Ask₃ Γ) → Mach π D R → Code π D R (Two (Hashes₇ Γ) (fun x : Ask₃ Γ => x.1.Ans) x × Mach π D R) := fun
    | .inl h, m => (·, m) <$> offer (.inl h) | .inr x, m => asking C j (some i) (.coins kid x) m
  have eq (j) (hj : j = 4 ∨ j = 5) (X') (a : Extra D R) (c : a.stored i kid = some s) : go C z test U j X' (.act i run (.session kid y)) (tweak m a) =
      (fun r => (r.1.1.1, tweak (r.2.after C (.act i run (.session kid y)) r.1.1.1) { a with stored := update a.stored i (update (a.stored i) kid (some r.1.2)) })) <$>
        ((scheme₇ D).step i run y () s).serve (host 4) m := by
    have := serve_abs (tweak · a) (h := host 4) (h' := host j) (fun x m => by
      rcases x with x | x
      exacts [Functor.map_map .., (asking_tweak hj _ (.coins kid x)).symm]) ((scheme₇ D).step i run y () s) m
    simp only [go, answer, acting, show j ≤ 5 by omega, if_true, show (tweak m a).stored i kid = some s from c, Option.elim_some, Functor.map_map]
    exact (congrArg _ this.symm).trans (Functor.map_map ..)
  refine both_le (κ := κ) (.quiet _ (fun x m => ?_) m) tie.twin ah (eq 4 (.inl rfl) _ _ (same.trans c)) (fun _ => eq 5 (.inr rfl) _ _ c) fun r hr hot st => ?_
  · rcases x with x | x
    exacts [.map _ (calm_hash x), calm_asking (by omega) _ (.coins kid x)]
  have al : Alike m r.1.2 := ((Keeps.serve (h := host 4) (I := Alike m) (fun x m' h => by
    rcases x with x | x
    exacts [.all (.offer (.inl x)) fun _ => h, keeps_asking h _ (.coins kid x)]) _ (.refl m)).ends hr).1
  refine ⟨(nx al _).1.mix (echoed tidy), tie.calm (nx al _).1 (echoed tidy) fine hot st (fun l kid' c => ?_) le_rfl le_rfl tie.room⟩
  have := tie.stored l kid' ((nx al (.installed none)).2 ▸ c)
  by_cases d : l = i
  · subst d; simp only [update_self, update_apply, this]
  · simp only [update_of_ne d, this]

end Glaze.Game.Generated.Plants.Naming

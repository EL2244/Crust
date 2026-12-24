import Ml87.Glaze.Centred.Proof.Plants.NamesPairs
-- A copy of `Glaze.Centred.Proof.Plants.NamesOpen` at the constants of ML-DSA-87.
/-! # The name of a key: the call that opens a commitment -/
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
variable {a aL aR : Extra D R} {o : σ} {e : ℝ≥0∞} {W : Safe π Γ R₀ × σ → ℝ≥0∞} {k : Fin R} {r : Run π Γ.ρ}

/-! ## The new list -/
/-- The notes after the first opening on the name of `r`. -/
structure Fixes (r : Run π Γ.ρ) (m m' : Mach π D R) : Prop where
  echo : ∃ op, m'.echo = update m.echo r.sid (some (r.coms, op))
  parts : ∃ p, m'.parts = update m.parts r.sid (some p)
  (number : m'.number = m.number) (seed : m'.seed = m.seed) (kept : m'.kept = m.kept) (owner : m'.owner = m.owner)
theorem Tie.fix {K} (h : Tie C X Q n κ m aL aR b TL TR) (fx : Fixes r m m') (hk : m.number r.sid = some k) (inj : ∀ sid, m.number sid = some k → sid = r.sid)
    (new : ∀ v t, outcome (X k).1.1.2 (m'.ops C r.sid) = some (v, t) → ∃ lst kid, m.seed r.sid = some (r.salt, (X k).1.1) ∧ TR (.pub (.list r.sid r.coms)) = some lst ∧
      TR (.pub (.id ⟨r.sid, lst, r.salt, (X k).1.1.1, v, t⟩)) = some kid ∧ Holds C K b TL TR r.sid kid) : Tie C X Q n (update κ k K) m' aL aR b TL TR := { h with
  stored := fx.kept ▸ h.stored
  seeded := by rw [fx.number, fx.seed]; exact h.seeded
  fixed := fun sid k' e v t p q c => by
    obtain ⟨op, e₁⟩ := fx.echo; obtain ⟨pt, e₂⟩ := fx.parts
    rw [fx.number] at p; rw [fx.seed]
    by_cases d : sid = r.sid
    · subst d; cases hk.symm.trans p
      rw [e₁, update_self] at q; cases q
      rw [update_self]; exact ⟨_, new v t c⟩
    · rw [update_of_ne fun f : k' = k => d (inj _ (f ▸ p))]
      refine h.fixed sid k' e v t p (by rwa [e₁, update_of_ne d] at q) ?_
      rwa [show m'.ops C sid = m.ops C sid from funext fun _ => by simp only [Mach.ops, e₁, e₂, update_of_ne d]] at c }
theorem Fixes.mix (fx : Fixes r m m') (hk : m.number r.sid = some k) (inj : ∀ sid, m.number sid = some k → sid = r.sid) (free : m.echo r.sid = none) (K κ') :
    mix m κ (update κ' k K) = mix m' (update κ k K) κ' ∧ mix m κ (update κ' k K) k = K := by
  have own : Naming.mix m κ (update κ' k K) k = K := (if_neg fun ⟨sid, p, q⟩ => q (inj _ p ▸ free)).trans (update_self ..)
  obtain ⟨op, e⟩ := fx.echo
  refine ⟨funext fun k' => ?_, own⟩
  by_cases d : k' = k
  · subst d; rw [own, Naming.mix, if_pos ⟨r.sid, fx.number ▸ hk, by simp [e]⟩, update_self]
  · have off {sid} (p : m.number sid = some k') : m'.echo sid = m.echo sid := by rw [e, update_of_ne fun c => d (by subst c; exact Option.some.inj (p.symm.trans hk))]
    simp only [Naming.mix, update_of_ne d, fx.number]
    exact if_congr (exists_congr fun sid => and_congr_right fun p => by rw [off p]) rfl rfl

/-! ## The name and the pair keys -/
theorem pub_right {K} {y : Ora₅ π Γ.ρ} (blind : Blind W) (hy : ¬ (y matches .coin .. | .commit ..)) (tw : Twin TL TR) (hk : Hot (R₀ := R₀) (.pub y) → K (.pub y)) {F}
    {e'} (e) (B : y.Ans → ℝ≥0∞) (he : e + mean (ro Low.law (.pub y) TR) (B ·.1) ≤ e') (h : ∀ v TL' TR', Read K (TL, TR) (TL', TR') → TR' (.pub y) = some v → W ((b, TL'), o) ≤ F (v, (b, TR'), o) + (e + B v)) :
    W ((b, TL), o) ≤ val (world C 5 z u H) early₁ (pub y : Code π D R _) F ((b, TR), o) + e' := by
  refine le_trans ?_ (add_le_add_right he _)
  rw [val_pub, blind (.pub y) (by cases y <;> simp_all), add_comm e, ← add_assoc, ← mean_add, ← mean_add_const]
  exact ro_both tw id hk fun v TL' TR' rd g => (h v TL' TR' rd g).trans (by rw [add_comm e, add_assoc])
theorem roots_right {K sid} {cm : Party Γ.ρ → Dig} (blind : Blind W) (own : ∀ l ∉ C, (b.sec (l, cm l)).sid = some sid) (tw : Twin TL TR) {F}
    (h : ∀ root TL' TR', Read K (TL, TR) (TL', TR') → (∀ i ∉ C, ∀ l ∈ C, TR' (.pub (.root sid {i, l} (among (b.sec (i, cm i)).seeds {i, l}))) = some (root (i, l))) →
      W ((b, TL'), o) ≤ F (root, (b, TR'), o) + e) : W ((b, TL), o) ≤ val (world C 5 z u H) early₁ (across fun p : Party Γ.ρ × Party Γ.ρ =>
        if p.1 ∉ C ∧ p.2 ∈ C then safe (.root p.1 (cm p.1) {p.1, p.2}) else pure 0 : Code π D R _) F ((b, TR), o) + e := by
  let Φ (p : Party Γ.ρ × Party Γ.ρ) (v : Dig) (T : Table π Γ R₀) := p.1 ∉ C → p.2 ∈ C → T (.pub (.root sid {p.1, p.2} (among (b.sec (p.1, cm p.1)).seeds {p.1, p.2}))) = some v
  rw [across, val_map]
  refine each_side (K := K) (Φ := fun l => Φ ((Fintype.equivFin _).symm l)) (fun _ _ _ _ g c d f => g _ _ (c d f))
    (Le := fun q p P => ∀ F, (∀ v p', P v p' → W ((b, p'.1), o) ≤ F (v, (b, p'.2), o) + e) → W ((b, p.1), o) ≤ val (world C 5 z u H) early₁ q F ((b, p.2), o) + e)
    (fun v p P c F d => (d v p c).trans_eq (by rw [val_pure])) (fun q g p P c F d => (c _ fun v p' f => f F d).trans_eq (by rw [val_seq])) (fun l p P rd c F d => ?_)
    (p := (TL, TR)) (P := fun v p' => Read K (TL, TR) p' ∧ ∀ l, Φ ((Fintype.equivFin _).symm l) (v l) p'.2) (.refl tw) (fun v p' rd c => ⟨rd, c⟩) _
    fun v p' c => h _ _ _ c.1 fun i hi l hl => by simpa [Φ, hi, hl] using c.2 (Fintype.equivFin _ (i, l))
  generalize (Fintype.equivFin _).symm l = x at c ⊢
  split
  · next g =>
    rw [val_root (own _ g.1), if_pos ⟨g.1, fun a => disjoint_left.1 a (by simp) g.2⟩, blind (.pub (.root sid {x.1, x.2} (among (b.sec (x.1, cm x.1)).seeds {x.1, x.2}))) (by simp),
      ← mean_add_const]
    exact ro_both (K := K) rd.twin id False.elim fun v TL' TR' r' f => d v (TL', TR') (c _ _ r' fun _ _ => f)
  · next g => exact (d _ p (c _ _ (.refl rd.twin) fun a b => (g ⟨a, b⟩).elim)).trans_eq (by rw [val_pure])
theorem naming_some {K v t} (h : outcome (X k).1.1.2 (m.ops C r.sid) = some (v, t)) : naming C U 5 (rekey X fun _ => K) r k (tweak m a) =
    pub (.list r.sid r.coms) >>= fun lst => let x : Record := ⟨r.sid, lst, r.salt, (X k).1.1.1, v, t⟩
    stopIf (x ∈ a.asked) true >>= fun _ => pub (.id x) >>= fun kid => stopIf (kid ∈ a.named) false >>= fun _ =>
    (across fun p : Party Γ.ρ × Party Γ.ρ => if p.1 ∉ C ∧ p.2 ∈ C then safe (.root p.1 ((m.owner (r.sid, p.1)).getD 0) {p.1, p.2}) else pure 0) >>= fun root =>
    safe (.put (Γ.ρ.N ^ 2) (paired C kid (shows C U (rekey X fun _ => K) k) root)) >>= fun _ =>
    pure (tweak m { a with keyed := update a.keyed kid (some k), asked := insert x a.asked, named := insert kid a.named }) := by
  simp only [naming, show outcome (shows C U (rekey X fun _ => K) k).1.2 ((tweak m a).ops C r.sid) = some (v, t) from h, true_and]; rfl
theorem naming_none {K} (h : outcome (X k).1.1.2 (m.ops C r.sid) = none) : naming C U 5 (rekey X fun _ => K) r k (tweak m a) = pure (tweak m a) := by
  simp only [naming, show outcome (shows C U (rekey X fun _ => K) k).1.2 ((tweak m a).ops C r.sid) = none from h]
theorem naming_le (sub : C ⊆ U.1) {c} (le : c ≤ n) (pos : 1 ≤ c) (tie : Tie C X Q n κ m aL aR b TL TR) (ech : Echoed m) (fine : b.Fine C 5) (fx : Fixes r m m')
    (hk : m.number r.sid = some k) (inj : ∀ sid, m.number sid = some k → sid = r.sid) (seed : m.seed r.sid = some (r.salt, (X k).1.1))
    (own : ∀ l ∉ C, (b.sec (l, (m.owner (r.sid, l)).getD 0)).sid = some r.sid) (one : ∀ s, W s ≤ 1) (blind : Blind W) {V : PairKeys Γ.ρ → Mach π D R × Safe π Γ R₀ × σ → ℝ≥0∞}
    (h : ∀ K a TL TR, Tie C X Q (n - c) (update κ k K) m' aL a b TL TR → W ((b, TL), o) ≤ V K (tweak m' a, (b, TR), o) + e) :
    W ((b, TL), o) ≤ mean (Common.unif _) (fun K => val (world C 5 z u H) early₁ (naming C U 5 (rekey X fun _ => K) r k (tweak m' aR)) (V K) ((b, TR), o)) + (e + Q / 2 ^ 512) := by
  rcases out : outcome (X k).1.1.2 (m'.ops C r.sid) with _ | ⟨v, t⟩
  · simp only [naming_none out, val_pure]
    rw [← add_assoc, ← mean_add_const]
    refine le_add_right (le_mean _ fun K _ => h K _ _ _ (Tie.fix { tie with room := room_le tie.room le (.inl rfl) } fx hk inj fun _ _ c => ?_))
    cases out.symm.trans c
  simp only [naming_some out, val_seq, val_pure]
  rw [← val_mean]
  refine pub_right (K := fun _ => False) (y := .list r.sid r.coms) blind (by simp) tie.twin False.elim _ (fun _ => 0) (by rw [mean_const, add_zero]) fun lst TL₁ TR₁ r₁ g₁ => ?_
  let x : Record := ⟨r.sid, lst, r.salt, (X k).1.1.1, v, t⟩
  rw [add_zero, ← val_mean, val_stopIf]; split
  · exact le_add_right ((one _).trans (ind_pos rfl).ge)
  have free : TR₁ (.pub (.id x)) = none := by_contra fun c => ‹¬ x ∈ aR.asked› (tie.ids _ ((r₁.hot _ (by trivial) c).resolve_right id))
  rw [← val_mean]
  refine pub_right (K := (· = .pub (.id x))) (y := .id x) (TL := TL₁) (TR := TR₁) blind (by simp) r₁.twin (fun _ => rfl) e (fun kid => ind (kid ∈ aR.named)) ?_ fun kid TL₂ TR₂ r₂ g₂ => ?_
  · gcongr
    rw [ro_none _ free, mean_map, ← card_Dig]
    exact mean_unif_set _ Q (le_self_add.trans tie.room)
  rw [← val_mean, val_stopIf]; split
  · next c => exact le_add_left (le_add_left ((one _).trans (ind_pos c).ge))
  have new : kid ∉ aR.named := ‹_›
  rw [← val_mean, ← add_assoc, fx.owner]
  refine le_add_right (roots_right (K := (· = .pub (.id x))) blind own r₂.twin fun root TL₃ TR₃ r₃ g₃ => ?_)
  have rd : Read (· = .pub (.id x)) (TL, TR) (TL₃, TR₃) :=
    (Read.trans ⟨r₁.twin, r₁.left, r₁.right, fun y c d => (r₁.hot y c d).imp_right False.elim, fun y c d => (r₁.apart y c d).imp_right False.elim⟩ r₂).trans r₃
  have pairs (G w) : TR₃ (.pub (.pair kid G w)) = none := by_contra fun c => new (tie.pairs _ _ _ ((rd.hot _ (by trivial) c).resolve_right (by simp)))
  have cells (sid G) : TL₃ (.cell sid (.pair kid G)) = none := by_contra fun c => new (tie.cells _ _ _ ((rd.apart _ (by trivial) c).resolve_right (by simp)))
  rw [fill_pairs (C := C) (sid := r.sid) (kid := kid) (root := root) blind fun p => by
    obtain ⟨G, w, c⟩ | ⟨G, c⟩ := spot_forms (π := π) (R₀ := R₀) (C := C) (sid := r.sid) (kid := kid) (root := root) p <;> rw [c]
    exacts [(r₃.twin _ id).trans (pairs G w), cells _ G], ← mean_add_const]
  refine mean_mono _ fun K _ => ?_
  rw [val_put paired_open]
  have other {y : Ora₅ π Γ.ρ} (c : ∀ G w, y ≠ .pair kid G w) : written (paired C kid (shows C U (rekey X fun _ => K) k) root) TR₃ (.pub y) = TR₃ (.pub y) := by
    rw [written, show paired C kid _ root y = none from by_contra fun d => let ⟨_, f⟩ := paired_off d; c _ _ f, Option.none_or]
  have cell {sid kid' G} (c : kid' ≠ kid) : tab C r.sid kid root TL₃ (fun p => some (K p.1 p.2)) (.cell sid (.pair kid' G)) = TL₃ (.cell sid (.pair kid' G)) := tab_off (fun p _ d => by
    obtain ⟨G, w, f⟩ | ⟨G, f⟩ := spot_forms (π := π) (R₀ := R₀) (C := C) (sid := r.sid) (kid := kid) (root := root) p <;> simp_all) _
  have firm (y v) (f : Firm y) (c : TR y = some v) : written (paired C kid (shows C U (rekey X fun _ => K) k) root) TR₃ y = some v := by
    rcases y with y | _ | _ | _
    · exact (other fun _ _ d => by subst d; exact f).trans (rd.right _ _ c)
    all_goals exact rd.right _ _ c
  refine h K _ _ _ (Tie.fix (tie.grow (.same rfl rfl rfl rfl) ech fine (twin_paired sub r₃.twin) (fun f => ⟨f, firm, fun _ _ c => ⟨c, rfl⟩⟩) (fun kid' G w v c => ?_)
    (fun sid kid' G v c => ?_) tie.stored (fun kid' G w c => ?_) (fun sid kid' G c => ?_) (fun x' c => ?_) (Set.subset_insert ..) (Set.subset_insert ..)
    (room_le tie.room le (.inr ⟨pos, _, rfl⟩))) fx hk inj fun v' t' c => ?_)
  · exact (other fun _ _ d => by cases d; cases (rd.right _ _ c).symm.trans (pairs ..)).trans (rd.right _ _ c)
  · exact (cell fun d => by subst d; cases (rd.left _ _ c).symm.trans (cells ..)).trans (rd.left _ _ c)
  · by_cases d : kid' = kid
    exacts [.inr (.inl d), (rd.hot _ (by trivial) fun g => c ((other (y := .pair kid' G w) fun _ _ f => d (by cases f; rfl)).trans g)).imp_right (by simp)]
  · by_cases d : kid' = kid
    exacts [.inr (.inl d), (rd.apart _ (by trivial) fun g => c ((cell d).trans g)).imp_right (by simp)]
  · exact (rd.hot _ (by trivial) fun g => c ((other (y := .id x') (by simp)).trans g)).imp_right fun d => by cases d; exact .inl rfl
  · cases out.symm.trans c
    refine ⟨lst, kid, seed, (other (by simp)).trans (r₃.right _ _ (r₂.right _ _ g₁)), (other (by simp)).trans (r₃.right _ _ g₂), fun i hi l => ⟨fun hl => ?_, fun hl => ?_⟩⟩
    · exact tab_at (spot_hidden hi hl) _
    · exact ⟨_, _, own i hi, (other (by simp)).trans (g₃ i hi l hl), by rw [written, paired_mixed sub hi hl]; rfl⟩

/-! ## The call -/
/-- The opening of `i`, once the list is fixed. -/
def tail (i : Party Γ.ρ) (r : Run π Γ.ρ) (m : Mach π D R) : Code π D R Opened₅ := do
  let y := (m.parts r.sid).elim 0 (· i); let op : Opened₅ := (y.1, y.2, ← sample (Common.unif B32))
  (fun _ => op) <$> write (.commit r.sid i op) r.com
theorem open_eq {j} (hj : 2 ≤ j) (i run) : go C z test U j X (.act i run (.open r)) m = (if m.echo r.sid = none then fixing C U j X r m else pure m) >>= fun m =>
    (fun op => (op, { m with showed := insert (r.sid, i) m.showed })) <$> tail i r m := by
  simp only [go, answer, acting, show ¬ j ≤ 1 by omega, if_false, tail, map_bind, Functor.map_map]
  split <;> simp only [map_bind, Functor.map_map, pure_bind] <;> rfl
theorem tail_le {i n' FL FR} (tie : Tie C X Q n' κ m aL aR b TL TR) (ech : Echoed m) (fine : b.Fine C 5) (ah : Ahead (β := Opened₅) (σ := σ) C X Q n' FL FR e) :
    val (world C 5 z u H) early₁ ((fun op => (op, { tweak m aL with showed := insert (r.sid, i) m.showed })) <$> tail i r (tweak m aL)) FL ((b, TL), o) ≤
      mean (Common.unif _) (fun κ' => val (world C 5 z u H) early₁ ((fun op => (op, { tweak m aR with showed := insert (r.sid, i) m.showed })) <$> tail i r (tweak m aR))
        (FR (mix m κ κ')) ((b, TR), o)) + e := by
  have nx : Next X m { m with showed := insert (r.sid, i) m.showed } := .same rfl rfl rfl rfl
  exact both_le (κ := κ) (p := tail i r m) (v := id) (mm := fun _ => { m with showed := insert (r.sid, i) m.showed }) (f := fun _ => aL) (g := fun _ => aR)
    (.next (.sample _) fun _ => .map _ (calm_write (.commit ..) _ id)) tie.twin ah rfl (fun _ => rfl) fun _ _ hot st =>
    ⟨nx.mix ech, tie.calm nx ech fine hot st tie.stored le_rfl le_rfl tie.room⟩
theorem fixing_tweak {j} (hj : j = 4 ∨ j = 5) (hk : m.number r.sid = some k) : fixing C U j (rekey X κ) r (tweak m a) =
    fixing C U 4 X r m >>= fun m => if j = 5 then naming C U 5 (rekey X κ) r k (tweak m a) else pure (tweak m a) := by
  have hk' : (tweak m a).number r.sid = some k := hk
  rcases hj with rfl | rfl <;>
    simp only [fixing, hk, hk', known_rekey, le_refl, show 4 ≤ 5 by omega, show ¬ 5 ≤ 4 by omega, show ¬ 4 = 5 by omega, if_true, if_false, bind_assoc, pure_bind] <;> rfl
theorem calm_fixing {s} (hk : m.number r.sid = some k) : Calm R₀ s (fixing C U 4 X r m) := by
  simp only [fixing, hk, le_refl, show 4 ≤ 5 by omega, show ¬ 5 ≤ 4 by omega, if_true, if_false, pure_bind]
  exact .next (calm_safe (y := .peek) fun _ => id) fun _ => .next (.across 0 (fun _ => .ite (calm_fetch _ _ _ fun _ => id) trivial) le_rfl) fun _ => .next (.sample _) fun _ => trivial
theorem step_open (sub : C ⊆ U.1) (i run) (r : Run π Γ.ρ) : Step C z u H test U n₀ Qr X (.act i run (.open r)) := by
  intro Q n κ m aL aR b TL TR o FL FR e le tie tidy fine fit ah
  have ech := echoed tidy
  have pos : 1 ≤ cost (.act i run (.open r) : Inner π Γ) := by simp [cost]
  simp only [open_eq (show 2 ≤ 4 by omega), open_eq (show 2 ≤ 5 by omega)]
  by_cases free : m.echo r.sid = none
  swap
  · simp only [show ¬ (tweak m _).echo r.sid = none from free, if_false, pure_bind]
    exact (tail_le { tie with room := room_le tie.room le (.inl rfl) } ech fine ah).trans (add_le_add_right le_self_add _)
  obtain ⟨-, mine, -, -, -, all⟩ := fit
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (tidy.seed r.sid (by simp [tweak, mine.2]))
  replace hk : m.number r.sid = some k := hk
  have inj (sid) (c : m.number sid = some k) : sid = r.sid := (tidy.number _ _ hk).2.2 _ c
  simp only [show (tweak m _).echo r.sid = none from free, if_true, fixing_tweak (.inr rfl) hk, show fixing C U 4 X r (tweak m aL) = _ from
    fixing_tweak (κ := fun k => (X k).1.2.2) (.inl rfl) hk, show ¬ 4 = 5 by omega, if_false, bind_assoc, pure_bind, val_seq]
  rw [← val_mean]
  refine (calm_le (e := e + Q / 2 ^ 512) (calm_fixing hk) tie.twin fun y hy hot st => ?_).trans (by gcongr; exact le_mul_of_one_le_left' (by exact_mod_cast pos))
  have fx : Fixes r m y.1 := by
    obtain ⟨op, p, c | ⟨_, _, _, -, -, c⟩⟩ := ((keeps_fixing r).ends hy).1 <;> rw [c] <;> exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl, rfl, rfl⟩
  have ech' : Echoed y.1 := fun sid c => by
    obtain ⟨op, d⟩ := fx.echo
    rw [fx.number]; by_cases f : sid = r.sid
    exacts [by simp [f, hk], ech sid (by rwa [d, update_of_ne f] at c)]
  rw [mean_redraw k]
  have nm (μ) : naming C U 5 (rekey X μ) r k (tweak y.1 aR) = naming C U 5 (rekey X fun _ => μ k) r k (tweak y.1 aR) := rfl
  simp only [nm, (fx.mix hk inj free ..).2]
  simp only [(fx.mix hk inj free ..).1, ← val_mean]
  refine naming_le sub le pos (tie.calm (.same rfl rfl rfl rfl) ech fine hot st tie.stored le_rfl le_rfl tie.room) ech (st fine).1 fx hk inj
    (mine.2.trans (congrArg (fun a => some (r.salt, a)) (tie.seeded _ _ _ hk mine.2))) (fun l hl => ?_) (fun _ => ?_) ?_ fun K a TL TR t => ?_
  rotate_left
  · exact val_le _ (fun _ => ind_le_one _) ah.one
  · exact Blind.val ah.left _
  · exact (tail_le t ech' (st fine).1 ah).trans_eq (by rw [← val_mean]; rfl)
  obtain ⟨-, cm, c, -⟩ := tidy.drawn _ _ (tidy.passed (tidy.made _ (all l hl)))
  rw [show m.owner (r.sid, l) = some cm from c]
  exact ((st fine).2.2 _ _ ((fine.owner ..).1 ((congrFun tidy.owner _).symm.trans c))).1

end Glaze.Game.Generated.Plants.Naming

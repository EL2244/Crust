import Ml87.Glaze.Centred.Proof.Plants.FoldsSteps
import Ml87.Glaze.Centred.Proof.Plants.FoldsDraws
import Ml87.Glaze.Centred.Proof.Plants.SplitsProof
-- A copy of `Glaze.Centred.Proof.Plants.Folds` at the constants of ML-DSA-87.
/-! # The last level is the simulator beside the game with many deals -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Folding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type} {test : ℕ → Pair → Prop} {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ} {n : Numbers} {Qr : ℕ}
  {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {X : Fin R → Full Γ} {m : Mach π D R} {b b' : Safe π Γ R₀} {g : Lab Γ π R} {i : Party Γ.ρ} {run : ℕ} {s : Kept π Γ.ρ}

theorem step_le (ok : Ok C (m, b) g) {r : Option (Run π Γ.ρ)} (held : ∀ y ∈ r, Held C z u b i y) (f x) :
    Le (game test C n Qr X) (joint test C U n Qr 7 0 z u X) whole ((lead i x (r.map blank) f).via fun o => call (R := Inner.Ans) (.act i run o)) (m, b)
      ((control₅ i True True x r f).serve (sim C U z u (shows C U X) i run) g)
      fun y x c => Ok C x c.2 ∧ ∃ s : Kept π Γ.ρ, c.1 = (y.1, y.2.1.map s.fill, y.2.2) ∧ After C z u i b r y x.2 s := fun o G G' le => by
  rw [val_via (h := joint test C U n Qr 7 0 z u X) (fun o => call (R := Inner.Ans) (.act i run o)) (acts test C U n Qr z u X i run) (fun x F s => val_call _), splits, serve_map, serve_serve_pair, mean_lawWith_map, mean_lawWith_map]
  exact lead_does ok held f x o G _ fun a x c o' y => le _ _ _ _ ⟨y.1, c.2.1, by rw [y.2.1], y.2.2⟩
variable (π D test) in
abbrev Played (R : ℕ) := Log (scheme₅ π D test) × (Party Γ.ρ → (ℕ → Option (Run π Γ.ρ)) × Folder) × Lab Γ π R
variable (C z u) in
/-- The caller with machine and safe beside the simulator. -/
structure Beside (t : Top π D test) (x : Both π D R R₀) (w : Played π D test R) : Prop where
  log : t.1 = w.1
  ok : Ok C x w.2.2
  state : ∀ i, t.2 i = (fun run => ((w.2.1 i).1 run).map blank, (w.2.1 i).2)
  held : ∀ i run r, (w.2.1 i).1 run = some r → Held C z u x.2 i r ∧ ∀ run' r', (w.2.1 i).1 run' = some r' → r'.cm = r.cm → run' = run
theorem Beside.still {t : Top π D test} {w : Played π D test R} {m' : Mach π D R} {g'} (h : Beside C z u t (m, b) w) (ok : Ok C (m', b') g') (k : Still b b') :
    Beside C z u t (m', b') (w.1, w.2.1, g') := ⟨h.log, ok, h.state, fun i run r e => ⟨(h.held i run r e).1.still k, (h.held i run r e).2⟩⟩
variable (R₀) in
theorem move_le {t : Top π D test} {w : Played π D test R} (h : Beside C z u t (m, b) w) (x : Move (scheme₅ π D test)) :
    Le (game test C n Qr X) (joint test C U n Qr 7 0 z u X) whole (ruling R₀ test C n Qr x t) (m, b) (plantedMove C test U n Qr (rekey z u) (shows C U X) x w)
      fun r x c => r.1 = c.1 ∧ Beside C z u r.2 x c.2 := by
  obtain ⟨log, st⟩ := t
  obtain ⟨_, st', g⟩ := w
  obtain rfl : log = _ := h.log
  rcases x with (y | y) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · refine (call_le (y := .hash y) (f := fun _ => g) (L := fun a x c => a = c ∧ x.2 = b) h.ok fun _ => .mapL ((offer_le _).mono ?_)).map ?_
    · rintro _ _ _ ⟨rfl, rfl⟩; exact ⟨h.ok.1, rfl, rfl⟩
    · rintro _ ⟨m', _⟩ _ ⟨ok, rfl, rfl⟩; exact ⟨rfl, h.still ok .refl⟩
  · refine (call_le (y := .ora y) (f := Prod.snd) (L := fun a x c => a = c.1 ∧ Still b x.2) h.ok fun _ => .mapL ((pub_le y h.ok.1.alike).mono fun _ _ _ x => ?_)).map
      fun _ _ _ x => ⟨x.2.1, h.still x.1 x.2.2⟩
    exact let ⟨t, k⟩ := h.ok.1.read x.2.1.1 x.2.1.2; ⟨t.after _ _ nofun, x.1, k⟩
  · simp only [ruling, plantedMove]
    refine .ite (fun _ => ?_) fun _ => .pure ⟨rfl, h⟩
    rw [show (st i).1 run = ((st' i).1 run).map blank from congrFun (congrArg Prod.fst (h.state i)) run, show (st i).2 = (st' i).2 from (congrArg Prod.snd (h.state i) :)]
    refine (step_le h.ok (fun y e => (h.held i run y e).1) _ x).bind ?_
    rintro ⟨y, r, f⟩ ⟨m', b'⟩ ⟨_, g'⟩ ⟨ok, s, rfl, after⟩
    have state (e : r = (r.map s.fill).map blank) (l) : update st i (update (st i).1 run r, f) l =
        (fun k => ((update st' i (update (st' i).1 run (r.map s.fill), f) l).1 k).map blank, (update st' i (update (st' i).1 run (r.map s.fill), f) l).2) := by
      by_cases c : l = i
      · subst c
        simp only [update_self, show st l = _ from h.state l]
        exact Prod.ext (funext fun k => by by_cases c : k = run <;> simp [c, ← e]) rfl
      · simpa only [update_of_ne c] using h.state l
    refine .pure ⟨rfl, ?_⟩
    obtain ⟨k, e, e'⟩ | ⟨cm, k, new, now⟩ := after
    · refine ⟨rfl, ok, state (by rw [show r.map s.fill = _ from e]; exact e'), fun l k' r' c => ?_⟩
      have same (k') : (update st' i (update (st' i).1 run (r.map s.fill), f) l).1 k' = (st' l).1 k' := by
        by_cases c : l = i
        · subst c; rw [update_self, show r.map s.fill = _ from e, update_eq_self]
        · rw [update_of_ne c]
      simp only [same] at c ⊢
      exact ⟨(h.held _ _ _ c).1.still k, (h.held _ _ _ c).2⟩
    have other {l k' r'} (c : (st' l).1 k' = some r') (ne : l = i → k' ≠ run) : (l, r'.cm) ≠ (i, cm) := by
      rintro ⟨⟩
      obtain z | ⟨r₀, e, e'⟩ := new
      exacts [(h.held _ _ _ c).1.1.1 z, ne rfl ((h.held _ _ _ e).2 _ _ c e'.symm)]
    refine ⟨rfl, ok, state (by rcases r with _ | r; rfl; exact congrArg some (now r rfl).2.1.symm), fun l k' r' c => ?_⟩
    by_cases c₁ : l = i
    swap
    · simp only [update_of_ne c₁] at c ⊢
      exact ⟨(h.held _ _ _ c).1.moves k (other c fun e => (c₁ e).elim), (h.held _ _ _ c).2⟩
    subst c₁
    simp only [update_self] at c ⊢
    have mine {r'} (c : r.map s.fill = some r') : r'.cm = cm ∧ Held C z u b' l r' := by
      obtain ⟨r, rfl, rfl⟩ := Option.map_eq_some_iff.1 c
      exact ⟨(now r rfl).1, (now r rfl).2.2⟩
    by_cases c₂ : k' = run
    · subst c₂
      rw [update_self] at c
      refine ⟨(mine c).2, fun k'' r'' c' e => by_contra fun ne => ?_⟩
      rw [update_of_ne ne] at c'
      exact other c' (fun _ => ne) (by rw [e, (mine c).1])
    · rw [update_of_ne c₂] at c
      refine ⟨(h.held _ _ _ c).1.moves k (other c fun _ => c₂), fun k'' r'' c' e => ?_⟩
      by_cases c₃ : k'' = run
      · rw [c₃, update_self] at c'
        exact (other c (fun _ => c₂) (by rw [← e, (mine c').1])).elim
      · rw [update_of_ne c₃] at c'
        exact (h.held _ _ _ c).2 _ _ c' e
  · exact .pure ⟨rfl, h⟩
  · simp only [ruling, plantedMove]
    refine .ite (fun _ => ?_) fun _ => .pure ⟨rfl, h⟩
    refine (call_le (y := .ask c x) (f := Prod.snd) (L := fun a x c => a = c.1 ∧ x.2 = b) h.ok fun _ => (asking_le h.ok.1 c x).mono ?_).map ?_
    · rintro _ _ _ ⟨e, rfl, t⟩; exact ⟨t.after _ _ nofun, e, rfl⟩
    · rintro _ ⟨m', _⟩ _ ⟨ok, rfl, rfl⟩; exact ⟨rfl, h.still ok .refl⟩
variable (R₀) in
theorem run_le (p : Prog (Move (scheme₅ π D test)) Move.Reply α) {t : Top π D test} {x : Both π D R R₀} {w : Played π D test R} (h : Beside C z u t x w) :
    Le (game test C n Qr X) (joint test C U n Qr 7 0 z u X) whole (p.serve (ruling R₀ test C n Qr) t) x (p.serve (plantedMove C test U n Qr (rekey z u) (shows C U X)) w)
      fun r x c => r.1 = c.1 ∧ Beside C z u r.2 x c.2 := by
  induction p generalizing t x w with
  | ret a => exact .pure ⟨rfl, h⟩
  | draw l k ih => exact .draw l fun a => ih a h
  | ask y k ih =>
    refine (move_le R₀ h y).bind ?_
    rintro ⟨a, t⟩ x ⟨_, w⟩ ⟨rfl, h⟩
    exact ih a h

/-! ## The last calls -/
/-- A call whose answer the simulator does not give. It keeps the state of the game, the records and the numbers of keys. -/
theorem aside_le {y : Inner π Γ} (hy : y matches .ora _ | .certified ..) (o : Outer D R) (G) {e : ℝ≥0∞}
    (le : ∀ a (m' : Mach π D R) b', m'.record = m.record → m'.keyed = m.keyed → G (a, m', b', o) ≤ e) : val (joint test C U n Qr 7 0 z u X) early₁ (call y) G (m, b, o) ≤ e := by
  rw [val_call, joint, mean_atop]
  change val _ _ (machine test C U n Qr 7 z X y m) _ (b, o) ≤ _
  rw [machine]
  split
  · exact (stop_le (test := test) (n := n) (Qr := Qr) (X := X) (p' := pure ()) (L := fun _ _ _ => False) o _ (fun _ => e) fun _ _ _ _ => False.elim).trans (mean_lawWith_pure ..).le
  rw [val_map]
  cases y with
  | ora y =>
    rw [answer, val_map, pub, safe, val_call]
    simp only [world]
    rw [if_pos (show b.1.Open C R₀ (.pub y) from trivial), mean_map]
    exact mean_le _ fun r _ => le _ _ _ (by cases y <;> rfl) (by cases y <;> rfl)
  | certified => exact (val_pure _).le.trans (le _ _ _ rfl rfl)
  | _ => cases hy
theorem close_le (o : Outer D R) {kid x A M σ} (t : ∀ kid, m.record kid = some x → g.table (.id x) = some kid) (t' : g.keyed = m.keyed) :
    val (joint test C U n Qr 7 0 z u X) early₁ (call (.close kid x A M σ)) (fun r => ind r.1) (m, b, o) ≤ mean (lawWith (ro laws₇) (((g.table (.id x)).bind g.keyed).elim (pure False)
      fun k => (signing D).verdict (model₇ D n.Qa n.Qs Qr) test C (X k).1.2.1
        ⟨holding (((g.table (.id x)).bind g.keyed).elim 0 fun k => ((shows C U X k).1, x.t)), M, σ⟩ (o.1 k)) o.2) fun r => ind r.1 := by
  rw [val_call, joint, mean_atop]
  change val _ _ (machine test C U n Qr 7 z X (.close kid x A M σ) m) _ (b, o) ≤ _
  rw [machine]
  split
  · rw [stop, val_map, val_call]; simp [world, early₁, ind]
  next al =>
    have al : m.Allows C n Qr (.close kid x A M σ) := by simpa using al
    simp only [answer, Nat.reduceLeDiff, if_false, val_map, t kid al.2.1, Option.bind_some, t']
    cases m.keyed kid
    · exact (val_pure _).le.trans (by simp [ind])
    · simp only [Option.elim_some, val_call, world, outside, mean_map]; exact le_rfl
theorem start_beside : Beside (test := test) C z u (⟨(), C.toList.map .corrupt⟩, fun _ => (fun _ => none, {})) (({ register := { keys := z.public } } : Mach π D R), ({}, fun _ => none))
    (⟨(), C.toList.map .corrupt⟩, fun _ => (fun _ => none, {}), { register := { keys := (rekey z u).public } }) :=
  ⟨rfl, ⟨⟨fun _ => rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, nofun, nofun⟩, neat_start (D := D) (R := R) (z := z)⟩, fun _ => rfl, nofun⟩
theorem _root_.Glaze.Game.Generated.Plants.folds : Folds := by
  intro Γ π D test C U n Qr R R₀ A _ _ _ _ _
  have start : (Env.random (laws₇ (Γ := Γ))).start = .pure fun _ => none := rfl
  have answer : (Env.random (laws₇ (Γ := Γ))).answer = ro laws₇ := rfl
  simp only [offered, Env.pr_eq_mean, start, answer, mean_lawWith_sample, ← draws_eq, mean_map, planting, serve_seq, serve_closed, bind_assoc, bind_map_left,
    mean_lawWith_seq, mean_closed, chance, worth, serve_pure, mean_lawWith_pure]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one ..) ?_
  refine le_trans ?_ (Eq.ge (mean_pure ..))
  refine le_trans ?_ (mean_comm ..).le
  refine le_trans ?_ (mean_stock _).ge
  refine mean_mono _ fun z _ => mean_mono _ fun u _ => mean_mono _ fun X _ => ?_
  refine le_trans ?_ (mean_lawWith_serve ..).ge
  rw [caller, val_seq]
  refine run_le R₀ _ start_beside (fun _ => none, fun _ => none) _ _ ?_
  rintro ⟨⟨x, sigs, M, σ⟩, t⟩ ⟨m, b⟩ ⟨_, w⟩ o ⟨rfl, h⟩
  simp only [val_seq]
  refine aside_le rfl o _ fun kid m₁ b₁ r₁ k₁ => aside_le rfl o _ fun a m₂ b₂ r₂ k₂ => aside_le rfl o _ fun c m₃ b₃ r₃ k₃ => ?_
  dsimp only
  split
  · exact close_le o (fun kid e => h.ok.1.table _ ▸ h.ok.1.record _ _ (by rw [← r₁, ← r₂, ← r₃]; exact e)) (by rw [k₃, k₂, k₁]; exact h.ok.1.keyed)
  · exact (val_pure _).le.trans (by simp [ind])

end Glaze.Game.Generated.Plants.Folding

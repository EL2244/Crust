import Glaze.Game.Proof.Generated.PlantMasksSteps
/-! # Whole runs at the last two levels

When a view gets its number, all its masks are drawn. At its first opening, the masks of honest pairs give way to the drawn openings. -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Masking
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {R : ℕ} {α τ : Type} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ : ℕ} {X : Fin R → Full Γ}
  {W : Fin R → Pads Γ} {δ : Extra Γ} {m : Mach Γ R}

theorem steps_allowed (h : Inv C X m) (f : Fit C X W δ m) {y} (ok : m.Allows C n Qr R₀ y)
    (last : ∀ i run v, y = .act i run (.coin v) → ¬ Last C m i v) (first : ∀ i run t, y = .act i run (.open t) → m.parts (t.step 1) ≠ none) :
    Steps test C X W δ y (ready C n Qr R₀ m y) := by
  have q := quiet_ready C n Qr R₀ m y
  replace f := f.quiet h q; replace h := h.quiet q
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · exact steps_quiet h f rfl fun _ => .refl _
  · exact steps_quiet h f (read_on ..) (quiet_read _ z)
  · exact steps_ask h f c x ok.1
  · have aside (hx : Aside x) (e : ∀ k m, answer test C k X (.act i run x) m = byCode test C k i run (fun _ => {}) x m)
        (a : ∀ (m : Mach Γ R) r, Quiet m (m.after (.act i run x) r)) : Steps test C X W δ (.act i run x) (ready C n Qr R₀ m (.act i run x)) :=
      steps_quiet h f (by rw [e, e]; exact byCode_aside i run _ hx) (e .. ▸ (quiet_byCode ..).mono fun r q => q.trans (a ..))
    cases x with
    | ora z => exact steps_quiet h f (read_on ..) (quiet_read _ z)
    | toss => exact steps_toss h f i run ok.2.2
    | deal v => exact steps_deal h f i run v (ok.2.1.trans_ne nofun) ok.2.2.1 ok.2.2.2
    | coin v => exact steps_coin h f i run v (last _ _ _ rfl)
    | commit t salt A => exact steps_commit h f i run t salt A ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1
    | «open» t =>
      obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (first _ _ _ rfl)
      exact steps_open h f i run t p ok.1 ok.2.1 hp
    | sign x => exact aside trivial (fun _ _ => rfl) fun m _ => .refl m
    | check l x => exact aside trivial (fun _ _ => rfl) fun m _ => .refl m
    | load x => exact aside trivial (fun _ _ => rfl) fun m _ => { Quiet.refl m with }
    | digests v => exact aside trivial (fun _ _ => rfl) fun m _ => by simp only [Mach.after]; split_ifs <;> exact { Quiet.refl m with }
    | test x => exact aside trivial (fun _ _ => rfl) fun m _ => by simp only [Mach.after]; split_ifs <;> exact { Quiet.refl m with }
    | session x y => exact aside trivial (fun _ _ => rfl) fun m r => by cases r <;> exact { Quiet.refl m with }

/-! ## The first opening -/
/-- The openings of a view are set. -/
def drawn (v : Entries Γ.ρ) (p : Party Γ.ρ → Part) : Tweak Γ := ⟨id, fun o => update o v (some p), fun _ => id⟩
/-- The contribution of `i` short of the masks of honest pairs. -/
def known (C : Finset (Party Γ.ρ)) (x : Full Γ) (T : Cell Γ → Option Part) (v : Entries Γ.ρ) (i : Party Γ.ρ) : Part :=
  bare x i x.1.1.2 + signed C i fun l => (T (v, min i l, max i l)).getD 0
theorem target_eq (x w T v) (i : Party Γ.ρ) :
    target C x w T v i = trim Γ.ρ (known C x T v i + signed Cᶜ i fun l => w (min i l, max i l)) := by
  rw [target, signed_split C, known, add_assoc, signed_congr (r := shared C w T v i) C i fun l hl _ => if_pos hl,
    signed_congr (r := shared C w T v i) Cᶜ i fun l hl _ => if_neg (mem_compl.1 hl)]
theorem sum_bare (x : Full Γ) (A : Mat) (S : Finset (Party Γ.ρ)) : ∑ i ∈ S, bare x i A =
    (modPair (∑ l ∈ S, ∑ U with Deals l U, x.1.2.1.piece U + ∑ l ∈ S, x.2 l), image A (∑ l ∈ S, ∑ U with Deals l U, x.1.2.1.piece U)) := by
  have held (i : Party Γ.ρ) : ∑ U with Deals i U, (x.1.2.1.heldBy i).piece U = ∑ U with Deals i U, x.1.2.1.piece U :=
    sum_congr rfl fun U hU => if_neg (mem_compl.1 (mem_of_min (mem_filter.1 hU).2))
  simp only [bare, held, ← sum_add_distrib, modPair, Prod.fst_sum, Prod.snd_sum, modq_sum, image_sum (s := S), prod_mk_sum]
/-- The distribution of the honest openings. -/
def openLaw (C : Finset (Party Γ.ρ)) (b : Party Γ.ρ → Part) : PMF (Party Γ.ρ → Part) :=
  given (Common.unif _) fun p => (∀ l, trim Γ.ρ (p l) = p l) ∧ ∑ l ∈ Cᶜ, p l = trim Γ.ρ (∑ l ∈ Cᶜ, b l)
theorem drawParts_eq {v} (full : ∀ c, ∃ x, m.board.masks (v, c) = some x) (x : Full Γ) : drawParts C x v m =
    (fun p => (p, (drawn v p).on m)) <$> sample (openLaw C (known C x m.board.masks v)) := by
  let a (p : Party Γ.ρ × Party Γ.ρ) : Part := if p.1 ∉ C ∧ p.2 ∈ C then (m.board.masks (v, min p.1 p.2, max p.1 p.2)).getD 0 else 0
  have read : (across (M := Prog (Party Γ.ρ × Party Γ.ρ) fun _ => Part) fun p => if p.1 ∉ C ∧ p.2 ∈ C then call p else pure 0).serve
      (fun p => board (Q := Hash₃ Γ) (R := Hashes₃ Γ) (· ∈ C) (some p.1) (.mask v p.2)) m.board = pure (a, m.board) := by
    rw [across, serve_map, serve_each_fixed _ (a := fun k => a ((Fintype.equivFin _).symm k)) fun k => ?_, map_pure]
    · exact congrArg (fun b => pure (b, m.board)) (funext fun p => by simp)
    · generalize (Fintype.equivFin _).symm k = p
      simp only [a]
      split_ifs
      · obtain ⟨x, hx⟩ := full (min p.1 p.2, max p.1 p.2)
        rw [serve_call]
        simp only [board, Option.elim, cell_some hx, hx]; rfl
      · rfl
  have sum : ∑ l ∈ Cᶜ, known C x m.board.masks v l = ∑ l ∈ Cᶜ, bare x l x.1.1.2 + ∑ i ∈ Cᶜ, signed C i fun l => a (i, l) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => congrArg _ (signed_congr C i fun l hl _ => (if_pos ⟨mem_compl.1 hi, hl⟩).symm)
  unfold drawParts openLaw
  rw [read, pure_bind, sum, sum_bare]; rfl
theorem good_drawn (h : Inv C X m) {v r w p} (f : Fit C X (update W r w) δ m) (e : m.number v = some r) (hp : m.parts v = none)
    (made : ∀ l ∉ C, m.made (v, l) ≠ none) (rel : ∀ i ∉ C, target C (X r) w m.board.masks v i = p i) :
    Inv C X ((drawn v p).on m) ∧ Fit C X W δ ((drawn v p).on m) := by
  have other {u} (z : u ≠ v) : ((drawn v p).on m).parts u = m.parts u := upd_ne z ..
  have apart {u s} (z : u ≠ v) (a : m.number u = some s) : update W r w s = W s := upd_ne (by rintro rfl; exact z (h.once _ _ _ a e)) ..
  refine ⟨{ h with shown := fun u a => ?_ }, fun c a b o => ?_, fun u i hi a => ?_⟩
  · by_cases z : u = v
    · exact z ▸ made
    · exact h.shown u (other z ▸ a)
  · have z : c.1 ≠ v := fun z => by rw [z] at o; cases (upd_self ..).symm.trans o
    rw [f.masks c a b (other z ▸ o)]
    show _ = (m.number c.1).map _
    rcases y : m.number c.1 with _ | s
    · rfl
    · exact congrArg (fun u : Pads Γ => some (u c.2)) (apart z y)
  · obtain ⟨k, s, a, b, c⟩ := f.part u i hi a
    refine ⟨k, s, a, b, c.trans ?_⟩
    by_cases z : u = v
    · subst z
      cases e.symm.trans b
      rw [hp, update_self, show ((drawn u p).on m).parts u = some p from upd_self ..]
      exact rel i hi
    · rw [other z, apart z b]; rfl

/-! ## The last coin -/
theorem Fit.unused {r u} (f : Fit C X (update W r u) δ m) (e : ∀ v, m.number v ≠ some r) : Fit C X W δ m := by
  have apart {v s} (a : m.number v = some s) : update W r u s = W s := upd_ne (by rintro rfl; exact e v a) ..
  refine ⟨fun c a b o => ?_, fun v i hi a => ?_⟩
  · rw [f.masks c a b o]
    rcases y : m.number c.1 with _ | s
    · rfl
    · exact congrArg (fun u : Pads Γ => some (u c.2)) (apart y)
  · obtain ⟨k, s, a, b, c⟩ := f.part v i hi a
    exact ⟨k, s, a, b, apart b ▸ c⟩
theorem fill_patch (v) (a b : Pads Γ) : (fill v fun c => if c.1 ∉ C ∧ c.2 ∉ C then a c else b c).on ((patch C δ).on m) =
    (patch C (filled v a δ.1, δ.2)).on ((fill v b).on m) := by
  refine congrArg (fun T => { (patch C δ).on m with board := { m.board with masks := T } }) (funext fun c => ?_)
  simp only [fill, patch, Tweak.on, filled]
  split_ifs <;> rfl

/-! ## Runs -/
variable (test C n Qr R₀ X) (g : (z : Hash₃ Γ) → τ → PMF (Hashes₃ Γ z × τ)) (φ : (α × Mach Γ R) × τ → ℝ≥0∞)
/-- The mean of `φ` at the end of a run at level `k`. -/
def val (k : ℕ) (p : Prog (Inner Γ) Inner.Ans α) (m : Mach Γ R) (u : τ) : ℝ≥0∞ :=
  mean (lawWith g (p.serve (machine test C n Qr R₀ k X) m) u) φ
/-- The claim for one caller. -/
def Under (p : Prog (Inner Γ) Inner.Ans α) (m : Mach Γ R) (u : τ) (δ : (Fin R → Pads Γ) → Extra Γ) : Prop :=
  mean (Common.unif _) (fun W => val test C n Qr R₀ X g φ 4 p ((patch C (δ W)).on m) u) ≤ val test C n Qr R₀ X g φ 5 p m u
variable {test C n Qr R₀ X g φ}
theorem val_ask (k x κ u) : val test C n Qr R₀ X g φ k (.ask x κ) m u = mean (lawWith g (answer test C k X x (ready C n Qr R₀ m x)) u)
    fun r => val test C n Qr R₀ X g φ k (κ r.1.1) (r.1.2.after x r.1.1) r.2 :=
  (mean_lawWith_seq ..).trans (mean_lawWith_map ..)
theorem Under.plain {x κ u} {δ : (Fin R → Pads Γ) → Extra Γ}
    (ih : ∀ a m u δ, (∀ W, Good C X W (δ W) m) → Under test C n Qr R₀ X g φ (κ a) m u δ)
    (hs : ∀ W, Steps test C X W (δ W) x (ready C n Qr R₀ m x)) : Under test C n Qr R₀ X g φ (.ask x κ) m u δ := by
  choose δ' e l using hs
  simp only [Under, val_ask, ready_on, e, mean_lawWith_map, Tweak.lift, after_on]
  rw [mean_comm]
  exact mean_mono _ fun r hr => ih _ _ _ δ' fun W => lawWith_leaves (l W) u r hr
variable (blind : ∀ (t : Tweak Γ) a m u, φ ((a, t.on m), u) = φ ((a, m), u)) (lost : ∀ a m u, m.stop → φ ((a, m), u) = 0) (small : ∀ r, φ r ≤ 1)
include lost in
theorem val_stop (p u) (h : m.stop) : val test C n Qr R₀ X g φ 4 p m u = 0 :=
  nonpos_iff_eq_zero.1 (mean_le _ fun r hr => (lost r.1.1 r.1.2 r.2 (lawWith_leaves (Leaves.serve (B := (·.stop)) _
    (fun y s a => machine_stop test C n Qr R₀ X s y ((quiet_ready ..).stop a)) p m h) u r hr)).le)
include blind in
theorem val_fill {k} (hk : k = 4 ∨ k = 5) (v p u) : val test C n Qr R₀ X g φ k p m u =
    mean (Common.unif (Pads Γ)) fun w => val test C n Qr R₀ X g φ k p ((fill v w).on m) u := by
  unfold val
  rw [fills_run test C n Qr R₀ X v m hk p τ g u φ]
  simp only [blind, mean_const]
include blind lost small in
theorem under (p : Prog (Inner Γ) Inner.Ans α) (m u δ) (good : ∀ W, Good C X W (δ W) m) : Under test C n Qr R₀ X g φ p m u δ := by
  induction p generalizing m u δ with
  | ret a => exact mean_le _ fun W _ => (mean_pure ..).le.trans ((blind ..).le.trans (mean_pure _ φ).ge)
  | draw d κ ih =>
    refine le_trans (mean_congr _ fun W _ => mean_bind ..).le (le_trans ?_ (mean_bind ..).ge)
    rw [mean_comm]
    exact mean_mono _ fun b _ => ih b m u δ good
  | ask x κ ih =>
    by_cases stop : m.stop
    · exact mean_le _ fun W _ => (val_stop lost _ u (m := (patch C (δ W)).on m) stop).trans_le zero_le
    have h := ((good fun _ => 0).resolve_left stop).1
    have f (W) := ((good W).resolve_left stop).2
    by_cases ok : m.Allows C n Qr R₀ x
    swap
    · refine mean_le _ fun W _ => ?_
      rw [val_ask]
      refine mean_le _ fun r hr => (val_stop lost _ _ ?_).trans_le zero_le
      rw [after_stop]
      exact lawWith_leaves (answer_stop test C X _ x (ready_stop _ _ _ _ _ _ (by rwa [allows_on]))) u r hr
    by_cases last : ∃ i run v, x = .act i run (.coin v) ∧ Last C m i v
    · obtain ⟨i, run, v, rfl, e⟩ := last
      let r : Fin R := ⟨m.count, e.2.2⟩
      have q := quiet_ready C n Qr R₀ m (.act i run (.coin v))
      unfold Under
      rw [val_fill blind (.inr rfl) v, mean_congr _ fun W _ => (val_fill blind (.inl rfl) v _ u).trans
        ((mean_mix (fun c : Party Γ.ρ × Party Γ.ρ => c.1 ∉ C ∧ c.2 ∉ C) _).trans (mean_comm ..)), mean_comm]
      refine mean_mono _ fun b _ => ?_
      simp only [fill_patch]
      rw [mean_swap r]
      refine mean_le _ fun w _ => Under.plain (δ := fun W => (filled v (W r) (δ (update W r w)).1, (δ (update W r w)).2)) ih fun W => ?_
      rw [ready_on]
      exact steps_last (h.quiet q) (((f _).unused fun u a => (h.below u r a).ne rfl).quiet h q) i run v e b
    by_cases first : ∃ i run t, x = .act i run (.open t) ∧ m.parts (t.step 1) = none
    · obtain ⟨i, run, t, rfl, e⟩ := first
      have made (l) (hl : l ∉ C) : m.made (t.step 1, l) ≠ none := (ok.2.2.2.2.1 l hl).trans_ne nofun
      obtain ⟨-, r, -, hr, -⟩ := (f fun _ => 0).part _ i ok.1 (made i ok.1)
      have five : val test C n Qr R₀ X g φ 5 (.ask (.act i run (.open t)) κ) m u = mean (openLaw C (known C (X r) m.board.masks (t.step 1)))
          fun p => val test C n Qr R₀ X g φ 5 (.ask (.act i run (.open t)) κ) ((drawn (t.step 1) p).on m) u := by
        simp only [val_ask, ready_on, answer_open_five]
        have e' (p) : ((drawn (t.step 1) p).on (ready C n Qr R₀ m (.act i run (.open t)))).parts (t.step 1) = some p := upd_self ..
        simp only [e', show ∀ p, ((drawn (t.step 1) p).on (ready C n Qr R₀ m (.act i run (.open t)))).number (t.step 1) = some r from fun _ => hr,
          show (ready C n Qr R₀ m (.act i run (.open t))).number (t.step 1) = some r from hr,
          show (ready C n Qr R₀ m (.act i run (.open t))).parts (t.step 1) = none from e, Option.elim, pure_bind]
        rw [drawParts_eq (m := ready C n Qr R₀ m (.act i run (.open t))) fun c => h.full (t.step 1, c) (hr.trans_ne nofun), bind_map_left, mean_lawWith_sample_seq]; rfl
      unfold Under
      rw [five, mean_redraw r]
      refine (parts_coupled C ok.1 _ _ _ (fun w => mean_le_one _ fun W => mean_le_one _ small) fun w p rel => ?_).trans (by rw [one_mul, add_zero]; rfl)
      refine Under.plain (m := (drawn (t.step 1) p).on m) (δ := fun W => δ (update W r w)) ih fun W => ?_
      obtain ⟨h', f'⟩ := good_drawn h (f (update W r w)) hr e made fun l hl => (target_eq ..).trans (rel l hl)
      refine steps_allowed h' f' (by rwa [allows_on]) (fun _ _ _ => nofun) fun _ _ _ z => ?_
      cases z
      exact (upd_self ..).trans_ne nofun
    exact Under.plain ih fun W => steps_allowed h (f W) ok (fun i run v z a => last ⟨i, run, v, z, a⟩) fun i run t z a => first ⟨i, run, t, z, a⟩

end Glaze.Game.Generated.Plant.Masking

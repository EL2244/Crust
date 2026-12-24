import Ml87.Glaze.Common.Tools.Calls
import Ml87.Glaze.Centred.Proof.Plants.Tidy
-- A copy of `Glaze.Centred.Proof.Plants.SessionsSide` at the constants of ML-DSA-87.
/-! # Two programs of the machine side by side -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Keyed
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β α' β' : Type} {C : Finset (Party Γ.ρ)}

abbrev Table (π : Primitives) (Γ : Setting) (R₀ : ℕ) := Tab (Low.Ans (π := π) (Γ := Γ) (R₀ := R₀))
/-- The values under list and id stay. -/
def Keeps (T T' : Table π Γ R₀) : Prop := ∀ y, (y matches .list .. | .id _) → ∀ v, T (.pub y) = some v → T' (.pub y) = some v
theorem Keeps.trans {T T' T'' : Table π Γ R₀} (h : Keeps T T') (h' : Keeps T' T'') : Keeps T T'' := fun y e v a => h' y e v (h y e v a)
variable {k : ℕ} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32}
theorem step_keeps {y} {b : Safe π Γ R₀} (o : b.1.Open C R₀ y) : ∀ r ∈ (step C k z u y b).support, Keeps b.2 r.2.2 := by
  have low (y) : ∀ r ∈ ((lawWith (ro Low.law) (code C k z u y b.1) b.2).map fun r => (r.1.1, r.1.2, r.2)).support, Keeps b.2 r.2.2 := fun r hr => by
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    refine lawWith_inv (Inv := Keeps b.2) (fun x T h r hr y e v a => ?_) _ (fun _ _ _ a => a) a ha
    rcases f : T x with _ | w
    · rw [ro_none _ f] at hr
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact (update_of_ne (by rintro rfl; exact nomatch f.symm.trans (h y e v a)) ..).trans (h y e v a)
    · rw [ro_some _ f] at hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact h y e v a
  cases y with
  | peek => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact fun _ _ _ a => a
  | put n w =>
    intro r hr y e v a; cases (PMF.mem_support_pure_iff ..).1 hr
    have : w y = none := by_contra fun f => by have := o.2 y f; cases y <;> first | exact Bool.noConfusion e | exact Bool.noConfusion this
    simp only [written, this, Option.none_or, a]
  | _ => rw [step]; exacts [low _, nofun, nofun]
theorem step_pub {y} {b : Safe π Γ R₀} : ∀ r ∈ (step C k z u (.pub y) b).support, r.2.2 (.pub y) = some r.1 := fun r hr => by
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rw [code, lawWith_map, low, lawWith_call] at ha
  obtain ⟨a, h, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
  clear ha; rename' h => ha
  rcases f : b.2 (.pub y) with _ | w
  · rw [ro_none _ f] at ha; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha; simp only [update_self]
  · rw [ro_some _ f] at ha; cases (PMF.mem_support_pure_iff ..).1 ha; exact f

/-! ## Programs that make no move in the game -/
def loud : Sub π Γ (Ext D R) → Bool | .ext (.inl (.inl _)) => false | .ext _ => true | _ => false
def Quiet (p : Code π D R α) : Prop := p.Calls loud 0
namespace Quiet
theorem pure (a : α) : Quiet (pure a : Code π D R α) := trivial
theorem bind {p : Code π D R α} {f : α → Code π D R β} (h : Quiet p) (h' : ∀ a, Quiet (f a)) : Quiet (p >>= f) := Prog.Calls.bind h h'
theorem map {p : Code π D R α} (f : α → β) (h : Quiet p) : Quiet (f <$> p) := Prog.Calls.map h
theorem safe (y : Chan π Γ) : Quiet (safe y : Code π D R _) := Prog.Calls.call_zero rfl _
theorem hash (y : Hash₇ Γ) : Quiet (offer (.inl y) : Code π D R _) := Prog.Calls.call_zero rfl _
theorem sample (l : PMF α) : Quiet (sample l : Code π D R α) := fun _ => trivial
theorem ite {c : Prop} [Decidable c] {p p' : Code π D R α} (h : Quiet p) (h' : Quiet p') : Quiet (if c then p else p') := Prog.Calls.ite h h'
theorem elim {o : Option β} {p : Code π D R α} {f : β → Code π D R α} (h : Quiet p) (h' : ∀ a, Quiet (f a)) : Quiet (o.elim p f) := by cases o; exacts [h, h' _]
theorem across {ι : Type} [Fintype ι] {f : ι → Code π D R α} (h : ∀ i, Quiet (f i)) : Quiet (across f) :=
  map _ ((Prog.Calls.each fun _ => h _).mono (Nat.mul_zero _).le)
theorem fetch (i cm) (y : Use Γ.ρ) : Quiet (fetch C i cm y : Code π D R _) := ite (safe _) ((safe _).bind fun _ => by cases y <;> exact safe _)
theorem closed (p : Prog Empty Nil α) : Quiet (closed p : Code π D R α) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x => exact x.elim
end Quiet

/-! ## Values of single calls -/
variable {test : ℕ → Pair → Prop} {n : Numbers} {Qr : ℕ} {X : Fin R → Full Γ} {b : Safe π Γ R₀} {g : Configs D R} {H : Tab (Hashes₇ Γ)}
theorem val_ext (x : Ext D R) (G) : val (under test C n Qr k z u X) early₁ (call (R := Sub.Ans Ext.Ans) (.ext x)) G (b, g, H) =
    mean (outside test C n Qr X x (g, H)) fun r => G (r.1, b, r.2) := (val_call ..).trans (mean_map ..)
theorem val_offer (x : Offer D R) (G) : val (under test C n Qr k z u X) early₁ (offer x) G (b, g, H) =
    mean (lawWith (ro laws₇) (offering test C n Qr (fun k => (X k).1) x g) H) fun r => G (r.1.1, b, r.1.2, r.2) := by
  rw [offer, val_ext, outside, mean_map]
theorem val_hash (y : Hash₇ Γ) (G) : val (under test C n Qr k z u X) early₁ (offer (.inl y)) G (b, g, H) = mean (ro laws₇ y H) fun r => G (r.1, b, g, r.2) := by
  rw [val_offer, offering, mean_lawWith_map, lawWith_call]
theorem val_hashes (p : Prog (Hash₇ Γ) (Hashes₇ Γ) α) (G) : val (under test C n Qr k z u X) early₁ (p.via fun y => offer (.inl y)) G (b, g, H) =
    mean (lawWith (ro laws₇) p H) fun r => G (r.1, b, g, r.2) := by
  induction p generalizing H with
  | ret a => rw [lawWith, mean_pure]; exact val_ret _
  | draw l f ih => exact (val_draw ..).trans ((congrArg _ (funext fun a => ih a)).trans (mean_bind ..).symm)
  | ask y f ih =>
    refine (val_seq (offer (.inl y)) _).trans ((val_hash y _).trans ?_)
    rw [lawWith, mean_bind]; exact congrArg _ (funext fun r => ih r.1)
theorem val_move (r : Fin R) (x) (G) : val (under test C n Qr k z u X) early₁ (move r x) G (b, g, H) =
    mean (lawWith (ro laws₇) (shifting (model₇ D n.Qa n.Qs Qr) C ((signing D).begun (X r).1) x (g r)) H) fun y => G (y.1.1, b, update g r y.1.2, y.2) := by
  rw [move, val_offer, offering, mean_lawWith_map]
theorem val_stop (v : Bool) (G : α × _ → ℝ≥0∞) (s) : val (under (D := D) test C n Qr k z u X) early₁ (stop v) G s = early₁ v :=
  (val_map ..).trans ((val_call ..).trans (mean_pure ..))
theorem early_le (v : Bool) : early₁ v ≤ 1 := ind_le_one _

/-! ## The relation -/
variable (test C n Qr z u X) in
/-- From one safe and one table of hashes, the programs end with results in `L`, which reads the keys in the game on the right and the table. -/
def Side (L : α → β → Configs D R → Table π Γ R₀ → Prop) (p : Code π D R α) (p' : Code π D R β) (g' : Configs D R) (T : Table π Γ R₀) : Prop :=
  ∀ b g H (G : α × Safe π Γ R₀ × Outer D R → ℝ≥0∞) (G' : β × Safe π Γ R₀ × Outer D R → ℝ≥0∞), (∀ r, G r ≤ 1) →
    (∀ a a' b g g' H, L a a' g' b.2 → G (a, b, g, H) ≤ G' (a', b, g', H)) →
    val (under test C n Qr 5 z u X) early₁ p G ((b, T), g, H) ≤ val (under test C n Qr 5 z u X) early₁ p' G' ((b, T), g', H)
namespace Side
variable {L : α → β → Configs D R → Table π Γ R₀ → Prop} {L' : α' → β' → Configs D R → Table π Γ R₀ → Prop} {p : Code π D R α} {p' : Code π D R β} {T : Table π Γ R₀}
theorem pure {a a'} (h : L a a' g T) : Side C z u test n Qr X L (pure a) (pure a') g T := fun _ _ _ _ _ _ e => by
  rw [val_pure, val_pure]; exact e _ _ _ _ _ _ h
theorem bind (h : Side C z u test n Qr X L p p' g T) {f : α → Code π D R α'} {f' : β → Code π D R β'}
    (h' : ∀ a a' g T, L a a' g T → Side C z u test n Qr X L' (f a) (f' a') g T) : Side C z u test n Qr X L' (p >>= f) (p' >>= f') g T := fun b g H G G' one e => by
  rw [val_seq, val_seq]
  exact h _ _ _ _ _ (fun _ => val_le _ early_le one) fun a a' b g g' H l => h' a a' g' b.2 l b.1 g H G G' one e
theorem map (h : Side C z u test n Qr X L p p' g T) {f : α → α'} {f' : β → β'} (h' : ∀ a a' g T, L a a' g T → L' (f a) (f' a') g T) :
    Side C z u test n Qr X L' (f <$> p) (f' <$> p') g T := h.bind (f := fun a => Pure.pure (f a)) (f' := fun a => Pure.pure (f' a)) fun a a' g T l => pure (h' a a' g T l)
theorem mono {L₁ : α → β → Configs D R → Table π Γ R₀ → Prop} (h : Side C z u test n Qr X L p p' g T) (h' : ∀ a a' g T, L a a' g T → L₁ a a' g T) :
    Side C z u test n Qr X L₁ p p' g T := fun b g H G G' one e => h b g H G G' one fun a a' b g g' H l => e a a' b g g' H (h' _ _ _ _ l)
theorem safe {y : Chan π Γ} {P : y.Ans → Table π Γ R₀ → Prop} (h : ∀ b, b.1.Open C R₀ y → b.2 = T → ∀ r ∈ (step C 5 z u y b).support, P r.1 r.2.2) :
    Side C z u test n Qr X (fun a a' g' T' => a = a' ∧ g' = g ∧ P a T') (Plants.safe y) (Plants.safe y) g T := fun b _ _ _ _ _ e => by
  simp only [Plants.safe, val_call, world]
  split
  · next o => rw [mean_map, mean_map]; exact mean_mono _ fun r hr => e _ _ _ _ _ _ ⟨rfl, rfl, h (b, T) o rfl r hr⟩
  · exact (mean_pure ..).trans_le (Eq.ge (mean_pure ..))
theorem quiet (q : Quiet p) : Side C z u test n Qr X (fun a a' g' T' => a = a' ∧ g' = g ∧ Keeps T T') p p g T := by
  induction p generalizing T with
  | ret a => exact pure ⟨rfl, rfl, fun _ _ _ a => a⟩
  | draw l f ih => intro b g H G G' one e; rw [val_draw, val_draw]; exact mean_mono _ fun a _ => ih a (q a) b g H G G' one e
  | ask y f ih =>
    have next {T'} (a) (k : Keeps T T') : Side C z u test n Qr X (fun a a' g' T'' => a = a' ∧ g' = g ∧ Keeps T T'') (f a) (f a) g T' :=
      fun b g H G G' one e => ih a (show (f a).Calls loud 0 by simpa using q.2 a) b g H G G' one fun a a' b g g' H l => e a a' b g g' H ⟨l.1, l.2.1, k.trans l.2.2⟩
    rcases y with y | ((y | y) | y) | v
    · refine (safe (P := fun _ => Keeps T) fun b o e => e ▸ step_keeps o).bind (f := f) (f' := f) ?_
      rintro a _ _ T' ⟨rfl, rfl, k⟩; exact next a k
    · intro b g' H G G' one e
      refine ((val_seq (offer (.inl y)) f).trans (val_hash y _)).trans_le (.trans ?_ ((val_seq (offer (.inl y)) f).trans (val_hash y _)).ge)
      exact mean_mono _ fun r _ => next _ (fun _ _ _ a => a) b g' _ G G' one e
    · cases q.1
    · cases q.1
    · intro b g' H G G' one e; rw [val_ask, val_ask]; exact (mean_pure ..).trans_le (Eq.ge (mean_pure ..))
theorem seq {p : Code π D R α} (q : Quiet p) {f : α → Code π D R α'} {f' : α → Code π D R β'}
    (h : ∀ a T', Keeps T T' → Side C z u test n Qr X L' (f a) (f' a) g T') : Side C z u test n Qr X L' (p >>= f) (p >>= f') g T :=
  (quiet q).bind fun a _ _ T' ⟨e, e', k⟩ => e ▸ e' ▸ h a T' k
theorem both {p : Code π D R α} (q : Quiet p) {f : α → α'} {f' : α → β'} (h : ∀ a T', Keeps T T' → L' (f a) (f' a) g T') :
    Side C z u test n Qr X L' (f <$> p) (f' <$> p) g T := (quiet q).map fun a _ _ T' ⟨e, e', k⟩ => e ▸ e' ▸ h a T' k
theorem read (y : Ora₅ π Γ.ρ) {f : y.Ans → Code π D R α'} {f' : y.Ans → Code π D R β'}
    (h : ∀ a T', Keeps T T' → T' (.pub y) = some a → Side C z u test n Qr X L' (f a) (f' a) g T') : Side C z u test n Qr X L' (pub y >>= f) (pub y >>= f') g T :=
  (safe (P := fun a T' => Keeps T T' ∧ T' (.pub y) = some a) fun _ o e r hr => ⟨e ▸ step_keeps o r hr, step_pub r hr⟩).bind
    fun a _ _ T' ⟨e, e', k⟩ => e ▸ e' ▸ h a T' k.1 k.2
theorem draw (l : PMF α) {f : α → Code π D R α'} {f' : α → Code π D R β'} (h : ∀ a ∈ l.support, Side C z u test n Qr X L' (f a) (f' a) g T) :
    Side C z u test n Qr X L' (sample l >>= f) (sample l >>= f') g T := fun b g H G G' one e =>
  (val_draw ..).trans_le (.trans (mean_mono _ fun a ha => h a ha b g H G G' one e) (val_draw ..).ge)
theorem pass {P : Prop} {f : Unit → Code π D R α'} {f' : Unit → Code π D R β'} (h : ¬ P → Side C z u test n Qr X L' (f ()) (f' ()) g T) :
    Side C z u test n Qr X L' (stopIf P false >>= f) (stopIf P false >>= f') g T := by
  unfold stopIf; split
  · intro _ _ _ _ _ _ _; rw [val_seq, val_stop]; exact (ind_neg nofun).trans_le zero_le
  · exact h ‹_›
theorem alarm {P : Prop} {v} (hv : v = true) {f' : Unit → Code π D R β} (h : ¬ P → Side C z u test n Qr X L p (f' ()) g T) :
    Side C z u test n Qr X L p (stopIf P v >>= f') g T := by
  unfold stopIf; split
  · intro _ _ _ _ _ one _; rw [val_seq, val_stop, hv]; exact (val_le _ early_le one).trans (ind_pos rfl).ge
  · exact h ‹_›
end Side

end Glaze.Game.Generated.Plants.Keyed

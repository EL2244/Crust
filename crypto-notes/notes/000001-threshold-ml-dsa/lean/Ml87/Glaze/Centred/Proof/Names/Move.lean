import Ml87.Glaze.Centred.Proof.Names.Hosts
import Ml87.Glaze.Centred.Proof.Names.Logs
-- A copy of `Glaze.Centred.Proof.Names.Move` at the constants of ML-DSA-87.
/-! # One move in both games -/
noncomputable section
namespace Glaze.Game.Named
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Argument.Host
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {D : Draws Γ.Δ Γ.R} {C : Finset (Party Γ.ρ)} {O σ τ α β : Type} {RO : O → Type}
variable (H : (z : Hash₃ Γ) → σ → PMF (Hashes₃ Γ z × σ)) {Qa Qs Qr : ℕ} {i : Party Γ.ρ} {run : ℕ} {bad : Party Γ.ρ → Prop}
  {T : Table₇} {a : Rho × Mat} {z c : Ideal Γ} {passed : Set B32} {w : Log (scheme₇ D)} {g : Config D.scheme} {s : σ} {shelf : Shelf}

theorem outward_keeps (x : In₇ Γ) (y) :
    Leaves (fun r => r.2.files = shelf.files ∧ ∀ id b v os, x = .other (.answer id b v, os) → r.1 = y) (shelf.outward x y) := by
  unfold Shelf.outward; split
  · exact ⟨rfl, nofun⟩
  · split
    · exact fun _ => ⟨rfl, nofun⟩
    · exact ⟨rfl, nofun⟩
  · exact ⟨rfl, fun _ _ _ _ _ => rfl⟩
variable (C a c passed w g i run T) in
/-- The end of a step on both sides. -/
def Ends (x : Command (types Γ) ⊕ In₇ Γ) (r : (Said₇ Γ × D.scheme.State × Shelf) × Ideal Γ × Table₇ × σ) (r' : (Said₇ Γ × Unit × Shelf) × Table₇ × Config D.scheme × σ) : Prop :=
  r'.1 = (r.1.1, (), r.1.2.2) ∧ r'.2.1 = r.2.2.1 ∧ r'.2.2.2 = r.2.2.2 ∧ Grows T r.2.2.1 ∧ Logs C r.2.2.1 a (w.add (.step i run x r.1.1 [])) r'.2.2.1.log ∧
    r'.2.2.1.state = update g.state i r.1.2.1 ∧ r.1.2.1.1.1.1.1.1 = a ∧ Shelved Γ r.2.2.1 a r.1.2.2 ∧ Coined C r.2.2.1 a r.2.1 c passed r'.2.2.1.shared
theorem wrapped_tied (hi : i ∉ C) (nc : ¬ Collides T) (logs : Logs C T a w g.log) (key : (g.state i).1.1.1.1.1 = a) (hs : Shelved Γ T a shelf)
    (coined : Coined C T a z c passed g.shared) {x} (al : (model₇ D Qa Qs Qr).allows w i run x) (new : x.isLeft → ∀ t, ¬ w.Started i run t)
    (ok : ∀ id S B os, x.getRight?.bind shelf.inward = some (.pool1 id S B, os) → Passed c passed id S B) :
    Tied (Ends C i run T a c passed w g x) (lawWith (hostUp D H i bad) (wrapped a upPub (upBelow i run (g.state i)) (g.state i) shelf x) (z, T, s))
      (lawWith (hostLow H (D.model Qa Qs Qr)) (wrapped a lowPub (lowBelow i run) () shelf x) (T, g, s)) := by
  have honest : ¬ g.log.Corrupt i := by rwa [logs.bad']
  rcases x with t | x
  · simp only [wrapped, lawWith_map]
    refine Coupled.map (Tied.imp (below_tied H _ hi nc coined ⟨honest, trivial, fun _ t m => new rfl t ((logs.started ..).1 m)⟩ nofun) ?_)
    rintro ⟨r, z₁, T₁, s₁⟩ _ ⟨rfl, k, z', co, rfl⟩
    exact ⟨rfl, rfl, rfl, fun _ _ => id, logs.command .., rfl, (congrArg Prod.fst k).trans key, hs, co⟩
  by_cases ins : ∃ r f k, x = .install r f k
  · obtain ⟨r, f, k, rfl⟩ := ins
    simp only [wrapped, lawWith_map]
    rw [pub_up, pub_low, PMF.map_comp, PMF.map_comp]
    refine Tied.maps _ fun y hy => ?_
    have gr := beside_grows _ _ _ y hy
    refine ⟨rfl, rfl, rfl, gr, (logs.grow gr).skip .., (update_eq_self ..).symm, key, ?_, coined.grow gr⟩
    have := install_filed _ a r f k _ y hy
    show Shelved Γ y.2.1 a (Option.elim y.1 _ _)
    cases e : y.1 with
    | none => exact hs.grow gr
    | some n =>
      intro n' f' (m : update shelf.files n (some f) n' = some f')
      by_cases e' : n' = n
      · subst e'; rw [update_self] at m; cases m; exact this _ e
      · rw [update_of_ne e'] at m; exact hs.grow gr n' f' m
  have e {Q σ' : Type} {R : Q → Type} (pub : {β : Type} → Public₇ β → Prog Q R β) (below) (same : σ') : wrapped a pub below same shelf (.inr x) =
      (shelf.inward x).elim (pure (.inner (.inner .refused, none), same, shelf)) fun y => below (.inr y) >>= fun r =>
        (fun z => (.inner z.1, r.2, z.2)) <$> pub (shelf.outward x r.1) := by
    cases x; exacts [absurd ⟨_, _, _, rfl⟩ ins, rfl, rfl]
  rw [e, e]
  cases m : shelf.inward x with
  | none => exact Coupled.pure ⟨rfl, rfl, rfl, fun _ _ => id, logs.skip .., (update_eq_self ..).symm, key, hs, coined⟩
  | some y =>
    simp only [Option.elim_some, lawWith_seq]
    refine Tied.seq (below_tied H _ hi nc coined ⟨honest, logs.allows nc hs m al, nofun⟩ fun _ _ _ _ e => by
      cases e; exact ⟨hs.known m, ok _ _ _ _ m⟩) ?_
    rintro ⟨r, z₁, T₁, s₁⟩ _ ⟨rfl, k, z', co, rfl⟩
    simp only [lawWith_map]
    rw [pub_up, pub_low, PMF.map_comp, PMF.map_comp]
    refine Tied.maps _ fun v hv => ?_
    have gr := beside_grows _ _ _ v hv
    have out := lawWith_leaves (outward_keeps ..) _ v hv
    exact ⟨rfl, rfl, rfl, gr, (logs.step hs m fun _ _ _ _ e => congrArg _ (out.2 _ _ _ _ e)).grow gr, rfl, (congrArg Prod.fst k).trans key,
      fun n f e => hs.grow gr n f (out.1 ▸ e), co.grow gr⟩

variable (C a) in
/-- The game with names beside the clerk and the game below. -/
structure Rel (u : Config (scheme₇ D) × Table₇ × σ) (v : (Log (scheme₇ D) × Clerk Γ) × Config D.scheme × σ) : Prop where
  base : v.2.2 = u.2.2
  table : v.1.2.table = u.2.1
  log : v.1.1 = u.1.log
  logs : Logs C u.2.1 a u.1.log v.2.1.log
  state : ∀ i ∉ C, u.1.state i = (v.2.1.state i, v.1.2.shelf i) ∧ (v.2.1.state i).1.1.1.1.1 = a ∧ Shelved Γ u.2.1 a (v.1.2.shelf i)
  coins : Coined C u.2.1 a u.1.shared v.1.2.ideal v.1.2.passed v.2.1.shared
variable {g₇ : Config (scheme₇ D)} {k : Clerk Γ} {s' : σ}
theorem step_tied (rel : Rel C a (g₇, k.table, s') ((g₇.log, k), g, s')) (nc : ¬ Collides k.table) (x) : Tied (fun r r' => r.1 = r'.1 ∧ Rel C a r.2 r'.2)
    (under (beside H) (model₇ D Qa Qs Qr).answer (.step i run x) (g₇, k.table, s'))
    (under (under H (D.model Qa Qs Qr).answer) (clerk C Qa Qs Qr a) (.step i run x) ((g₇.log, k), g, s')) := by
  show Tied _ _ (PMF.map _ (lawWith _ (clerk C Qa Qs Qr a (.step i run x) (g₇.log, k)) (g, s')))
  have bad : g₇.log.Corrupt = (· ∈ C) := rel.logs.bad
  rw [clerk_step]
  by_cases may : i ∉ C ∧ (model₇ D Qa Qs Qr).allows g₇.log i run x ∧ (x.isLeft → ∀ t, ¬ g₇.log.Started i run t)
  swap
  · rw [if_neg may, under, Model.answer, bad, if_neg may]
    simp only [lawWith_pure, PMF.pure_map]
    exact Coupled.pure ⟨rfl, rel⟩
  obtain ⟨st, key, hs⟩ : g₇.state i = (g.state i, k.shelf i) ∧ (g.state i).1.1.1.1.1 = a ∧ Shelved Γ k.table a (k.shelf i) := rel.state i may.1
  obtain ⟨passed, z', e₁, co, ok⟩ := law_pass H (D.model Qa Qs Qr) (s := s') k rel.logs.bad' rel.coins (o := x.getRight?.bind (k.shelf i).inward)
    fun _ _ _ _ e => by rcases x with _ | x; exacts [(nomatch e), hs.known e]
  rw [if_pos may, law_step (beside H) _ (c := ()) rfl (bad ▸ may), lawWith_seq, e₁, PMF.pure_bind, lawWith_seq, lawWith_serve, up_step,
    lawWith_map, PMF.map_comp, PMF.bind_map, PMF.map_bind, st, key, PMF.map]
  refine Tied.seq (wrapped_tied H (g := { g with shared := z' }) may.1 nc rel.logs key hs co may.2.1 may.2.2 ok) ?_
  rintro ⟨r, z₁, T₁, s₁⟩ ⟨r', T₂, g₁, s₂⟩ ⟨e₃, e₄, e₅, gr, lg, e₂, key₁, hs₁, co₁⟩
  dsimp only at e₃ e₄ e₅; subst e₃ e₄ e₅
  simp only [comp_def, lawWith_pure, PMF.pure_map]
  refine Coupled.pure ⟨rfl, rfl, rfl, rfl, lg, fun j hj => ?_, co₁⟩
  dsimp only at e₂ ⊢
  rw [e₂]
  by_cases e : j = i
  · subst e; simp only [update_self]; exact ⟨trivial, key₁, hs₁⟩
  · simp only [update_of_ne e]; exact let h := rel.state j hj; ⟨(@update_of_ne _ _ (_) _ _ e ..).trans h.1, h.2.1, h.2.2.grow gr⟩
theorem ideal_tied (rel : Rel C a (g₇, k.table, s') ((g₇.log, k), g, s')) (c x) : Tied (fun r r' => r.1 = r'.1 ∧ Rel C a r.2 r'.2)
    (under (beside H) (late (model₇ D Qa Qs Qr)) (.ideal c x) (g₇, k.table, s'))
    (under (under H (D.model Qa Qs Qr).answer) (clerk C Qa Qs Qr a) (.ideal c x) ((g₇.log, k), g, s')) := by
  have bad : g₇.log.Corrupt = (· ∈ C) := rel.logs.bad
  have real : under (beside H) (model₇ D Qa Qs Qr).answer (.ideal c x) (g₇, k.table, s') = if ∀ i ∈ c, i ∈ C then
      (ideal₂ (· ∈ C) c x.1 g₇.shared).map fun r => (some r.1, { g₇ with shared := r.2 }, k.table, s') else .pure (none, g₇, k.table, s') := by
    rw [under, Model.answer, bad]
    split <;> simp only [*, lawWith_map, lawWith_sample, lawWith_pure, PMF.map_comp, PMF.pure_map] <;> rfl
  have low : under (under H (D.model Qa Qs Qr).answer) (clerk C Qa Qs Qr a) (.ideal c x) ((g₇.log, k), g, s') = if ∀ i ∈ c, i ∈ C then
      (ideal₂ (· ∈ C) c x.1 k.ideal).map fun r => (some r.1, (g₇.log, { k with ideal := r.2 }), g, s') else .pure (none, (g₇.log, k), g, s') := by
    rw [under, clerk]
    dsimp only
    by_cases h : ∀ i ∈ c, i ∈ C
    · rw [if_pos h, if_pos h, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl
    · rw [if_neg h, if_neg h, lawWith_pure, PMF.pure_map]
  have fin {p : PMF (x.1.Ans × Ideal Γ)} (t : Tied (fun r r' => r.1 = r'.1 ∧ Coined C k.table a r.2 r'.2 k.passed g.shared) p (ideal₂ (· ∈ C) c x.1 k.ideal)) :
      Tied (fun r r' => r.1 = r'.1 ∧ Rel C a r.2 r'.2) (p.map fun r => (some r.1, { g₇ with shared := r.2 }, k.table, s'))
        ((ideal₂ (· ∈ C) c x.1 k.ideal).map fun r => (some r.1, (g₇.log, { k with ideal := r.2 }), g, s')) :=
    Coupled.map (Tied.imp t fun r r' e => ⟨congrArg some e.1, { rel with coins := e.2 }⟩)
  have drawn (h : undrawn (.ideal c x) g₇ = none) : under (beside H) (late (model₇ D Qa Qs Qr)) (.ideal c x) (g₇, k.table, s') =
      under (beside H) (model₇ D Qa Qs Qr).answer (.ideal c x) (g₇, k.table, s') := by rw [under, late, h]; rfl
  rw [low]
  obtain ⟨x, hx⟩ := x
  cases x <;> try cases hx
  · rw [drawn (by cases c <;> rfl), real]
    split; exacts [fin (rel.coins.make _ _ _), Coupled.pure ⟨rfl, rel⟩]
  rcases c with _ | i
  · rw [drawn rfl, real, if_pos nofun, if_pos nofun]
    exact fin (Coupled.pure ⟨rfl, rel.coins⟩)
  rename_i id S B
  by_cases hi : i ∈ C
  swap
  · have n : ¬ ∀ j ∈ some i, j ∈ C := fun h => hi (h i rfl)
    rw [drawn (by simp only [undrawn, bad, hi, false_and, if_false, Option.bind_fun_none]), real, if_neg n, if_neg n]
    exact Coupled.pure ⟨rfl, rel⟩
  have ok : ∀ j ∈ some i, j ∈ C := fun j e => by cases e; exact hi
  rw [if_pos ok] at real ⊢
  refine (congrArg (Tied _ · _) ?_).mpr (fin (rel.coins.corrupt (bad := (· ∈ C)) hi))
  rw [under, late]
  simp only [undrawn, bad, hi, true_and]
  cases g₇.shared.coins id with
  | none => exact real
  | some p =>
    simp only [Option.bind_some]
    split
    · simp only [Option.elim_some, lawWith_pure, PMF.pure_map]
    · exact real

theorem move_tied (x u v) (rel : Rel C a u v) (nc : ¬ Collides u.2.1) : Tied (fun r r' => r.1 = r'.1 ∧ Rel C a r.2 r'.2)
    (under (beside H) (late (model₇ D Qa Qs Qr)) x u) (under (under H (D.model Qa Qs Qr).answer) (clerk C Qa Qs Qr a) x v) := by
  obtain ⟨g₇, T, s⟩ := u
  obtain ⟨⟨w, k⟩, g, s'⟩ := v
  have e₁ := rel.base; have e₂ := rel.table; have e₃ := rel.log
  dsimp only at e₁ e₂ e₃ nc; subst e₁ e₂ e₃
  rcases x with (y | y) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · simp only [under, late, undrawn, Option.elim_none, Model.answer, clerk, lawWith_map, lawWith_call, beside, PMF.map_comp]
    exact Tied.maps _ fun _ _ => ⟨rfl, { rel with base := rfl }⟩
  · have : clerk C Qa Qs Qr a (.oracle (.inr y)) (g₇.log, k) = (fun r => (r.1, g₇.log, { k with table := r.2 })) <$> own (D := D) y k.table := rfl
    simp only [under, late, undrawn, Option.elim_none, Model.answer, this, lawWith_map, lawWith_call, beside, PMF.map_comp, law_own]
    refine Tied.maps _ fun r hr => ?_
    have gr : Grows k.table r.2 := beside_grows H (call (.inr y)) (k.table, s') (r.1, r.2, s') (by
      rw [lawWith_call]; exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
    exact ⟨rfl, rfl, rfl, rfl, rel.logs.grow gr, fun i hi => let h := rel.state i hi; ⟨h.1, h.2.1, h.2.2.grow gr⟩, rel.coins.grow gr⟩
  · exact step_tied H rel nc x
  · simp only [under, late, undrawn, Option.elim_none, Model.answer, clerk, model₇, Model.static, false_and, if_false, lawWith_pure, PMF.pure_map]
    exact Coupled.pure ⟨rfl, rel⟩
  · exact ideal_tied H rel c x

end Glaze.Game.Named

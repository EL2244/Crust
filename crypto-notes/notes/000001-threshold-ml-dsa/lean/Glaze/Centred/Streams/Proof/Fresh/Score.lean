import Glaze.Centred.Streams.Proof.Fresh.Layers
import Glaze.Centred.Streams.Proof.Fresh.Hides
import Glaze.Centred.Streams.Proof.Fresh.Stays
/-! # Score reads its dithers from the stream -/
noncomputable section
namespace Glaze.Game.Streams
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Argument.Host (Only Hashy only_members only_digest only_steer)
variable {Γ : Setting} {P : Routine Γ.Δ Γ.R} {N : Tapes P.draws} {g : Fix Γ} {bad : Party Γ.ρ → Prop} {i : Party Γ.ρ}
  {os : Party Γ.ρ → Option Opening} {u : Supply N} {pair : Party Γ.ρ → B32} {sent : Party Γ.ρ → Option Four} {k : Public} {run : ℕ}
  {α : Type} {p : Code Γ α} (a : (Vault Γ × P.draws.Store) × Rounds Γ × Low Γ)

def Scoring : Op Γ → Prop | .hash _ | .ora _ | .score .. => True | _ => False
/-- Share, key and latent of an attempt that is scored. -/
def scorable (id : B32) (n : ℕ) : Option (Score × (Fin 128 → ℤ) × P.Latent) := do
  pure (((← a.2.1 id).coins n).1, (← a.1.2.listed (id, n)).1.κ, (← a.1.2.drawn (id, n)).1.2)
variable (N g) in
/-- The operations of Score, where each score draws its word. -/
def scoring : (x : Op Γ) → Open N x.Ans
  | .score id _ B n c => (scorable a id n).elim (pure 0) fun w => (fun z => w.1 + (round (P.units B.row w.2.1 w.2.2 c z) : ℤ)) <$> sample normalWord
  | x => pure (hashed g x)
theorem top_score₀ (id S B n c m) : top₀ g bad i os u pair sent k (.score id S B n c) ((a.1, m), a.2) = (scorable a id n).elim
    (pure (0, (a.1, m), a.2)) fun w => pure (w.1 + (round (P.units B.row w.2.1 w.2.2 c (u.dithers m)) : ℤ), (a.1, m + 1), a.2) := by
  obtain ⟨⟨v, t⟩, e⟩ := a
  simp only [top₀, operate, ask, serve_seq, serve_call, mid_eq (x := .inr (.share id n)) trivial, mid_reading (x := .inr (.share id n)) trivial,
    pure_bind, reading, scorable]
  cases e.1 id <;> cases t.listed (id, n) <;> cases t.drawn (id, n) <;> rfl
theorem top_score₁ (id S B n c) : (top₁ N g bad i os pair sent k (.score id S B n c) a).Same ((·, a) <$> scoring N g a (.score id S B n c)) := by
  obtain ⟨⟨v, t⟩, e⟩ := a
  simp only [top₁, Draws.operate, ask, serve_seq, serve_call, mid_reading (x := .inr (.share id n)) trivial, pure_bind, reading, scorable, scoring]
  cases e.1 id <;> cases t.listed (id, n) <;> cases t.drawn (id, n) <;> try exact .refl _
  exact .sample_map _ _ _
theorem serve_scoring₁ (h : Only Scoring p) : (p.serve (top₁ N g bad i os pair sent k) a).Same ((·, a) <$> p.via (scoring N g a)) := by
  induction p with
  | ret x => exact .refl _
  | draw l f ih => exact h.elim
  | ask x f ih =>
    have e : (top₁ N g bad i os pair sent k x a).Same ((·, a) <$> scoring N g a x) := by
      cases x <;> first | exact h.1.elim | exact top_score₁ a _ _ _ _ _ | exact .refl _
    simp only [Prog.ask_eq, serve_seq, serve_call, via_bind, via_call, _root_.map_bind]
    exact (e.left _).trans (by rw [bind_map_left]; exact .right _ fun r => ih r (h.2 r))
theorem serve_scoring₀ (h : Only Scoring p) (m : ℕ) :
    (fun r => (r.1, r.2.1.1, r.2.2)) <$> p.serve (top₀ g bad i os u pair sent k) ((a.1, m), a.2) =
      (·, a) <$> feed u.dithers (p.via (scoring N g a)) m := by
  induction p generalizing m with
  | ret x => rfl
  | draw l f ih => exact h.elim
  | ask x f ih =>
    cases x <;> first | exact h.1.elim | exact ih _ (h.2 _) m | skip
    simp only [Prog.ask_eq, serve_seq, serve_call, via_bind, via_call, top_score₀, scoring]
    cases scorable a _ _
    · exact ih _ (h.2 _) m
    · simp only [Option.elim_some, bind_map_left, feed_sample_bind, pure_bind]; exact ih _ (h.2 _) _
theorem calm_scoring (h : Only Scoring p) (b) : Calm (p.serve (top₀ g bad i os u pair sent k) b) :=
  (Asks.only h).calm (fun x h ⟨⟨b, m⟩, c⟩ => by
    cases x <;> first | exact h.elim | exact .pure _ | skip
    rw [top_score₀ (b, c)]; cases scorable (b, c) _ _ <;> exact .pure _) b
theorem noDraw_hashy (h : Only Hashy p) : NoDraw (p.via (scoring N g a)) :=
  noDraw_only (A := fun _ => True) (h.via fun x h => by cases x <;> first | exact h.elim | trivial)
theorem scoring_hashy (h : Only Hashy p) : Only Scoring p := by
  induction p with
  | ret x => trivial
  | draw l f ih => exact h
  | ask x f ih => exact ⟨by have := h.1; cases x <;> trivial, fun r => ih r (h.2 r)⟩

section
attribute [local irreducible] each steer digest forMembers Takes Only Ends
variable (k : Public) (l : Ledger Γ) (id : B32) (b : ℕ) (x : Held Γ) (v : View Γ) (ct : Dig) (seeds : Party Γ.ρ → B32)
/-- Score after the commitments are checked. -/
def scores : Code Γ (Said Γ × Ledger Γ) := do
  let mu ← digest (fun x => op (.hash x)) k.pk v.msg
  let r ← each x.order.K fun n => do
    let pads ← forMembers x.set 0 fun j => op (.ora (.cellPad id j b (seeds j) n))
    let c ← steer x.order.rules k mu (v.sums n - ∑ j ∈ x.set, trim x.order.rules.ten (pads j))
    (c, ·) <$> c.elim (pure 0) fun c => op (.score id x.set x.order (x.order.number b n) c)
  let o := padWith 0 fun n => (r n).2
  pure (.scores o, l.staged id x b (.scored ct (padWith none fun n => (r n).1) o))
theorem hashy_digest (pk m) : Only Hashy (digest (fun x => op (Γ := Γ) (.hash x)) pk m) := only_digest (fun _ => .call trivial) ..
theorem hashy_pads (n) : Only Hashy (forMembers x.set 0 fun j => op (.ora (.cellPad id j b (seeds j) n))) := only_members fun _ => .call trivial
theorem hashy_steer (R mu y) : Only Hashy (steer (Γ := Γ) R k mu y) := only_steer (fun _ => trivial) ..
theorem only_pure {Q β : Type} {R : Q → Type} {A : Q → Prop} (y : β) : Only A (pure y : Prog Q R β) := by unfold Only; trivial
theorem only_scores : Only Scoring (scores k l id b x v ct seeds) :=
  (scoring_hashy (hashy_digest ..)).bind fun _ => .bind (.each fun _ => (scoring_hashy (hashy_pads ..)).bind fun _ =>
    (scoring_hashy (hashy_steer ..)).bind fun c => .map (by cases c; exacts [only_pure _, .call trivial])) fun _ => only_pure _
theorem takes_scores : Takes normalWord ((scores k l id b x v ct seeds).via (scoring N g a)) x.order.K := by
  simp only [scores, via_bind, via_each, via_map, via_pure]
  refine .noDraw_bind (noDraw_hashy a (hashy_digest ..)) fun mu => .bind_le (n := x.order.K * 1) (m := 0) (.each fun n =>
    .noDraw_bind (noDraw_hashy a (hashy_pads ..)) fun _ => .noDraw_bind (noDraw_hashy a (hashy_steer ..)) fun c => .map ?_)
    (fun _ => .pure ..) (by omega)
  rcases c with _ | c
  · exact .pure ..
  refine (via_call (scoring N g a) (.score id x.set x.order (x.order.number b n) c)).symm ▸ ?_
  rw [scoring]
  cases scorable a _ _
  exacts [.pure .., .map (.sample _)]
theorem ends_scores : Ends (fun r => 3 ≤ level r.2 id b) (scores k l id b x v ct seeds) :=
  .step _ fun _ => .step _ fun _ => .pure (by simp only [level, Ledger.staged, update_self, Option.elim_some, rank, le_refl])
end

theorem matches_score (id b seeds) : Matches N g bad i os run (.inr (.score id b seeds)) := by
  intro s a S hS
  obtain ⟨e₁, e₀⟩ := body_inner (N := N) (g := g) (bad := bad) (i := i) (os := os) (run := run) (x := .inr (.score id b seeds)) (s := s) rfl a
  have easy (h : Only Easy (control s.1.1 i run (.inr (.score id b seeds)) s.1.2.1)) :=
    unused (S := S) fun u => by rw [e₀, e₁, inner_easy h]
  cases e : s.1.2.1.pools id with
  | none => exact easy (by simp only [control, e]; trivial)
  | some x =>
  cases st : x.stage b <;> try (refine easy ?_; simp only [control, e, st]; trivial)
  rename_i v ct
  have c₁ : Only Hashy (forMembers x.set 0 fun j => op (.ora (.padCommit id j b (seeds j)))) := only_members fun _ => .call trivial
  have run : control s.1.1 i run (.inr (.score id b seeds)) s.1.2.1 = forMembers x.set 0 (fun j => op (.ora (.padCommit id j b (seeds j)))) >>=
      fun cms => if ∀ j ∈ x.set, cms j = v.cms j then scores s.1.1 s.1.2.1 id b x v ct seeds else pure (.refused, s.1.2.1) := by
    simp only [control, e, st]; rfl
  simp only [inner₀, inner₁, run, serve_seq, c₁.serve fun _ h => top_hashy h _, c₁.serve fun _ h => top_hashy₀ h _, pure_bind] at e₀ e₁
  split at e₁
  case isFalse m => exact unused fun u => by rw [e₀, e₁, if_neg m]; rfl
  rename_i m
  simp only [if_pos m] at e₀
  have only := only_scores s.1.1 s.1.2.1 id b x v ct seeds
  have new : Key.score (id, i, b) ∉ S := fun h => by
    have := hS _ h rfl
    simp only [Spent, level, e, st, Option.elim_some, rank] at this; omega
  have size : sizes s id = x.order.K := by simp only [sizes, e, Option.elim_some]
  simp only [e₀, e₁, supplied, LawfulMonad.bind_assoc, bind_map_left]
  rw [size]
  rw [← LawfulMonad.bind_assoc]
  refine (used (E := fun r => Spent r.1.2 r.2.2.2 (.score (id, i, b))) (hides_score N (id, i, b) x.order.K) new
    (fun x => .map (.map (calm_scoring only _))) ?_ ?_).mono fun _ _ => After.of rfl
  · let c := ((s.1.2.2, a.1), s.2, a.2)
    let F (r : (Said Γ × Ledger Γ) × (Vault Γ × P.draws.Store) × Rounds Γ × Low Γ) : (Said₂ Γ × State₂ Γ) × P.draws.Store × Low Γ :=
      ((.inner r.1.1, (s.1.1, r.1.2, r.2.1.1), r.2.2.1), r.2.1.2, r.2.2.2)
    refine .trans (.of_eq ?_) ((((feed_same (takes_scores (N := N) (g := g) c s.1.1 s.1.2.1 id b x v ct seeds)).map (·, c)).trans
      (serve_scoring₁ (bad := bad) (i := i) (os := os) (pair := s.1.2.2.pair) (sent := fun _ => none) (k := s.1.1) c only).symm).map F |>.trans
      (.of_eq ?_))
    · simp only [_root_.map_bind]
      refine bind_congr fun y => ?_
      rw [← serve_scoring₀ (bad := bad) (i := i) (os := os) (u := { dithers := along y }) (pair := s.1.2.2.pair) (sent := fun _ => none)
        (k := s.1.1) c only 0, Functor.map_map, Functor.map_map]
    · rw [Functor.map_map]
  · rw [Functor.map_map]
    exact ((ends_scores s.1.1 s.1.2.1 id b x v ct seeds).serve (I := fun _ => True) (fun _ _ _ => .all _ fun _ => trivial) trivial).map
      fun _ h => h.1

end Glaze.Game.Streams

import Ml87.Glaze.Game.Proof.Streams.Layers
import Ml87.Glaze.Game.Proof.Streams.Hides
-- A copy of `Glaze.Game.Proof.Streams.Steps` at the constants of ML-DSA-87.
/-! # Steps with no stream, Prove and Pool5 -/
noncomputable section
namespace Glaze.Game.Streams
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Argument.Host (Only Hashy only_members only_digest only_steer)
open scoped ENNReal
variable {Γ : Setting} {P : Routine Γ.Δ Γ.R} {N : Tapes P.draws} {g : Fix Γ} {bad : Party Γ.ρ → Prop} {i : Party Γ.ρ}
  {os : Party Γ.ρ → Option Opening} {u : Supply N} {pair : Party Γ.ρ → B32} {sent : Party Γ.ρ → Option Four} {k : Public} {run : ℕ}
  {id : B32} {s : State₂ Γ}

/-! ## Steps with no stream -/
variable (i run) in
def Soft : ((Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) ⊕ Inner Γ → Prop
  | .inl y => Drawless y | .inr y => Only Easy (control y.2.2.1.1 i run y.2.1 y.2.2.1.2.1)
theorem body_soft {x} (h : Only (Soft i run) (outer i x s)) (a) : body₀ g bad i os u run x s a = body₁ N g bad i os run x s a := by
  rw [body₀, feed_noDraw _ _ (noDraw_only h), body₁]
  refine (Asks.only h).congr (fun y h a => ?_) a
  rcases y with y | y
  · rw [outer₀, arg_eq h, outer₁]
  · exact inner_easy h a
theorem matches_soft {x} (h : ∀ s, Only (Soft i run) (outer i x s)) : Matches N g bad i os run x :=
  fun s _ _ _ => unused fun _ => body_soft (h s) _
def Calmly : Command (types Γ) ⊕ In Γ → Prop | .inl _ | .inr (.ready _) | .inr (.reveal ..) | .inr (.answer ..) => True | _ => False
theorem only_control {x} (h : Calmly x) (l) : Only Easy (control k i run x l) := by
  rcases x with x | x
  · cases x <;> trivial
  cases x <;> first | exact h.elim | rw [control]
  · split
    · exact .bind (.call trivial) fun _ => trivial
    · trivial
  · split
    · split
      · exact .bind (only_digest (fun _ => .call trivial) ..) fun _ => .bind (.call trivial) fun _ => .bind (.call trivial) fun _ => trivial
      · trivial
    · trivial
  · split
    · split
      · refine .bind (only_members fun _ => .call trivial) fun _ => ?_
        split
        · exact .bind (.call trivial) fun _ => trivial
        · trivial
      · trivial
    · trivial
theorem only_next {x : In₂ Γ} (h : ∀ id y, x ≠ .pool5 id y) (tr) (p : Round Γ) : Only Drawless (p.next tr pair i x) := by
  cases x <;> first | trivial | exact (h _ _ rfl).elim | rw [Round.next]
  · split
    · exact .bind (only_members fun _ => .call trivial) fun _ => trivial
    · trivial
  · refine .bind (only_members fun _ => .call trivial) fun _ => ?_
    split
    · exact .bind (.call trivial) fun _ => .bind (.call trivial) fun _ => trivial
    · trivial
  · exact .bind (only_members fun _ => .call trivial) fun _ => trivial
theorem only_pool {x : In₂ Γ} (h : ∀ id y, x ≠ .pool5 id y) : Only (Soft i run) (Prog.via (fun y => call (R := Steps.Ans Γ) (.inl y)) <|
    (s.2 id).elim (pure (Said₂.inner .refused, s)) fun p => do
      let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
      (·.elim (.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr s.1.2.2.pair i x) := by
  refine .via (A := Drawless) ?_ fun _ h => .call h
  cases s.2 id
  · trivial
  · exact .bind (.map (.call trivial)) fun _ => .map (only_next h ..)

/-! ## Prove -/
theorem calm_prove (n ct c o a) : Calm (top₀ g bad i os u pair sent k (.prove id n ct c o) a) := by
  obtain ⟨⟨⟨v, t⟩, m⟩, r, l⟩ := a
  simp only [top₀, operate, Draws.operate, serve_map, ask, serve_call, mid₀, adapt, Ask.pool]
  refine .map (.map (.map (.map ?_)))
  cases r id
  · exact .pure _
  · simp only [ora₂, ask₂, feed_call_bind, feed_map, serve_seq, serve_call, serve_map, arg_eq (y := .inl _) trivial]
    refine (calm_arg ..).bind fun _ => .map ?_
    rw [feed_noDraw _ _ (noDraw_only (A := fun _ => True) (.call trivial)), serve_call, arg_fed (y := .inr (.prove ..)) trivial]
    exact .map (calm_link ..)
theorem prove_top (n ct c o m a) : (sample (Common.unif (Fin (2 ^ 63))) >>= fun x =>
    top₀ g bad i os ({ start := x } : Supply N) pair sent k (.prove id n ct c o) ((a.1, m), a.2)).Same
    ((fun r => (r.1, (r.2.1, m), r.2.2)) <$> top₁ N g bad i os pair sent k (.prove id n ct c o) a) := by
  obtain ⟨⟨v, t⟩, r, l⟩ := a
  simp only [top₀, top₁, operate, Draws.operate, serve_map, ask, serve_call, mid₀, mid₁, adapt, Ask.pool, Functor.map_map]
  cases r id
  · exact .sample_const _ _
  simp only [ora₂, ask₂, feed_call_bind, feed_map, serve_seq, serve_call, serve_map, arg_eq (y := .inl _) trivial, arg_hash, pure_bind,
    Functor.map_map]
  simp only [feed_noDraw _ _ (noDraw_only (A := fun _ => True) (.call trivial)), serve_call, arg_fed (y := .inr (.prove ..)) trivial, arg₁,
    Functor.map_map, ← _root_.map_bind]
  refine .map (.trans (.of_eq ?_) ((prove_same _ _ _).serve _ l.2)) _
  simp only [serve_seq, serve_sample, bind_map_left]
theorem serve_either {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} (H : (x : Q) → σ → Prog Q' R' (R x × σ)) (c : Prop) [Decidable c]
    (x y : α) (a) : (if c then pure x else pure y : Prog Q R α).serve H a = pure (if c then x else y, a) := by split <;> rfl
theorem level_at {l : Ledger Γ} {p b st} : level (l.staged id p b st) id b = rank st := by
  simp only [level, Ledger.staged, update_self, Option.elim_some]
theorem matches_prove (id b n w) : Matches N g bad i os run (.inr (.prove id b n w)) := fun s a S hS => by
  obtain ⟨e₁, e₀⟩ := body_inner (N := N) (g := g) (bad := bad) (os := os) (run := run) (x := .inr (.prove id b n w)) (s := s) rfl a
  have easy (h : Only Easy (control s.1.1 i run (.inr (.prove id b n w)) s.1.2.1)) := unused (S := S) (x := .inr (.prove id b n w))
    fun u => (e₀ u).trans ((congrArg _ (inner_easy h a)).trans e₁.symm)
  cases e : s.1.2.1.pools id with
  | none => exact easy (by simp only [control, e]; trivial)
  | some p =>
    cases st : p.stage b <;> try exact easy (by simp only [control, e, st]; trivial)
    rename_i ct picks o
    cases c : picks n with
    | none => exact easy (by simp only [control, e, st, c]; trivial)
    | some c' =>
      by_cases m : w i = o n ∧ (Γ.row #p.set).InWindow (∑ j ∈ p.set, w j)
      swap
      · exact easy (by simp only [control, e, st, c, if_neg m]; trivial)
      simp only [e₀, e₁, inner₀, inner₁, control, e, st, c, if_pos m, op, serve_seq, serve_call, _root_.map_bind, supplied,
        LawfulMonad.bind_assoc, bind_map_left, serve_either, map_pure]
      rw [← LawfulMonad.bind_assoc]
      refine (used (hides_start N (id, i, b) n) (fun q => ?_) (fun v => (calm_prove ..).bind fun r => .pure _) ?_
        (.step _ fun r => ?_)).mono fun _ _ => After.of rfl
      · have := hS _ q rfl
        simp only [Spent, level, e, Option.elim_some, st, rank] at this; omega
      · rw [← LawfulMonad.bind_assoc]
        refine ((prove_top _ _ _ _ 0 ((s.1.2.2, a.1), s.2, a.2)).left _).trans (.of_eq ?_)
        rw [bind_map_left]
      · refine .pure ?_
        simp only [Spent]
        split <;> exact level_at.ge.trans' (by simp [rank])

/-! ## Pool5 -/
variable (pair i id) in
/-- The check share, if the step goes on. -/
def sharing₅ (p : Round Γ) (secrets : Party Γ.ρ → B32) : Calls₂ Γ (Option Ext) := do
  let cms ← forMembers p.set 0 fun l => ora₂ (.checkCommit id l (secrets l))
  if p.step = 4 ∧ ∀ l ∈ p.set, cms l = (p.lines l).2.2 then
    let seed' ← ora₂ (.checkSeed id p.seed (onSet p.set fun l => ((p.lines l).2.2, secrets l)))
    let r ← each p.size fun n => ora₂ (.weights seed' n)
    let view ← ora₂ (.view p.seed seed' ((List.range p.size).map p.links))
    let pads ← forMembers (p.set.erase i) 0 fun l => ora₂ (.checkPad (pair l) id view (min i l) (max i l))
    pure (some (∑ n : Fin p.size, (p.coins n).check p.lam (p.links n) (r n) + signed p.set i pads))
  else pure none
theorem next₅ (tr p secrets) : Round.next tr pair i p (.pool5 id secrets) = sharing₅ i pair id p secrets >>= fun o =>
    o.elim (pure none) fun share => sample (Common.unif B32) >>= fun salt => ora₂ (.shareCommit id i share salt) >>= fun commit =>
      pure (some (.commit commit, { p with step := 5, share, salt, commit })) := by
  simp only [Round.next, sharing₅, LawfulMonad.bind_assoc]
  refine bind_congr fun cms => ?_
  split
  · simp only [LawfulMonad.bind_assoc, pure_bind, Option.elim_some]
  · rfl
theorem only_sharing (p secrets) : Only (·.isLeft) (sharing₅ i pair id p secrets) := by
  refine .bind (only_members fun _ => .call rfl) fun _ => ?_
  split
  · exact .bind (.call rfl) fun _ => .bind (.each fun _ => .call rfl) fun _ => .bind (.call rfl) fun _ =>
      .bind (only_members fun _ => .call rfl) fun _ => trivial
  · trivial
theorem ends_sharing (p secrets) : Ends (fun o => o ≠ none → p.step = 4) (sharing₅ i pair id p secrets) := by
  refine .step _ fun _ => ?_
  split
  · exact .all _ fun _ _ => ‹_ ∧ _›.1
  · exact fun n => (n rfl).elim
theorem Ends.eval {Q α : Type} {R : Q → Type} {A : Q → Prop} {E : α → Prop} {p : Prog Q R α} (h : Ends E p) (o : Only A p) (e) :
    E (Hop.eval e p) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact o.elim
  | ask x k ih => exact ih _ (h _) (o.2 _)
variable (g) in
def below₂ : (y : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) → Two (Hashes₂ Γ) Ask₂.Ans y
  | .inl y => below g y | .inr (.commit ..) => 0 | .inr (.take ..) => none | .inr (.prove ..) | .inr (.verify ..) => false
  | .inr (.make ..) | .inr (.bind ..) | .inr (.accept _) => ()
theorem matches_pool5 (id secrets) : Matches N g bad i os run (.inr (.pool5 id secrets)) := fun s a S hS => by
  have h₁ (y) : outer₁ N g bad i os run (.inl (.inl y)) a = pure (below g y, a) := by rw [outer₁, arg_hash]; rfl
  have h₀ (u : Supply N) (y) : outer₀ g bad i os u run (.inl (.inl y)) a = pure (below g y, a) := by
    rw [outer₀, arg_eq (y := .inl _) trivial, arg_hash]; rfl
  cases e : s.2 id with
  | none => exact unused fun u => by simp only [body₀, body₁, outer, e]; rfl
  | some p =>
    have o := only_sharing (i := i) (pair := s.1.2.2.pair) (id := id) p secrets
    have q₁ := o.serve (H := fun y => outer₁ N g bad i os run (.inl y)) (e := below₂ g) (s := a) fun
      | .inl y, _ => h₁ y
    have q₀ (u : Supply N) := o.serve (H := fun y => outer₀ g bad i os u run (.inl y)) (e := below₂ g) (s := a) fun
      | .inl y, _ => h₀ u y
    have st := (ends_sharing p secrets).eval o (below₂ g)
    have nd (y) : NoDraw (call (R := Steps.Ans Γ) (.inl y)) := fun _ => trivial
    generalize Hop.eval _ _ = c at st q₁ q₀
    rcases c with _ | share
    · exact unused fun u => by
        simp only [body₀, body₁, outer, e, Option.elim_some, feed_via _ _ nd, serve_via, serve_call, next₅, bind_map_left, feed_call_bind,
          feed_map, feed_noDraw_bind _ _ (noDraw_only o), serve_seq, h₀, h₁, pure_bind, serve_map, q₀, q₁]
        rfl
    simp only [body₀, body₁, outer, e, Option.elim_some, feed_via _ _ nd, serve_via, serve_call, next₅, bind_map_left, feed_call_bind,
      feed_map, feed_noDraw_bind _ _ (noDraw_only o), serve_seq, h₀, h₁, pure_bind, serve_map, q₀, q₁, feed_sample_bind, ora₂, feed_pure,
      serve_sample, serve_pure, map_pure, _root_.map_bind, supplied, LawfulMonad.bind_assoc]
    rw [← LawfulMonad.bind_assoc]
    refine (used (hides_salt N id i) (fun q => ?_) (fun _ => .pure _) (.refl _) (.step _ fun _ => ?_)).mono fun _ _ => After.of rfl
    · obtain ⟨p', e', le⟩ := hS _ q rfl
      cases e.symm.trans e'
      have := st nofun; omega
    · exact ⟨_, update_self .., le_rfl⟩

end Glaze.Game.Streams

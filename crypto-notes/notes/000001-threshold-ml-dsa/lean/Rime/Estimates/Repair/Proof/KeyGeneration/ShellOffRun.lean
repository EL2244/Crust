import Rime.Estimates.Repair.Proof.KeyGeneration.ShellOffMild
open Common.Hop
noncomputable section
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace Rime.Estimates.Repair.Still.Keygen.Shell.Off
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β ι : Type} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G}
  {i : Party G} {m : ℕ} {σ rs : Dig} {b b' b'' : Box' T} {M B : Party G × Dig → Prop}
structure Grew (m : ℕ) (M B : Party G × Dig → Prop) (b b' : Box' T) : Prop where
  eq : b' = { b with roots := b'.roots, macs := b'.macs, pads := b'.pads, past := b'.past, shown := b'.shown }
  roots : ∀ V ∈ b'.roots, V ∈ b.roots
  macs : ∀ c ∈ b'.macs, c ∈ b.macs ∨ M c
  pads : ∀ c ∈ b'.pads, c ∈ b.pads ∨ B c
  past : ∀ n ∈ b'.past, n ∈ b.past ∨ n = m
theorem Grew.refl : Grew m M B b b := ⟨rfl, fun _ => id, fun _ => .inl, fun _ => .inl, fun _ => .inl⟩
theorem Grew.trans (h : Grew m M B b b') (h' : Grew m M B b' b'') : Grew m M B b b'' :=
  ⟨by rw [h'.eq, h.eq], fun V v => h.roots V (h'.roots V v), fun c v => (h'.macs c v).elim (h.macs c) .inr,
    fun c v => (h'.pads c v).elim (h.pads c) .inr, fun c v => (h'.past c v).elim (h.past c) .inr⟩
def Ready (g : (z : Ora T ⊕ Cell G) → Below T z) (m : ℕ) (σ rs : Dig) (b : Box' T) : Prop :=
  ¬ b.lost ∧ ¬ b.won ∧ Made g b m σ rs ∧ ∀ ms ∈ b.star, ∀ a, Honest a → ms a ≠ m
theorem Ready.grew (h : Ready g m σ rs b) (e : Grew m M B b b') : Ready g m σ rs b' := by rw [e.eq]; exact h
theorem Ready.pass (h : Ready g m σ rs b) {z : Ora T} (k : Mild z) : Pass g C' ld b i m σ rs z := by
  unfold Pass; split
  · exact k.elim
  · exact k.elim
  · exact k.elim
  · exact h.2.2.1
  · exact ⟨h.2.2.1, fun ms a x _ y _ e => (h.2.2.2 ms a x y e).elim⟩
  · exact ⟨h.2.2.1, by rintro rfl; exact k.elim, fun ms a x y e => (h.2.2.2 ms a x y e).elim⟩
  · trivial
theorem text_grew {p : Y T α} (n : NoDraw p.run) (h : Ready g m σ rs b) (k : ∀ z ∈ asked (shifted g i σ rs) p.run, Mild z ∨
      (∃ x gid j y, z = .h (.mac x gid j y) ∧ M (i, gid) ∧ ∀ c ∈ b.closed, (c.1, c.2.1) ≠ (i, gid)) ∨
      ∃ x y, z = .h (.box x y) ∧ B (i, y) ∧ ∀ c ∈ b.closed, (c.1, c.2.2) ≠ (i, y)) :
    ∃ b', run g C' ld (text i m p).run b = (Hop.eval (shifted g i σ rs) p.run, b') ∧ Grew m M B b b' := by
  obtain ⟨b', e, w⟩ := text_run g C' ld (σ := σ) (rs := rs) (i := i) (m := m) p n h.1 h.2.1 fun z hz => by
    rcases k z hz with a | ⟨x, gid, j, y, rfl, -, a⟩ | ⟨x, y, rfl, -, a⟩
    exacts [h.pass a, a, a]
  refine ⟨b', e, w.eq, fun V v => (w.roots V v).elim id fun ⟨x, y, a⟩ => ?_, fun c v => (w.macs c v).imp_right fun ⟨e, x, j, y, a⟩ => ?_,
    fun c v => (w.pads c v).imp_right fun ⟨e, x, a⟩ => ?_, fun c v => (w.past c v).imp_right (·.1)⟩
  · rcases k _ a with a | ⟨_, _, _, _, a, -⟩ | ⟨_, _, a, -⟩ <;> cases a
  · rcases k _ a with a | ⟨_, _, _, _, a, s, -⟩ | ⟨_, _, a, -⟩ <;> cases a
    rw [← e] at s; exact s
  · rcases k _ a with a | ⟨_, _, _, _, a, -⟩ | ⟨_, _, a, s, -⟩ <;> cases a
    rw [← e] at s; exact s

variable (g C' ld m σ rs M B) in
def Gives (V : Dig) (p : W T α) (v : Option α) : Prop := ∀ b, Ready g m σ rs b → b.kem m = some V →
  ∃ b', run g C' ld p.run b = (v, b') ∧ Grew m M B b b'
variable {V : Dig}
theorem gives_bind {p : W T α} {f : α → W T β} {v w} (h : Gives g C' ld m σ rs M B V p v) (h' : ∀ a, Gives g C' ld m σ rs M B V (f a) (w a)) :
    Gives g C' ld m σ rs M B V (p >>= f) (v.bind w) := fun b r k => by
  obtain ⟨b₁, e, x⟩ := h b r k
  cases v with
  | none => exact ⟨b₁, run_stop g C' ld e, x⟩
  | some a =>
    obtain ⟨b₂, e', x'⟩ := h' a b₁ (r.grew x) (by rw [x.eq]; exact k)
    exact ⟨b₂, (run_then g C' ld e).trans e', x.trans x'⟩
theorem gives_eq {p : W T α} {v v'} (h : Gives g C' ld m σ rs M B V p v) (e : v = v') : Gives g C' ld m σ rs M B V p v' := e ▸ h
theorem gives_text {p : Y T α} (h : CalmO Mild p) : Gives g C' ld m σ rs M B V (text i m p) (Hop.eval (shifted g i σ rs) p.run) :=
  fun _ r _ => text_grew h.noDraw r fun z hz => .inl (calm_asked _ h z hz)
theorem gives_mapM {l : List ι} {f : ι → W T α} {v} (h : ∀ j, Gives g C' ld m σ rs M B V (f j) (v j)) :
    Gives g C' ld m σ rs M B V (l.mapM f) (l.mapM v) := by
  induction l with
  | nil => exact fun b _ _ => ⟨b, rfl, .refl⟩
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact gives_bind (h a) fun _ => gives_bind ih fun _ b _ _ => ⟨b, rfl, .refl⟩
theorem gives_dec (ct : G.W.kem.CT) : Gives g C' ld m σ rs M B V (OptionT.mk (call (Op.dec m ct)))
    (some (G.W.kem.dec (G.W.kem.gen (at' g (.draw σ V .kem))).2 ct)) := fun b r k =>
  ⟨{ b with past := m :: b.past }, (run_call g C' ld (.dec m ct) b).trans (refuse_some g C' ld (x := .dec m ct) r.1 r.2.1 (by
    simp only [act, kemOf, eval_optionBind, eval_must, if_pos r.2.2.2, eval_got, k, Option.bind_some, Nat.reduceLeDiff, if_false,
      eval_optionMap, r.2.2.1.draw]; rfl)),
    rfl, fun _ => id, fun _ => .inl, fun _ => .inl, fun n a => (List.mem_cons.1 a).symm⟩
theorem gives_three (p V₂ e₁ rho sid k x e y) : Gives g C' ld m σ rs M B V (replyThree p i m V₂ e₁ rho sid k x e y)
    ((Hop.eval (reads g i) (Run.step (T := T) p 0 i (.three σ rs V V₂ e₁ rho sid k x) (.three e y)).run).map fun z => (z.1, z.2.map zero)) := by
  unfold replyThree
  refine gives_eq (gives_bind (gives_text ?_) fun pid => gives_bind (gives_text ?_) fun _ =>
    gives_bind (gives_mapM fun j => gives_bind (gives_dec (y j).1) fun key => gives_text ?_) fun got => gives_text ?_) ?last
  case last =>
    simp only [Run.step, eval_optionBind, eval_H, eval_optionMapM, eval_test, eval_all, eval_view, eval_optionPure, Option.bind_some,
      Option.map_bind, Function.comp_def, eval_ite, eval_optionMap, Option.map_some]
    by_cases c : dealtBy i = [] <;> simp only [c, if_true, if_false, Option.bind_some] <;> rfl
  all_goals repeat' first
    | (with_reducible
      first
      | exact ok_test _ | exact ok_need _ | apply ok_all | exact mild_view ..
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_mk | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each | apply calmO_elim)
    | ((with_reducible apply ok_H); trivial) | ((with_reducible apply ok_expand); trivial) | split | dsimp only
end Rime.Estimates.Repair.Still.Keygen.Shell.Off

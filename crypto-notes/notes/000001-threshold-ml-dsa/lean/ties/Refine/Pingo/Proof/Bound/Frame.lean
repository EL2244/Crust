import Refine.Pingo.Proof.Bound.Take
import Refine.Pingo.Proof.Rules
/-! # The steps of the inner pool -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace Bound
variable {Γ : Family} [Keys] [Kind] [Wait] {key : key.Key} {K : Signer Γ} {O : Outside} {live}
set_option linter.unusedSectionVars false

/-- The blocks v and h beside a stage. -/
def Beside (K : Signer Γ) (O : Outside) (v : List session.bound.Block) (h : List Held) (w : Option Stage) : Stage → Prop
  | .rooted x _ | .tossed x .. => ∀ tr, Blocks K O tr v x h
  | .ready x tr _ => Blocks K O tr v x h
  | _ => w = none → v = [] ∧ h = []
theorem stands_iff {p s} : Stands K O live key p s ↔
    @Pingo.Stands Γ K O live loose key p.plain s.1 ∧ p.late = Kind.late ∧ WaitIs K O live p s Wait.stage ∧ Beside K O p.blocks.val s.2 Wait.stage s.1 := by
  obtain ⟨s, h⟩ := s
  cases s <;> exact Iff.rfl
theorem ended {p : session.bound.Pool} {s} (h : Stands K O live key p s) {q : session.Pool} {v : alloc.vec.Vec _} (hk : q.key = p.plain.key)
    (hl : q.layout = p.plain.layout) (he : q.stage = .Ended) (hv : v.val = []) :
    Free K O live key { p with plain := q, blocks := v, waiting := none } (.ended, []) :=
  ⟨⟨hk ▸ h.1.1, hl ▸ h.1.2.1, by dsimp only; rw [he]; trivial⟩, h.2.1, rfl, fun _ => ⟨hv, rfl⟩⟩

/-- After a step of the inner pool the blocks stay, or go with the pool. -/
theorem after_spec {p s} (h : Stands K O live key p s) {T : Type} (out : core.result.Result T Abort) {q} {f : Stage → P (Bytes × Stage)} {m y}
    (e : Signer.pooling f m s.1 = some y) (hq : @Pingo.Stands Γ K O live loose key q y.2)
    (keep : Yields (f s.1) fun r => s.1 ≠ .ended ∧ r.2 ≠ .ended ∧ Beside K O p.blocks.val s.2 Wait.stage r.2) :
    session.bound.Pool.after { p with plain := q } out ⦃ r p' => r = out ∧ Free K O live key p' (y.2, if y.1.isOk then s.2 else []) ⦄ := by
  obtain ⟨z, e1, e2⟩ := Option.map_eq_some_iff.1 e
  have st := hq.2.2
  unfold session.bound.Pool.after
  rcases z with a | z <;> cases e2
  · cases e' : q.stage <;> rw [e'] at st <;> first | exact st.elim | skip
    simp only [alloc.vec.Vec.clear, bind_tc_ok, spec_ok]
    exact ⟨rfl, hq, h.2.1, rfl, fun _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨k0, k1, k2⟩ := keep _ _ e1
    have n := h.2.2.1.none k0
    have g : Free K O live key { p with plain := q } (z.1.2, s.2) := (@stands_iff Γ _ _ free).2 ⟨hq, h.2.1, n.2, by rw [n.1] at k2; exact k2⟩
    cases e' : q.stage <;> first | exact (spec_ok _).2 ⟨rfl, g⟩ | skip
    rw [e'] at st
    dsimp only at st
    cases e3 : z.1.2 <;> rw [e3] at st <;> first | exact st.elim | exact (k1 e3).elim
theorem after_runs {p s} (h : Stands K O live key p s) {x} {f : Stage → P (Bytes × Stage)} {m}
    (run : Runs x (Signer.pooling f m s.1) (Pingo.Gave (@Pingo.Stands Γ K O live loose key)))
    (keep : Yields (f s.1) fun r => s.1 ≠ .ended ∧ r.2 ≠ .ended ∧ Beside K O p.blocks.val s.2 Wait.stage r.2) :
    Runs (x >>= fun (out, q) => session.bound.Pool.after { p with plain := q } out) (plain f m s) (Gave (Free K O live key)) := by
  unfold plain
  refine Runs.map run fun ⟨out, q⟩ y e g => spec_mono (after_spec h out e g.2 keep) ?_
  rintro ⟨_, p'⟩ ⟨rfl, st⟩
  exact ⟨g.1, st⟩

variable (c : Ctx key K O live) {p s} (h : Stands K O live key p s)
include c h
theorem start_step (x : Slice U8) : Runs (session.bound.Pool.start p x) (plain (K.start O) (bytes x.val) s) (Gave (Free K O live key)) := by
  refine after_runs h (@Pingo.start_step Γ _ loose _ _ _ _ c _ _ h.1 x) ?_
  have := (stands_iff.1 h).2.2.2
  cases e : s.1 <;> rw [e] at this <;> first | exact .throw | skip
  unfold Signer.start
  repeat' first | exact .pure ⟨nofun, nofun, this⟩ | refine .bind fun _ => ?_
theorem coins_step (x : Slice U8) : Runs (session.bound.Pool.coins p x) (plain (Signer.coins O) (bytes x.val) s) (Gave (Free K O live key)) := by
  refine after_runs h (@Pingo.coins_step Γ _ loose _ _ _ _ c _ _ h.1 x) ?_
  have := (stands_iff.1 h).2.2.2
  cases e : s.1 <;> rw [e] at this <;> first | exact .throw | skip
  unfold Signer.coins
  repeat' first | exact .throw | exact .pure ⟨nofun, nofun, this⟩ | refine .bind fun _ => ?_ | split
theorem toss_step (x : Slice U8) : Runs (session.bound.Pool.toss p x) (plain K.toss (bytes x.val) s) (Gave (Free K O live key)) := by
  refine after_runs h (@Pingo.toss_step Γ _ loose _ _ _ _ c _ _ h.1 x) ?_
  have := (stands_iff.1 h).2.2.2
  cases e : s.1 <;> rw [e] at this <;> first | exact .throw | skip
  unfold Signer.toss
  repeat' first | exact .pure ⟨nofun, nofun, this⟩ | refine .bind fun _ => ?_
theorem close_step (b) : session.bound.Pool.close p b ⦃ p' => Stands K O live key p' (close b.val s) ⦄ := by
  obtain ⟨s, hs⟩ := s
  have cl := @Pingo.close_step Γ _ loose _ _ _ _ c _ _ h.1 b
  have st := h.1.2.2
  have bs := (stands_iff.1 h).2.2.2
  have last (v : alloc.vec.Vec _) (hv : Beside K O v.val (close b.val (s, hs)).2 Wait.stage (close b.val (s, hs)).1)
      (hw : ∀ q, WaitIs K O live { p with plain := q, blocks := v } (close b.val (s, hs)) Wait.stage) :
      (session.Pool.close p.plain b >>= fun q => ok { p with plain := q, blocks := v }) ⦃ p' => Stands K O live key p' (close b.val (s, hs)) ⦄ :=
    spec_bind cl fun q g => (spec_ok _).2 (stands_iff.2 ⟨g, h.2.1, hw q, hv⟩)
  unfold session.bound.Pool.close
  cases e : p.plain.stage <;> rw [e] at st <;> cases s <;> first | exact st.elim | skip
  all_goals simp only [bind_tc_ok, uncurry_apply_pair, bind_assoc, ← e]
  any_goals exact last _ bs fun _ => h.2.2.1
  rename_i x tr m
  have nb : x.blocks.length = K.blocks := st.1.2.2.2.2.2.1
  split
  · have := bs.1
    rw [bind_assoc]
    step as ⟨z, _, hb⟩
    obtain ⟨z, back⟩ := z
    simp only [bind_tc_ok, uncurry_apply_pair]
    refine last _ ?_ fun _ => wait_none (h.2.2.1.none nofun)
    rw [show back = _ from hb]
    simpa [close, Pingo.close, Beside] using (blocks_set bs b.val .Used .used .used trivial (.inr ⟨rfl, rfl⟩)).resolve_right (by scalar_tac)
  · simp only [bind_tc_ok]
    refine last _ ?_ fun _ => wait_none (h.2.2.1.none nofun)
    have := bs.1; have := bs.2.1
    simp only [close, Pingo.close, if_true]
    rw [List.set_eq_of_length_le (by scalar_tac), List.set_eq_of_length_le (by scalar_tac)]
    exact bs
theorem due_step : session.bound.Pool.roots_due p ⦃ r => r = match s.1 with | .coins _ e => O.verdict e | _ => false ⦄ := by
  obtain ⟨s, hs⟩ := s
  cases s <;> exact @Pingo.due_step Γ _ loose _ _ _ _ c _ _ h.1

end Bound
end Refine.Pingo

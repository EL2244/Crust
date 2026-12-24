import Refine.SeedEngine.Proof.Full.Closed
import Refine.SeedEngine.Proof.Full.Running
import Refine.SeedEngine.Proof.Program.Closed
import Refine.SeedEngine.Proof.Program.Spread
import Refine.SeedEngine.Statement.Guarding
/-! # The plans of the builder keep the rule on guards -/
noncomputable section
namespace Refine.SeedEngine.Batch.Guarding
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Build (need_refused card Within OfKind kindOf)
open Full (guarding)
variable {c d : Program} {n : ℕ} {P : Plan} {run : Bool}

/-- What guard tests, on a program that is not refused. -/
def Tested (run : Bool) (c : Program) : Prop := c.refused = false → ∀ x ∈ guarding c.plan, c.plan.terms.f.val < card x.1 ∧
  Within x.1 c.plan.parties.preparers ∧ (run ∨ x.2 → x.1 = c.plan.parties.preparers) ∧ (x.2 → 1 < c.plan.terms.slots.val ∧ run = false)
theorem Tested.plain (h : c.plan.seals = none) : Tested run c := fun _ x hx => by simp [guarding, h] at hx
theorem Tested.of (h : Tested run c) (e1 : d.plan.terms = c.plan.terms) (e2 : d.plan.parties = c.plan.parties)
    (e3 : guarding d.plan = guarding c.plan) (e4 : d.refused = false → c.refused = false) : Tested run d := fun ok => by
  rw [e1, e2, e3]; exact h (e4 ok)
theorem Tested.guard (U lean) (hr : run → c.plan.run) (hr' : c.plan.run = false → run = false) : Tested run (Build.guard U lean c) := by
  rintro ok _ ⟨⟩
  obtain ⟨-, -, -, w, f, all, l, -⟩ := (need_refused ..).1 ok
  exact ⟨f, w, fun a => all (a.imp_left hr), fun a => ⟨(l a).1, hr' (l a).2⟩⟩
theorem Tested.call (h : Tested false c) (x : Build.Call) (e : Build.Extends c (x.next c)) : Tested false (x.next c) := by
  by_cases g : ∃ U b, x = .guard U b
  · obtain ⟨U, b, rfl⟩ := g
    exact .guard U b nofun fun _ => rfl
  refine h.of e.fixed.1 e.fixed.2 (Build.seals_of_kind ?_) e.refused
  by_cases s : ∃ b, x = .seal b
  · obtain ⟨b, rfl⟩ := s
    exact Build.kindOf_seal ..
  · exact ((OfKind.refl c).call x (fun U b a => g ⟨U, b, a⟩) fun b a => s ⟨b, a⟩).2
theorem Tested.rule (h : Tested run c) (ok : c.refused = false) (R : Regular P) (e1 : P.terms = c.plan.terms) (e2 : P.parties = c.plan.parties)
    (e3 : guarding P = guarding c.plan) (e4 : P.run = run) : Rule P := fun S hS => by
  obtain ⟨f, w, all, l⟩ := h ok (S.guards, S.lean) (by rw [← e3, guarding, Option.mem_def.1 hS]; rfl)
  rw [← e1] at f l
  rw [← e2] at w all
  rw [← e4] at all l
  exact ⟨f, w, fun a => congrArg (·.val) (all (.inl a)), fun a => ⟨(l a).2, (l a).1,
    (congrArg (·.val) (all (.inr a))).trans (R.parties.2.2.2 (l a).1 R.kind.1)⟩⟩

theorem build_tested (h : Build.Built c n) : Tested false c := by
  induction h with
  | new => exact .plain rfl
  | call x b hx h1 h2 ih => exact ih.call x (Build.May.extends ⟨_, b, hx, h1.trans_lt h2⟩)
  | pack _ _ ih => exact ih
theorem spread_tested (h : Spread.Built c n) : Tested false c := by
  induction h with
  | new => exact .plain rfl
  | call x b hx h1 h2 ih => exact ih.call x (b.sound.extends x hx (by omega))
  | onCovering _ ih | inParts _ ih => exact ih.of rfl rfl rfl fun e => ((need_refused ..).1 e).1
  | pack _ _ ih => exact ih
/-- No call changes terms, parties or the kind of program, and a refusal stays. -/
theorem full_fixed (h : Full.Firm c n) (hn : n < 2 ^ 31) (x : Full.Call) (ok : x.Ok c) : let d := x.next c
    d.plan.terms = c.plan.terms ∧ d.plan.parties = c.plan.parties ∧ d.plan.run = c.plan.run ∧ (d.refused = false → c.refused = false) := by
  by_cases h1 : x = .grow
  · subst h1
    obtain ⟨g1, g2, g3, -, -, -, -, -, -, -, -, g⟩ := Full.grow_same c
    exact ⟨g1, g2, g3, fun e => ((need_refused ..).1 (g e)).1⟩
  by_cases h2 : ∃ w, x = .first (.output w)
  · obtain ⟨w, rfl⟩ := h2
    exact ⟨rfl, rfl, rfl, id⟩
  by_cases h3 : ∃ r, x = .check r
  · obtain ⟨r, rfl⟩ := h3
    have a := h.check_adds hn r
    obtain ⟨s, v, e⟩ := Full.check_form c r
    show (Full.runCheck r c).2.plan.terms = _ ∧ (Full.runCheck r c).2.plan.parties = _ ∧ (Full.runCheck r c).2.plan.run = _ ∧
      ((Full.runCheck r c).2.refused = false → _)
    rw [e]
    exact ⟨a.fixed.1, a.fixed.2.1, a.fixed.2.2.1, a.refused⟩
  by_cases h4 : ∃ U lean, x = .first (.guard U lean)
  · obtain ⟨U, lean, rfl⟩ := h4
    exact ⟨rfl, rfl, rfl, fun e => ((need_refused ..).1 e).1⟩
  have a := h.adds hn x (h.fine ok) h1 (not_exists.1 h2) (not_exists.1 h3) fun U lean e => h4 ⟨U, lean, e⟩
  exact ⟨a.fixed.1, a.fixed.2.1, a.fixed.2.2.1, a.refused⟩
theorem full_tested (h : Full.Built c n) : Tested c.plan.run c := by
  induction h with
  | new | run => exact .plain rfl
  | call x b a _ _ ih | within x b a _ _ _ _ ih =>
    obtain ⟨e1, e2, e3, e4⟩ := full_fixed b.firm.1 b.firm.2 x a
    rw [e3]
    by_cases g : ∃ U l, x = .first (.guard U l)
    · obtain ⟨U, l, rfl⟩ := g
      exact .guard U l id id
    · exact ih.of e1 e2 (b.even.call x a fun U l e => g ⟨U, l, e⟩).kind e4

theorem build_rule (h : Build.Built c n) (e : P ∈ Build.finish c) : Rule P :=
  let ⟨R, _, _, K, _⟩ := Build.finish_ok h e
  (build_tested h).rule (Build.finish_some e).1 R.plain.toRegular K.fixed.1 K.fixed.2.1 K.seals R.batch
open Spread Build in
theorem spread_fixed (W : Words64) (h : Spread.Built c n) (e : P ∈ Spread.finish c) :
    c.refused = false ∧ P.terms = c.plan.terms ∧ P.parties = c.plan.parties := by
  unfold Spread.finish at e
  split at e
  swap
  · cases e
  rename_i a
  obtain rfl := Option.some.inj e
  have hn := h.lt
  have y := h.ready
  obtain ⟨i1, k1, -⟩ := linked_of y.inv hn y.unclosed fun ok => ⟨y.outward.2 ok, y.zoned ok⟩
  have w1 := weighedOf_le i1.1
  have wv : (weigh (linked (opening c))).plan.weighed.val = weighedOf (linked (opening c)) := word_val (by omega)
  obtain ⟨-, -, k4, -⟩ := Spread.checked_spec W ((weigh_inv i1).mono (m := n + 2 ^ 20 + 1) (by omega) (by omega)) (by omega) (by omega)
  obtain ⟨V, e⟩ := Code.cutRounds_steps (settle (Spread.checked (weigh (linked (opening c)))))
  unfold Spread.closed
  rw [show cutRounds _ = _ from e _]
  exact ⟨((need_refused ..).1 a.1).1, k4.terms.trans k1.ext.fixed.1, k4.parties.trans k1.ext.fixed.2⟩
theorem ruled_holds : Ruled := fun W => by
  refine ⟨fun _ _ h _ => build_rule h, fun c n h P e => ?_, fun c n h P e => ?_, fun c m P e => ?_⟩
  · obtain ⟨R, -, run, -⟩ := (Spread.rules_holds W c n h).1 P e
    obtain ⟨ok, e1, e2⟩ := spread_fixed W h e
    exact (spread_tested h).rule ok R e1 e2 (Build.seals_of_kind (Spread.finish_kind e)) run
  · obtain ⟨R, -, -, K⟩ := Full.closes_holds c n h P e
    unfold Full.finish at e
    split at e
    · rename_i a
      exact (full_tested h).rule a.1 R.plain.toRegular K.fixed.1 K.fixed.2.1 K.seals (R.batch.trans a.2.1.symm)
    · cases e
  · have R := (Full.grown_holds.1 c m P e).1
    obtain ⟨n, b, ok, hn⟩ := m
    obtain ⟨rfl, r, -⟩ := Full.grow_plan e
    exact (full_tested (b.call .grow ok le_rfl hn)).rule r R.plain.1.toRegular rfl rfl rfl rfl

end Refine.SeedEngine.Batch.Guarding

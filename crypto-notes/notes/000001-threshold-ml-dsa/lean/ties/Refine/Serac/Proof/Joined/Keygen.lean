import Refine.Serac.Proof.Joined.Hands
import Refine.Serac.Proof.Joined.Plans
import Refine.Serac.Proof.Joined.KeygenTurns
import Refine.Serac.Proof.Keygen
import Refine.Serac.Proof.Keygen.Program
import Refine.SeedEngine.Proof.Name
/-! # Key generation meets no halt (a read or a give out of place) -/
noncomputable section
namespace Refine.Serac.Proof.Joined.KeyRun
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Plan Wire Public Place)
open Refine.SeedEngine.Batch.Proof.Safe
open Refine.NunatakCores (Given Disclosed)
open Refine.NunatakCores.Prep.Sound (Ok disclosed_there)
open serac.keygen (program.Layout compare.Tree)
open Refine.Serac.Keygen
open Turn
variable {α β γ : Type} {aes : Cipher} {r : run.Run} {x : Party} {w : Wire} {u : Public} {p : profile.Profile} {L : program.Layout}
variable [X : serac.Ext] (W : Words64) {k₀ k : keys.Keys} {g : keygen.Keygen} {y : State}

/-- The run of a holder, with the state of its work. -/
def Going (aes : Cipher) (P : Plan) (j : ℕ) (y : State) (r : run.Run) : Prop :=
  ∃ x, Between aes r x ∧ x.plan = P ∧ x.me = j ∧ (x.stage = .Sent → Phase y (x.done + 1))
structure Made' (aes : Cipher) (k₀ : keys.Keys) (g : keygen.Keygen) (y : State) (P : Plan) : Prop where
  holds : Holds g y
  start : g.me = k₀.me ∧ g.setup = k₀.«name» ∧ bytes g.keys.val = Seal.delta k₀
  form : g.shut = g.profile.sealed ∧ g.profile.sealed = k₀.«seal».isSome
  plan : P.terms = k₀.terms ∧ RunOk P ∧ FlowOk P ∧ KeyLays g.profile g.layout P
  state : (∃ s, g.waiting = some (s, P)) ∧ g.run = none ∨ g.waiting = none ∧ ∃ r, g.run = some r ∧ Going aes P g.me.val y r

include W
theorem program_returns (p : profile.Profile) {t} (ht : Valid t) : ∃ l, program p t = ok l := (spec_imp_exists (keygen_plan W p ht)).imp fun _ a => a.1
theorem program_guards {t a} (ht : Valid t) (e : program p t = ok (.Ok a)) :
    a.2.terms = t ∧ RunOk a.2 ∧ FlowOk a.2 ∧ KeyLays p a.1 a.2 ∧ Guarded p (everyone p) a.2 := by
  obtain ⟨l, e', h⟩ := spec_imp_exists (keygen_plan W p ht)
  cases Result.ok_injective (e.symm.trans e'); exact h
theorem program_lays {t a} (ht : Valid t) (e : program p t = ok (.Ok a)) : a.2.terms = t ∧ RunOk a.2 ∧ FlowOk a.2 ∧ KeyLays p a.1 a.2 :=
  let h := program_guards W ht e; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
theorem pass_fine {P j} (G : Going aes P j y r) (K : KeyLays p L P) (hj : j < N p) (b : Slice U8) :
    ∃ a, pass (made p j L) r b = ok (some a) ∧ ∀ v, a = .ok v → v.2.holders = P.terms.holders := by
  obtain ⟨x, B, rfl, rfl, -⟩ := G
  obtain ⟨a, e, h⟩ := pass_ok W B b (read := made p x.me L) (Q := fun v => v.holders = x.plan.terms.holders) fun s z Z _ e1 e2 _ _ => by
    rw [← e1, ← e2]; exact made_finds Z (e1 ▸ K) (e2 ▸ hj)
  exact ⟨a, e, fun v c => (h v c).2⟩
variable (A : Aes inferInstance aes) (Al : Aligns inferInstance)
include A Al
theorem round_fine {P j} (G : Going aes P j y r) (K : KeyLays p L P) (hk : Either k) (b : Slice U8)
    (wet : ¬ Dry aes k r b fun r₁ r₂ => ∃ y', work L y r₁ = some (.ok y', r₂)) :
    ∃ a, Keygen.round L y r k b = ok (some a) ∧ ∀ v, a = .ok v → Going aes P j v.2.2 v.2.1 := by
  obtain ⟨x, B, rfl, rfl, f⟩ := G
  obtain ⟨o, s, e, m⟩ := take_ok W A Al hk B b fun d => wet (.inl ⟨x, B.runs, d⟩)
  cases o with
  | Err c => exact ⟨.error c, by rw [Keygen.round, e, bind_tc_ok]; rfl, fun _ c => by cases c⟩
  | Ok _ =>
    obtain ⟨z, S, e1, e2, -, d⟩ := m rfl
    have f' : Phase y z.done := by
      rcases d with ⟨-, d⟩ | ⟨s, d⟩
      · rw [d]; exact ⟨by omega, by omega, by omega, by omega⟩
      · exact d ▸ f s
    obtain ⟨c | y', s', z', e3, S', l, q⟩ := work_goes S (e1 ▸ K) f'
    · exact ⟨.error c, by rw [Keygen.round, e, bind_tc_ok]; simp only [e3]; rfl, fun _ c => by cases c⟩
    obtain ⟨o, v, e4, m⟩ := send_ok W A Al hk S' fun d => wet (.inr ⟨s, s', z', e, ⟨y', e3⟩, S'.runs, d⟩)
    cases o with
    | Err c => exact ⟨.error c, by rw [Keygen.round, e, bind_tc_ok]; simp only [e3, e4, bind_tc_ok]; rfl, fun _ c => by cases c⟩
    | Ok out =>
      obtain ⟨z'', B', a1, a2, a3, -⟩ := m out rfl
      refine ⟨.ok (out, v, y'), by rw [Keygen.round, e, bind_tc_ok]; simp only [e3, e4, bind_tc_ok]; rfl, ?_⟩
      rintro _ ⟨⟩
      exact ⟨z'', B', a1.trans (l.plan.trans e1), a2.trans (l.me.trans e2), fun _ => by rw [a3, l.done]; exact q y' rfl⟩
theorem hands_fine {P j} (G : Going aes P j y r) (K : KeyLays p L P) (hk : Either k) (b : Slice U8) {T} (wet : ¬ Dry aes k r b T) :
    Hands aes k r b fun r₁ r₂ => ∃ y', work L y r₁ = some (.ok y', r₂) := by
  obtain ⟨x, B, rfl, rfl, f⟩ := G
  refine hands_ok W A Al hk B b wet fun s z S ⟨e1, _, _, d⟩ _ ⟨_, e⟩ => (work_goes S (e1 ▸ K) ?_).engaged e
  rcases d with ⟨-, d⟩ | ⟨s, d⟩
  · rw [d]; exact ⟨by omega, by omega, by omega, by omega⟩
  · exact d ▸ f s
theorem step_fine {P} (h : Made' aes k₀ g y P) (b : Slice U8) (own : Own g k) (wet : Wet aes g k b) :
    ∃ a, keygen.Keygen.step g k b = ok a ∧ ∀ v, a = .Ok v → ∃ y', Made' aes k₀ v.1 y' P := by
  obtain ⟨no, yes⟩ := (keygenSteps_holds W g y b h.holds).2.1 k own.1
  by_cases c : Seal.delta k = bytes g.keys.val
  swap
  · obtain ⟨a, e, rfl⟩ := spec_imp_exists (no (.inl c)); exact ⟨_, e, fun _ c => by cases c⟩
  rcases h.state with ⟨⟨s, hw⟩, hr⟩ | ⟨hw, r, hr, G⟩
  · obtain ⟨q, eq, -⟩ := spec_imp_exists ((SeedEngine.Proof.requests_holds W).2.1 b)
    have S := (yes c).1 s P q hw eq
    cases q with
    | Err _ => obtain ⟨a, e, rfl⟩ := spec_imp_exists S; exact ⟨_, e, fun _ c => by cases c⟩
    | Ok q =>
      dsimp only at S
      split at S
      · obtain ⟨a, e, rfl⟩ := spec_imp_exists S; exact ⟨_, e, fun _ c => by cases c⟩
      rename_i nb
      obtain ⟨o, eo, m⟩ := start_ok (aes := aes) W own.1 h.plan.2.1 h.plan.2.2.1 s q (by rw [not_not.1 nb]; simp) h.plan.2.2.2.parties.2
      obtain ⟨a, e, t⟩ := spec_imp_exists (S o eo)
      refine ⟨a, e, ?_⟩
      rintro v rfl
      cases o with
      | Err _ => cases t
      | Ok o =>
        cases t
        obtain ⟨x, B, e1, e2, e3, -⟩ := m o rfl
        exact ⟨y, ⟨h.holds.fixed, h.holds.bits, h.holds.nodes, h.holds.s₁, h.holds.s₂⟩, h.start, h.form, h.plan,
          .inr ⟨rfl, _, rfl, x, B, e1, e2.trans (congrArg _ (own.2 c)), fun s => by simp [e3] at s⟩⟩
  · obtain ⟨o, eo, m⟩ := round_fine W A Al G h.plan.2.2.2 own.1 b fun d => wet r hr (d.imp_right fun ⟨a, b, c, e1, ⟨y', e2⟩, e3⟩ =>
      ⟨a, b, c, e1, ⟨y, y', h.holds, e2⟩, e3⟩)
    obtain ⟨a, e, t⟩ := spec_imp_exists ((yes c).2 r o hw hr eo)
    refine ⟨a, e, ?_⟩
    rintro v rfl
    cases o with
    | error _ => exact t.elim
    | ok o =>
      obtain ⟨-, t1, t2, ⟨s1, s2, s3, s4, s5, -, s7⟩, t4⟩ := t
      exact ⟨o.2.2, t4, by rw [s2, s3, s4]; exact h.start, by rw [s1, s7]; exact h.form, by rw [s1, s5]; exact h.plan, .inr ⟨t2, _, t1, s2 ▸ m o rfl⟩⟩
theorem maker_made (h : Maker aes k₀ g) : ∃ y P, Made' aes k₀ g y P := by
  induction h with
  | new p o d salt own a hk few e =>
    obtain ⟨l, el⟩ := program_returns W p hk.fit.valid
    obtain ⟨no, yes⟩ := keygenStarts_holds W p k₀ o d salt own hk few
    by_cases c : NunatakCores.OnRecord k₀ o d ∧ k₀.«seal» = none
    swap
    · obtain ⟨_, e', rfl⟩ := spec_imp_exists (no ((not_and_or.1 c).imp_right Option.isSome_iff_ne_none.2))
      cases Result.ok_injective (e.symm.trans e')
    obtain ⟨_, e', t⟩ := spec_imp_exists (yes l c.1 c.2 el)
    cases Result.ok_injective (e.symm.trans e')
    cases l with
    | Err _ => exact t.elim
    | Ok l =>
      obtain ⟨z, sh, t1, rfl, t3, t4, t5, t6, -, t7, s, -, t8, -⟩ := t
      exact ⟨_, l.2, t1, ⟨t3, t4, t5.trans (delta_plain c.2).symm⟩, ⟨sh.trans z.symm, by simp [z, c.2]⟩, t6 ▸ program_lays W hk.fit.valid el,
        .inl ⟨⟨s, t8⟩, t7⟩⟩
  | «sealed» p d fresh k a hk few e =>
    obtain ⟨l, el⟩ := program_returns W p hk.fit.valid
    obtain ⟨no, yes⟩ := keygenBegins_holds W p k d fresh (.inl hk) few
    by_cases c : NunatakCores.OnRecord k none d ∧ p.sealed = true
    swap
    · obtain ⟨⟨_, _⟩, e', rfl, -⟩ := spec_imp_exists (no ((not_and_or.1 c).imp_right Bool.eq_false_iff.2))
      cases Result.ok_injective (e.symm.trans e')
    obtain ⟨_, e', t⟩ := spec_imp_exists (yes l c.1 c.2 el)
    cases Result.ok_injective (e.symm.trans e')
    cases l with
    | Err _ => cases t.1
    | Ok l =>
      obtain ⟨kid, x, -, es, t⟩ := t
      obtain ⟨_, es', u, v⟩ := spec_imp_exists (NunatakCores.Proof.sealed_salt k kid kid fresh)
      cases Result.ok_injective (es.symm.trans es')
      obtain ⟨u1, u2, u3, u4, u5, -⟩ := u.same
      cases x with
      | Err _ => exact t.elim
      | Ok s =>
        obtain ⟨sh, t1, rfl, t3, t4, t5, t6, -, t7, t8, -⟩ := t
        exact ⟨_, l.2, t1, ⟨t3.trans u2.symm, t4.trans u3.symm, t5.trans u5.symm⟩, ⟨sh.trans c.2.symm, c.2.trans (u4.trans v.1).symm⟩,
          u1 ▸ t6 ▸ program_lays W hk.fit.valid el, .inl ⟨⟨s, t8⟩, t7⟩⟩
  | step g k b a _ own wet e ih =>
    obtain ⟨y, P, h⟩ := ih
    obtain ⟨_, e', t⟩ := step_fine W A Al h b own wet
    cases Result.ok_injective (e.symm.trans e')
    exact (t a rfl).imp fun _ h => ⟨P, h⟩
omit A Al
omit W X in
theorem Made'.suits {P d x sh} (h : Made' aes k₀ g y P) (t : IsShare g d x sh) (m : x.holders = P.terms.holders) : Suits sh k₀ := by
  obtain ⟨⟨-, t1, t2, t3, -⟩, ⟨t4, -⟩, -⟩ := t
  exact ⟨by rw [t1, ← h.plan.1]; exact h.plan.2.2.2.row.2, by rw [t2, m, h.plan.1], by rw [t3, h.start.2.1], by rw [t4, h.start.1], t1 ▸ h.form.2⟩
theorem finish_fine {P} (h : Made' aes k₀ g y P) (b : Slice U8) :
    ∃ a, keygen.Keygen.finish g b = ok a ∧ ∀ sh, a = .Ok sh → FitShare sh ∧ HasAdmitted sh k₀ := by
  obtain ⟨-, -, no, yes⟩ := keygenSteps_holds W g y b h.holds
  rcases h.state with ⟨-, hr⟩ | ⟨-, r, hr, G⟩
  · obtain ⟨a, e, rfl⟩ := spec_imp_exists (no (.inr hr)); exact ⟨_, e, fun _ c => by cases c⟩
  cases z : g.shut
  swap
  · obtain ⟨a, e, rfl⟩ := spec_imp_exists (no (.inl z)); exact ⟨_, e, fun _ c => by cases c⟩
  obtain ⟨o, eo, m⟩ := pass_fine W G h.plan.2.2.2 h.holds.fixed.2.1 b
  obtain ⟨a, e, t⟩ := spec_imp_exists (yes r o z hr eo)
  refine ⟨a, e, ?_⟩
  rintro sh rfl
  cases o with
  | error _ => exact t.elim
  | ok o => exact ⟨t.group.1, h.suits t (m o rfl), h.start.2.2 ▸ t.own.2.2.2⟩
theorem sealed_fine {P} (h : Made' aes k₀ g y P) (b : Slice U8) (k held) (hk : Either k) :
    ∃ a, keygen.Keygen.finish_sealed g k held b = ok a ∧ ∀ sh, a = .Ok sh → FitShare sh ∧
      (bareKeys k = bareKeys k₀ → k.«seal».isSome = k₀.«seal».isSome → HasAdmitted sh k) := by
  obtain ⟨no, yes⟩ := keygenEnds_holds W g y k held b h.holds hk
  by_cases c : g.shut = false ∨ Seal.delta k ≠ bytes g.keys.val ∨ g.run = none
  · obtain ⟨a, e, rfl⟩ := spec_imp_exists (no c); exact ⟨_, e, fun _ c => by cases c⟩
  rcases h.state with ⟨-, hr⟩ | ⟨-, r, hr, G⟩
  · exact absurd (.inr (.inr hr)) c
  obtain ⟨o, eo, m⟩ := pass_fine W G h.plan.2.2.2 h.holds.fixed.2.1 b
  obtain ⟨a, e, t⟩ := spec_imp_exists (yes r o (by simp_all) (by simp_all) hr eo)
  refine ⟨a, e, ?_⟩
  rintro sh rfl
  cases o with
  | error _ => cases t
  | ok o =>
    dsimp only at t
    split at t
    · cases t
    obtain ⟨_, ⟨⟩, x, t, e1, -, e2⟩ := t
    refine ⟨e1 ▸ t.group.1.with' _ _ _, ?_⟩
    intro u v
    obtain ⟨s1, s2, s3, s4, s5⟩ := h.suits (sh := x) t (m o rfl)
    have a : k.terms = k₀.terms := congrArg (·.terms) u
    refine ⟨?_, e2⟩
    rw [e1]
    exact ⟨a ▸ s1, a ▸ s2, (congrArg (·.«name») u).trans s3, (congrArg (·.me) u).trans s4, s5.trans v.symm⟩

/-! ## The coordinator's part -/
omit W in
theorem arrays (l : List (alloc.vec.Vec U8)) (h : ∀ s ∈ l, s.val.length = 64) : ∃ v : List (Array U8 64#usize), v.map (·.val) = l.map (·.val) :=
  ⟨l.attach.map fun s => .from s.1.val (h s.1 s.2), by
    rw [List.map_map, ← List.attach_map_val (l := l) (f := (·.val))]; exact List.map_congr_left fun _ _ => Array.from_val ..⟩
def Hosting (h : keygen.Host) : Prop := Row h.profile ∧ Valid h.terms ∧ (∀ P ∈ h.plan, Plain P) ∧ ∀ c ∈ h.relay, ∃ P x, Plain P ∧ Batch.Coordinates P c x
theorem host_fine {h : keygen.Host} (H : Hosting h) (m : Slice (alloc.vec.Vec U8)) : ∃ a, keygen.Host.round h m = ok a ∧ Hosting a.2 := by
  obtain ⟨a, b, c, d⟩ := id H
  obtain ⟨on, off⟩ := (keygenHosts_holds W).2 h m a b
  cases e : h.relay with
  | some z =>
    obtain ⟨P, x, pl, co⟩ := d z e
    obtain ⟨o, eo, -, t⟩ := spec_imp_exists (((NunatakCores.Prep.relays W P pl).2 z x co).1 m)
    obtain ⟨⟨_, _⟩, e', -, rfl⟩ := spec_imp_exists (on z o e eo)
    exact ⟨_, e', a, b, c, by rintro _ ⟨⟩; exact ⟨P, _, pl, t⟩⟩
  | none =>
    have S := off e
    have gone : Hosting { h with plan := none } := ⟨a, b, nofun, d⟩
    cases ep : h.plan with
    | none => rw [ep] at S; obtain ⟨⟨_, _⟩, e', -, rfl⟩ := spec_imp_exists S; exact ⟨_, e', H⟩
    | some P =>
      rw [ep] at S
      dsimp only at S
      split_ifs at S with n s
      · obtain ⟨⟨_, _⟩, e', -, rfl⟩ := spec_imp_exists S; exact ⟨_, e', gone⟩
      · obtain ⟨⟨_, _⟩, e', -, rfl⟩ := spec_imp_exists S; exact ⟨_, e', gone⟩
      have n31 : h.terms.n.val ≤ 31 := b.2.2.1
      obtain ⟨v, hv⟩ := arrays m.val (by simpa using s)
      have lv : v.length < 2 ^ 32 := by have := congrArg List.length hv; simp at this n; omega
      obtain ⟨kid, -, hk⟩ := spec_imp_exists (standIn_spec h.terms a b)
      let q : seed_engine.name.Request := ⟨kid, h.setup, NunatakCores.word32 (2 ^ h.terms.n.val - 1), 0#u32, .new _, Build.vec v⟩
      have vv : q.salts.val = v := Build.vec_val lv
      obtain ⟨id, -, hi⟩ := spec_imp_exists ((SeedEngine.Proof.requests_holds W).1 q nothing (by simp [q]) (vv ▸ lv)).2
      obtain ⟨z, ez, co⟩ := spec_imp_exists ((NunatakCores.Prep.relays W P (c P ep)).1 id)
      obtain ⟨⟨_, _⟩, e', rfl, -⟩ := spec_imp_exists (S q id z hk rfl (Build.set_val ((Nat.sub_le ..).trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))))
        rfl rfl (vv ▸ hv) (by simpa [nothing] using hi) ez)
      exact ⟨_, e', a, b, nofun, by rintro _ ⟨⟩; exact ⟨P, _, c P ep, co⟩⟩
theorem hosted_hosting {h : keygen.Host} (H : Hosted h) : Hosting h := by
  induction H with
  | new p t setup h ht e =>
    obtain ⟨l, el⟩ := program_returns W p ht
    obtain ⟨_, e', s⟩ := spec_imp_exists ((keygenHosts_holds W).1 p t setup l ht el)
    cases Result.ok_injective (e.symm.trans e')
    cases l with
    | Err _ => cases s
    | Ok l =>
      cases s
      have := program_lays W ht el
      exact ⟨this.2.2.2.row.1, ht, by rintro _ ⟨⟩; exact this.2.1.plain, fun _ c => by cases c⟩
  | round h m a _ e ih =>
    obtain ⟨_, e', s⟩ := host_fine W ih m
    cases Result.ok_injective (e.symm.trans e'); exact s

omit W in
theorem _root_.Refine.Serac.Proof.Joined.makesOn_holds : MakesOn := fun W aes A Al => by
  refine ⟨fun k₀ g M => ?_, fun h H => ?_⟩
  · obtain ⟨y, P, h⟩ := maker_made W A Al M
    refine ⟨y, h.holds, h.state.elim (.inr ·.2) (.inl ·.1), fun w hw => ?_, fun b => ⟨finish_fine W h b, sealed_fine W h b,
      fun k o w => (step_fine W A Al h b o w).imp fun _ a => a.1, fun r hr => ?_⟩⟩
    · rcases h.state with ⟨⟨_, e⟩, -⟩ | ⟨e, -⟩ <;> cases e.symm.trans hw
      exact h.plan.2.1
    rcases h.state with ⟨-, e⟩ | ⟨-, _, e, G⟩
    · cases e.symm.trans hr
    cases e.symm.trans hr
    refine ⟨let ⟨_, B, _⟩ := G; B.engaged, (pass_fine W G h.plan.2.2.2 h.holds.fixed.2.1 b).imp fun _ a => a.1, fun k o w => ?_⟩
    exact ⟨(round_fine W A Al G h.plan.2.2.2 o.1 b fun d => w r hr (d.imp_right fun ⟨a, b, c, e1, ⟨y', e2⟩, e3⟩ =>
      ⟨a, b, c, e1, ⟨y, y', h.holds, e2⟩, e3⟩)).imp fun _ a => a.1, hands_fine W A Al G h.plan.2.2.2 o.1 b (w r hr)⟩
  · have := hosted_hosting W H
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2, fun m => (host_fine W this m).imp fun _ a => a.1⟩

end Refine.Serac.Proof.Joined.KeyRun

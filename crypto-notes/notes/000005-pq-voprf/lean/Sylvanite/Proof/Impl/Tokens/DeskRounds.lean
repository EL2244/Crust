import Sylvanite.Proof.Impl.Tokens.DeskRealRel
import Sylvanite.Proof.Impl.Tokens.Machine
import Sylvanite.Proof.Math.Oracle.Loop
import Sylvanite.Proof.Math.Tokens.Bis
/-! A step of desk.rs asks for coins at most 17 times in a row. -/
open Aeneas Aeneas.Std sylvanite_tokens machine
namespace Sylvanite.Tok.Desk
open Impl Impl.Tok Impl.Tok.Cl Engine Impl.Tok.Shape

/-- The calls of MAC, OPRF and generator that are left, for `n` requests in a session. -/
def rank {L N A} (n : ℕ) : Client.At L N A → ℕ
  | .nonces .. => n + 1
  | .blind _ _ _ reqs => n - reqs.length
  | .finalize _ _ _ _ _ i => n - i
  | .keyCheck .. | .keyNew .. => 2
  | .keyOld .. | .keySeal .. => 1
  | _ => 0

def inwardB : Client.BAction → Bool
  | .random _ | .seal _ | .check .. | .validate .. | .load .. | .blind .. | .finalize _ => true
  | _ => false

theorem inward_eq (a : Action) : inward a = inwardB (actionV a) := by cases a <;> rfl

theorem rank_le {L N A n} (h : n ≤ 16) (a : Client.At L N A) : rank n a ≤ 17 := by
  cases a <;> simp only [rank] <;> omega

theorem step_rank {pd} (c : Client.Config (Client.lib pd)) (m a) (ev : Client.Event Tok.Bytes Tok.Bytes Tok.Bytes) (h : a.Inv c) :
    let y := Client.step c m a ev
    y.2.1.Inv c → (inwardB y.2.2.bytes → 0 < rank c.count y.2.1) ∧ (0 < rank c.count a → rank c.count y.2.1 < rank c.count a) := by
  cases a <;> simp only [Client.step, Client.orStop, Client.orRefund, Client.stop, Client.refund, Client.finish, Client.needKey,
    Client.haveKey, Client.keyGet, Client.blinded, Client.retry, Client.listed, Option.elim]
  all_goals repeat' split
  all_goals simp_all [rank, inwardB, Client.Action.bytes, Client.At.Inv]
  all_goals omega

variable {T K St Sk E : Type} {k : Kind} {I : sylvanite_core.scheme.Scheme T K St Sk E} {code : U8}

noncomputable def left (c : engine.Client K St) : ℕ := rank (cfgV c.config).count (atV c.at)

structure Fit (c : engine.Client K St) (a : Action) : Prop where
  ok : Client.ConfigOk (cfgV c.config)
  inv : (atV c.at).Inv (cfgV c.config)
  due : inward a → 0 < left c

theorem Fit.list {c : engine.Client K St} {a} (h : Fit c a) : Fit c .List := ⟨h.ok, h.inv, nofun⟩

theorem Fit.le {c : engine.Client K St} {a} (h : Fit c a) : left c ≤ 17 :=
  rank_le (by have := h.ok.batch; unfold Client.Config.count; split <;> omega) _

theorem resume_fit {c : engine.Client K St} {a} (h : Fit c a) (ev now) :
    Post (engine.resume c ev now) fun r => Fit r.2 r.1 ∧ (0 < left c → left r.2 < left c) := by
  have s : Post (engine.step c ev) fun r => Fit r.2 r.1 ∧ (0 < left c → left r.2 < left c) := by
    unfold engine.step
    refine .bind fun ⟨⟨p, b⟩, m⟩ e => ?_
    have x := step_spec c.config h.ok c.memory c.at ev h.inv
    erw [e, WP.spec_ok] at x
    obtain ⟨-, x₁, x₂, x₃⟩ := x
    have y := step_rank _ _ _ _ h.inv x₃
    simp only [uncurry, Impl.Tok.Engine.val_enter]
    rw [← x₁] at x₃ y; rw [← x₂] at y
    exact .ok ⟨⟨h.ok, x₃, fun w => y.1 (inward_eq b ▸ w)⟩, y.2⟩
  unfold engine.resume
  refine .bind fun ⟨x, c'⟩ e => .bind fun b _ => ?_
  have := s _ e
  split
  · refine .bind fun b _ => ?_
    split
    · rw [Impl.Tok.Engine.val_enter]
      exact .ok ⟨⟨this.1.ok, trivial, nofun⟩, id⟩
    · exact .ok this
  · exact .ok this

theorem begin_fit {c : engine.Client K St} {a} (h : Fit c a) (op f o t) : Post (engine.begin c op f o t) fun r => Fit r.2 r.1 := by
  have i : Post (engine.begin c op f o t) fun r => (atV r.2.at).Inv (cfgV c.config) := by
    unfold engine.begin engine.clear
    simp only [bind_tc_ok]
    refine .bind fun ⟨⟨p, a⟩, m⟩ e => ?_
    have x := start_spec c.config h.ok c.memory op f o t
    erw [e, WP.spec_ok] at x
    simp only [uncurry, Impl.Tok.Engine.val_enter]
    exact .ok (x.2.1 ▸ x.2.2.2)
  intro r e
  have b := begin_facts c op f o t r e
  exact ⟨b.2.1 ▸ h.ok, b.2.1 ▸ i r e, by simp [b.2.2.2.1]⟩

variable [sylvanite_core.Hasher]

theorem inner_fit {c : engine.Client K St} {a} (h : Fit c a) (b x now) :
    Post (engine.inner I c b x now) fun r => Fit r.2 r.1 ∧ (0 < left c → left r.2 < left c) := by
  unfold engine.inner
  refine .bind fun c' e => .bind fun ⟨g, ev⟩ _ => ?_
  have z : c'.config = c.config ∧ c'.at = c.at := by cases b <;> (obtain rfl := Result.ok_injective e; simp)
  have f : Fit { c' with engine := g } .List := ⟨z.1 ▸ h.ok, by simpa only [z.1, z.2] using h.inv, nofun⟩
  have l : left { c' with engine := g } = left c := by simp only [left, z.1, z.2]
  exact l ▸ resume_fit f ev now

omit [sylvanite_core.Hasher] in
theorem emit_fit {d : desk.Desk K St} (h : Fit d.client d.todo) : Post (desk.emit I d) fun r =>
    r.2.client = d.client ∧ Fit r.2.client r.2.todo ∧ ∀ m, r.1 = .Coins m → inward r.2.todo := by
  have p (a) : Post (desk.pass d.client.config d.clerk a) fun i => ∀ m, i ≠ .Coins m := by
    cases a <;> unfold desk.pass <;> dsimp only
    all_goals repeat' first | exact .ok nofun | refine .bind fun _ _ => ?_
  have o : Post (desk.own d.client.config d.clerk) fun i => ∀ m, i ≠ .Coins m := by
    unfold desk.own
    repeat' first | exact .ok nofun | refine .bind fun _ _ => ?_ | split | dsimp only
  unfold desk.emit
  split
  · exact .bind fun i e => .ok ⟨rfl, h.list, fun m x => (p _ i e m x).elim⟩
  split
  · exact .bind fun i e => .ok ⟨rfl, h.list, fun m x => (p _ i e m x).elim⟩
  split
  · refine .bind fun i e => .ok ⟨rfl, h, fun m x => ?_⟩
    subst x
    revert e
    unfold desk.wanted engine.coins
    cases d.todo <;> simp [inward]
  split
  · exact .ok ⟨rfl, h, nofun⟩
  · exact .bind fun i e => .ok ⟨rfl, h, fun m x => (o i e m x).elim⟩

def FitIo (r : desk.Io × desk.Desk K St) : Prop := Fit r.2.client r.2.todo ∧ ∀ m, r.1 = .Coins m → inward r.2.todo

omit [sylvanite_core.Hasher] in
theorem enter_fit {d : desk.Desk K St} {a} (h : Fit d.client a) (t) : Post (desk.enter I d a t) fun r => r.2.client = d.client ∧ FitIo r :=
  .bind fun c _ => emit_fit (d := { d with clerk := c, todo := a }) h

theorem desk_inner {d : desk.Desk K St} (h : Fit d.client d.todo) (x t) :
    Post (desk.inner I d x t) fun r => FitIo r ∧ (0 < left d.client → left r.2.client < left d.client) := by
  unfold desk.inner
  refine .bind fun ⟨a, c⟩ e => ?_
  have y := inner_fit (I := I) h _ x t _ e
  exact (enter_fit (d := { d with client := c, todo := .List }) y.1 t).mono fun r z => ⟨z.2, z.1 ▸ y.2⟩

omit [sylvanite_core.Hasher] in
theorem desk_resume {d : desk.Desk K St} (h : Fit d.client d.todo) (ev t) : Post (desk.resume I d ev t) FitIo := by
  unfold desk.resume
  refine .bind fun ⟨y, c⟩ _ => ?_
  cases y <;> unfold desk.follow <;> dsimp only
  · exact (emit_fit (d := { d with clerk := c }) h).mono fun _ z => z.2
  · refine .bind fun ⟨a, c'⟩ e => ?_
    exact (enter_fit (d := { d with clerk := c, client := c' }) (resume_fit h _ t _ e).1 t).mono fun _ z => z.2
  · exact .ok ⟨h, nofun⟩

omit [sylvanite_core.Hasher] in
theorem desk_start {d : desk.Desk K St} (h : Fit d.client d.todo) (f t) : Post (desk.start I d f t) FitIo := by
  unfold desk.start
  refine .bind fun ⟨b, c⟩ _ => ?_
  simp only [uncurry]
  split
  · refine .bind fun ⟨a, c₁⟩ e => .bind fun c₂ _ => .bind fun i _ => ?_
    exact (emit_fit (d := { d with client := c₁, clerk := { c₂ with stage := i }, todo := a }) (begin_fit h _ _ _ _ _ e)).mono fun _ z => z.2
  · exact .ok ⟨h, nofun⟩

theorem asks_le {n r} (a : Asks I n r) : ∀ x, r = .ok x → FitIo x → n ≤ left x.2.client := by
  induction a with
  | zero => exact fun _ _ _ => Nat.zero_le _
  | @succ n m d y t a ih =>
    rintro _ e g
    obtain rfl := Result.ok_injective e
    have p := g.1.due (g.2 m rfl)
    rcases n with _ | n
    · exact p
    generalize e' : desk.inner I d y t = r at a ih
    cases a
    have := desk_inner g.1 y t _ e'
    exact Nat.succ_le_of_lt ((ih _ rfl this.1).trans_lt (this.2 p))

variable [Ind.Secrets]

theorem reach_fit {d : desk.Desk K St} (h : Reach k I code d) : Fit d.client d.todo := by
  induction h with
  | opened e =>
    rw [opened_eq] at e
    split at e
    · obtain ⟨c₀, m, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨x, y, z, -⟩ := made_facts _ _ _ m
      have o := config_ok_spec c₀.config
      rw [x, z, WP.spec_ok] at o
      exact ⟨x ▸ o rfl, by rw [y.2.1]; trivial, nofun⟩
    · cases e
  | start _ e ih => exact (desk_start ih _ _ _ e).1
  | resume _ e ih => exact (desk_resume ih _ _ _ e).1
  | inner _ e ih => exact (desk_inner ih _ _ _ e).1.1

theorem rounds : Rounds k I code := by
  intro d h ev t a
  generalize e : desk.resume I d ev t = r at a
  have g := fun x (y : r = .ok x) => desk_resume (I := I) (reach_fit h) ev t x (e.trans y)
  cases a with
  | succ a => exact absurd ((asks_le (.succ a) _ rfl (g _ rfl)).trans (g _ rfl).1.le) (by decide)

theorem _root_.Sylvanite.Tok.Bis.left {Q α β} {R : Q → Type} {Φ : α → β → Prop} {c : Comp Q R α} {c'} (h : Bis Φ c c') {p : α → Prop}
    (hp : ∀ a, c.Gives a → p a) : Bis (fun a b => Φ a b ∧ p a) c c' := by
  induction h with
  | pure h => exact .pure ⟨h, hp _ rfl⟩
  | query q _ ih => exact .query q fun r => ih r fun a g => hp a ⟨r, g⟩
  | sample q _ ih => exact .sample q fun r => ih r fun a g => hp a ⟨r, g⟩

variable {Q : Type} {R : Q → Type} {M : Final.Model Q R} {b : Option ℕ} {now : U64}

omit [Ind.Secrets] in
theorem loop_eq_work {f r} (hf : f ≤ 17) (h : ¬ Asks I (f + 1) r) :
    Comp.Halts (lap (M := M) I b now) (17 - f, r) ∧ Comp.loop (lap (M := M) I b now) (17 - f, r) = work I b now f r := by
  have out {f r} (n : ∀ m d, val r ≠ some (.Coins m, d)) : Comp.Halts (lap (M := M) I b now) (17 - f, r) ∧
      Comp.loop (lap (M := M) I b now) (17 - f, r) = work I b now f r := by
    have e : lap (M := M) I b now (17 - f, r) = pure ((val r).map .inr) := by
      simp only [lap]
    have a : Comp.Halts (lap (M := M) I b now) (17 - f, r) := .intro _ fun t g => by
      rw [e] at g; revert g; cases val r <;> nofun
    refine ⟨a, ?_⟩
    rw [Comp.loop_eq a, e]; unfold work; split
    · exact (n _ _ ‹_›).elim
    · cases val r <;> rfl
  induction f generalizing r with
  | zero => exact out fun m d e => h (Impl.Tok.Engine.val_some.1 e ▸ .succ (x := none) (t := now) .zero)
  | succ f ih =>
    by_cases c : ∀ m d, val r ≠ some (.Coins m, d)
    · exact out c
    obtain ⟨m, d, e⟩ : ∃ m d, val r = some (.Coins m, d) := by simpa using c
    have k := fun x => ih (r := desk.inner I d x now) (by omega) fun a => h (Impl.Tok.Engine.val_some.1 e ▸ .succ a)
    rw [show 17 - (f + 1) = 16 - f by omega]
    rw [show 17 - f = 16 - f + 1 by omega] at k
    have a : Comp.Halts (lap (M := M) I b now) (16 - f, r) := .intro _ fun t g => by
      simp only [lap, e] at g
      split at g
      · cases g; exact (k _).1
      · obtain ⟨x, -, ⟨⟩⟩ := Comp.gives_map.1 g; exact (k _).1
    refine ⟨a, ?_⟩
    rw [Comp.loop_eq a]; unfold work
    simp only [lap, e]
    split
    · exact (k _).2
    · exact (bind_map_left ..).trans (bind_congr fun x => (k _).2)

/-- On the states of an object the loop is the loop of 17 rounds. -/
theorem Reach.loop {d : desk.Desk K St} (h : Reach k I code d) (ev) :
    Comp.loop (lap (M := M) I b now) (0, desk.resume I d ev now) = work I b now 17 (desk.resume I d ev now) :=
  (loop_eq_work le_rfl (rounds d h ev now)).2

theorem work_reach {f r o} (h : ∀ x, r = .ok x → Reach k I code x.2) (g : (work (M := M) I b now f r).Gives (some o)) :
    Reach k I code o.2 := by
  induction f generalizing r with
  | zero => unfold work at g; split at g; exacts [by omega, h _ (Impl.Tok.Engine.val_some.1 g)]
  | succ f ih =>
    unfold work at g
    split at g
    · rename_i e e'
      cases e'
      have := h _ (Impl.Tok.Engine.val_some.1 e)
      split at g
      · exact ih (fun _ y => this.inner y) g
      · obtain ⟨x, -, g⟩ := Comp.gives_bind.1 g; exact ih (fun _ y => this.inner y) g
    · exact h _ (Impl.Tok.Engine.val_some.1 g)

end Sylvanite.Tok.Desk

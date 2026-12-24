import Sylvanite.Proof.Impl.Tokens.DeskReports
import Sylvanite.Proof.Impl.Tokens.DeskFeeds
import Sylvanite.Proof.Impl.Tokens.DeskFactsSwap
import Sylvanite.Proof.Impl.Tokens.DeskRealCode
/-! With lawful files, `simulation` plays alike whichever file in date a refill gets. -/
open Aeneas Aeneas.Std sylvanite_tokens Function
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Gate Impl Impl.Tok Impl.Tok.Cl Tok.Ind Sylvanite.Ind
open Engine (completed)
open Visits (reading)

theorem Yields.diag {Q : Type} {R : Q → Type} {α} {Φ : α → Prop} {c : Comp Q R α} (h : ∀ a, Yields c a → Φ a) :
    Bis (fun a b => a = b ∧ Φ a) c c := by
  induction c with
  | pure a => exact .pure ⟨rfl, h a (.pure a)⟩
  | query q _ ih => exact .query q fun r => ih r fun a y => h a (.query r y)
  | sample p _ ih => exact .sample p fun r => ih r fun a y => h a (.sample r y)

theorem _root_.Sylvanite.Tok.Bis.map_left {Q : Type} {R : Q → Type} {α β γ} {Φ : α → β → Prop} {c : Comp Q R α} {c'} (h : Bis Φ c c') {f : α → γ}
    {Ψ : γ → β → Prop} (hf : ∀ a b, Φ a b → Ψ (f a) b) : Bis Ψ (f <$> c) c' := by
  simpa [Comp.map_def] using h.bind (f := fun a => .pure (f a)) (g := .pure) fun a b e => .pure (hf a b e)

variable {Q : Type} {R : Q → Type} {M : Model Q R} {Leak Dev : Type} {Λ : Keys.Lists} {F : Feed Λ} {l : Limits} {D P w o : ℕ} {k : Kind}
  {ok : accept.Config → Prop} {code : U8} {one : Dev} {short : Bytes → Comp Q R (Option Bytes)}

theorem ask_zero {G RG} (Y : Simulation M G RG) (s σ) :
    ideal F l D P k Y (.ask (.inl 0)) (s, σ) = pure ((s.now, s.issued), s, σ) := by
  have (m : Mem) (t) : m.later P t t = m := by simp [Mem.later]
  simp only [ideal, pass_zero, this]
  simp

theorem refill_file {c cell began u x b z σ ph o}
    (y : Yields (refill (M := M) (Leak := Leak) (Dev := Dev) k short c cell began u x b z σ ph) o) (e : o.1 = .file) :
    o.2.1 = .list ∨ o.2.1 = .idle := by
  revert e
  cases ph <;> simp only [refill] at y
  case fetch =>
    split at y
    · rw [y.of_pure]; simp [ending]
    obtain ⟨r, -, y⟩ := y.of_bind
    split at y
    · rw [y.of_pure]; simp [ending]
    obtain ⟨r, -, y⟩ := y.of_bind
    rw [y.of_pure]; split <;> simp [ending]
  case raise =>
    iterate 3 (split at y; · rw [y.of_pure]; simp [ending, refunding])
    obtain ⟨⟨r, z', σ'⟩, v, rfl⟩ := y.of_map
    dsimp only
    (repeat' split) <;> simp [ending]
  case post =>
    split at y
    · rw [y.of_pure]; simp [refunding]
    obtain ⟨r, -, rfl⟩ := y.of_map
    split <;> simp [ending]
  case mark => split at y <;> rw [y.of_pure] <;> (try split) <;> simp [ending]
  all_goals
    rw [y.of_pure]
    (repeat' split) <;> simp [ending, refunding]

instance (p : Phase) : Decidable p.fills := inferInstanceAs (Decidable (_ ≤ _))

/-- The object waits for its list, or for nothing. -/
def Waits (s : Ideal Λ) (h : ℕ) : Prop := ∀ j, s.jobs h = some j → j.phase = .list ∨ j.phase = .idle

theorem go_file {h x s σ a s' σ'} (y : Yields (ideal F l D P k (simulation l D P k ok code one short M Leak) (.go h x) (s, σ)) (a, s', σ')) :
    (a = none → s' = s) ∧ (a = some .file → Waits s' h) := by
  rcases e : s.jobs h with _ | j
  · simp only [ideal, e, Option.bind_none] at y; cases y.of_pure; simp
  rcases f : s.clients j.owner with _ | c
  · simp only [ideal, e, f, Option.bind_some, Option.map_none] at y; cases y.of_pure; simp
  simp only [ideal, e, f, Option.bind_some, Option.map_some] at y
  by_cases n₁ : j.phase = .idle ∨ 300 < x.jitter ∨ j.phase = .list ∧ ¬ F.Admits s.now x
  · rw [if_pos n₁] at y; cases y.of_pure; simp
  rw [if_neg n₁] at y
  by_cases n₂ : j.began + (if j.op = 1#u8 then 3600 else 300) < s.now.1 + x.jitter
  · rw [if_pos n₂] at y; cases y.of_pure; simp
  rw [if_neg n₂] at y
  split at y
  case h_6 =>
    obtain ⟨_, y₁, ⟨⟩⟩ := y.of_map
    obtain ⟨o, y₂, rfl⟩ := y₁.of_map
    refine ⟨nofun, fun v i u => ?_⟩
    have r := refill_file y₂ (Option.some.inj v)
    refine ((wf_fin (s := s) (P := P) (k := k) (h := h) (j := j) (c := c) (x := x)).2.1.symm.trans u |> Option.some.inj) ▸ ?_
    dsimp only
    split
    exacts [r, .inr rfl]
  case h_2 =>
    split at y
    · obtain ⟨_, -, ⟨⟩⟩ := y.of_map; simp
    · cases y.of_pure; simp
  all_goals
    have := y.of_pure
    split at this <;> cases this <;> simp

theorem start_file (j : Job) (c f u n) : (j.start P c f u n).1 ≠ .file := by
  unfold Job.start; dsimp only; (repeat' split) <;> nofun

theorem start_out {G RG} {Y : Simulation M G RG} {h f j s σ a u} (y : Yields (ideal F l D P k Y (.start h f j) (s, σ)) (a, u)) :
    (a = none → u.1 = s) ∧ a ≠ some .file := by
  have := y.of_pure
  (repeat' split at this) <;> cases this <;> simp [start_file]

/-- Settings that `simulation` admits. -/
def Proper (P : ℕ) (k : Kind) (ok : accept.Config → Prop) (c : accept.Config) : Prop :=
  ok c ∧ c.period.val = P ∧ P ≤ 2 ^ 32 ∧ k ∈ kinds ∧ kindV (completed c).kind = k

structure Lined (F : Feed Λ) (P : ℕ) (k : Kind) (ok : accept.Config → Prop) (s : Ideal Λ) : Prop where
  now : F.Reached s.now ∧ s.now.1 < 2 ^ 62
  cfg : ∀ n c, s.clients n = some c → Proper P k ok c.1
  timed : ∀ h j, s.jobs h = some j → j.phase.fills → ∃ e, e * P + 300 ≤ s.now.1 ∧ e * P ≤ j.began ∧ j.began ≤ s.now.1 + 300 ∧
    j.began + 7200 < (e + 1) * P

theorem follows_fills {p p' : Phase} {a b} (y : Follows p p' a b) (f : p'.fills) : p.fills := by
  have z : p' ≠ .idle := by rintro rfl; exact absurd f (by decide)
  rcases y with y | y
  · exact (z y).elim
  cases p
  case look | bar | read => obtain ⟨-, rfl⟩ := y; exact absurd f (by decide)
  case idle | take | clear => exact y.elim
  all_goals decide

theorem Lined.step (hP : 86400 ≤ P) {s u : Ideal Λ} {q} (x : Lined F P k ok s) (st : Step F D P k s q u)
    (ad : ∀ n c lead, q = .setup n c lead → u = s ∨ Proper P k ok c) : Lined F P k ok u := by
  cases st with
  | same => exact x
  | @setup n c lead =>
    rcases ad _ _ _ rfl with e | e
    · rw [e]; exact x
    refine ⟨x.now, fun g c z => ?_, x.timed⟩
    simp only [update_apply] at z; split at z
    · cases z; exact e
    · exact x.cfg g c z
  | @make n h op site =>
    refine ⟨x.now, x.cfg, fun g j z f => ?_⟩
    simp only [Ideal.set, update_apply] at z; split at z
    · cases z; dsimp only at f; exact absurd f (by decide)
    · exact x.timed g j z f
  | @late h _ j =>
    refine ⟨x.now, x.cfg, fun g j z f => ?_⟩
    simp only [Ideal.set, update_apply] at z; split at z
    · cases z; dsimp only at f; exact absurd f (by decide)
    · exact x.timed g j z f
  | @start h field jit j c e _ jt _ =>
    refine ⟨x.now, x.cfg, fun g i z f => ?_⟩
    simp only [Ideal.set, update_apply] at z; split at z
    swap; · exact x.timed g i z f
    cases z
    revert f
    have := c.2.lead.isLt
    unfold Job.start; dsimp only
    (repeat' split) <;> intro f <;> first | (dsimp only at f; exact absurd f (by decide)) | exact x.timed h j e f | skip
    all_goals
      rename_i du _
      replace du := not_not.1 du
      rw [add_assoc] at du
      have := due_era hP (by omega) du.1 du.2
      exact ⟨(s.now.1 + (c.2.lead + jit)) / P, this.1, by dsimp only; omega, by dsimp only [Ideal.set]; omega, by dsimp only; omega⟩
  | @go h r j c p' key e f _ fo =>
    obtain ⟨a, b, d, κ, -, g⟩ := wf_fin (s := s) (P := P) (k := k) (h := h) (j := j) (c := c) (x := r) (p' := p') (key := key)
    refine ⟨a ▸ x.now, fun n c' z => ?_, fun i j' z fl => ?_⟩
    · rw [g] at z
      obtain ⟨c'', y, rfl⟩ := Option.map_eq_some_iff.1 z
      split at y
      · cases y; exact x.cfg _ c f
      · exact x.cfg _ c'' y
    · rw [a]
      by_cases v : i = h
      · subst v; cases b.symm.trans z; exact x.timed _ j e (follows_fills fo fl)
      · rw [d i v] at z
        obtain ⟨j'', y, rfl⟩ := Option.map_eq_some_iff.1 z
        exact x.timed _ j'' y fl
  | ask y =>
    have le := pass_le (F := F) y s.now
    refine ⟨⟨x.now.1.next y, ?_⟩, fun n c z => ?_, fun h j z f => ?_⟩
    · have := x.now.2
      cases y <;> simp only [Feed.pass, Sum.elim_inl, Sum.elim_inr]
      · split <;> omega
      · exact this
    · obtain ⟨c', v, rfl⟩ := Option.map_eq_some_iff.1 z
      exact x.cfg _ c' v
    · obtain ⟨e, a⟩ := x.timed h j z f
      exact ⟨e, by dsimp only; omega⟩

theorem Waits.step {s u : Ideal Λ} {q h} (x : Waits s h) (st : Step F D P k s q u) (a : ∀ f j, q ≠ .start h f j) (b : ∀ r, q ≠ .go h r) :
    Waits u h := by
  cases st with
  | same | setup | ask => exact x
  | @make n g op site =>
    intro j z
    simp only [Ideal.set, update_apply] at z; split at z
    · cases z; exact .inr rfl
    · exact x j z
  | @late g r | @start g r =>
    intro j z
    dsimp only [Ideal.set] at z
    rw [update_of_ne (by rintro rfl; first | exact b _ rfl | exact a _ _ rfl)] at z
    exact x j z
  | @go g r j c p' key =>
    intro i z
    rw [(wf_fin (s := s) (P := P) (k := k) (h := g) (j := j) (c := c) (x := r)).2.2.1 h (by rintro rfl; exact b _ rfl)] at z
    obtain ⟨i', y, rfl⟩ := Option.map_eq_some_iff.1 z
    exact x i' y

theorem refill_list (c cell began u x b z σ) : refill (M := M) (Leak := Leak) (Dev := Dev) k short c cell began u x b z σ .list =
    pure (match listing c cell began x with
      | .ok (key, url) => (.read 4, .peek, { z with key, url }, σ)
      | .error e => (.fail e, .idle, { z with key := none }, σ)) := by
  simp only [refill, listing]
  split <;> simp_all

/-- A refill at its list step does the same with either file. -/
theorem go_other (hc : Consistent F D P k ok w o) (hl : F.Lawful w) {s : Ideal Λ} (x : Lined F P k ok s) {h} (wt : Waits s h)
    {r : Reply} {y y'} (ev : r.ev = .Bytes y) (a : F.file s.now.2 s.now.1 y ∧ InDate P w s.now.1 y)
    (a' : F.file s.now.2 s.now.1 y' ∧ InDate P w s.now.1 y') (σ) :
    ideal F l D P k (simulation l D P k ok code one short M Leak) (.go h { r with ev := .Bytes y' }) (s, σ) =
      ideal F l D P k (simulation l D P k ok code one short M Leak) (.go h r) (s, σ) := by
  rcases e : s.jobs h with _ | j
  · simp only [ideal, e, Option.bind_none]
  rcases f : s.clients j.owner with _ | c
  · simp only [ideal, e, f, Option.bind_some, Option.map_none]
  simp only [ideal, e, f, Option.bind_some, Option.map_some]
  rcases wt j e with ph | ph
  swap; · simp only [ph, true_or, if_true]
  have ad : F.Admits s.now r := by rintro z v; cases ev.symm.trans v; exact a.1
  have ad' : F.Admits s.now { r with ev := .Bytes y' } := by rintro z ⟨⟩; exact a'.1
  simp only [ad, ad', not_true, and_false, or_false]
  by_cases n₁ : j.phase = .idle ∨ 300 < r.jitter
  · simp only [if_pos n₁]
  by_cases n₂ : j.began + (if j.op = 1#u8 then 3600 else 300) < s.now.1 + r.jitter
  · simp only [if_neg n₁, if_pos n₂]
  simp only [if_neg n₁, if_neg n₂]
  obtain ⟨m, t₁, t₂, t₃, t₄⟩ := x.timed h j e (by rw [ph]; decide)
  obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := x.cfg _ _ f
  have big := hc.2.2.2.1
  have lt := x.now.2
  have le : s.now.1 ≤ j.began + 3600 := by split at n₂ <;> omega
  rw [add_mul] at t₄
  have e₁ : j.began / P = m := Nat.div_eq_of_lt_le t₂ (by rw [add_mul]; omega)
  have e₂ : s.now.1 / P = m := Nat.div_eq_of_lt_le (by omega) (by rw [add_mul]; omega)
  have d₁ := Nat.div_add_mod' j.began P
  have d₂ := Nat.div_add_mod' s.now.1 P
  rw [e₁] at d₁; rw [e₂] at d₂
  have nv : (reading j.began 0 0).val = j.began := Nat.mod_eq_of_lt (show j.began + 0 + 0 < 2 ^ 64 by omega)
  have tm {r : Reply} {y} (ev : r.ev = .Bytes y) (a : F.file s.now.2 s.now.1 y ∧ InDate P w s.now.1 y) : F.Timely D c.1 s.now j.began r := by
    refine ⟨le, by omega, by rw [c₂]; omega, by omega, y, ev, a.1, ?_⟩
    have pv : (completed c.1).period.val = P := (completed_eq c.1).1 ▸ c₂
    obtain ⟨b, p, q⟩ := dates (completed c.1) (reading j.began 0 0) y (by omega) (by rw [nv, pv]; omega)
    rw [p, if_pos (q.2 ?_)]
    rw [nv, pv, (completed_eq c.1).2, hc.2.2.2.2 _ c₁]
    have := a.2
    unfold InDate at this ⊢
    rwa [show j.began - j.began % P = s.now.1 - s.now.1 % P by omega]
  have := alike_of hc hl _ _ x.now.1 .refl c.1 c₁ c₂ c₃ c₄ c₅ j.cell j.cell _ _ _ _ rfl (tm (r := { r with ev := .Bytes y' }) rfl a') (tm ev a)
  simp only [ph, simulation, refill_list, this]

theorem carried_eq (hc : Consistent F D P k ok w o) (hl : F.Lawful w) {α} (A : M.Adv _ _ α) :
    (simulation l D P k ok code one short M Leak).play F l D P k (carried P F w A) =
      (simulation l D P k ok code one short M Leak).play F l D P k A := by
  set Y := simulation l D P k ok code one short M Leak
  have hP := hc.2.2.2.1
  simp only [Simulation.play, carried, wrap_map, wrap_wrap, Functor.map_map]
  refine ((Bis.wrap (fun (x : (ℕ → Bool) × Ideal Λ × Y.σ) (y : Ideal Λ × Y.σ) => x.2 = y ∧ Lined F P k ok y.1 ∧ ∀ h, x.1 h → Waits y.1 h) ?_ A
    (s := (fun _ => false, _)) ⟨rfl, ⟨⟨.init, by simp⟩, fun _ _ e => (by cases e), fun _ _ e => by cases e⟩, nofun⟩).map fun _ _ e => e.1).eq
  rintro q ⟨z, _⟩ ⟨s, σ⟩ ⟨rfl, x, wt⟩
  dsimp only at x wt
  have held {a u} (y : Yields (ideal F l D P k Y q (s, σ)) (a, u)) : Step F D P k s q u.1 ∧ Lined F P k ok u.1 := by
    have st := Moves.step (s := (s, σ)) ⟨a, y⟩
    refine ⟨st, x.step hP st ?_⟩
    rintro n c lead rfl
    have := y.of_pure
    simp only [Y, simulation] at this
    (repeat' split at this) <;> cases this <;> first | exact .inl rfl | contradiction | skip
    rename_i g _
    obtain ⟨p, q, -⟩ := Visits.admitted_cfg g.2.1
    obtain ⟨b, e, v⟩ := Un.val_of_spec (roomy_spec c)
    have := v.1 (Option.some.inj (e.symm.trans g.2.2))
    have pe := g.1.2.2.2.2.2
    exact .inr ⟨g.1.2.2.1, pe, by omega, q ▸ p.kind, q⟩
  have noted {h a u} (v : a = none → u = s) (v' : a = some Out.file → Waits u h) (o : ∀ g, g ≠ h → Waits s g → Waits u g) g
      (e : Option.elim a z (fun o => update z h (o matches .file)) g = true) : Waits u g := by
    rcases a with _ | a
    · exact v rfl ▸ wt g e
    simp only [Option.elim, update_apply] at e
    split at e
    · subst g; exact v' (by cases a <;> simp_all)
    · exact o g ‹_› (wt g e)
  cases q
  case start h field jit =>
    simp only [carry, wrap_map, wrap_call, Functor.map_map]
    refine (Yields.diag (Φ := fun o => Lined F P k ok o.2.1 ∧ ∀ g, Option.elim o.1 z (fun o => update z h (o matches .file)) g = true → Waits o.2.1 g)
      fun ⟨a, u⟩ y => ⟨(held y).2, noted (start_out y).1 (fun e => ((start_out y).2 e).elim) fun g n v =>
        v.step (held y).1 (by simp [n.symm]) nofun⟩).map_left ?_
    rintro _ _ ⟨rfl, v⟩
    exact ⟨rfl, rfl, v⟩
  case go h r =>
    simp only [carry, wrap_bind, wrap_map, wrap_call, Functor.map_map, ask_zero, pure_bind]
    have (r' : Reply) (e : r' = r ∨ ∃ y y', r.ev = .Bytes y ∧ r' = { r with ev := .Bytes y' } ∧ z h ∧
        (F.file s.now.2 s.now.1 y ∧ InDate P w s.now.1 y) ∧ F.file s.now.2 s.now.1 y' ∧ InDate P w s.now.1 y') :
        ideal F l D P k Y (.go h r') (s, σ) = ideal F l D P k Y (.go h r) (s, σ) := by
      obtain rfl | ⟨y, y', e, rfl, g⟩ := e
      exacts [rfl, go_other hc hl x (wt h g.1) e g.2.1 g.2.2 σ]
    rw [this _ (by (repeat' split) <;> first | exact .inl rfl | exact .inr ⟨_, _, ‹_›, rfl, ‹_›⟩)]
    refine (Yields.diag (Φ := fun o => Lined F P k ok o.2.1 ∧ ∀ g, Option.elim o.1 z (fun o => update z h (o matches .file)) g = true → Waits o.2.1 g)
      fun ⟨a, u⟩ y => ⟨(held y).2, noted (go_file y).1 (go_file y).2 fun g n v => v.step (held y).1 nofun (by simp [n.symm])⟩).map_left ?_
    rintro _ _ ⟨rfl, v⟩
    exact ⟨rfl, rfl, v⟩
  all_goals
    simp only [carry, wrap_map, wrap_call, Functor.map_map]
    refine (Yields.diag (Φ := fun o => Lined F P k ok o.2.1 ∧ ∀ g, z g = true → Waits o.2.1 g)
      fun ⟨a, u⟩ y => ⟨(held y).2, fun g v => (wt g v).step (held y).1 nofun nofun⟩).map_left ?_
    rintro _ _ ⟨rfl, v⟩
    exact ⟨rfl, rfl, v⟩

end Sylvanite.Tok.Desk

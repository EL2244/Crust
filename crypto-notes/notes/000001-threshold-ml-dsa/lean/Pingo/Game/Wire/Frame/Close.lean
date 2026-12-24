import Pingo.Game.Wire.Frame.Alters
import Pingo.Game.Wire.Logic
import Pingo.Game.Wire.Tables.Moves

/-! # Pingo: the end of a move, from one change -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation Pingo.Ledger
variable {Γ : Family} {X : Ctx Γ} {V : Touch Γ → Prop} {s t : Mir Γ} {L L' : Rec Γ} {h h' : Ghost Γ} {c : Config (scheme Γ)}
  {i : Party Γ} {n : ℕ}

/-- All touched calls and entries of the ghost name the place `j` of `pid`, which run `n` of party `i` owns. -/
theorem For.of_owned {pid j} (o : Owned t h' i n pid j)
    (call : ∀ x, V (.call x) → ∀ y ∈ Ledger.about t.ledger x, y = (pid, j) :=
      by intro x v; cases x <;> first | (simp at v; done) | (intro _ e; cases e; done) | (revert v; simp [Ledger.about]))
    (desk : ∀ i' n', V (.desk i' n') → i' = i ∧ n' = n := by simp)
    (ghost : ∀ p l, V (.held p l) ∨ V (.ready p l) → (p, l) = (pid, j) := by simp) : For V t h' i n :=
  ⟨desk, fun x v y e => by cases call x v y e; exact o, fun p l v => by cases ghost p l (.inl v); exact o,
    fun p l v => by cases ghost p l (.inr v); exact o⟩
/-- The other runs after a change for run `n` of party `i`. -/
theorem Change.others {g C p part} (ch : Change C V s L h t L' h') (f : For V t h' i n) (D : Desks g C s L h) (m : Match C s p part c)
    (i' n' r') (ne : (i', n') ≠ (i, n)) (e : (s.book.desk i').pool n' = some r') :
    StageOk g t L' h' n' r'.L r'.j r'.stage ∧ VaultOk t (some r') ((c.state i').vault n') := by
  obtain ⟨a₁, a₂, -, -, a₅⟩ := D.pool i' n' r' e
  have k pid (p : pidOf r'.stage = some pid) (o : Owned t h' i n pid r'.j) : False :=
    ne (Prod.ext_iff.2 (Owned.unique (Owned.frame ⟨(a₅.owned p).1, _, (a₅.owned p).2, a₂⟩ ch) o))
  exact ⟨a₅.frame ch fun pid p => ⟨fun x v e => k pid p (f.call x v _ e), fun v => k pid p (f.held _ _ v),
    fun v => k pid p (f.ready _ _ v)⟩, (e ▸ (m.state i' a₁).2.2.2 n').frame ch fun y q pid p x v z => by
      cases q; exact k pid p (f.call x v _ z)⟩
theorem Change.desk {C} (ch : Change C V s L h t L' h') (nd : ∀ i n, ¬ V (.desk i n) := by simp) : t.book.desk = s.book.desk :=
  funext fun _ => desk_ext (fun _ => (ch.pool ..).resolve_right (nd _ _)) fun _ => (ch.approved ..).resolve_right fun v => nd _ _ v.2

namespace Ctx.Fine
variable (F : X.Fine c s L)
include F
/-- A move that is no step of an honest party. -/
theorem still (D : Desks X.g X.C s L h) (ch : Change X.C V s L h t L' h') (fine : ¬ t.truth.bad) (tabs : Tabs X.g X.C X.p.key t L')
    (shut : Shut X.C t) (names : Names X.g X.C X.p.key t L' h')
    (off : (∀ x, V (.call x) → Ledger.about t.ledger x = none) ∧ (∀ i n, ¬ V (.desk i n)) ∧
      ∀ pid j, ¬ V (.held pid j) ∧ ¬ V (.ready pid j) :=
      by refine ⟨fun x v => ?_, by simp, by simp⟩; cases x <;> first | (simp at v; done) | rfl) :
    X.Fine { c with shared := ⟨t.truth.tapes, t.truth.fair, t.book.started, t.book.passed⟩ } t L' :=
  ⟨fine, tabs, shut, ⟨h', names, D.still ch off⟩, F.same.still ch ⟨off.1, off.2.1⟩⟩
/-- A step, where the change ends with the new desk `d`. -/
theorem finish {x out d v w} (D : Desks X.g X.C s L h) (hi : i ∉ X.C) (ch : Change X.C V s L h (t.stepped i n x d) L' h')
    (f : For V (t.stepped i n x d) h' i n) (fine : ¬ t.truth.bad) (tabs : Tabs X.g X.C X.p.key t L') (shut : Shut X.C t)
    (names : Names X.g X.C X.p.key (t.stepped i n x d) L' h') (begun : t.book.begun i n ↔ s.book.begun i n)
    (own : ∀ r, d.pool n = some r → r.L.S r.j = i ∧ (s.book.begun i n ∨ x.isLeft) ∧ 0 < r.L.blocks.val * r.L.size ∧
      StageOk X.g (t.stepped i n x d) L' h' n r.L r.j r.stage)
    (vault : VaultOk (t.stepped i n x d) (d.pool n) v)
    (approved : ∀ r, d.approved n = some r → (s.book.desk i).approved n = some r ∨
      r.2.1.length < 256 ∧ x = .inl (.sign ⟨holding X.p, r.1, r.2, none⟩))
    (shared : w = ⟨t.truth.tapes, t.truth.fair, t.book.started, t.book.passed⟩) :
    X.Fine (stepped c i n x out d v w) (t.stepped i n x d) L' := by
  have e : (t.stepped i n x d).book.desk i = d := update_self ..
  have b : (t.stepped i n x d).book.begun i n ↔ s.book.begun i n ∨ x.isLeft := by simp [Mir.stepped, begun]
  refine ⟨fine, tabs.alike rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl, shut, ⟨h', names, D.frame ch f
    (fun r q => let ⟨a₁, a₂, a₃, a₄⟩ := own r (e ▸ q); ⟨hi, a₁, b.2 a₂, a₃, a₄⟩) fun r q =>
      (approved r (e ▸ q)).imp_right fun a => ⟨b.2 (.inr (by rw [a.2]; rfl)), a.1⟩⟩, ?_⟩
  have := F.same.step (x := x) (out := out) (v := v) D ch f hi (by rwa [e]) b fun r q => (approved r (e ▸ q)).imp_right (·.2)
  rw [e] at this; subst shared; exact this
/-- A step on a message, where `t` is the mirror before the run takes its new stage `u`. -/
theorem after {r} {y : In Γ} {out u v w} (D : Desks X.g X.C s L h) (hr : (s.book.desk i).pool n = some r)
    (ch : Change X.C V s L h t L' h') (f : For V t h' i n) (fine : ¬ t.truth.bad) (tabs : Tabs X.g X.C X.p.key t L')
    (shut : Shut X.C t) (names : Names X.g X.C X.p.key (t.stepped i n (.inr y) ((s.book.desk i).after n r.L r.j u)) L' h')
    (fresh : ∀ x, u ≠ .named x) (own : StageOk X.g t L' h' n r.L r.j u) (vault : VaultOk t (some ⟨r.L, r.j, u⟩) v)
    (shared : w = ⟨t.truth.tapes, t.truth.fair, t.book.started, t.book.passed⟩) (nd : ∀ i n, ¬ V (.desk i n) := by simp) :
    X.Fine (stepped c i n (.inr y) out ((s.book.desk i).after n r.L r.j u) v w)
      (t.stepped i n (.inr y) ((s.book.desk i).after n r.L r.j u)) L' := by
  have c₂ : Change X.C (· = .desk i n) t L' h' (t.stepped i n (.inr y) ((s.book.desk i).after n r.L r.j u)) L' h' := by
    rw [← ch.desk nd]; exact .restage ch.lawful i n _ _ u _ rfl fun x e => (fresh x e).elim
  have e : ((s.book.desk i).after n r.L r.j u).pool n = some ⟨r.L, r.j, u⟩ := update_self ..
  obtain ⟨a₁, a₂, a₃, a₄, -⟩ := D.pool i n r hr
  refine F.finish (V := fun z => V z ∨ z = .desk i n) D a₁ ((ch.mono fun _ => .inl).trans (c₂.mono fun _ => .inr))
    ⟨fun i' n' v => v.elim (f.desk _ _) fun e => by cases e; exact ⟨rfl, rfl⟩, fun x v => f.call x (by simpa using v),
      fun p l v => f.held p l (by simpa using v), fun p l v => f.ready p l (by simpa using v)⟩ fine tabs shut names
    ⟨fun _ => a₃, (ch.begun ..).1⟩ (fun r' q => ?_) (e ▸ vault.frame c₂) (fun _ => .inl) shared
  cases e.symm.trans q
  exact ⟨a₂, .inl a₃, a₄, own.frame c₂⟩
end Ctx.Fine
/-- The names after a run takes a stage past step 1. -/
theorem Names.restaged (N : Names X.g X.C X.p.key t L h) {d : Desk Γ} (e : d = t.book.desk i) (x Y j) {u} (fresh : ∀ x, u ≠ .named x) :
    Names X.g X.C X.p.key (t.stepped i n x (d.after n Y j u)) L h := by
  subst e; exact N.frame (V := (· = .desk i n)) (.restage N.lawful i n Y j u _ rfl fun x e => (fresh x e).elim)
end Pingo.Game

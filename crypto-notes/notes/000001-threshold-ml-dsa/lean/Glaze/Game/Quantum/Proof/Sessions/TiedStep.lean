import Glaze.Game.Quantum.Proof.Sessions.TiedSide
import Glaze.Game.Quantum.Proof.Sessions.TiedStays
import Glaze.Game.Quantum.Proof.Sessions.TiedFrame
/-! # Steps, commands, oracle calls and corruptions keep the invariant -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Pairing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Sess (ruling tabled watched Runs)
variable {Γ : Setting}
variable {U : Finset (Party Γ.ρ)} {α : Type}

theorem runs_mine (z : Mine Γ) : Runs NoStep (fun _ => True) (mine z) := Runs.call trivial
theorem runs_theirs (z : Ora Γ) : Runs NoStep (fun _ => True) (theirs z) := Runs.call trivial
theorem runs_fetch (id b) (i : Party Γ.ρ) (sd) : Runs NoStep (fun _ => True) (fetch id b i sd) :=
  (runs_theirs _).bind fun _ _ => Runs.bind (Runs.each (P := fun _ _ => True) fun _ => runs_theirs _) fun _ _ => Runs.pure trivial
theorem runs_read (N : Notes Γ) (z : Ora Γ) : Runs NoStep (fun _ => True) (N.read z) := by
  cases z with
  | padCommit => exact Runs.elim (fun _ => runs_mine _) fun _ _ => trivial
  | cellPad =>
    rw [Notes.read]; exact Runs.elim (fun _ => (runs_mine _).bind fun _ _ => Runs.map (runs_mine _)) fun _ _ => Runs.pure trivial
  | content | mask => exact runs_mine _
theorem runs_members (S : Finset (Party Γ.ρ)) (d : α) {f : Party Γ.ρ → Below Γ α} (h : ∀ l, Runs NoStep (fun _ => True) (f l)) :
    Runs NoStep (fun _ => True) (forMembers S d f) :=
  (Runs.each (P := fun _ _ => True) fun l => Runs.ite (fun _ => h l) fun _ => Runs.pure trivial).mono (fun _ h => h) fun _ _ => trivial
theorem runs_masks (S : Finset (Party Γ.ρ)) (i) {f : Party Γ.ρ → Below Γ Response} (h : ∀ l, Runs NoStep (fun _ => True) (f l)) :
    Runs NoStep (fun _ => True) (masks f S i) := (runs_members _ _ h).bind fun _ _ => trivial
theorem runs_follow (N : Notes Γ) (i run x y) : Runs NoStep (fun _ => True) (N.follow i run x y) := by
  refine Runs.map (Runs.via (fun z _ => ?_) (Runs.all _))
  cases z with
  | hash => exact Runs.call trivial
  | ora => exact runs_read ..
  | tag => exact Runs.map (Runs.call trivial)
  | _ => trivial
/-- The pool that an input joins, and the block that an input and a reply answer. -/
def joinOf : In Γ → Option (B32 × ℕ) | .join id _ B => some (id, B) | _ => none
def answerOf : In Γ → Option (B32 × ℕ) | .answer id b => some (id, b) | _ => none
def sends : Said Γ → Bool | .response _ => true | _ => false
/-- The input that is sent on joins and answers as the first one. An input that is not sent on does neither. -/
def Passed (x : In Γ) : Option (In Γ) → Prop
  | some x' => joinOf x' = joinOf x ∧ answerOf x' = answerOf x
  | none => joinOf x = none ∧ answerOf x = none
theorem runs_before (N : Notes Γ) (i run x) : Runs NoStep (fun r => r.2.ledger = N.ledger ∧ Passed x r.1) (N.before U i run x) := by
  cases x with
  | reveal id b cms sums =>
    simp only [Notes.before]
    split
    · refine Runs.ite (fun _ => Runs.map ((Runs.foldlM (P := fun r => r.2.2.ledger = N.ledger) ?_ rfl).mono (fun _ h => h)
        fun _ h => ⟨h, rfl, rfl⟩)) fun _ => ⟨rfl, rfl, rfl⟩
      rintro ⟨c, z, s⟩ l h
      refine Runs.ite (fun _ => Runs.bind (P := fun r => r.2.ledger = N.ledger) ?_ fun _ h' => (runs_mine _).bind fun _ _ => Runs.pure h') fun _ => h
      exact Runs.elim (fun _ => Runs.map ((runs_fetch ..).mono (fun _ h => h) fun _ _ => h)) fun _ _ => h
    · exact ⟨rfl, rfl, rfl⟩
  | score id b seeds =>
    simp only [Notes.before]
    split
    · refine Runs.bind (runs_members _ _ fun l => runs_read N (.padCommit id l b (seeds l))) fun _ _ => Runs.pure (And.intro rfl ?_)
      dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  | answer id b =>
    simp only [Notes.before]
    split
    · refine Runs.bind (runs_members _ _ fun _ => Runs.elim (fun _ => Runs.pure trivial) fun _ _ => ?_) fun _ _ => ⟨rfl, rfl, rfl⟩
      exact Runs.call trivial
    · exact ⟨rfl, rfl, rfl⟩
  | _ => exact ⟨rfl, rfl, rfl⟩
theorem runs_after (N : Notes Γ) (i run x x' y) :
    Runs NoStep (fun r => r.2.ledger = N.ledger ∧ r.2.key = N.key ∧ sends r.1 = sends y) (N.after U i run x x' y) := by
  unfold Notes.after
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · exact (runs_fetch ..).bind fun _ _ => Runs.bind (P := fun _ => True) ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩ fun _ _ =>
        (runs_mine _).bind fun _ _ => (runs_theirs _).bind fun _ _ => ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · exact (runs_masks _ _ fun _ => runs_theirs _).bind fun _ _ => (runs_masks _ _ fun _ => runs_mine _).bind fun _ _ => ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
/-- An input that is not sent on leaves the notes as they were. -/
theorem before_none (N : Notes Γ) (i run x) : Runs (fun _ => True) (fun r => r.1 = none → r.2 = N) (N.before U i run x) := by
  cases x with
  | reveal id b cms sums =>
    simp only [Notes.before]
    split
    · exact Runs.ite (fun _ => Runs.map ((Runs.all _).mono (fun _ h => h) fun _ _ => nofun)) fun _ _ => rfl
    · exact fun _ => rfl
  | score | answer =>
    simp only [Notes.before]
    split
    · exact (Runs.all _).bind fun _ _ _ => rfl
    · exact fun _ => rfl
  | _ => exact fun _ => rfl

/-! ## Logs -/
variable {w w' : Log (scheme Γ)} {i : Party Γ.ρ} {run : ℕ}
theorem joins_add (x y) : joins (w.add (.step i run (.inr x) y [])) = (joinOf x).elim (joins w) (insert · (joins w)) := by
  cases x <;> first | rfl | simp [joins, Log.add, joinOf]
theorem answers_add (x y) : answers (w.add (.step i run (.inr x) y [])) =
    if sends y then (answerOf x).elim (answers w) (insert · (answers w)) else answers w := by
  cases x <;> cases y <;> first | rfl | simp [answers, Log.add, answerOf, sends]
theorem started_add (x y j r t) : (w.add (.step i run (.inr x) y [])).Started j r t ↔ w.Started j r t := by
  simp [Log.Started, Log.add]
theorem allows_eq (Qa Qs x) : (model Γ Qa Qs).allows w i run (.inr x) ↔ (∀ p ∈ joinOf x, ∑ p ∈ insert p (joins w), p.2 * Γ.ρ.K ≤ Qa) ∧
    ∀ p ∈ answerOf x, #(insert p (answers w)) ≤ Qs := by
  cases x <;> simp [model, joinOf, answerOf]
theorem Logs.allows (h : Logs w w') {x x'} (e : Passed x (some x')) (Qa Qs) :
    (model Γ Qa Qs).allows w i run (.inr x) ↔ (model Γ Qa Qs).allows w' i run (.inr x') := by
  rw [allows_eq, allows_eq, e.1, e.2, h.joins, h.answers]
theorem Logs.step (h : Logs w w') {x x' y y'} (e : Passed x (some x')) (e' : sends y = sends y') :
    Logs (w.add (.step i run (.inr x) y [])) (w'.add (.step i run (.inr x') y' [])) :=
  ⟨fun j r t => by rw [started_add, started_add, h.started], by rw [joins_add, joins_add, e.1, h.joins],
    by rw [answers_add, answers_add, e.2, e', h.answers]⟩
theorem Logs.alone (h : Logs w w') {x y} (e : Passed x none) : Logs (w.add (.step i run (.inr x) y [])) w' :=
  ⟨fun j r t => by rw [started_add, h.started], by rw [joins_add, e.1]; exact h.joins,
    by rw [answers_add, e.2]; split_ifs <;> exact h.answers⟩
theorem Logs.command (h : Logs w w') (t y) : Logs (w.add (.step i run (.inl t) y [])) (w'.add (.step i run (.inl t) y [])) := by
  refine ⟨fun j r t' => ?_, h.joins, h.answers⟩
  have := h.started j r t'
  simp only [Log.Started, Log.add, List.mem_cons, exists_or] at this ⊢
  rw [this]

/-! ## Moves -/
variable (F : Ctx Γ)
/-- A step under the control layer, over any host. -/
theorem ruled_step {σ : Type} (h : (y : Sess.Inner Γ) → σ → PMF (y.Ans × σ)) (i run x) (t : Sess.Top Γ) (u : σ) :
    under h (ruling F.U F.Qa F.Qs F.k) (.step i run x) (t, u) =
    if i ∉ F.U.1 ∧ (model Γ F.Qa F.Qs).allows t.1 i run x ∧ (x.isLeft → ∀ c, ¬ t.1.Started i run c) then
      (lawWith (fun y => h (.act i y)) (control F.k i run x (t.2 i)) u).map fun r =>
        (some (r.1.1, []), (t.1.add (.step i run x r.1.1 []), update t.2 i r.1.2), r.2)
    else .pure (none, t, u) := by
  simp only [under, ruling]
  split_ifs
  · rw [lawWith_map, lawWith_via, PMF.map_comp]; simp only [lawWith_call]; rfl
  · rw [lawWith_pure, PMF.pure_map]
theorem below_step (i run x) (u : Sess.Top Γ × RSt Γ) :
    lawWith (below F) (down (.step i run x)) u = under (rightIn F) (ruling F.U F.Qa F.Qs F.k) (.step i run x) u := lawWith_call ..
theorem below_stopped (p : Below Γ α) {t : Sess.Top Γ} {v : RSt Γ} (h : v.1.2.stop ≠ none) :
    ∀ r ∈ (lawWith (below F) p (t, v)).support, r.2.2.1.2.stop ≠ none :=
  lawWith_inv (Inv := fun u : Sess.Top Γ × RSt Γ => u.2.1.2.stop ≠ none) (stop_below F) p h
/-- The ledger that the translator finds. -/
theorem below_follow (N : Notes Γ) (i run x y) (t : Sess.Top Γ) (v : RSt Γ) : ∀ r ∈ (lawWith (below F) (N.follow i run x y) (t, v)).support,
    ∃ e ∈ (fixed (echoed F N v.1.1.pools y) (control N.key i run x (N.ledger i))).support,
      r = ({ N with ledger := update N.ledger i e.2 }, t, v) := by
  intro r hr
  rw [below_run F (runs_follow N i run x y), side_follow, PMF.map_comp, PMF.mem_support_map_iff] at hr
  obtain ⟨e, he, rfl⟩ := hr
  exact ⟨e, he, rfl⟩
theorem keeps_step {x : In Γ} (h : StepOk F x) (i run) : Keeps F (.step i run (.inr x)) := by
  rintro ⟨t, u⟩ ⟨N, t', v⟩ ⟨hl, he, hg⟩
  dsimp only at hl he hg
  refine Sess.coupled_map_right ?_
  rw [translating, lawWith_seq, below_run F (runs_before N i run x), PMF.bind_map]
  refine Sess.coupled_draw_right _ fun r hr => ?_
  obtain ⟨hN, sh⟩ := (runs_before N i run x).result r hr
  have hn := (before_none N i run x).result r hr
  rcases h N t'.2 u v i run hg r hr with st | ok
  · exact Sess.coupled_of_supports fun a _ b hb => .inl (.inr (below_stopped F _ st b hb))
  obtain ⟨⟨_ | x', N₁⟩, v₁⟩ := r
  · obtain rfl : N₁ = N := hn rfl
    rw [leftMove, ruled_step, if_pos ⟨ok.1, (allows_eq ..).2 ⟨by simp [sh.1], by simp [sh.2]⟩, nofun⟩]
    refine Sess.coupled_of_supports fun a ha b hb => ?_
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hb
    rcases ok.2 y (he ▸ hy) with bad | ⟨e, g⟩
    · exact .inl (.inl bad)
    · refine .inr ⟨by rw [e], hl.alone sh, ?_, g⟩
      dsimp only; rw [e, he, update_eq_self]
  dsimp only at hN sh ok
  simp only [comp_apply]
  rw [lawWith_seq, below_step, leftMove, ruled_step, ruled_step]
  by_cases c : i ∉ F.U.1 ∧ (model Γ F.Qa F.Qs).allows t.1 i run (.inr x)
  · rw [if_pos ⟨c.1, c.2, nofun⟩, if_pos ⟨c.1, (hl.allows sh ..).1 c.2, nofun⟩, PMF.bind_map, PMF.map]
    refine Sess.coupled_bind (by simpa only [he] using ok.2 c.1) fun y y' e => Sess.coupled_of_supports fun a ha b hb => ?_
    obtain rfl := (PMF.mem_support_pure_iff ..).1 ha
    rcases e with (bad | st) | cl
    · exact .inl (.inl bad)
    · exact .inl (.inr (below_stopped F _ st b hb))
    simp only [comp_apply] at hb
    obtain ⟨z, hz, hb⟩ := mem_lawWith_seq.1 hb
    rw [below_run F (runs_after N₁ i run x x' y'.1.1), PMF.mem_support_map_iff] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨h1, h2, h3⟩ := (runs_after N₁ i run x x' y'.1.1).result w hw
    rcases cl w hw with st | ⟨e, fo, g⟩
    · exact .inl (.inr (below_stopped F _ st b hb))
    obtain ⟨f, hf, rfl⟩ := mem_lawWith_map.1 hb
    obtain ⟨q, hq, rfl⟩ := below_follow F _ _ _ _ _ _ _ f hf
    have hk : w.1.2.key = F.k := g.key
    rw [hk, h1, e] at hq
    refine .inr ⟨by dsimp only; rw [e], hl.step sh (by rw [← e, h3]), ?_, ?_⟩
    · dsimp only; rw [fo q hq, h1, hN, he]
    · dsimp only; rw [fo q hq, h1]; exact g
  · have c' : ¬ (i ∉ F.U.1 ∧ (model Γ F.Qa F.Qs).allows t'.1 i run (.inr x')) := fun e => c ⟨e.1, (hl.allows sh ..).2 e.2⟩
    rw [if_neg fun e => c ⟨e.1, e.2.1⟩, if_neg fun e => c' ⟨e.1, e.2.1⟩, PMF.pure_bind]
    refine Coupled.pure (.inr ⟨rfl, hl, hN.trans he, ok.1 ?_⟩)
    by_contra n
    refine c ⟨fun e => n (.inl e), ?_⟩
    cases x <;> first | trivial | exact absurd (.inr rfl) n
/-- A command calls nothing. -/
theorem control_command (k : Public) (i : Party Γ.ρ) (run : ℕ) (c : Command (types Γ)) : ∃ y : Said Γ, ∃ f : (ℕ → Option Bytes) → ℕ → Option Bytes,
    ∀ l : Ledger Γ, control k i run (.inl c) l = pure (y, { l with approved := f l.approved }) := by
  cases c with
  | sign r =>
    by_cases e : r.share = holding k
    · exact ⟨.done, fun a => update a run (some r.msg), fun l => by simp only [control, if_pos e]⟩
    · exact ⟨.refused, id, fun l => by simp only [control, if_neg e]; rfl⟩
  | _ => exact ⟨.refused, id, fun _ => rfl⟩
theorem keeps_command (i run c) : Keeps F (.step i run (.inl c)) := by
  rintro ⟨t, u⟩ ⟨N, t', v⟩ ⟨hl, he, hg⟩
  dsimp only at hl he hg
  obtain ⟨y, f, e⟩ := control_command F.k i run c
  refine Sess.coupled_map_right ?_
  rw [translating, lawWith_seq, below_step, leftMove, ruled_step, ruled_step]
  simp only [e, lawWith_pure, PMF.pure_map, ← hl.started]
  by_cases a : i ∉ F.U.1 ∧ ∀ c, ¬ t.1.Started i run c
  · rw [if_pos ⟨a.1, trivial, fun _ => a.2⟩, if_pos ⟨a.1, trivial, fun _ => a.2⟩, PMF.pure_bind]
    refine Sess.coupled_of_supports fun a ha b hb => ?_
    obtain rfl := (PMF.mem_support_pure_iff ..).1 ha
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hb
    obtain ⟨q, hq, rfl⟩ := below_follow F _ _ _ _ _ _ _ z hz
    rw [hg.key, e] at hq
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hq
    have L := hg.ledger i
    exact .inr ⟨rfl, hl.command .., by dsimp only; rw [he], hg.reled ⟨congrArg f L.approved, L.absent, L.held⟩ (hg.backed i)⟩
  · rw [if_neg fun e => a ⟨e.1, e.2.2 rfl⟩, if_neg fun e => a ⟨e.1, e.2.2 rfl⟩, PMF.pure_bind]
    exact Coupled.pure (.inr ⟨rfl, hl, he, hg⟩)
theorem keeps_oracle (x) : Keeps F (.oracle x) := by
  rintro ⟨t, u⟩ ⟨N, t', v⟩ h
  rcases x with x | z
  · have e : lawWith (below F) (down (.oracle (.inl x))) (t', v) = .pure (F.g x, t', v) := by
      rw [below_run F (p := down (.oracle (.inl x))) (P := fun _ => True) ⟨trivial, fun _ => trivial⟩, side_hash, PMF.pure_map]
    simp only [leftMove, rightMove, under, ruling, translating, lawWith_map, lawWith_call, leftIn_hash, e, PMF.pure_map]
    exact Coupled.pure (.inr ⟨rfl, h⟩)
  · simp only [leftMove, rightMove, under, ruling, translating, lawWith_map, lawWith_call, leftIn_ora, below_run F (runs_read N z),
      side_read, PMF.pure_map]
    exact Coupled.pure (.inr ⟨congrArg (rd F · z) h.2.2.under_eq, h⟩)
theorem keeps_corrupt (i) : Keeps F (.corrupt i) := by
  rintro ⟨t, u⟩ ⟨N, t', v⟩ h
  have e : lawWith (below F) (down (.corrupt i)) (t', v) = .pure (none, t', v) := by
    rw [below_run F (p := down (.corrupt i)) (P := fun _ => True) ⟨trivial, fun _ => trivial⟩]
    exact (congrArg _ (lawWith_call ..)).trans (PMF.pure_map ..)
  simp only [leftMove, rightMove, under, ruling, translating, lawWith_map, lawWith_pure, e, PMF.pure_map]
  exact Coupled.pure (.inr ⟨rfl, h⟩)

end Glaze.Game.Quantum.Sessions.Pairing

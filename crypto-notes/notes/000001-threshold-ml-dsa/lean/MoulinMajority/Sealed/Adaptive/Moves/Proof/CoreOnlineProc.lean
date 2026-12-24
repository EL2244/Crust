import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreOnlineFeed
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreGive
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreOnline
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted lastOf Loaded Heard' Plain lockAt scriptOf
  phase_stage phase_nil phase_fixed phase_echo phase_end commons_length commons_cons suffix_cons_of online_honest echoIn Passes' Kin formed_quiet shape formed_eq face_echo back_said)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (Awaits online_none online_some)
variable {w : Both W} {m : ℕ} {i : Party G} {run p k : ℕ} {xs : Party G → Vals} {tags : Party G → Mac}

/-- The share as a batch reads it. -/
abbrev sharesOf (i : Party G) (a : Seat G) : Shares G := (keyIn a.proc.t).toList.map (i, ·, a.share)
theorem take_online (a : Seat G) (armed) : a.take W i armed (.layer (.online k xs tags)) = if isBatch a.proc.t then
    Option.map (fun y => (y.1, { a with proc := y.2 }, none)) <$> old a.ring (a.proc.take i (formOf W) (sharesOf i a) armed (.online k xs tags)) else pure none := by
  obtain ⟨⟨t, _⟩, _⟩ := a
  cases t <;> rfl
theorem idle_online {a : Seat G} (n : ¬ Awaits a.proc k) (armed) : a.take W i armed (.layer (.online k xs tags)) = pure none := by
  rw [take_online, online_none n]; split <;> rfl
namespace Both
/-- The logs grow, and all processes stay. -/
abbrev staying (w : Both W) (i : Party G) (new : Seen G) (e : Event (layered W)) : Both W :=
  w.ext (hashed w.s new) (w.S.log.add e) (update w.S.desk i (w.S.desk i)) (update w.B.desk i (w.mendedDesk i))
theorem Inv.stay (h : w.Inv m) {new x} {y : Said G} (A : Seen.Apart (new ++ w.s.seen)) (tr : True' w.g new []) (no : ∀ c v, (.inr (.inl c), v) ∉ new)
    (n : y.stored = none) : w.Wider (hashed w.s new) (w.S.log.add (.step i run x y [])) (update w.S.desk i (w.S.desk i)) ∧
      (w.staying i new (.step i run x y [])).Inv m :=
  have V := h.wider (dS := update w.S.desk i (w.S.desk i)) A tr (later_step (i := i) (run := run) w.S.log x y []) (fun j => by rw [update_eq_self]) no
  ⟨V, h.desks (d' := w.mendedDesk i) V (h.names_hashed V) (h.stores_ext V (recs_same _ rfl) (recs_same _ rfl) (none_step n))
    ⟨(h.static.armed i).1, fun r u => ((h.static.armed i).2 r u).ext V⟩ fun q => .inr ⟨q, rfl, rfl⟩⟩
/-- A process that steps at its age descends from each phase that its party opened at this age or below. -/
theorem Inv.line_next (h : w.Inv m) {a N x wd t₀ dS dB} (hl : (w.S.desk i).procs p = some a) (lv : a.proc.live) (dp : a.proc.depth ≠ 0)
    (V : w.Wider N (w.S.log.add (.step i run x ⟨wd, [], some (t₀, a.proc.rid, a.proc.age), none, [], none⟩ [])) dS) :
    let w' := w.ext N (w.S.log.add (.step i run x ⟨wd, [], some (t₀, a.proc.rid, a.proc.age), none, [], none⟩ [])) dS dB
    ∀ v₀ o th H b ts msg, w'.Began i v₀ o th H b ts msg → (w.B.said.lookup (v₀, i)).isSome → w'.Line i o.x.rid → a.proc.rid = o.x.rid →
      w.opened (v₀, i) < a.proc.age + 1 → a.proc.th = th ∧ ready a.proc.memory ∧ ∀ τ ∈ ts, Spent a τ := by
  intro w' v₀ o th H b ts msg bg s ln e lt
  obtain ⟨-, -, -, -, -, -, ag, p₈⟩ := h.phases.opened i v₀ o th H b ts msg (h.began_old V s bg) s
  refine (p₈ (ln.ext V)).1 p a hl lv dp e (lt_of_le_of_ne (Nat.lt_succ_iff.1 lt) fun c => ?_)
  have := ln
  rw [Line, ← e, show w'.S.log = w.S.log.add _ from rfl, ages_step] at this
  exact (List.nodup_cons.1 this).1 (e ▸ ag _ (c ▸ Nat.lt_succ_self _))
/-- What a process holds whose phase k waits. -/
theorem ProcOk.awaits {c c'} (ok : w.ProcOk i c c') (aw : Awaits c.proc k) : let a := c.proc; ∃ o H b spent ts msg X y, Follows i o c ∧ c.share = o.share ∧
    w.Began i (a.phase k).1 o a.th H b ts msg ∧
    a.past = H.map (·.1) ∧ w.Aged i a.rid a.age ∧ a.memory.batch = (w.A o H).2.batch ∧ a.memory.phases 0 = some (spend spent b) ∧
    (∀ k, w.PhaseOk i a b k) ∧ (w.B.said.lookup ((a.phase k).1, i)).isSome ∧ a.memory.phases (k + 1) = some (w.P a.t b ts msg X).2 ∧
    (w.P a.t b ts msg X).1.1 = .sent y ∧ Led w.s.seen (a.phase k).1 (a.phase k).2 (w.C a.t b ts msg X) ∧ w.Spoke (a.phase k).2 i y ∧
    (X ≠ [] → w.Begun (a.phase k).1 i ∧ X <:+ w.fedX ((a.phase k).1, i)) ∧ Owned i a.memory ∧ a.memory.batch.isSome := by
  obtain ⟨lv, d, κ, s, e, e₁, -⟩ := aw
  rcases ok.2.2.2.2.2 lv with ⟨u, -⟩ | ⟨o, H, f, sh, -, p₁, p₂, p₃, p₄, p₅, ⟨q₁, q₂, -⟩ | ⟨q₀, q₁, q₂, q₃, b, spent, q₄, q₅, q₆⟩⟩
  · rw [u] at e; cases e
  · rw [q₁, (Core.Sent.stage p₁.2.2.1 p₁.mem q₂).2.2.2.2.2.1 k] at e; cases e
  obtain u | ⟨c', ts, msg, r₁, r₂, r₃, r₄⟩ := q₆ k
  · cases u.symm.trans e
  cases e.symm.trans r₁
  obtain ⟨u, -⟩ | ⟨X, y, rfl, s₂, s₃, s₄, s₅⟩ := r₄
  · cases u.symm.trans e₁
  have bg : w.Began i (c.proc.phase k).1 o c.proc.th H b ts msg := ⟨p₁, p₂, f.1 ▸ q₀, f.1 ▸ q₁, p₃, q₄, q₂, r₂⟩
  have ow : Owned i (w.A o H).2 := p₁.1 ▸ owned_at p₁.2.2.1 p₁.mem
  have lo := f.1 ▸ bg.form.1
  have sb : c.proc.memory.batch.isSome := by
    rw [q₃]; exact Option.isSome_iff_ne_none.2 fun n => by have := ow.2.2 n 0; rw [q₄] at this; cases this
  refine ⟨o, H, b, spent, ts, msg, X, y, f, sh, bg, p₄, p₅, q₃, q₅, q₆, r₃, r₁, s₂, s₃, s₄, s₅, ⟨q₃ ▸ ow.1, fun k' d md => ?_, fun n => by rw [n] at sb; cases sb⟩, sb⟩
  rcases k' with _ | k'
  · cases q₅.symm.trans md; exact lo.1
  obtain u | ⟨c', ts', msg', r₁, -, -, ⟨-, u⟩ | ⟨X, y, rfl, s₂, -⟩⟩ := q₆ k'
  · cases u.symm.trans md
  · cases r₁.symm.trans md; exact u
  · cases r₁.symm.trans md; exact (phase_stage lo ⟨y, s₂⟩).2.1
/-- The seat after a step in phase k. -/
abbrev stepped (c : Seat G) (k : ℕ) (μ : Memory G) (v : Dig) (n : ℕ) : Seat G :=
  { c with proc := { c.proc with memory := μ, phase := update c.proc.phase k ((c.proc.phase k).1, v), age := n } }
/-- The process after a step in phase k. Its batch, its load and its other phases stay. -/
theorem ProcOk.stepped {c c' : Seat G} {m₁ m₁' v' x} (ok : w.ProcOk i c c') (aw : Awaits c.proc k) (sh : Shade m₁ m₁') (bt : m₁.batch = c.proc.memory.batch)
    (rest : ∀ k' ≠ k + 1, m₁.phases k' = c.proc.memory.phases k') (ag : c.proc.age ∈ ages w.S.log i c.proc.rid)
    (now : ∀ o H b, (w.A o H).2.phases 0 = some b → w.At i o c.proc.th H → w.PhaseOk i (stepped c k m₁ v' (c.proc.age + 1)).proc b k) :
    w.ProcOk i (stepped c k m₁ v' (c.proc.age + 1)) { stepped c k m₁' v' (c.proc.age + 1) with share := x } := by
  obtain ⟨o, H, b, spent, ts, msg, X, y, f, se, bg, p₄, p₅, q₃, q₅, q₆, -⟩ := ok.awaits aw
  refine ⟨⟨rfl, rfl, rfl, sh⟩, ok.2.1, ok.2.2.1, ok.2.2.2.1, ok.2.2.2.2.1, fun _ => .inr ⟨o, H, f, se, fun n => (n bg.2.2.1).elim, bg.1, bg.2.1, bg.2.2.2.2.1, p₄,
    fun n l => ?_, .inr ⟨f.1 ▸ bg.2.2.1, f.1 ▸ bg.2.2.2.1, bg.2.2.2.2.2.2.1, bt.trans q₃, b, spent, bg.2.2.2.2.2.1, (rest 0 (by omega)).trans q₅, fun k' => ?_⟩⟩⟩
  · exact (Nat.lt_succ_iff_lt_or_eq.1 l).elim (p₅ n) fun e => e ▸ ag
  by_cases c₀ : k' = k
  · subst c₀; exact now o H b bg.2.2.2.2.2.1 bg.1
  have := q₆ k'
  simp only [PhaseOk, rest (k' + 1) (by omega), update_of_ne c₀] at this ⊢
  exact this
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core

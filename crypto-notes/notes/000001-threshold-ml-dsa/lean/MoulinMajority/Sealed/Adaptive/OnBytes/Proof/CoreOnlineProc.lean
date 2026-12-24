import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreOnlineFeed
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreGive
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i : Party G} {run p k : ℕ} {xs : Party G → Vals} {tags : Party G → Mac}

/-- Phase k of the process waits for a reply. -/
def Awaits (a : Proc G) (k : ℕ) : Prop := a.live ∧ ∃ c κ s, a.memory.phases (k + 1) = some c ∧ c.wait = some κ ∧ c.log.head? = some s
theorem online_none {a : Proc G} (n : ¬ Awaits a k) (l armed) : a.take i D l armed (.online k xs tags) = pure none := by
  show (if ¬ a.live then pure none else a.online i D l k xs tags) = _
  by_cases lv : a.live
  swap; · exact if_pos lv
  rw [if_neg (not_not.2 lv)]
  simp only [Proc.online]
  rcases e : a.memory.phases (k + 1) with _ | c
  · rfl
  dsimp only
  rcases e₁ : c.wait with _ | κ
  · rfl
  rcases e₂ : c.log.head? with _ | s
  · rfl
  · exact (n ⟨lv, c, κ, s, e, e₁, e₂⟩).elim
theorem online_some {a : Proc G} {c κ s} (lv : a.live) (e : a.memory.phases (k + 1) = some c) (e₁ : c.wait = some κ) (e₂ : c.log.head? = some s) (l armed) :
    a.take i D l armed (.online k xs tags) = want (.hash (.next (a.phase k).2 (shape D c s.1 (only a.t.signers xs)).1)) >>= fun th =>
      a.inner i D l 0 (a.phase k).2 th (k + 1) (.inr (.reply (shape D c s.1 (only a.t.signers xs)).1 (shape D c s.1 (only a.t.signers xs)).2 tags)) >>= fun y =>
        pure (some (spoken y.1, { a with memory := y.2, phase := update a.phase k ((a.phase k).1, th) })) := by
  unfold Proc.take; rw [if_neg (not_not.2 lv)]
  rw [← formed_eq D e₂]
  simp only [Proc.online, e, e₁, e₂]
theorem Shadow.awaits {a a' : Proc G} (h : Shadow a a') : Awaits a' k ↔ Awaits a k := by
  obtain ⟨e, -, sp⟩ := h
  have lv : a'.live = a.live := by rw [e]
  refine and_congr (by rw [lv]) ?_
  obtain ⟨u, u'⟩ | ⟨c, c', u, u', lk⟩ := sp (k + 1)
  · simp [u, u']
  have := congrArg Option.isSome lk.head
  simp only [Option.isSome_map] at this
  simp only [u, u', Option.some.injEq, exists_and_left, exists_eq_left', lk.wait, ← Option.isSome_iff_exists, this]
theorem ages_mark {L : Log (layered D)} {x y t rid n} : ages (L.add (.step i run x (y, some (t, rid, n)) [])) i rid = n :: ages L i rid := by
  simp [ages, Log.add]
namespace Both
/-- A process that steps at its age descends from each phase that its party opened at this age or below. -/
theorem Inv.line_next (h : w.Inv m) {a new x y t₀ dS dB} (hl : (w.S.desk i).procs p = some a) (A : Apart (new ++ w.s.seen)) (lv : a.live) (dp : a.depth ≠ 0) :
    let w' := w.ext new (.step i run x (y, some (t₀, a.rid, a.age)) []) dS dB
    ∀ v₀ t x th H b ts msg, w'.Began i v₀ t x th H b ts msg → (w.B.said.lookup (v₀, i)).isSome → w'.Line i x.rid → a.rid = x.rid → w.opened (v₀, i) < a.age + 1 →
      a.th = th ∧ ready a.memory ∧ ∀ τ ∈ ts, Spent a τ := by
  intro w' v₀ t x th H b ts msg bg s ln e lt
  obtain ⟨-, -, -, -, -, -, ag, p₈⟩ := h.phases.opened i v₀ t x th H b ts msg (h.began_old A s bg) s
  refine (p₈ ln.ext).1 p a hl lv dp e (lt_of_le_of_ne (Nat.lt_succ_iff.1 lt) fun c => ?_)
  have := ln
  rw [Line, ← e, show w'.S.log = w.S.log.add _ from rfl, ages_mark] at this
  exact (List.nodup_cons.1 this).1 (e ▸ ag _ (c ▸ Nat.lt_succ_self _))
theorem Inv.shares_pub (h : w.Inv m) : w.shares.map (fun z => (z.1, z.2.1)) = (mine w.S.recs i).map fun z => (z.1, z.2.1) := by
  rw [shares, h.static.kept, mine, List.map_map, List.map_map, List.map_map]
  exact List.map_congr_left fun y _ => by dsimp only [comp]; split_ifs <;> rfl
/-- What a process holds whose phase k waits. -/
theorem ProcOk.awaits {a a'} (ok : w.ProcOk i a a') (aw : Awaits a k) : ∃ H b spent ts msg X y, w.Began i (a.phase k).1 a.t (a.sown i) a.th H b ts msg ∧
    a.past = H.map (·.1) ∧ w.Aged i a.rid a.age ∧ a.memory.batch = (w.A a.t (a.sown i) H).2.batch ∧ a.memory.phases 0 = some (spend spent b) ∧
    (∀ k, w.PhaseOk i a b k) ∧ (w.B.said.lookup ((a.phase k).1, i)).isSome ∧ a.memory.phases (k + 1) = some (w.P a.t b ts msg X).2 ∧
    (w.P a.t b ts msg X).1.1 = .sent y ∧ Led w.s.seen (a.phase k).1 (a.phase k).2 (w.C a.t b ts msg X) ∧ w.Spoke (a.phase k).2 i y ∧
    (X ≠ [] → w.Begun (a.phase k).1 i ∧ X <:+ w.fedX ((a.phase k).1, i)) ∧ Owned i a.memory ∧ a.memory.batch.isSome := by
  obtain ⟨lv, c, κ, s, e, e₁, -⟩ := aw
  rcases ok.2.2.2 (.inl lv) with u | ⟨H, p₁, p₂, p₃, p₄, p₅, ⟨q₁, q₂, -⟩ | ⟨q₁, q₂, q₃, b, spent, q₄, q₅, q₆⟩⟩
  · rw [u] at e; cases e
  · rw [q₁, (Core.Sent.stage p₁.admit q₂).2.2.2.2.2.1 k] at e; cases e
  obtain u | ⟨c', ts, msg, r₁, r₂, r₃, r₄⟩ := q₆ k
  · cases u.symm.trans e
  cases e.symm.trans r₁
  obtain ⟨u, -⟩ | ⟨X, y, rfl, s₂, s₃, s₄, s₅⟩ := r₄
  · cases u.symm.trans e₁
  have bg : w.Began i (a.phase k).1 a.t (a.sown i) a.th H b ts msg := ⟨p₁, p₂, q₁, p₃, q₄, q₂, r₂⟩
  have ow := owned_at (D := D) (g := w.g) (K := w.K) (H := H) p₁.admit
  have sb : a.memory.batch.isSome := by
    rw [q₃]; exact Option.isSome_iff_ne_none.2 fun n => by have := ow.2.2 n 0; rw [q₄] at this; cases this
  refine ⟨H, b, spent, ts, msg, X, y, bg, p₄, p₅, q₃, q₅, q₆, r₃, r₁, s₂, s₃, s₄, s₅, ⟨q₃ ▸ ow.1, fun k' c mc => ?_, fun n => by rw [n] at sb; cases sb⟩, sb⟩
  rcases k' with _ | k'
  · cases q₅.symm.trans mc; exact bg.shape.1.1
  obtain u | ⟨c', ts', msg', r₁, -, -, ⟨-, u⟩ | ⟨X, y, rfl, s₂, -⟩⟩ := q₆ k'
  · cases u.symm.trans mc
  · cases r₁.symm.trans mc; exact u
  · cases r₁.symm.trans mc; exact (phase_stage bg.shape.1 ⟨y, s₂⟩).2.1
/-- The process after a step in phase k. Its batch, its load and its other phases stay. -/
theorem ProcOk.stepped {a a' : Proc G} {m₁ m₁' v'} (ok : w.ProcOk i a a') (aw : Awaits a k) (sh : Shade m₁ m₁') (bt : m₁.batch = a.memory.batch)
    (rest : ∀ k' ≠ k + 1, m₁.phases k' = a.memory.phases k') (ag : a.age ∈ ages w.S.log i a.rid)
    (now : ∀ H b, (w.A a.t (a.sown i) H).2.phases 0 = some b → w.At i a.t (a.sown i) a.th H →
      w.PhaseOk i { a with memory := m₁, phase := update a.phase k ((a.phase k).1, v') } b k) :
    w.ProcOk i { a with memory := m₁, phase := update a.phase k ((a.phase k).1, v'), age := a.age + 1 }
      { a with memory := m₁', phase := update a.phase k ((a.phase k).1, v'), age := a.age + 1 } := by
  obtain ⟨H, b, spent, ts, msg, X, y, bg, p₄, p₅, q₃, q₅, q₆, -⟩ := ok.awaits aw
  refine ⟨⟨rfl, sh⟩, ok.2.1, ok.2.2.1, fun _ => .inr ⟨H, bg.1, bg.2.1, bg.2.2.2.1, p₄, fun n l => ?_, .inr ⟨bg.2.2.1, bg.2.2.2.2.2.1, bt.trans q₃, b, spent,
    bg.2.2.2.2.1, (rest 0 (by omega)).trans q₅, fun k' => ?_⟩⟩⟩
  · exact (Nat.lt_succ_iff_lt_or_eq.1 l).elim (p₅ n) fun e => e ▸ ag
  by_cases c : k' = k
  · subst c; exact now H b bg.2.2.2.2.1 bg.1
  have := q₆ k'
  simp only [PhaseOk, rest (k' + 1) (by omega), update_of_ne c] at this ⊢
  exact this
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Core

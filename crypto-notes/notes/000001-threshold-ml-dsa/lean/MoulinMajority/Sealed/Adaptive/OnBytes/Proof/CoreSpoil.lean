import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreOnlineProc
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
variable {w : Both D} {m : ℕ} {i : Party G} {run p : ℕ}

theorem spoil_none {a : Proc G} {k} (n : ¬ (a.live ∧ (a.memory.phases (k + 1)).isSome)) (l armed) : a.take i D l armed (.spoil k) = pure none := by
  show (if ¬ a.live then pure none else a.spoil k) = _
  by_cases lv : a.live
  swap; · exact if_pos lv
  rw [if_neg (not_not.2 lv), Proc.spoil, Option.not_isSome_iff_eq_none.1 fun u => n ⟨lv, u⟩]; rfl
theorem spoil_some {a : Proc G} {k c} (lv : a.live) (e : a.memory.phases (k + 1) = some c) (l armed) : a.take i D l armed (.spoil k) =
    pure (some (.nothing, { a with memory := { a.memory with phases := update a.memory.phases (k + 1) (some { c with wait := none }) } })) := by
  show (if ¬ a.live then pure none else a.spoil k) = _
  rw [if_neg (not_not.2 lv), Proc.spoil, e]; rfl
open Both
/-- A phase ends on a reply that it cannot read. -/
theorem step_spoil (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (k) : w.Steps i run (.inr (.give p (.spoil k))) m := by
  by_cases aw : ∃ a ∈ (w.S.desk i).procs p, a.live ∧ (a.memory.phases (k + 1)).isSome
  swap
  · refine Both.steps_none h (Nat.le_succ m) hi fun a a' hl _ ok => ⟨[], ?_, nofun, fun _ => ?_⟩
    · rw [spoil_none fun u => aw ⟨a, hl, u⟩]; rfl
    · have sh := ok.1.mended (i := i) w.B
      rw [spoil_none fun u => aw ⟨a, hl, by rw [sh.1] at u; exact u.1, by
        obtain ⟨-, v⟩ | ⟨c, -, v, -⟩ := sh.2.phases (k + 1)
        · rw [v] at u; cases u.2
        · rw [v]; rfl⟩]
      rfl
  obtain ⟨a, hl, lv, some'⟩ := aw
  obtain ⟨c, ph⟩ := Option.isSome_iff_exists.1 some'
  obtain ⟨u, -⟩ | ⟨a₀, a', u, hr, ok⟩ := h.procs i hi p
  · cases u.symm.trans hl
  cases hl.symm.trans u
  rcases ok.2.2.2 (.inl lv) with u | ⟨H, p₁, p₂, p₃, p₄, p₅, ⟨q₁, q₂, -⟩ | ⟨q₁, q₂, q₃, b, spent, q₄, q₅, q₆⟩⟩
  · rw [u] at ph; cases ph
  · rw [q₁, (Core.Sent.stage p₁.admit q₂).2.2.2.2.2.1 k] at ph; cases ph
  obtain u | ⟨c₀, ts, msg, r₁, r₂, r₃, r₄⟩ := q₆ k
  · cases u.symm.trans ph
  cases ph.symm.trans r₁
  have bg : w.Began i (a.phase k).1 a.t (a.sown i) a.th H b ts msg := ⟨p₁, p₂, q₁, p₃, q₄, q₂, r₂⟩
  have seat : c.party = i := by
    obtain ⟨-, u⟩ | ⟨X, y, rfl, s₂, -⟩ := r₄
    exacts [u, (phase_stage bg.shape.1 ⟨y, s₂⟩).2.1]
  have ow := owned_at (D := D) (g := w.g) (K := w.K) (H := H) p₁.admit
  have sb : a.memory.batch.isSome := by
    rw [q₃]; exact Option.isSome_iff_ne_none.2 fun n => by have := ow.2.2 n 0; rw [q₄] at this; cases this
  let m₁ : Memory G := { a.memory with phases := update a.memory.phases (k + 1) (some { c with wait := none }) }
  refine steps_shell (wd := .nothing) (b := { a with memory := m₁ }) (s' := w.s) h hl hr (by rw [spoil_some lv ph]; rfl) fun A bu => ?_
  obtain ⟨m'', em, sh⟩ : ∃ m'', w.B.mended i a' = { a with memory := m'' } ∧ Shade a.memory m'' := ⟨_, (ok.1.mended _).1, (ok.1.mended _).2⟩
  obtain ⟨u, -⟩ | ⟨c₁, c', u, pc, lk⟩ := sh.phases (k + 1)
  · cases u.symm.trans ph
  cases ph.symm.trans u
  let m₂ : Memory G := { m'' with phases := update m''.phases (k + 1) (some { c' with wait := none }) }
  have sh' : Shade m₁ m₂ := sh.late ⟨lk.1, lk.2, rfl, lk.4, lk.5⟩
  have sb' : m''.batch.isSome := by
    obtain ⟨u, -⟩ | ⟨_, _, -, u, -⟩ := sh.batch
    · rw [u] at sb; cases sb
    · rw [u]; rfl
  have d₁ : ({ a with memory := m₁ } : Proc G).depth ≠ 0 := by simp [Proc.depth, m₁, sb]
  have d₂ : ({ a with memory := m₂ } : Proc G).depth ≠ 0 := by simp [Proc.depth, m₂, sb']
  have d₀ : a.depth ≠ 0 := by simp [Proc.depth, sb]
  simp only [stamp, aged, if_neg d₁, em] at bu ⊢
  refine ⟨.nothing, { a with memory := m₂ }, w.B, w.z, w.u, w.fedX, w.opened, ?_, ?_, fun d l => acts_pure .., ?_⟩
  · rw [spoil_some (a := { a with memory := m'' }) lv pc]; exact rights_pure ..
  · simp only [if_neg d₂]
  simp only [if_neg d₂]
  let ev' : Event (layered D) := .step i run (.inr (.give p (.spoil k))) (.nothing, some (a.t, a.rid, a.age)) []
  have A' : Apart ([] ++ w.s.seen) := A
  have h₀ : (w.kept i [] ev').Inv (m + 1) := h.keep nofun A'
  have line := h.line_next (run := run) (x := .inr (.give p (.spoil k))) (y := .nothing) (t₀ := a.t) (dS := w.S.desk)
    (dB := (w.kept i [] ev').B.desk) hl A' lv d₀
  have o₀ : m₁.phases 0 = a.memory.phases 0 := by simp [m₁]
  have ag : a.age ∈ ages (w.S.log.add ev') i a.rid := by rw [ages_mark]; exact .head _
  have ok₁ : (w.kept i [] ev').ProcOk i { a with memory := m₁, age := a.age + 1 } { a with memory := m₂, age := a.age + 1 } := by
    refine ⟨⟨rfl, sh'⟩, ok.2.1, seen_sub ok.2.2.1, fun _ => .inr ⟨H, p₁.ext, p₂.ext A' p₁, p₃, p₄, fun n l => ?_,
      .inr ⟨q₁, q₂, q₃, b, spent, q₄, o₀.trans q₅, fun k' => ?_⟩⟩⟩
    · exact (Nat.lt_succ_iff_lt_or_eq.1 l).elim (fun l => (p₅.ext (w := w) : (w.kept i [] ev').Aged i a.rid a.age) n l) fun e => e ▸ ag
    by_cases e : k' = k
    · subst e; exact .inr ⟨_, ts, msg, update_self .., seen_sub r₂, r₃, .inl ⟨rfl, seat⟩⟩
    · have e' : m₁.phases (k' + 1) = a.memory.phases (k' + 1) := by simp [m₁, e]
      refine (q₆ k').imp e'.trans fun ⟨c, ts, msg, r₁, r₂, r₃, r₄⟩ => ⟨c, ts, msg, e'.trans r₁, seen_sub r₂, r₃,
        r₄.imp_right fun ⟨X, y, s₁, s₂, s₃, s₄⟩ => ⟨X, y, s₁, s₂, s₃.mono seen_sub, s₄⟩⟩
  have := (h₀.mono (Nat.le_succ m)).seat (p := p) hi ok₁ fun v₁ t x₁ th H b ts msg b₁ s₁ l₁ _ _ e lt =>
    let ⟨r₁, r₂, r₃⟩ := line v₁ t x₁ th H b ts msg b₁ s₁ l₁ e lt
    ⟨r₁, by simp only [ready, o₀]; exact r₂, fun τ u => by simp only [Spent, o₀]; exact r₃ τ u⟩
  simp only [seated, kept, Both.ext, update_self, update_idem] at this
  exact this
end MoulinMajority.Adaptive.Sealed.OnBytes.Core

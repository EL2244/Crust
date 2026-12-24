import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreOnlineProc
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreSpoil
/-! # A phase ends on a reply that it cannot read -/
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
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (spoil_none spoil_some)
variable {w : Both W} {m : ℕ} {i : Party G} {run p : ℕ}

theorem take_spoil (a : Seat G) (armed k) : a.take W i armed (.layer (.spoil k)) = if isBatch a.proc.t then
    Option.map (fun y => (y.1, { a with proc := y.2 }, none)) <$> old a.ring (a.proc.take i (formOf W) (sharesOf i a) armed (.spoil k)) else pure none := by
  obtain ⟨⟨t, _⟩, _⟩ := a
  cases t <;> rfl
theorem idle_spoil {a : Seat G} {k} (n : ¬ (a.proc.live ∧ (a.proc.memory.phases (k + 1)).isSome)) (armed) : a.take W i armed (.layer (.spoil k)) = pure none := by
  rw [take_spoil, spoil_none n]; split <;> rfl
open Both in
theorem step_spoil (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (k) : w.Steps i run (.inr (.give p (.layer (.spoil k)))) m := by
  by_cases aw : ∃ a ∈ (w.S.desk i).procs p, a.proc.live ∧ (a.proc.memory.phases (k + 1)).isSome
  swap
  · refine Both.steps_none h (Nat.le_succ m) hi fun a a' hl _ ok => ⟨[], ?_, ⟨nofun, nofun⟩, nofun, fun _ => ?_⟩
    · rw [idle_spoil fun u => aw ⟨a, hl, u⟩]; rfl
    · have sh := (ok.1.mended (i := i) w.B).2.2
      dsimp only
      rw [idle_spoil fun u => aw ⟨a, hl, by rw [sh.1] at u; exact u.1, by
        obtain ⟨-, v⟩ | ⟨c, -, v, -⟩ := sh.2.phases (k + 1)
        · rw [v] at u; cases u.2
        · rw [v]; rfl⟩, h.static.chest]
      exact rights_pure ..
  obtain ⟨A, hl, lv, some'⟩ := aw
  obtain ⟨c, ph⟩ := Option.isSome_iff_exists.1 some'
  obtain ⟨u, -⟩ | ⟨a₀, a', u, hr, ok⟩ := h.procs i hi p
  · cases u.symm.trans hl
  cases hl.symm.trans u
  rcases ok.2.2.2.2.2 lv with ⟨u, -⟩ | ⟨o, H, f, se, -, p₁, p₂, p₃, p₄, p₅, ⟨q₁, q₂, -⟩ | ⟨q₀, q₁, q₂, q₃, b, spent, q₄, q₅, q₆⟩⟩
  · rw [u] at ph; cases ph
  · rw [q₁, (Core.Sent.stage p₁.2.2.1 p₁.mem q₂).2.2.2.2.2.1 k] at ph; cases ph
  obtain u | ⟨c₀, ts, msg, r₁, r₂, r₃, r₄⟩ := q₆ k
  · cases u.symm.trans ph
  cases ph.symm.trans r₁
  have bg : w.Began i (A.proc.phase k).1 o A.proc.th H b ts msg := ⟨p₁, p₂, f.1 ▸ q₀, f.1 ▸ q₁, p₃, q₄, q₂, r₂⟩
  have seat : c.party = i := by
    obtain ⟨-, u⟩ | ⟨X, y, rfl, s₂, -⟩ := r₄
    exacts [u, (phase_stage (f.1 ▸ bg.form.1) ⟨y, s₂⟩).2.1]
  have ow : Owned i (w.A o H).2 := p₁.1 ▸ owned_at p₁.2.2.1 p₁.mem
  have sb : A.proc.memory.batch.isSome := by
    rw [q₃]; exact Option.isSome_iff_ne_none.2 fun n => by have := ow.2.2 n 0; rw [q₄] at this; cases this
  obtain ⟨a, κ', sh₀, st₀⟩ := A
  obtain ⟨et, ex, rfl⟩ : a.t = o.t ∧ a.sown i = o.x ∧ κ' = o.ring := f
  dsimp only at *
  let m₁ : Memory G := { a.memory with phases := update a.memory.phases (k + 1) (some { c with wait := none }) }
  refine steps_shell (wd := .nothing) (b := ⟨{ a with memory := m₁ }, o.ring, sh₀, st₀⟩) (y := none) (s' := w.s) h hl hr
    (by rw [take_spoil, if_pos q₀, spoil_some lv ph]; rfl) fun A₁ _ _ bu _ => ?_
  have A : Seen.Apart ([] ++ w.s.seen) := A₁.1
  obtain ⟨m'', sh', em, sh⟩ : ∃ m'' sh', w.B.mended i a' = ⟨{ a with memory := m'' }, o.ring, sh', st₀⟩ ∧ Shade a.memory m'' := by
    obtain ⟨r₁, r₂, r₃, r₄⟩ := ok.1.mended w.B (i := i)
    generalize w.B.mended i a' = q at *
    obtain ⟨q₁, q₂, q₃, q₄⟩ := q
    exact ⟨q₁.memory, q₃, by cases r₁; cases r₂; exact congrArg (Seat.mk · _ _ _) r₃, r₄⟩
  obtain ⟨u, -⟩ | ⟨c₁, c', u, pc, lk⟩ := sh.phases (k + 1)
  · cases u.symm.trans ph
  cases ph.symm.trans u
  let m₂ : Memory G := { m'' with phases := update m''.phases (k + 1) (some { c' with wait := none }) }
  have sh₁ : Shade m₁ m₂ := sh.late ⟨lk.1, lk.2, rfl, lk.4, lk.5⟩
  have sb' : m''.batch.isSome := by
    obtain ⟨u, -⟩ | ⟨_, _, -, u, -⟩ := sh.batch
    · rw [u] at sb; cases sb
    · rw [u]; rfl
  have d₁ : ({ a with memory := m₁ } : Proc G).depth ≠ 0 := by simp [Proc.depth, m₁, sb]
  have d₂ : ({ a with memory := m₂ } : Proc G).depth ≠ 0 := by simp [Proc.depth, m₂, sb']
  have d₀ : a.depth ≠ 0 := by simp [Proc.depth, sb]
  simp only [spoke', stamp, aged, if_neg d₁, em, Option.map_none] at bu ⊢
  refine ⟨.nothing, ⟨{ a with memory := m₂ }, o.ring, sh', st₀⟩, none, { w.B with chest := w.s.toChest }, w.d, w.z, w.u, w.used, w.fedX, w.opened, ?_, ?_, ⟨rfl, rfl⟩, fun d l => acts_pure .., ?_⟩
  · rw [take_spoil, if_pos q₀, spoil_some (a := { a with memory := m'' }) lv pc, h.static.chest]; exact rights_pure ..
  · simp only [if_neg d₂]
  simp only [if_neg d₂]
  let C : Seat G := ⟨a, o.ring, sh₀, st₀⟩
  let ev' : Event (layered W) := .step i run (.inr (.give p (.layer (.spoil k)))) ⟨.nothing, [], some (a.t, a.rid, a.age), none, [], none⟩ []
  obtain ⟨Vw, h₀⟩ : w.Wider (hashed w.s []) (w.S.log.add ev') _ ∧ (w.staying i [] ev').Inv (m + 1) := h.stay A ⟨nofun, nofun⟩ nofun rfl
  have line := h.line_next (a := C) (dB := (w.staying i [] ev').B.desk) hl lv d₀ Vw
  have o₀ : m₁.phases 0 = a.memory.phases 0 := by simp [m₁]
  have ag : a.age ∈ ages (w.S.log.add ev') i a.rid := by rw [ages_step]; exact .head _
  have okx : (w.staying i [] ev').ProcOk i C a' := ok.ext Vw
  have ok₁ : (w.staying i [] ev').ProcOk i ⟨{ a with memory := m₁, age := a.age + 1 }, o.ring, sh₀, st₀⟩ ⟨{ a with memory := m₂, age := a.age + 1 }, o.ring, sh', st₀⟩ := by
    refine ⟨⟨rfl, rfl, rfl, sh₁⟩, okx.2.1, okx.2.2.1, okx.2.2.2.1, okx.2.2.2.2.1, fun _ => .inr ⟨o, H, ⟨et, ex, rfl⟩, se, fun n => (n (et ▸ q₀)).elim,
      p₁.ext Vw, p₂, p₃, p₄, fun n l => ?_, .inr ⟨q₀, q₁, q₂, q₃, b, spent, q₄, o₀.trans q₅, fun k' => ?_⟩⟩⟩
    · exact (Nat.lt_succ_iff_lt_or_eq.1 l).elim (fun l => (p₅.ext Vw : (w.staying i [] ev').Aged i a.rid a.age) n l) fun e => e ▸ ag
    by_cases e : k' = k
    · subst e; exact .inr ⟨_, ts, msg, update_self .., Vw.seen r₂, r₃, .inl ⟨rfl, seat⟩⟩
    · have e' : m₁.phases (k' + 1) = a.memory.phases (k' + 1) := by simp [m₁, e]
      refine (q₆ k').imp e'.trans fun ⟨c, ts, msg, r₁, r₂, r₃, r₄⟩ => ⟨c, ts, msg, e'.trans r₁, Vw.seen r₂, r₃,
        r₄.imp_right fun ⟨X, y, s₁, s₂, s₃, s₄⟩ => ⟨X, y, s₁, s₂, s₃.mono Vw.seen, s₄⟩⟩
  have lg := h.static.log
  have := (h₀.mono (Nat.le_succ m)).seat (p := p) A hi ok₁ fun v₁ x₁ th H b ts msg b₁ s₁ l₁ _ _ e lt =>
    let ⟨r₁, r₂, r₃⟩ := line v₁ x₁ th H b ts msg b₁ s₁ l₁ e lt
    ⟨r₁, by simp only [ready, o₀]; exact r₂, fun τ u => by simp only [Spent, o₀]; exact r₃ τ u⟩
  simp only [seated, Both.ext, update_self, update_idem] at this
  simp only [Both.placed, titled, Option.map_none, Option.toList_none, List.append_nil, ← lg]; exact this
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core

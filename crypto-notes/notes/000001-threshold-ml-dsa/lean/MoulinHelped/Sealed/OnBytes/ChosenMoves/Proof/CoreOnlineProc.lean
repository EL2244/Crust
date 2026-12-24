import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreOnlineFeed
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreSignB
import MoulinHelped.Sealed.OnBytes.Proof.CoreOnline
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf lastOf Loaded Heard' Plain lockAt scriptOf
  phase_stage phase_nil phase_fixed phase_echo phase_end commons_length commons_cons suffix_cons_of online_honest echoIn Passes' Kin formed_quiet shape formed_eq face_echo back_said)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinHelped.Sealed.OnBytes.Core (Awaits online_none online_some)
variable {w : Both W} {m : ℕ} {i : Party G} {run p k : ℕ} {xs : Party G → Vals} {tags : Party G → Mac}

/-- The share as a batch reads it. -/
abbrev sharesOf (i : Party G) (a : Seat G) : Shares G := (keyIn a.proc.t).toList.map (i, ·, a.share)
theorem take_online (a : Seat G) (armed) : a.take i W armed (.layer (.online k xs tags)) = if isBatch a.proc.t then
    Option.map (fun y => (y.1, { a with proc := y.2 }, none)) <$> old a.ring (a.proc.take i (formOf W) (sharesOf i a) armed (.online k xs tags)) else pure none := by
  obtain ⟨⟨t, _⟩, _⟩ := a
  cases t <;> rfl
theorem idle_online {a : Seat G} (n : ¬ Awaits a.proc k) (armed) : a.take i W armed (.layer (.online k xs tags)) = pure none := by
  rw [take_online, online_none n]; split <;> rfl
namespace Both
/-- What a process holds whose phase k waits. -/
theorem ProcOk.awaits {c c'} (ok : w.ProcOk i c c') (aw : Awaits c.proc k) : let a := c.proc; ∃ o H b spent ts msg X y, Follows i o c ∧ c.share = o.share ∧
    w.Began i false (a.phase k).1 o a.th H b ts msg ∧
    a.past = H.map (·.1) ∧ w.Aged i a.rid a.age ∧ a.memory.batch = (w.A o H).2.batch ∧ a.memory.phases 0 = some (spend spent b) ∧
    (∀ k, w.PhaseOk i a b k) ∧ (w.B.said.lookup ((a.phase k).1, i)).isSome ∧ a.memory.phases (k + 1) = some (w.P a.t b ts msg X).2 ∧
    (w.P a.t b ts msg X).1.1 = .sent y ∧ Led w.s.seen (a.phase k).1 (a.phase k).2 (w.C a.t b ts msg X) ∧ w.Spoke (a.phase k).2 i y ∧
    (X ≠ [] → w.Begun (a.phase k).1 i ∧ X <:+ w.fedX ((a.phase k).1, i)) ∧ Owned i a.memory ∧ a.memory.batch.isSome ∧
    (∀ τ ∈ ts, Spent c τ) ∧ ∀ k', (a.memory.phases (k' + 1)).isSome → (a.phase k').1 = (a.phase k).1 → k' = k := by
  obtain ⟨⟨lv, qk⟩, d, κ, s, e, e₁, -⟩ := aw
  rcases ok.2.2.2.2.2 lv with ⟨u, -⟩ | ⟨o, H, f, sh, -, p₁, p₂, p₃, p₄, p₅, ⟨q₁, q₂, -⟩ | ⟨q₀, q₁, q₂, q₇, q₃, b, spent, q₄, q₅, q₆⟩⟩
  · rw [u] at e; cases e
  · rw [q₁, (Core.Sent.stage p₁.2.2.1 p₁.mem q₂).2.2.2.2.2.1 k] at e; cases e
  obtain ⟨u, -⟩ | ⟨c', f', ts, msg, r₁, r₂, r₃, r₄, -, r₆, r₇, r₈⟩ := q₆ k
  · cases u.symm.trans e
  cases e.symm.trans r₁
  obtain rfl : f' = false := by rw [← r₄, Option.isNone_iff_eq_none.1 qk]; rfl
  obtain ⟨u, -⟩ | ⟨u, -⟩ | ⟨-, X, y, rfl, s₂, s₃, s₄, s₅⟩ := r₈
  · cases u.symm.trans e₁
  · cases u
  have bg : w.Began i false (c.proc.phase k).1 o c.proc.th H b ts msg := ⟨p₁, p₂, f.1 ▸ q₀, f.1 ▸ q₁, p₃, q₄, q₂, q₇, nofun, r₂⟩
  have ow : Owned i (w.A o H).2 := p₁.1 ▸ owned_at p₁.2.2.1 p₁.mem
  have lo := f.1 ▸ bg.form.1
  have sb : c.proc.memory.batch.isSome := by
    rw [q₃]; exact Option.isSome_iff_ne_none.2 fun n => by rw [ow.2.2 n 0] at q₄; cases q₄
  refine ⟨o, H, b, spent, ts, msg, X, y, f, sh, bg, p₄, p₅, q₃, q₅, q₆, r₃, r₁, s₂, s₃, s₄, s₅, ⟨q₃ ▸ ow.1, fun k' d md => ?_, fun n => by rw [n] at sb; cases sb⟩, sb, r₆, r₇⟩
  rcases k' with _ | k'
  · cases q₅.symm.trans md; exact lo.1
  obtain ⟨u, -⟩ | ⟨c', f', ts', msg', r₁, -, -, -, -, -, -, ⟨-, u⟩ | ⟨-, Y, u, -⟩ | ⟨-, X, y, rfl, s₂, -⟩⟩ := q₆ k'
  · cases u.symm.trans md
  · cases r₁.symm.trans md; exact u
  · cases r₁.symm.trans md; exact (OnBytes.Core.quick_party u).trans lo.1
  · cases r₁.symm.trans md; exact (phase_stage lo ⟨y, s₂⟩).2.1
/-- The seat after a step in phase k. -/
abbrev stepped (c : Seat G) (k : ℕ) (μ : Memory G) (v : Dig) (n : ℕ) : Seat G :=
  { c with proc := { c.proc with memory := μ, phase := update c.proc.phase k ((c.proc.phase k).1, v), age := n } }
/-- The process after a step in phase k. Its batch, its load and its other phases stay. -/
theorem ProcOk.stepped {c c' : Seat G} {m₁ m₁' v' x q'} (ok : w.ProcOk i c c') (aw : Awaits c.proc k) (sh : Shade m₁ m₁') (hq : ∀ k, (q' k).isSome = (c.proc.quick k).isSome)
    (bt : m₁.batch = c.proc.memory.batch) (rest : ∀ k' ≠ k + 1, m₁.phases k' = c.proc.memory.phases k') (ag : c.proc.age ∈ ages w.S.log i c.proc.rid)
    (now : ∀ o H b, ((w.A o H).2.phases 0).map (armed w.g w.K o) = some b → w.At i o c.proc.th H → w.PhaseOk i (stepped c k m₁ v' (c.proc.age + 1)).proc b k) :
    w.ProcOk i (stepped c k m₁ v' (c.proc.age + 1)) { stepped c k m₁' v' (c.proc.age + 1) with share := x, proc.quick := q' } := by
  obtain ⟨o, H, b, spent, ts, msg, X, y, f, se, bg, p₄, p₅, q₃, q₅, q₆, -⟩ := ok.awaits aw
  refine ⟨⟨rfl, rfl, rfl, sh, hq⟩, ok.2.1, ok.2.2.1, ok.2.2.2.1, ok.2.2.2.2.1, fun _ => .inr ⟨o, H, f, se, fun n => (n bg.2.2.1).elim, bg.1, bg.2.1, bg.2.2.2.2.1, p₄,
    fun n l => ?_, .inr ⟨f.1 ▸ bg.2.2.1, f.1 ▸ bg.2.2.2.1, bg.rd, bg.gv, bt.trans q₃, b, spent, bg.arm, (rest 0 (by omega)).trans q₅, fun k' => ?_⟩⟩⟩
  · exact (Nat.lt_succ_iff_lt_or_eq.1 l).elim (p₅ n) fun e => e ▸ ag
  by_cases c₀ : k' = k
  · subst c₀; exact now o H b bg.arm bg.1
  have st (n) : (update c.proc.phase k ((c.proc.phase k).1, v') n).1 = (c.proc.phase n).1 := by
    by_cases e : n = k
    · rw [e, update_self]
    · rw [update_of_ne e]
  refine (q₆ k').imp (fun u => ⟨(rest _ (by omega)).trans u.1, u.2⟩) fun ⟨c₁, f, ts, msg, r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈⟩ => ⟨c₁, f, ts, msg, (rest _ (by omega)).trans r₁, ?_⟩
  dsimp only
  rw [update_of_ne c₀]
  refine ⟨r₂, r₃, r₄, r₅, fun τ u => by simp only [rest 0 (by omega)]; exact r₆ τ u, fun n u e => r₇ n ?_ ((st n).symm.trans e), r₈⟩
  by_cases e' : n = k
  · obtain ⟨-, c₂, -, -, u', -⟩ := aw
    rw [e', u']; rfl
  · rwa [rest _ (by omega)] at u
end Both
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core

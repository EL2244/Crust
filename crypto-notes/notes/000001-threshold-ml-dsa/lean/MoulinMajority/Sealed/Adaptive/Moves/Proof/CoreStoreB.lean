import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreStoreA
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreGame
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
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
variable {w : Both W} {m : ℕ} {i j : Party G} {o : Origin G} {v : Dig} {r : Broadcast G} {H : Path G} {f : Formed G} {E : Party G → Prop}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (lookup_mem lookup_at lookup_ne mem_honest Heard' echoIn)
theorem lock_write (t : Task G) : lockK t + 1 < writeK t ∧ 6 ≤ writeK t := by cases t <;> simp [lockK, writeK]
namespace Both
/-- The tests of the reply e at party i on the hash u, as in Passed. -/
def Takes (w : Both W) (i : Party G) (o : Origin G) (u : Dig) (e : Broadcast G × (Bool → Party G → Vals) × Dig) (H : Path G) : Prop :=
  w.At i o u H ∧ H ≠ [] ∧ w.Sent o H ∧ w.Open i o u H ∧ ∀ y ∈ lastOf (w.A o H).2 0, let l := if y.2.2.1 then e.2.1 false else e.1.list
    (y.2.1 → l i = y.2.2.2.entry i) ∧ ∀ k ∈ y.1.erase i, k ∉ G.corrupt → (o.ring k, k, i, u, W.said (faceOf (w.A o H).2 0) k (l k)) ∈ w.B.made
/-- Party k has opened its last message before the write on the hash u, the reply r lists its entry, and its runs p stand there. -/
structure Poised (w : Both W) (k : Party G) (o : Origin G) (u : Dig) (H : Path G) (r : Broadcast G) (root : Root G) (p : Base G) : Prop where
  (at' : w.At k o u H) (opened : w.Open k o u H) (sent : w.Sent o H) (spoke : w.Spoke u k (w.msg o H)) (entry : ∀ j, r.list k = (w.msg o H).entry j)
  (base : w.B.base.lookup (o.x.rid, k) = some p) (tag : tagAt w.z (firstOf root o.x.rid) (w.A o H).2 k (w.msg o H))
  top : ∀ v' o' H', w.At k o' v' H' → o'.x.rid = o.x.rid → H' ≠ [] → w.Open k o' v' H' → w.wrote o' H' = none → H' <:+ H ∧ o' = o
  runs : if o.x.rid ∈ w.B.stored ∧ Writes o.t k then ∃ r v' y, w.wrote o ((r, 0, v') :: H) = some y ∧ (k, y.1, y.2) ∈ w.z.2.stored ∧
      (∀ l ∈ everyone o.t \ G.corrupt, ∃ b, w.Spoke u l b ∧ r.list l = b.entry k) ∧ Mirror w.z (firstOf root o.x.rid) (fun _ => False) p (w.A o ((r, 0, v') :: H)).2
    else Mirror w.z (firstOf root o.x.rid) (fun _ => False) p (w.A o H).2
theorem Inv.unfailed (h : w.Inv m) (A : w.s.Good) (a : w.At j o v H) (kb : ¬ isBatch o.t) (k) : w.B.failed.lookup (o.x.rid, k) = none :=
  Option.eq_none_iff_forall_ne_some.2 fun κ u => by
    obtain ⟨⟨t, nonces, s, -, b, -⟩, -⟩ := h.records.failed _ _ κ u
    obtain ⟨n', -, -, s', -⟩ := a.named
    cases A.seen.eq s s'; exact kb b
theorem At.hash (a : w.At j o v H) {v'} (a' : w.At j o v' H) (ne : H ≠ []) : v = v' := by
  obtain ⟨e, H, rfl⟩ := List.exists_cons_of_ne_nil ne
  exact a.tail.2.1.symm.trans a'.tail.2.1
theorem last_stage (a : w.At j o v H) (kb : ¬ isBatch o.t) (s : w.Sent o H) (len : H.length + 2 = writeK o.t) : w.wrote o H = none ∧
    echoOf (w.A o H).2 = everyone o.t ∧ ((w.A o H).2.phases 0).isSome ∧ (∀ a b, (w.msg o H).entry a = (w.msg o H).entry b) ∧
    ∃ y, lastOf (w.A o H).2 0 = some y ∧ y = (everyone o.t, true, false, w.msg o H) := by
  have gs := (goes_iff kb).1 s
  obtain ⟨s₁, -, -, -, -, -, -, -, s₂, ⟨y, my, ey⟩, -, s₃, -, -, -, s₄, -⟩ := gs.stage kb a.2.2.1 a.mem
  obtain ⟨s₅, s₆⟩ := s₄ len
  have := lock_write o.t
  rw [Both.wrote, wrote_key kb, Both.msg, msgAt, Both.A, run_key kb]
  refine ⟨Option.not_isSome_iff_eq_none.1 fun c => by have := s₃.1 c; omega, s₅, s₁.2 (by omega), gs.flat kb a.2.2.1 a.mem len, y, my, ?_⟩
  rw [s₅, echoIn, show lastOf _ 0 = some y from my] at s₂
  exact Prod.ext s₂ (Prod.ext (s₆ y my).1 (Prod.ext (s₆ y my).2 ey))
theorem Takes.facts {u e y} (tk : w.Takes i o u e H) (wr : w.wrote o (e :: H) = some y) : ¬ isBatch o.t ∧ H.length + 2 = writeK o.t ∧ i ∈ storers o.t ∧
    y.1.runNo = code o.x.rid ∧ G.members y.1.committee = storers o.t := by
  have kb := wrote_kind wr
  obtain ⟨-, s₁, s₂, -, -, s₃, s₄, -⟩ := key_wrote kb tk.1.2.2.1 tk.1.mem ((wrote_key kb).symm.trans wr)
  exact ⟨kb, s₁, tk.1.1 ▸ s₂, s₃, s₄⟩
/-- Before a write all honest parties of the run stand on one hash. -/
theorem Inv.ends (h : w.Inv m) (A : w.s.Good) {u e y} (tk : w.Takes i o u e H) (wr : w.wrote o (e :: H) = some y) :
    ∃ root, w.B.roots.lookup o.x.rid = some (o.t, root) ∧ ∀ k ∈ everyone o.t \ G.corrupt, ∃ o' H' p, o'.t = o.t ∧ o'.x.rid = o.x.rid ∧
      H'.map (·.1) = H.map (·.1) ∧ o'.ring i = o.ring k ∧ w.Poised k o' u H' e.1 root p := by
  obtain ⟨kb, len, -⟩ := tk.facts wr
  obtain ⟨a, ne, sn, op, ps⟩ := tk
  have lw := lock_write o.t
  have all := h.all_said A a ne (.inr (by omega)) op
  rw [tagging_last kb (by omega)] at all
  obtain ⟨-, -, -, -, y₀, my, ey⟩ := last_stage a kb sn len
  obtain ⟨p₁, p₂⟩ := ps y₀ my
  subst ey
  obtain ⟨root, rt⟩ : ∃ root, w.B.roots.lookup o.x.rid = some (o.t, root) := by
    obtain ⟨o', H', a', -, -, -, -, dl⟩ := all i (mem_sdiff.2 ⟨a.2.2.2.1, a.2.1⟩)
    obtain ⟨p, bp⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 dl)
    obtain ⟨o₀, root, _, _, rt, -, a₀, er, -⟩ := h.runs.base _ _ _ a.2.1 bp
    obtain ⟨rfl, -⟩ := a.same A.1 h.static.seen a'
    exact ⟨root, (a₀.rid A.1 a er).1 ▸ rt⟩
  refine ⟨root, rt, fun k mk => ?_⟩
  obtain ⟨o', H', a', op', sn', rg, sp, dl⟩ := all k mk
  obtain ⟨et, er, -, ec, el, -⟩ := a'.across A.1 a
  have kb' : ¬ isBatch o'.t := et ▸ kb
  have len' : H'.length + 2 = writeK o'.t := by rw [et, el, len]
  have ne' : H' ≠ [] := fun c => by rw [c, et] at len'; simp at len'; omega
  obtain ⟨dry, ech, -, fl, -⟩ := last_stage a' kb' sn' len'
  obtain ⟨p, bp⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 dl)
  obtain ⟨o₀, root', v₀, H₀, rt', -, a₀, e₀, -, -, rest⟩ := h.runs.base _ _ _ a'.2.1 bp
  have nf := h.unfailed A a' kb' k
  obtain ⟨-, sn₀, dry₀, mx, br⟩ := rest nf
  obtain ⟨sf, rfl⟩ := mx u o' H' a' rfl ne' op' dry
  obtain rfl : H' = H₀ := sf.eq_of_length_le (by
    obtain ⟨-, -, s₁, -, -, -, -, -, -, -, -, s₂, -⟩ := ((goes_iff kb').1 sn₀).stage kb' a₀.2.2.1 a₀.mem
    have : H₀.length + 1 ≠ writeK o'.t := fun c => by have := s₂.2 c; rw [← wrote_key kb', show Core.wrote _ _ _ _ = none from dry₀] at this; cases this
    omega)
  cases a'.hash a₀ ne'
  rw [er, rt] at rt'; cases (Prod.mk.inj (Option.some.inj rt')).2
  rw [if_pos kb', if_neg ne'] at br
  refine ⟨o', H', p, et, er, ec, rg, a', op', sn', sp, fun j => ?_, bp, ?_, mx, br.2⟩
  · by_cases c : k = i
    · subst c; obtain ⟨rfl, rfl⟩ := a.same A.1 h.static.seen a'
      exact (p₁ rfl).trans (fl ..)
    rcases h.tags.said _ _ _ _ _ a'.2.1 (p₂ k (mem_erase.2 ⟨c, (mem_sdiff.1 mk).1⟩) (mem_sdiff.1 mk).2) with ⟨b, s, eb⟩ | ⟨o₁, x, a₁, -⟩
    · cases sp.symm.trans s; exact ((OnBytes.Core.back_said ..).symm.trans eb).trans (fl ..)
    · have := (a₁.across A.1 a).2.2.2.2.1; simp at this; omega
  · rcases h.tags.true _ _ _ a'.2.1 sp with ⟨o₁, H₁, a₁, -, -, -, tg⟩ | ⟨_, _, _, _, _, _, _, _, bg, -, ld, -⟩
    · obtain ⟨rfl, rfl⟩ := a'.same A.1 h.static.seen a₁
      obtain ⟨root', rt', tg⟩ := tg nf (ech ▸ a'.2.2.2.1) dry
      rw [er, rt] at rt'; cases (Prod.mk.inj (Option.some.inj rt')).2
      exact tg
    · exact (a'.ne_led A.1 bg.2.2.2.2.2.2.2 ld).elim
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core

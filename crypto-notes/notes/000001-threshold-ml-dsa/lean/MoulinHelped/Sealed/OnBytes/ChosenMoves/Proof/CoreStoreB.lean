import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreStoreA
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreTip
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf lastOf echoAt quickAt bodyAt Same)
variable {G : Setup} {α β : Type} {W : Wire G}
variable {w : Both W} {m : ℕ} {i j : Party G} {o : Origin G} {v : Dig} {r : Broadcast G} {H : Path G} {f : Formed G} {E : Party G → Prop}
open MoulinHelped.Sealed.OnBytes.Core (lookup_mem lookup_at lookup_ne mem_honest Heard' echoIn)
theorem lock_write (t : Task G) : lockK t + 1 < writeK t ∧ 8 ≤ writeK t := by cases t <;> simp [lockK, writeK]
namespace Both
/-- The tests of the reply e at party i on the hash u, as in Passed. -/
def Takes (w : Both W) (i : Party G) (o : Origin G) (u : Dig) (e : Broadcast G × (Bool → Party G → Vals) × Dig) (H : Path G) : Prop :=
  w.At i o u H ∧ H ≠ [] ∧ w.Sent o H ∧ w.Open i o u H ∧ ∀ y ∈ lastOf (w.A o H).2 0, let l := if y.2.2.1 then e.2.1 false else e.1.list
    (y.2.1 → l i = y.2.2.2.entry i) ∧ ∀ k ∈ y.1.erase i, k ∉ G.corrupt → (o.ring k, k, i, u, W.said (faceOf (w.A o H).2 0) k (l k)) ∈ w.B.made
/-- Party k has opened its last message before the write on the hash u, the reply r lists its entry, and its runs p stand there. -/
structure Primed (w : Both W) (k : Party G) (o : Origin G) (u : Dig) (H : Path G) (r : Broadcast G) (root : Root G) (p : Base G) : Prop where
  (at' : w.At k o u H) (opened : w.Open k o u H) (sent : w.Sent o H) (spoke : w.Spoke u k (w.msg o H)) (entry : ∀ j, r.list k = (w.msg o H).entry j)
  (base : w.B.base.lookup (o.x.rid, k) = some p) (tag : tagAt w.z (firstOf root o.x.rid) (w.A o (gist o.t H)).2 k (w.msg o H))
  (kept : p.ready = false ∧ w.Kept k o H)
  top : ∀ v' o' H', w.At k o' v' H' → o'.x.rid = o.x.rid → H' ≠ [] → w.Open k o' v' H' → w.wrote o' H' = none → gist o.t H' <:+ gist o.t H ∧ o' = o
  runs : if o.x.rid ∈ w.B.stored then ∃ r v' y, w.wrote o ((r, 0, v') :: gist o.t H) = some y ∧ (k, y.1, y.2) ∈ w.z.2.stored ∧
      (∀ l ∈ storers o.t \ G.corrupt, ∃ b, w.Spoke u l b ∧ r.list l = b.entry k) ∧ Copy w.z (firstOf root o.x.rid) p (w.A o ((r, 0, v') :: gist o.t H)).2
    else Copy w.z (firstOf root o.x.rid) p (w.A o (gist o.t H)).2
theorem Primed.pare {k u root p d} (h : w.Primed k o u H r root p) (m : k ∈ storers o.t) : w.Primed k o u H (pared o.t d r) root p :=
  { h with entry := fun j => (pared_list m).trans (h.entry j) }
theorem Inv.unfailed (h : w.Inv m) (A : w.s.Good) (a : w.At j o v H) (kb : ¬ isBatch o.t) (k) : w.B.failed.lookup (o.x.rid, k) = none :=
  Option.eq_none_iff_forall_ne_some.2 fun κ u => let ⟨_, a', b, e, _⟩ := h.records.failed _ _ κ u; kb ((a'.rid A.1 a e).1 ▸ b)
theorem At.hash (a : w.At j o v H) {v'} (a' : w.At j o v' H) (ne : H ≠ []) : v = v' := by
  obtain ⟨e, H, rfl⟩ := List.exists_cons_of_ne_nil ne
  exact a.tail.2.1.symm.trans a'.tail.2.1
theorem last_stage' {H₁} (a : w.At j o v H₁) (kb : ¬ isBatch o.t) (s : w.Sent o H) (len : H.length + 2 = writeK o.t) : w.wrote o H = none ∧
    echoOf (w.A o H).2 = storers o.t ∧ ((w.A o H).2.phases 0).isSome ∧ (∀ a b, (w.msg o H).entry a = (w.msg o H).entry b) ∧
    ∃ y, lastOf (w.A o H).2 0 = some y ∧ y = (storers o.t, true, false, w.msg o H) := by
  have gs := (goes_iff kb).1 s
  obtain ⟨s₁, -, -, -, -, -, -, -, s₂, ⟨y, my, ey⟩, -, s₃, -, -, -, s₄, -⟩ := gs.stage kb a.2.2.1 a.mem
  obtain ⟨s₅, s₆⟩ := s₄ len
  have := lock_write o.t
  rw [Both.wrote, wrote_key kb, Both.msg, msgAt, Both.A, run_key kb]
  refine ⟨Option.not_isSome_iff_eq_none.1 fun c => by have := s₃.1 c; omega, s₅, s₁.2 (by omega), gs.flat kb a.2.2.1 a.mem len, y, my, ?_⟩
  rw [s₅, echoIn, show lastOf _ 0 = some y from my] at s₂
  exact Prod.ext s₂ (Prod.ext (s₆ y my).1 (Prod.ext (s₆ y my).2 ey))
theorem last_stage (a : w.At j o v H) (kb : ¬ isBatch o.t) (s : w.Sent o H) (len : H.length + 2 = writeK o.t) : w.wrote o H = none ∧
    echoOf (w.A o H).2 = storers o.t ∧ ((w.A o H).2.phases 0).isSome ∧ (∀ a b, (w.msg o H).entry a = (w.msg o H).entry b) ∧
    ∃ y, lastOf (w.A o H).2 0 = some y ∧ y = (storers o.t, true, false, w.msg o H) := last_stage' a kb s len
theorem Takes.facts {u e y} (tk : w.Takes i o u e H) (wr : w.wrote o (e :: H) = some y) : ¬ isBatch o.t ∧ H.length + 2 = writeK o.t ∧ i ∈ storers o.t ∧
    y.1.runNo = code o.x.rid ∧ G.members y.1.committee = storers o.t := by
  have kb := wrote_kind wr
  obtain ⟨-, s₁, s₂, -, -, s₃, s₄, -⟩ := key_wrote kb tk.1.2.2.1 tk.1.mem ((wrote_key kb).symm.trans wr)
  exact ⟨kb, s₁, tk.1.1 ▸ s₂, s₃, s₄⟩
/-- Before a write all honest parties that store stand on one hash. -/
theorem Inv.ends (h : w.Inv m) (A : w.s.Good) {u e y} (tk : w.Takes i o u e H) (wr : w.wrote o (e :: H) = some y) :
    ∃ root, w.B.roots.lookup o.x.rid = some (o.t, root) ∧ ∀ k ∈ storers o.t \ G.corrupt, ∃ o' H' p, o'.t = o.t ∧ o'.x.rid = o.x.rid ∧
      H'.map (·.1) = H.map (·.1) ∧ o'.ring i = o.ring k ∧ w.Primed k o' u H' e.1 root p := by
  obtain ⟨kb, len, mi, -⟩ := tk.facts wr
  obtain ⟨a, ne, sn, op, ps⟩ := tk
  have lw := lock_write o.t
  have all := h.all_said A a ne (.inr (by omega)) op
  rw [tagging_last kb (by omega)] at all
  obtain ⟨-, -, -, -, y₀, my, ey⟩ := last_stage a kb sn len
  obtain ⟨p₁, p₂⟩ := ps y₀ my
  subst ey
  obtain ⟨root, rt⟩ : ∃ root, w.B.roots.lookup o.x.rid = some (o.t, root) := by
    obtain ⟨o', H', a', -, -, -, -, dl⟩ := all i (mem_sdiff.2 ⟨mi, a.2.1⟩)
    obtain ⟨p, bp⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 dl)
    obtain ⟨o₀, root, _, _, rt, -, a₀, er, -⟩ := h.runs.base _ _ _ bp
    obtain ⟨rfl, -⟩ := a.same A.1 h.static.seen a'
    exact ⟨root, (a₀.rid A.1 a er).1 ▸ rt⟩
  refine ⟨root, rt, fun k mk => ?_⟩
  obtain ⟨o', H', a', op', sn', rg, sp, dl⟩ := all k mk
  obtain ⟨et, er, -, ec, el, -⟩ := a'.across A.1 a
  have kb' : ¬ isBatch o'.t := et ▸ kb
  have len' : H'.length + 2 = writeK o'.t := by rw [et, el, len]
  replace sn' : w.Sent o' H' := Core.Says.key a'.2.2.1 a'.mem kb' sn'
  obtain ⟨ew, ee⟩ := Core.Sent.word a'.2.2.1 a'.mem sn'
  rw [show w.word o' H' = w.msg o' H' from ew] at sp
  have wk : Writes o'.t k := (writes_iff kb' a'.2.2.2.1).2 (et ▸ (mem_sdiff.1 mk).1)
  have ne' : H' ≠ [] := fun c => by rw [c, et] at len'; simp at len'; omega
  obtain ⟨dry, ech, -, fl, -⟩ := last_stage a' kb' sn' len'
  obtain ⟨p, bp⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 dl)
  obtain ⟨o₀, root', v₀, H₀, rt', -, a₀, e₀, -, -, rest⟩ := h.runs.base _ _ _ bp
  have nf := h.unfailed A a' kb' k
  obtain ⟨-, sn₀, dry₀, mx, br⟩ := rest nf
  obtain ⟨sf, rfl⟩ := mx u o' H' a' rfl ne' op' dry
  rw [if_pos kb'] at br
  have nr (c : p.ready = true) : False := by rw [br.1.1] at c; cases c
  replace sf := sf.resolve_right fun c => nr c.1
  have eg : gist o'.t H' = gist o'.t H₀ := gist_eq sf (by
    obtain ⟨-, -, s₁, -, -, -, -, -, -, -, -, s₂, -⟩ := ((goes_iff kb').1 sn₀).stage kb' a₀.2.2.1 a₀.mem
    have : H₀.length + 1 ≠ writeK o'.t := fun c => by have := s₂.2 c; rw [← wrote_key kb', show Core.wrote _ _ _ _ = none from dry₀] at this; cases this
    omega)
  have l₀ : H₀.length = H'.length := by rw [← gist_length (t := o'.t), ← eg, gist_length]
  rw [er, rt] at rt'; cases (Prod.mk.inj (Option.some.inj rt')).2
  rw [if_neg fun c => ne' (List.eq_nil_of_length_eq_zero (by rw [← l₀, c]; rfl))] at br
  refine ⟨o', H', p, et, er, ec, rg, a', op', sn', sp, fun j => ?_, bp, ?_, ⟨br.1.1, br.1.2.congr eg⟩,
    fun v₁ o₁ H₁ a₁ e₁ n₁ p₁ d₁ => (mx v₁ o₁ H₁ a₁ e₁ n₁ p₁ d₁).imp_left fun x => eg ▸ x.resolve_right fun c => nr c.1, ?_⟩
  · by_cases c : k = i
    · subst c; obtain ⟨rfl, rfl⟩ := a.same A.1 h.static.seen a'
      exact (p₁ rfl).trans (fl ..)
    rcases h.tags.said _ _ _ _ _ (p₂ k (mem_erase.2 ⟨c, (mem_sdiff.1 mk).1⟩) (mem_sdiff.1 mk).2) with ⟨b, s, eb⟩ | ⟨o₁, x, a₁, -⟩
    · cases sp.symm.trans s; exact ((OnBytes.Core.back_said ..).symm.trans eb).trans (fl ..)
    · have := (a₁.across A.1 a).2.2.2.2.1; simp at this; omega
  · rcases h.tags.true _ _ _ sp with ⟨o₁, H₁, a₁, -, -, -, tg⟩ | ⟨_, _, _, _, _, _, _, _, bg, -, ld, -⟩
    · obtain ⟨rfl, rfl⟩ := a'.same A.1 h.static.seen a₁
      obtain ⟨root', rt', tg⟩ := tg nf (by rw [show echoAt _ = _ from ee, ech, et]; exact (mem_sdiff.1 mk).1) dry
      rw [er, rt] at rt'; cases (Prod.mk.inj (Option.some.inj rt')).2
      exact tg
    · exact (a'.ne_led A.1 bg.2.2.2.2.2.2.2.2.2 ld).elim
  · have := br.2
    simp only [wk, and_true] at this
    rw [eg]
    split_ifs at this ⊢
    swap; · exact this.resolve_left fun c => (departs_iff kb' a'.2.2.2.1).1 c.1 (et ▸ (mem_sdiff.1 mk).1)
    obtain ⟨r', v', y', w₁, s₁, en, cp⟩ := this
    refine ⟨r', v', y', w₁, s₁, fun l ml => ?_, cp⟩
    obtain ⟨b, sb, eb⟩ := en l ml
    obtain ⟨_, _, -, -, -, -, sl, -⟩ := all l (et ▸ ml)
    exact ⟨_, sl, eb.trans (congrArg (·.entry k) (h.echoed A.1 a' a₀ rfl kb' ne' l₀ (by omega) sl sb))⟩
end Both
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core

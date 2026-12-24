import MoulinHelped.Adaptive.Proof.LiesLinkFactor
import MoulinHelped.Adaptive.Proof.LiesLinkMove
import MoulinHelped.Adaptive.Proof.LiesLinkRule
/-! # The box takes over the keys of the MACs: the whole game -/
open Common.Hop
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Liar
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Brief (Caller Hosts boxL boxR)
open MoulinHelped.Adaptive.Gap MoulinHelped.Adaptive.Queue
open scoped ENNReal
variable {G : Setup} {g : Oracles} {y : Queue.Stage G × Brief.Box G} {y' : Queue.Stage G × Seen G}

theorem bound_iff : Bound g y y' ↔ ∃ ds p, y'.1.1 = { y.1.1 with committed := p } ∧ Near g y.1.1 ds p y.1.2 y'.1.2 y.2 y'.2 :=
  ⟨fun ⟨ds, p, γ, e, a, W, J, e', B, K⟩ => ⟨ds, p, e, a, W, ⟨γ, J, e'⟩, B, K⟩,
    fun ⟨ds, p, e, a, W, ⟨γ, J, e'⟩, B, K⟩ => ⟨ds, p, γ, e, a, W, J, e', B, K⟩⟩
theorem Bound.dark (L : Bound g y y') : Dark y.1 ↔ Dark y'.1 := by
  obtain ⟨ds, p, γ, -, a, W, J, e, -⟩ := L
  have := seen_less W J
  unfold Dark
  rw [a.1, a.2, e]
  exact or_congr_right ⟨Fast.Cut.torn_of this.symm, Fast.Cut.torn_of this⟩

theorem couples (guards : Guards) : Couples := by
  intro G α g A θ pay pay' hG void void' le
  rw [val_caller, val_caller]
  refine val_le_both θ (Bound g) (Dark ·.1) (Dark ·.1) (val_fixed θ _ void dark_stays) (val_fixed θ _ void' dark_stays)
    (fun _ _ L => L.dark) (fun a y y' L d => le a y y' L d fun d' => d (L.dark.2 d')) ?_ A _ _
    ⟨[], [], 0, rfl, ⟨rfl, rfl⟩, (kept_holds G g hG).1,
      ⟨rfl, nofun, nofun, nofun, ⟨rfl, rfl⟩, fun _ _ => iff_of_false nofun nofun, rfl⟩, rfl, Queued.start, nofun, ⟨nofun, nofun⟩, nofun, nofun⟩
  rintro x ⟨⟨w, h⟩, b⟩ ⟨⟨w', h'⟩, b', t, fl⟩ F F' L₀ live dead rel
  obtain ⟨ds, p, e0, L⟩ := bound_iff.1 L₀
  clear L₀
  replace rel := fun r y y' L => rel r y y' (bound_iff.2 L)
  obtain ⟨γ, J, e⟩ := L.tied
  have W := L.well
  dsimp only at L J e e0 W
  subst e0
  obtain ⟨k1, k2, -⟩ := (kept_holds G g hG).2 w h.s ds W
  rw [Queue.kernel_eq, Queue.kernel_eq, show h'.s.takes = h.s.takes from e ▸ rfl, (parts G).2 w _ x p, Up.mean_bind, Up.mean_bind, Up.mean_map]
  refine Up.mean_mono _ fun y hy => ?_
  have fr := (fronts_holds G w h.s.takes x hG W.sane).2 y hy
  rw [Queue.restOn, Queue.restOn, Up.mean_map, Up.mean_map]
  cases y with
  | said r w₁ =>
    refine (mean_ret ..).trans_le (le_of_le_of_eq ?_ (mean_ret ..).symm)
    exact rel r _ _ ⟨ds, p, rfl, L.alive, k1 w₁ fr.1 fr.2.1, ⟨γ, J.passed fr.2.1.passed, e⟩, L.queued.goes fr.2.1,
      Up.crowds_congr fr.2.1.passed ds ▸ L.guard⟩
  | late y f =>
    simp only [MoveOutcome.put, Queue.rest, L.alive.1, L.alive.2, Bool.false_eq_true, if_false]
    rw [lawWith_map, lawWith_map, Up.mean_map, Up.mean_map]
    exact after_le guards hG L _ _ _ fun r h h' e e' L' => rel _ _ _ ⟨ds, p, rfl, L'⟩
  | pass w₁ a κ f =>
    obtain ⟨I, ps⟩ := fr
    have R := k2 w₁ a κ I ps
    have sane := ps.sane
    have look : (p.lookup I).isSome = (w.committed.lookup I).isSome := lookup_rids I J.rids
    have len : p.length = w₁.committed.length := by simpa [ps.grows.passed] using congrArg List.length J.rids
    have cc := Up.crowds_congr ps.grows.passed ds
    simp only [MoveOutcome.put, Queue.rest, ps.run.2.2, Option.elim, look, ps.grows.passed, L.alive.1, L.alive.2, Bool.false_eq_true, false_or,
      show World.Sound Task.plan { w₁ with committed := p } a.transcript = w₁.Sound Task.plan a.transcript from rfl]
    by_cases c : (w.committed.lookup I).isSome
    · rw [if_pos c] at R
      rw [if_pos c, if_pos c, mean_ret, mean_ret]
      have J' := J.passed ps.grows.passed
      refine rel _ _ _ ⟨ds, p, rfl, L.alive, R.well, ⟨γ, J', e⟩, ?_, cc ▸ L.guard⟩
      have := L.queued.add (ds' := []) hG (by rw [List.append_nil]; exact L.queued.goes ps.grows) (by rw [List.append_nil]; exact R.well)
        J'.rids ps.run ps.fresh.1
      rwa [List.append_nil] at this
    rw [if_neg c] at R sane
    rw [if_neg c, if_neg c]
    by_cases sd : w₁.Sound Task.plan a.transcript
    swap
    · rw [if_pos sd, if_pos sd, mean_ret, mean_ret]
      exact dead _ _ _ _ (.inl rfl) (.inl rfl)
    have owes : w₁.Owes ds := by rw [World.Owes, ps.grows.passed]; exact W.owes.imp fun _ _ x => ⟨x.1, ps.grows.pays _ x.2⟩
    obtain ⟨-, -, index, -⟩ := firsts_holds G w₁ ds a κ I h.s hG sane owes ps.run.1 ps.run.2.1 ps.run.2.2
    have ready (aim π) : Ready (w₁.with I (w₁.added a κ aim π)) g h.s (ds ++ [w₁.due a κ h.s]) a κ I := by
      have := R sd aim π 0
      rwa [show (fun j => Pi.single .wideMask ((0 : Party G → Vals) j) : Party G → OutputShares) = 0 from funext fun _ => Pi.single_zero _,
        add_zero] at this
    rw [if_neg (not_not.2 sd), if_neg (not_not.2 sd), ← ps.grows.passed, len, mean_ask, mean_ask, watch, Up.mean_map]
    simp only [mean_sample, Up.mean_map, adds_eq _ index, adds_eq (w := { w₁ with committed := p }) _ index]
    refine firstly G g w w₁ h.s ds p γ b b' a κ I hG W J (fun t => live (.inr t)) ps (Option.not_isSome_iff_eq_none.1 c) sd ready
      (fun v e => F (f .quiet, (w₁.with I v, queue h ((w₁.with I v).entryAt I a κ)), e))
      (fun v e => F' (f .quiet, (World.with { w₁ with committed := p } I v,
        queue h' ((World.with { w₁ with committed := p } I v).entryAt I a κ)), e, t, fl || decide (Breaks b' t (.inl w₁.committed.length))))
      fun aim π v' e₁ e₁' γ' J' same => ?_
    refine rel _ _ _ ⟨_, p ++ [(I, v')], rfl, L.alive, (ready aim π).well, ⟨γ', J', e.trans same.symm⟩,
      L.queued.add hG (L.queued.goes ps.grows).first (ready aim π).well J'.rids ps.run ps.fresh.1, ?_⟩
    rw [Up.crowds_with owes.length_eq, cc, decide_eq_false (show ¬ Breaks b' t (.inl w₁.committed.length) from id), Bool.or_false]
    exact (guards G g w h.s ds p γ b b' t fl hG W J L.guard).2.2.2 _
end MoulinHelped.Adaptive.Liar

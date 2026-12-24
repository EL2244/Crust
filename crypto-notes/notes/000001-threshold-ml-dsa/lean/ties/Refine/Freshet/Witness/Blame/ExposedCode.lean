import Refine.Freshet.Witness.Blame.Exposed
import Refine.Freshet.Witness.Blame.CaughtNeeded
import Refine.Freshet.Proof.Prepare.All
/-! # Expose on the crate's call, and a run that meets its premises -/
noncomputable section
namespace Refine.Freshet.Prepare.Caught
open Common Rust Spec Classical Honest Blame
open Aeneas Aeneas.Std Aeneas.Std.WP freshet freshet.prepare
open Refine.RangeKeys.Spec (cut)
open Refine.Nilas (byteList)

theorem exposure : Exposure := ⟨fun _ _ hs hL _ ok _ hk => exposed hs hL ok hk, fun O grp g U hL j hj hb k rs hk =>
  spec_mono ((Prepare.exposes O g grp U.at j hj hb).2 k rs hk) fun _ h =>
    h.1 ▸ exposed U.group.setting.ok hL hj.1 (by rwa [show (judgingOf j).counted.dealers = nats _ from rfl, nats_length]) _⟩

theorem exposedLive : ExposedLive := by
  obtain ⟨R, h⟩ := ones
  obtain ⟨out, F⟩ := tilts h.toSeven
  have ok := judged_ok h.toSeven F
  have o := opens_all h.toSeven F
  have n7 : (judged R out).counted.dealers.length = 7 := by show R.S.length = 7; rw [h.all]; rfl
  have e7 : (judged R out).counted.dealers[6]! = 7 := (place h.toSeven (k := 6) (by omega)).1
  have sub : [7].Sublist (judged R out).counted.dealers := by show [7].Sublist R.S; rw [h.all]; decide
  have rep : Replied R.O R.g _ _ _ [1, 2, 3] (after R out) := fun l hl => ⟨_, _, _, facing_state h.toSeven F hl, rfl, sends h.toSeven hl⟩
  have ex : ∀ l, ∃ w, l ∈ [1, 2, 3] → Part R.O R.g (judged R out) (after R out l) 7 w := fun l => by
    by_cases hl : l ∈ [1, 2, 3]
    · have f := inv h.ok h.std.lengths (facing_state h.toSeven F hl)
      obtain ⟨w, a, -⟩ := (sent_of h.ok f (read_of o) (sends h.toSeven hl)).shows h.ok f.ok.1 (read_of o) sub
      exact ⟨_, fun _ => ⟨[7], w, 0, sub, a, Nat.one_pos, rfl, rfl⟩⟩
    · exact ⟨[], fun c => absurd c hl⟩
  choose w hw using ex
  have parts : ∀ l ∈ [1, 2, 3], Part R.O R.g (judged R out) (after R out l) 7 [w 1, w 2, w 3][l - 1]! := fun l hl => by
    have := hw l hl
    fin_cases hl <;> exact this
  have E := exposed h.ok h.std.lengths ok (k := 6) (by omega) [w 1, w 2, w 3]
  have f2 : R.g.s.f = 2 := by rw [h.n]; rfl
  have named := ((E.catches _ _ _ _ _ o rep (by decide) (e7 ▸ parts)).1 (by rw [f2]; decide)).resolve_right (not_holds h F)
  refine ⟨R.O, R.g, h.n, h.std.lengths, _, _, _, judged R out, 6, after R out, _, ok, o, rep, by omega, e7, parts, not_holds h F,
    ⟨(shape_eq h.toSeven F).2.2, (examined h F (k := 6) (by omega)).2.1⟩, fun p => ⟨fun m => by_contra fun n => ?_, fun e => e ▸ e7 ▸ named⟩⟩
  rcases (E.names p (e7 ▸ n)).1 m with a | ⟨a, b⟩
  · rw [(shape_eq h.toSeven F).2.2] at a; cases a
  obtain ⟨s, len⟩ := List.mem_filter.1 a
  have low := (ok.2.2.1.2 p s).1
  have pos : 0 < (judged R out).counted.dealt.shape.showingLen R.g := by
    have := ok.1.1.1.sizes h.ok; have := ok.1.1.1.2.2.2; unfold Shape.showingLen Shape.lots Shape.keyLots; omega
  have hp : p ∈ [1, 2, 3] := by_contra fun c => by
    rw [getElem!_neg _ (p - 1) (by simp at c ⊢; omega)] at len
    exact pos.ne (of_decide_eq_true len)
  obtain ⟨y, o', x, f, rfl, e⟩ := rep p hp
  exact b (E.stands y o' _ x _ _ _ f o e (e7 ▸ parts _ hp)).2

end Refine.Freshet.Prepare.Caught

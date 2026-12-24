import Stateless.Steps.Proof.Completes.Dealer
/-! # An honest evaluator's rounds, up to the unmasking -/
noncomputable section
namespace Stateless.Steps.Honest
open Classical Finset Function Common
open Nunatak.Adder (Bit)
open Nunatak.Engine (B32 B64 encodeTag)

namespace Scene
variable {P : Setup} {Q : Type} {R : Q → Type} (w : Scene P Q R)

/-- Reply `n` of the evaluator in place `y` is that of the session, and it holds what the next reply needs. -/
def Gives (y : Place) (n : ℕ) (x : Option (Said P × Run P Unit)) : Prop :=
  ∃ said z, x = some (said, z) ∧ w.Says n y said ∧ w.Drawn y (n + 1) z ∧ (y ≠ 0 → w.Holds y (n + 1) z)

/-- The part of replies 1 to `E + 1` that follows the taking of the messages. -/
def opening (y : Place) (n : ℕ) (z : Run P Unit) : OptionT (Prog Q R) (Said P × Run P Unit) :=
  let shares := w.sharesOf y n z
  let z' := { z with mine := z.mine + shares }
  if n ≤ w.s.C.E then pure (.only fun x => if x = across y then some (.sealed (shares, 0)) else none, z') else OptionT.lift do
    let salt ← w.h.draw (.salt w.pair (z.views 0))
    let VP ← w.h.ro (.prover y (z.views n) (some (salt, shares)))
    let (ms, c) ← prove w.h (.seed (w.s.party (across y))) w.pair salt VP (tables w.s fun k i => w.s.C.openerRel₁ (w.halfOf y z' k i))
      (tables w.s fun k i => w.s.C.openerRel₂ (if y = 1 then 1 else 0) (w.r k i) ((z.mine + z.theirs).at k i)
        ((z.mine + shares).at k i))
    pure (.only fun x => if x = across y then some (.sealed (shares, ms, 0)) else if x = 0 then
      some (.sealed (0, 0, c, VP, 0)) else none, z')

variable {w} {y : Place} {n : ℕ} {z : Run P Unit}

theorem ev_opening (hn : n ≤ w.s.C.E) (hy : y ≠ 0) (z : Run P Unit) :
    ev w.o (evaluatorRound w.h w.A w.s w.l w.g y (n + 1) (w.inbox n y) z) = ev w.o (w.opening y (n + 1)
      { z with got := z.got + (if y = 2 then w.dealtAt n else 0),
               theirs := z.theirs + if 1 ≤ n then w.shares (across y) n else 0 }) := by
  have h₁ (h : y = 2) : ev w.o (bodyFrom (w.inbox n y) 0) = some (w.read n 0 2) := by
    subst h; exact w.ev_bodyFrom ((due_low hn _ _).2 (by simp))
  have h₂ (h : 1 ≤ n) : ev w.o (bodyFrom (w.inbox n y) (across y)) = some (w.read n (across y) y) :=
    w.ev_bodyFrom ((due_low hn _ _).2 (.inr ⟨h, (across_ne hy).1, (across_ne hy).2.2.symm⟩))
  unfold evaluatorRound
  dsimp only
  rw [if_neg (by omega), if_pos (by omega)]
  by_cases e₁ : y = 2 <;> by_cases e₂ : 1 ≤ n
  · rw [if_pos e₁, if_pos e₁, if_pos e₂, ev_bind, ev_map, h₁ e₁, Option.map_some, Option.bind_some, if_pos (by omega), ev_bind,
      ev_map, h₂ e₂, Option.map_some, Option.bind_some, w.read_dealt hn, w.read_shares (by omega) hy]
    rfl
  · rw [if_pos e₁, if_pos e₁, if_neg e₂, ev_bind, ev_map, h₁ e₁, Option.map_some, Option.bind_some, if_neg (by omega), ev_bind,
      ev_pure, Option.bind_some, w.read_dealt hn]
    rfl
  · rw [if_neg e₁, if_neg e₁, if_pos e₂, ev_bind, ev_pure, Option.bind_some, if_pos (by omega), ev_bind,
      ev_map, h₂ e₂, Option.map_some, Option.bind_some, w.read_shares (by omega) hy]
    rfl
  · rw [if_neg e₁, if_neg e₁, if_neg e₂, ev_bind, ev_pure, Option.bind_some, if_neg (by omega), ev_bind, ev_pure, Option.bind_some]
    rfl

theorem opening_gives (h1 : 1 ≤ n) (hn : n ≤ w.s.C.E + 1) (hy : y ≠ 0) (hd : w.Drawn y (n + 1) z) (hg : y = 2 → z.got = w.gotTo n)
    (hm : z.mine = w.upTo y n) (ht : z.theirs = w.upTo (across y) n) : w.Gives y n (ev w.o (w.opening y n z)) := by
  have hs := hd.sharesOf_eq hy hg hm ht
  have hd' : w.Drawn y (n + 1) { z with mine := z.mine + w.shares y n } := ⟨hd.1, hd.2, hd.3⟩
  have hh : w.Holds y (n + 1) { z with mine := z.mine + w.shares y n } :=
    ⟨hg, by rw [← upTo_succ, ← hm], ht, fun h => by omega, fun h => by omega⟩
  unfold opening
  dsimp only
  rw [hs]
  by_cases e : n ≤ w.s.C.E
  · rw [if_pos e]
    refine ⟨_, _, rfl, fun x => ?_, hd', fun _ => hh⟩
    rw [due_low e]
    by_cases hx : x = across y
    · exact .inr ⟨.inr ⟨h1, hy, hx⟩, _, if_pos hx, by rw [read, body, if_pos e, if_neg hy]⟩
    · exact .inl ⟨by simp [hy, hx], if_neg hx⟩
  · obtain rfl : n = w.s.C.E + 1 := by omega
    rw [if_neg e, T₁_eq hy fun k i hu => hd'.halfOf_eq le_rfl hy le_rfl hg hu, hm, ht, upTo_succ, T₂_eq hy hy le_rfl le_rfl,
      hd.views (w.s.C.E + 1) (by omega), hd.views 0 (by omega), ev_lift]
    simp only [res_bind, w.ro_eq, w.dr_eq, res_prove, Option.bind_some, res_pure]
    refine ⟨_, _, rfl, fun x => ?_, ⟨hd.1, hd.2, hd.3⟩, fun _ => ⟨hg, rfl, rfl, fun h => by omega, fun h => by omega⟩⟩
    rw [due_one]
    by_cases hx : x = across y
    · refine .inr ⟨by rw [hx]; exact (across_ne hy).2.1.symm, _, if_pos hx, ?_⟩
      simp only [read, body, e, if_false, if_true, hy, hx, (across_ne hy).1, lv, salt, VP, k₁, k₂]
      rw [if_neg hy, if_neg hy]
    · by_cases hx' : x = 0
      · refine .inr ⟨by rw [hx']; exact hy, _, (if_neg hx).trans (if_pos hx'), ?_⟩
        simp only [read, body, e, if_false, if_true, hy, hx', cn, salt, VP, k₁, k₂]
        rw [if_neg hy, if_neg hy]
      · refine .inl ⟨?_, (if_neg hx).trans (if_neg hx')⟩
        clear * - hy hx hx'; revert x y; decide

theorem evaluator_zero (hy : y ≠ 0) (hd : w.Drawn y 1 z) (hh : w.Holds y 0 z) (inbox : Place → Option (Payload P)) :
    w.Gives y 0 (ev w.o (evaluatorRound w.h w.A w.s w.l w.g y 0 inbox z)) := by
  unfold evaluatorRound
  dsimp only
  rw [if_pos rfl]
  exact ⟨_, _, rfl, fun x => .inl ⟨by simp [due_low, hy], rfl⟩, hd, fun _ => ⟨hh.got, hh.mine.trans (w.upTo_congr _ (by omega)),
    hh.theirs, fun h => by omega, fun h => by omega⟩⟩

theorem evaluator_low (hn : n ≤ w.s.C.E) (hy : y ≠ 0) (hd : w.Drawn y (n + 2) z) (hh : w.Holds y (n + 1) z) :
    w.Gives y (n + 1) (ev w.o (evaluatorRound w.h w.A w.s w.l w.g y (n + 1) (w.inbox n y) z)) := by
  rw [ev_opening hn hy]
  refine opening_gives (by omega) (by omega) hy ⟨hd.1, hd.2, hd.3⟩ (fun e => ?_) hh.mine ?_
  · dsimp only; rw [if_pos e, hh.got e]; exact w.gotTo_succ n
  · dsimp only; rw [hh.theirs]
    split_ifs
    · exact w.upTo_succ _ n
    · rw [add_zero]; exact w.upTo_congr _ (by omega)

theorem evaluator_check (hy : y ≠ 0) (hd : w.Drawn y (w.s.C.E + 3) z) (hh : w.Holds y (w.s.C.E + 2) z) :
    w.Gives y (w.s.C.E + 2) (ev w.o (evaluatorRound w.h w.A w.s w.l w.g y (w.s.C.E + 2) (w.inbox (w.s.C.E + 1) y) z)) := by
  have ho := across_ne hy
  have ht : z.theirs + w.shares (across y) (w.s.C.E + 1) = w.upTo (across y) (w.s.C.E + 2) := by
    rw [hh.theirs]; exact w.upTo_succ ..
  have two : res w.o (verifyTwo w.h w.pair (w.salt (across y)) (w.VP (across y)) (w.lv (across y)) (w.T₂ (across y))) =
      some (w.p₂ (across y), w.cn (across y)) := by
    rw [show w.pair = w.k₂ (across y) by rw [k₂, if_neg ho.1]]; exact w.res_verifyTwo ..
  have hsalt : w.dr (.salt w.pair (w.V 0)) = w.salt (across y) := by rw [salt, k₂, if_neg ho.1]
  have hVP : w.ro (.prover (across y) (w.V (w.s.C.E + 1)) (some (w.salt (across y), w.shares (across y) (w.s.C.E + 1)))) =
    w.VP (across y) := by rw [VP, if_neg ho.1]
  have hT : ∀ z' : Run P Unit, z'.stA = z.stA → z'.stB = z.stB → z'.got = z.got →
      (tables w.s fun k i => w.s.C.dealerRel (decide (y = 1))
        ((if y = 1 then z'.half₁ w.h w.A w.s w.l else z'.half₂ w.h w.A w.s w.l) k i)) = if y = 1 then w.T₁ 0 else w.T₂ 0 := by
    intro z' h1 h2 h3
    have (k i) (hu : w.s.Uses k i) := hd.halfOf_eq (by omega) hy le_rfl hh.got hu
    simp only [halfOf, half] at this
    unfold Run.half₁ Run.half₂ at this ⊢
    rw [h1, h2, h3]
    obtain rfl | rfl := evaluator_cases hy <;> exact w.valid.tables_congr fun k i hu => congrArg _ (this k i hu)
  have tags : ∀ k p, (Nunatak.Engine.decodeTag ((w.read (w.s.C.E + 1) 0 y).tags k p)).isSome := fun k p => by
    rw [read_tags]; rfl
  have out : w.Says (w.s.C.E + 2) y (.only fun x => if x = across y then
      some (.sealed (0, 0, 0, w.ro (.used (w.cn 0)), if y = 1 then w.p₁ 0 else w.p₂ 0, 0, 0)) else none) := fun x => by
    rw [due_two]
    by_cases hx : x = across y
    · refine .inr ⟨by rw [hx]; exact ⟨ho.2.1.symm, ho.1⟩, _, if_pos hx, ?_⟩
      simp only [read, body, show ¬ w.s.C.E + 2 ≤ w.s.C.E by omega, Nat.add_left_cancel_iff, Nat.reduceEqDiff, if_false, if_true, hy]
    · refine .inl ⟨?_, if_neg hx⟩
      clear * - hy hx; revert x y; decide
  unfold evaluatorRound
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl, ev_bind, w.ev_bodyFrom ((due_one _ _).2 ho.2.1), Option.bind_some, ev_bind,
    w.ev_bodyFrom ((due_one _ _).2 hy.symm), Option.bind_some, w.read_shares le_rfl hy, w.read_levels hy, ht, hh.mine,
    hd.views (w.s.C.E + 1) (by omega), hd.views 0 (by omega), ev_bind, ev_lift, w.dr_eq, Option.bind_some]
  erw [hsalt]
  rw [ev_bind, ev_lift, w.ro_eq, Option.bind_some, hVP, ev_bind, ev_lift]
  erw [T₂_eq ho.1 hy (by omega) (by omega), two]
  simp only [Option.bind_some, ev_bind, ev_lift, w.ro_eq, hT, read_mac_dealer]
  obtain rfl | rfl := evaluator_cases hy
  · have one : ev w.o (verifyOne w.h (.seed w.s.S.E₂) (w.ro (.prover 0 (w.V (w.s.C.E + 1)) none)) (w.cn 0) (w.T₁ 0)) =
        some (w.p₁ 0) := w.ev_verifyOne ..
    simp only [if_true, ev_bind, ev_map, read_coins_dealer, one, Option.map_some, Option.bind_some, ev_lift, w.ro_eq, ev_need _ tags,
      ev_pure]
    simp only [read_tags, Option.getD_some]
    exact ⟨_, _, rfl, out, ⟨hd.1, hd.2, hd.3⟩, fun _ => ⟨fun h => absurd h (by decide), w.upTo_congr _ (by omega), rfl,
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun h => by omega⟩⟩
  · have two' : res w.o (verifyTwo w.h (.seed w.s.S.E₁) (w.dr (.salt (.seed w.s.S.E₁) (w.V 0)))
        (w.ro (.prover 0 (w.V (w.s.C.E + 1)) none)) (w.lv 0) (w.T₂ 0)) = some (w.p₂ 0, w.cn 0) := w.res_verifyTwo ..
    simp only [show (2 : Place) ≠ 1 by decide, if_false, ev_bind, res_bind, w.dr_eq, read_levels_dealer, two', Option.bind_some,
      ev_lift, w.ro_eq, ev_need _ tags, ev_pure]
    simp only [read_tags, Option.getD_some]
    exact ⟨_, _, rfl, out, ⟨hd.1, hd.2, hd.3⟩, fun _ => ⟨fun h => (hh.got h).trans (w.gotTo_congr (by omega)),
      w.upTo_congr _ (by omega), rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun h => by omega⟩⟩

theorem evaluator_unmask (hy : y ≠ 0) (hd : w.Drawn y (w.s.C.E + 4) z) (hh : w.Holds y (w.s.C.E + 3) z) :
    w.Gives y (w.s.C.E + 3) (ev w.o (evaluatorRound w.h w.A w.s w.l w.g y (w.s.C.E + 3) (w.inbox (w.s.C.E + 2) y) z)) := by
  have ho := across_ne hy
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := hh.checks le_rfl
  have tops : topsOf w.s (if y = 1 then z.half₁ w.h w.A w.s w.l else z.half₂ w.h w.A w.s w.l) = w.tops y :=
    tops_eq fun k i hu => hd.halfOf_eq (by omega) hy (by omega) hh.got hu
  unfold evaluatorRound
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, ev_bind, w.ev_bodyFrom ((due_two _ _).2 ⟨ho.2.1, hy⟩),
    Option.bind_some, ev_bind, w.ev_bodyFrom ((due_two _ _).2 ⟨hy.symm, hy⟩), Option.bind_some, ev_bind, ev_need, Option.bind_some,
    w.unmask_eq, tops, c₅, ev_bind, ev_pure, Option.bind_some]
  · refine ⟨_, _, rfl, fun x => ?_, ⟨hd.1, hd.2, hd.3⟩, fun _ => ⟨fun h => (hh.got h).trans (w.gotTo_congr (by omega)),
      hh.mine.trans (w.upTo_congr _ (by omega)), hh.theirs.trans (w.upTo_congr _ (by omega)),
      fun _ => ⟨c₁, c₂, c₃, c₄, rfl, c₆⟩, fun _ => rfl⟩⟩
    rw [due_three]
    by_cases hx : x = across y
    · refine .inr ⟨⟨hy, hx⟩, _, if_pos hx, ?_⟩
      simp only [read, body, show ¬ w.s.C.E + 3 ≤ w.s.C.E by omega, Nat.add_left_cancel_iff, Nat.reduceEqDiff, if_false]
      rfl
    · exact .inl ⟨by simp [hx], if_neg hx⟩
  · rw [(w.read_verdict y).1, (w.read_verdict y).2, (w.read_used ho.1 y).1, (w.read_used ho.1 y).2, c₁, c₂, c₃, c₄]
    refine ⟨rfl, w.tested _, rfl, ?_⟩
    obtain rfl | rfl := evaluator_cases hy <;> exact w.tested 0
end Scene
end Stateless.Steps.Honest

import Refine.Freshet.Witness.Blame.UnnamedStays
import Refine.Freshet.Witness.Honest.Played
import Refine.Freshet.Proof.Prepare.Guards
/-! # The same on the crate's calls -/
noncomputable section
namespace Refine.Freshet.Prepare.Unnamed
open Common Rust Spec Classical Honest Blame
open Aeneas Aeneas.Std Aeneas.Std.WP freshet freshet.prepare
open Refine.RangeKeys (Gives)

theorem read_gives {α β ε ε' : Type} {k : ε → ε'} {f : α → β} {I : α → Prop} {r : core.result.Result α ε}
    {s : Except ε' β} (h : Gives k f I r s) : read k f r = s := by
  cases r
  exacts [h.1.symm, Eq.symm h]
theorem Facing.began {O g y out c x} (h : Facing O g y out c x) : c.Began g O := by
  induction h with
  | starts _ _ _ e => exact Began.new e
  | keeps _ _ _ _ _ ih => exact Began.take ih ..
  | takes _ _ _ _ ih => exact ih
  | hears _ _ _ ih => exact Began.judge ih ..
  | drops _ _ ih => exact ih
theorem Reached.began {O g y out d s} (h : Reached O g y out d s) : match s with
    | .checking c _ => c.Began g O
    | .counted _ _ k => k.dealt.Began g O
    | .judging _ _ _ _ j _ => j.counted.dealt.Began g O
    | .planned _ _ p _ => p.counted.dealt.Began g O
    | .opened _ => True := by
  induction h with
  | starts f => exact Facing.began f
  | keeps _ _ _ _ _ ih => exact Began.take ih ..
  | takes _ _ _ _ ih => exact ih
  | hears _ _ _ _ ih => exact Began.judge ih ..
  | drops _ _ ih => exact ih
  | counts _ _ _ e _ ih => exact Began.count ih e
  | sifts _ _ _ e _ ih => exact Began.spares ih e
  | settles _ _ _ _ _ ih => exact Began.settle ih ..
  | exposes _ _ _ _ ih => exact ih
  | plans _ _ e ih => exact Began.plan ih e
  | opens => trivial

theorem onCalls : OnCalls := by
  intro X O grp g U hL
  have hs := U.group.setting.ok
  have Ck := Prepare.checks O g grp U.at
  have J := Prepare.judges O g grp U.at
  have Tb := Prepare.tabulates O g grp U.at
  refine ⟨fun rs seed right => ⟨fun k ok hb => ?_, fun p ok hb => ?_⟩, fun y out d x => ?_⟩
  · exact spec_mono ((J.1 k rs seed ok).2 hb) fun r h => read_gives h ▸ (decodings O g hs _ _ right).1 _ ok
  · exact spec_mono ((Tb rs).1 p seed ok hb) fun r h => read_gives h ▸ (decodings O g hs _ _ right).2 _ ok.1 ok.2.1.1
  intro R
  have free := (stays O g hs hL y out d).1
  refine ⟨fun c l a b h => ?_, fun req seed => ⟨fun k rs h => ?_, fun replies j₀ j es good deal h => ?_, fun p plan rs good h un => ?_⟩⟩
  · have C := Ck.2 c (h.checking_ok hs hL)
    refine ⟨free _ h, fun k => spec_mono (C.1 h.began l a b).1 fun ⟨_, z⟩ e => ?_, fun k => spec_mono (C.1 h.began l b b).2.2 fun z e => ?_,
      ?_, fun salt => spec_mono (C.2.2 salt h.began) ?_⟩
    · show R (.checking (checkingOf z) x)
      exact (show checkingOf z = _ from congrArg Prod.snd e.1) ▸ .keeps _ _ _ h k
    · exact e.1 ▸ .hears _ _ h k
    · by_cases hl : l.val ∈ g.s.parties
      · exact spec_mono (C.2.1 l hl).2.2 fun z e => e.1 ▸ .drops _ h
      · rw [((outside O g grp U.at).1 c l (h.checking_ok hs hL) hl).2.2]
        exact (spec_ok _).2 h
    · rintro _ e k rfl pts
      exact .counts (bytes salt.val) h (by rw [bytes_length]; exact salt.property) e.1 pts
  · refine spec_mono ((J.1 k rs seed (h.counted_ok hs hL)).2 h.began) ?_
    rintro _ e j rfl
    exact ⟨e.2, .sifts _ _ h e.1⟩
  · obtain ⟨fit, same, ok⟩ := h.judging_fit hs hL
    have m : Matches j es.val := .intro (right := deal) <| nats_inj (by
      rw [nats, List.map_map]
      exact (List.map_map (f := examinedOf) (g := Examined.dealer)).symm.trans fit)
    have P := (J.2 j good).2.2.1 es.deref
    rw [deref_val] at P
    refine ⟨spec_mono (P.1 m) fun r e => e ▸ free _ h, fun l D w sh => spec_mono (P.2.2 l D w h.began m ?_) fun ⟨j', fs⟩ e => ⟨e.2.1, e.2.2.2, ?_⟩,
      fun k rs sh => spec_mono ((Prepare.exposes O g grp U.at j good h.began).2 k rs ?_) fun j' e => ⟨e.2, fun z hz => ?_, e.1 ▸ .exposes _ _ h sh⟩,
      spec_mono ((J.2 j good).2.2.2 es seed h.began m) ?_⟩
    · have a := sh.1.length_le
      have b := rising_length ok.1.2.1
      have := hs.2
      rw [same, nats_length] at a
      omega
    · have := Reached.settles _ _ _ h sh
      rwa [← e.1] at this
    · have a := sh.1
      rwa [same, show (judgingOf j).counted.dealers = nats _ from rfl, nats_length] at a
    · exact (deal z hz).trans (Std.Array.ext _ _ (bytes_inj.1 (congrArg (·.counted.deal) e.1).symm))
    · rintro _ e p rfl
      have r := Reached.plans _ h e.1
      exact ⟨e.2, free _ r, r⟩
  · obtain ⟨ok, pk, curve⟩ := h.planned_curve hs hL (owned rs.val) (bytes seed.val)
    refine spec_mono ((Tb rs).1 p seed good h.began) fun r e => ?_
    have reach : R (.opened (read stopOf tablingOf r)) := read_gives e ▸ .opens _ _ h un
    have tab := (decodings O g hs (owned rs.val) (bytes seed.val) _).2 _ ok pk curve un.2.1
    rw [← read_gives e] at tab
    refine ⟨reach, ?_⟩
    have n := free _ reach
    cases r with
    | Ok t => exact spec_mono ((Tb rs).2.1 t e.2).2.1 fun N eN => eN ▸ n
    | Err f =>
      obtain ⟨i, -, ei, -⟩ := tab
      obtain ⟨f, N⟩ := f
      cases f <;> cases ei
      exact ⟨⟨_, rfl, fun c => n (List.mem_cons.2 (.inl c.symm))⟩, fun c => n (List.mem_cons.2 (.inr c))⟩

end Refine.Freshet.Prepare.Unnamed

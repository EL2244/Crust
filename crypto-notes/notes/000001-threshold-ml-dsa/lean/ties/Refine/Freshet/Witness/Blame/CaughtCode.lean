import Refine.Freshet.Witness.Blame.Caught
import Refine.Freshet.Witness.Blame.Later
import Refine.Freshet.Witness.Honest.Live
import Refine.Freshet.Proof.Prepare.All
/-! # The same tests on the crate's calls, and a run that meets their premises -/
noncomputable section
namespace Refine.Freshet.Prepare.Caught
open Common Rust Spec Classical Honest Blame
open Aeneas Aeneas.Std Aeneas.Std.WP freshet freshet.prepare
open Fips204.Keccak (cshake256)

theorem onCode : OnCode := by
  intro X O grp g U hL
  have hs := U.group.setting.ok
  have J := Prepare.judges O g grp U.at
  refine ⟨fun x i front pc hx => ?_, fun j hj hb => ⟨fun k hk => ?_, fun es L he same hD => ?_⟩⟩
  · refine spec_mono ((Prepare.dealings O g grp U (arr 64#usize 0) (arr 32#usize 0) front).2.2.2.2.2.1 x i pc fun _ => hx) ?_
    rintro ⟨v | e, x'⟩ h <;> exact (congrArg (Kept O g _ _ _ _) h.1).mp (kept hx.1 _ _ _)
  · exact spec_mono ((J.2 j hj).2.1 k hb hk) fun e h => h.1 ▸ fitted hs hj.1 _
  · have m : Matches j es.val := .intro (right := same) <| nats_inj (by
      have := congrArg (List.map Examined.dealer) he
      rw [results_dealers, List.map_map] at this
      rw [nats, List.map_map]; exact this)
    refine spec_mono (fold_pure (a := fun r : coordinator.Judging × Slice coordinator.Examined => (judgingOf r.1, r.2.val.map examinedOf))
      (f := fun r (a : Usize × Slice U8 × Slice U8) => r.1.settle O g r.2 a.1.val (nats a.2.1.val) (bytes a.2.2.val))
      (I := fun r => JudgingGood g r.1 ∧ Matches r.1 r.2.val ∧ (judgingOf r.1).counted.dealt.Began g O) (fun a ha r hr =>
        spec_mono (((J.2 r.1 hr.1).2.2.1 r.2).2.2 a.1 a.2.1 a.2.2 hr.2.2 hr.2.1 (hD a ha)) fun ⟨y, _⟩ h =>
          ⟨h.1, h.2.1, h.2.2, (show judgingOf y = _ from congrArg Prod.fst h.1) ▸ Began.settle hr.2.2 ..⟩) ⟨hj, m, hb⟩) fun r h => ?_
    have := sifted hs hL hj.1 (L.map fun a => (a.1.val, nats a.2.1.val, bytes a.2.2.val))
    rw [hearing, List.foldl_map, ← he] at this
    exact (congrArg (Sifted O g _ _ ·.2) h.1).mpr this

theorem siftedLive : SiftedLive := by
  obtain ⟨ρ, ex⟩ : ∃ ρ : Rho, (Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (.ofFn ρ)).isSome := ⟨_, expands⟩
  let g : Group := ⟨⟨7⟩, ⟨[], distinct 7, []⟩, ρ, 0⟩
  have hs : Lawful (Honest.oracles cshake256) g := standard ex
  obtain ⟨u, -, sg, hf, -, S, sh, -⟩ := fair_all (g := g) (by decide : 4 ≤ 7 ∧ 7 ≤ 128) (Honest.signs g.m) (views := 1) (span := 1) (by omega) shapes_fit.1
  have h : Seven (runOf (Honest.oracles cshake256) g u) := ⟨(Honest.vouches hs hf sg (distinct_facts (by decide)).1).toDeals, rfl, S, fun _ _ _ => rfl⟩
  generalize hR : runOf (Honest.oracles cshake256) g u = R at h
  have eO : Hashed [] R.O := hR ▸ Honest.hashed fun _ _ => rfl
  have eS : R.sh = ⟨[1], 0, 1, 1, 48, 15, 0⟩ := hR ▸ sh
  obtain ⟨out, F⟩ := forged h
  have ex : ∀ l, ∃ s, l ∈ five → ∃ cols, (echoed R l).spares R.O R.g (tags R l) = .ok (s, answer R l, cols) := fun l => by
    by_cases hl : l ∈ five
    · obtain ⟨s, cols, e⟩ := spares_eq h hl; exact ⟨s, fun _ => ⟨cols, e⟩⟩
    · obtain ⟨s, -⟩ := spares_eq h (l := 1) (by decide); exact ⟨s, fun c => absurd c hl⟩
  choose s hs using ex
  have a0 := Blame.results_at h F (k := 0) (by omega)
  refine ⟨R.O, R.g, eO, h.n, h.std.lengths, left R out, ask R, R.on (five ++ [6]) (answer R) [], judging R out, [(6, [1], shows R)], s,
    judging_ok h F, (left_facts h F).2.1.trans eS, ⟨R.salt, _, [], _, [], h.salt, Blame.count_eq h F, opens_eq h F [], rfl⟩, fun l hl => ?_, (by decide : 0 < 5), fun l hl mis => ?_,
    a0.2.2.2.1, rfl, ?_⟩
  · obtain ⟨cols, e⟩ := hs l hl
    refine ⟨_, _, _, (left_facts h F).1 l hl, rfl, _, _, _, _, _, echo_eq h l, e, ?_⟩
    rw [show (Blame.holds R out l).session.me = l from congrArg (·.session.me) (holds_check l)]
    exact on_mem h.rises.2 _ _ (List.mem_append_left _ hl)
  · rw [a0.2.2.2.1] at mis
    exact absurd (List.mem_singleton.1 mis) (h.honest hl).2.2.1
  · exact (congrArg (·.2[0]!.passes) (settles h F).2.1).trans a0.2.2.1

end Refine.Freshet.Prepare.Caught

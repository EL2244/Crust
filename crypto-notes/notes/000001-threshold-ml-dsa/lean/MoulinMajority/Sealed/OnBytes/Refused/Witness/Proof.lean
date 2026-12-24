import MoulinMajority.Sealed.OnBytes.Refused.Witness.Spec
import MoulinMajority.Sealed.OnBytes.Witness.Wins
import MoulinMajority.Sealed.OnBytes.Refused.Main
/-! # A fixed output wins beside an honest member -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions (types holding mine drive drive_calls startsBatch)
open MoulinMajority.Witness hiding honest Keys Ready Signs
open MoulinMajority.Witness.More MoulinMajority.Linking.Mch
open Shared.Games Shared.Gauss Moulin Moulin.Proof Moulin.Engine
open Moulin.Proof.Box (Ora X)

theorem wins' : ∃ (G : Setup) (N : Setting G Unit) (a : Forgery (types G Unit)) (i : Party G), G.Ok ∧ N.Apart ∧ i ∈ a.origin.com.parties ∧ i ∉ G.corrupt ∧
    ∀ level, 0 < forgeryOnBytes N level fun _ => pure a := by
  obtain ⟨key, xs, l, w, s, cy, home, hT0, -, hfit, no, m, -⟩ := Seen.keyed fineTable fun _ _ _ _ => rfl
  obtain ⟨numbered, apart⟩ := apart_bytes
  let N : Setting (trio 1) Unit := ⟨((fun _ => ((), fun k => decide (k = key))) <$> drive l : Sessions.Moves _ _), fun _ _ => 3, 0, numbered, fun _ => []⟩
  let o : (z : Octet (trio 1)) → Octet.Ans (trio 1) z := fun | .inl z => fineTable z | .inr (.inl f) => ofBytes f 0 | .inr (.inr x) => x.law.support_nonempty.some
  let kept := s.stored.filter fun y => decide (y.2.1 = key) && decide (y.2.1.committee = 0)
  let pub : (types (trio 1) Unit).Pub := (kept.map (·.2.1), ())
  let h := holding (trio 1) Unit N.level pub.1 key
  let σ := Correct.assemble (key.pk 0) (enc' 14 0) ⟨least (tb key).row 0 (enc' 14 0) 0, take 48 Live.fineOut, Live.fineBall⟩
    (Correct.offset (least (tb key).row 0 (enc' 14 0) 0))
  let log : Log (layered N.form) := ⟨pub, []⟩
  have e : N.form.driver = (fun _ => ((), fun k => decide (k = key) && decide (k.committee = 0))) <$> drive l := Functor.map_map (f := Prog _ _) ..
  have mk : key ∈ pub.1 := by
    obtain ⟨v, hv⟩ := hfit.2.2.1 ⟨0, by decide⟩ (mem_sdiff.2 ⟨by rw [trio_on_zero]; exact mem_univ _, notMem_empty _⟩)
    exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hv, by simp [home]⟩, rfl⟩
  have hon (h c) : (model N.form).Honest log h c := ⟨⟨c, rfl, trivial⟩, fun ⟨i, _, v, _⟩ => nomatch v⟩
  have some' {P} (a : (model N.form).Enough log h P) : ∃ c, P c := by
    by_contra v
    exact absurd (le_trans a (card_le_card (t := ∅) fun c m => (mem_filter.1 m).2.elim (fun u => (v ⟨c, u⟩).elim) fun u => (u (hon _ c)).elim)) (by show ¬ 3 ≤ 0; decide)
  have stays {strict new} (a : (model N.form).Agreed log strict h new) : False := by
    obtain ⟨aux, a⟩ := a
    obtain ⟨c, i, -, run, _, _, m⟩ : ∃ c, log.Party c fun i => ∃ run, log.Started i run (.reshare h new aux) := by
      cases strict
      exacts [let ⟨c, _, u⟩ := a; ⟨c, u⟩, some' a]
    cases m
  have prot (strict) : (model N.form).Protects log strict h := by
    refine ⟨.inl ⟨key, mk, rfl, fun k v _ => ?_⟩, fun h' v => ?_⟩
    · obtain ⟨y, my, rfl⟩ := List.mem_map.1 v
      rw [show y.2.1 = key from of_decide_eq_true (Bool.and_eq_true_iff.1 (List.mem_filter.1 my).2).1]
      exact ⟨rfl, Nat.le_add_right ..⟩
    obtain rfl : h' = h := by
      induction v with
      | first => rfl
      | next _ a ih => subst ih; exact (stays a).elim
    have e : {c ∈ h.com.parties | ¬ (model N.form).Honest log h c} = ∅ := filter_eq_empty_iff.2 fun c _ v => v (hon _ c)
    exact ⟨by rw [e]; show 0 < 3; decide, by rw [e]; exact Nat.zero_le _⟩
  have fresh {c r} (a : log.Approved c r) : False := by obtain ⟨i, -, run, _, _, m⟩ := a; cases m
  have new (level : Fin 5) : (model N.form).New log log.Approved false level ⟨h, [], σ⟩ := fun h' v u => by
    obtain rfl : h' = h := by
      clear u
      induction v with
      | first => rfl
      | next _ a _ _ ih => subst ih; exact (stays a).elim
    fin_cases level
    · obtain ⟨r, f, c, -, a⟩ := u; exact fresh a
    · obtain ⟨c, r, f, a⟩ := some' u; exact fresh a
    · obtain ⟨r, f, a⟩ := u; obtain ⟨c, a⟩ := some' a; exact fresh a
    · obtain ⟨r, f, a, -⟩ := u; obtain ⟨c, a⟩ := some' a; exact fresh a
    · obtain ⟨r, f, a, -⟩ := u; obtain ⟨c, a⟩ := some' a; exact fresh a
  have won (level) (st) : fixed o (((model N.form).unapproved level ⟨h, [], σ⟩ ⟨log, st, ()⟩).via N.oracle) = .pure True := by
    have acc : fixed fineTable (KeyOnly.accepts hash 55 (key.pk 0) [] σ) = .pure True := accepted_fine key hT0 _ [] _ fun _ => rfl
    show fixed o (Prog.via _ (((Prog.via _ _ : Prog _ _ Prop) >>= _) >>= _)) = _
    rw [Hop.via_bind, Hop.via_bind, fixed_bind, fixed_bind, Common.via_via, fixed_via _ fineTable o fun _ => rfl]
    erw [acc]
    rw [PMF.pure_bind]
    exact (PMF.pure_bind ..).trans (congrArg PMF.pure (eq_true ⟨⟨trivial, prot _⟩, new level⟩))
  refine ⟨trio 1, N, ⟨h, [], σ⟩, ⟨0, by decide⟩, trio_ok 1, apart _ _ (trio_ok 1) rfl, mem_filter.2 ⟨mem_univ _, key, mk, rfl, home.trans (by decide)⟩, notMem_empty _, fun level => ?_⟩
  rw [forgeryOnBytes, reach, Model.adv, MoulinMajority.Threshold.pr_lazy]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Moulin.Base.Four.Wit.Walk.Walk.lazy (octet_support o) (walk_of_mem_fixed o _ ?_) _ nofun)) (PMF.apply_ne_top _ _)
  rw [fixed_map, Model.game, fixed_bind, Model.play, fixed_bind]
  let st (i : Party (trio 1)) : (onBytes N).State := ((mine kept i, fun _ => 0, 0), {})
  refine (PMF.mem_support_map_iff ..).2 ⟨True, (PMF.mem_support_bind_iff ..).2 ⟨(⟨h, [], σ⟩, ⟨⟨pub, []⟩, st, ()⟩),
    (PMF.mem_support_bind_iff ..).2 ⟨(pub, st, ()), ?_, ?_⟩, ?_⟩, by simp⟩
  · show _ ∈ (fixed o (Prog.via _ (_ >>= _))).support
    rw [Hop.via_bind, fixed_bind, Common.via_via, fixed_via _ fineTable o fun _ => rfl, e, Threshold.serve_map', fixed_map]
    refine (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩, ?_⟩
    refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
    exact (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
  · rw [show (trio 1).corrupt = ∅ from rfl, toList_empty]; exact (PMF.mem_support_pure_iff ..).2 rfl
  · dsimp only
    rw [fixed_bind]
    erw [won level st]
    rw [PMF.pure_bind]
    exact (PMF.mem_support_pure_iff ..).2 (eq_true ⟨trivial, fun _ _ _ _ _ _ _ _ m => nomatch m⟩).symm
theorem split_wins : Refused.Witness.Splits := by
  obtain ⟨G, N, a, i, o, p, m, c, w⟩ := wins'
  have s := Refused.Main.stricter G Unit N
  exact ⟨G, N, a, i, ⟨o, p⟩, s.2.1 a i _ m c, fun level => by rw [s.2.2]; exact w level⟩
end MoulinMajority.Sealed.OnBytes

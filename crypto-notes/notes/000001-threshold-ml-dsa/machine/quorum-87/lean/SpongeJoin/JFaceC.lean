import Moulin.JFaceC
import SpongeJoin.JFaceDef
/-! What depends on ML-KEM or on the pad in Moulin/JFaceC, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open E2E E2E.RO Fields MM Spec Classical
open MM.Share (groups)
variable [Kit]
variable {o : Ops} {U : Setup} {P : SP}

attribute [local irreducible] Spec.online Plan.read valsRead maskOf sumKey Wide mates in
/-- A call of phase changes nothing, or is one of the two replies and gives the public successor. -/
theorem phase_cases (hI : SInv U P) (hS : ¬ Stuck P) (inp msg : Bytes) : Same P .phase inp (call o U P .phase inp msg) ∨
    ∃ x, next o U (pub P) .phase inp msg = some x ∧ Goes U P .phase (call o U P .phase inp msg) x ∧ inp.getD 1 0 ∈ [1, 2] := by
  have hd := (alive hS).1
  unfold call next
  dsimp only
  rw [if_neg (show ¬ P.dead = true by rw [hd]; decide), openAt_pub]
  split
  case h_2 => exact .inl (same_still ..)
  next rid cs k x hr hc hk hp =>
  have u := up hI hS (rid_of_cs hI hc)
  rw [hp]
  unfold steps
  dsimp only
  split
  · next r =>
    refine .inl ?_
    split
    · unfold opening
      dsimp only
      split
      · exact same_still ..
      · exact ⟨_, rfl, .inr ⟨rfl, .inr ⟨_, rfl, by rw [getD_step r (by decide)]; decide⟩⟩⟩
    · exact same_still ..
  split
  · next r =>
    refine .inl ?_
    split
    · unfold Spec.check
      split
      · exact same_still ..
      · exact ⟨_, rfl, .inr ⟨rfl, .inr ⟨_, rfl, by rw [getD_step r (by decide)]; decide⟩⟩⟩
    · exact same_still ..
  split
  · exact .inl (same_still ..)
  next r =>
  split
  · next y _ =>
    refine (online_cases (o := o) u cs k x.2 (hI.spent x.1 (List.mem_of_getElem? (openAt_get hp).1)).1 y.1 y.2.1 _ inp).imp id fun g =>
      ⟨_, rfl, g.2, ?_⟩
    have e : inp.getD 1 255 = x.1.r := not_not.1 fun c => r (.inl c)
    rcases g.1 with z | z <;> rw [getD_step (e.trans z) (by decide)] <;> decide
  · exact .inl (same_still ..)

attribute [local irreducible] Par.step Spec.fetch pairKey derive in
theorem first_cases (hI : SInv U P) (hS : ¬ Stuck P) (hr : P.rid = none) (ns : Place → Y) (cts : Place → Bytes) (rc : List Y) :
    Dies P (Ora.first o U P ns cts rc) ∨ Goes U P .first (Ora.first o U P ns cts rc)
      ({ pub P with rid := some (pubH o (.rid P.hd P.name ((U.par P.hd).places.map ns))), rc := rc, round := 2, tr := []
                    th := pubH o (.first (pubH o (.rid P.hd P.name ((U.par P.hd).places.map ns))) ((U.par P.hd).places.map ns) rc) },
        .msg none, none) := by
  unfold Ora.first
  dsimp only
  split
  · exact .inl (dies_refuse ..)
  rw [(hI.fresh hr).1]
  obtain ⟨m, t, e, h1, h2, h3⟩ := join_step (U.par P.hd) P.ω hI.me.1 _
  rw [e]
  refine .inr ⟨by simp only [pub, h1, List.map_nil], ⟨_, _, _, rfl, nofun, nofun⟩, rfl, (alive hS).1, fun _ => h2, h3, ?_, hI.sums⟩
  dsimp only
  rw [List.length_map]
  split
  · exact List.length_range
  · rfl
theorem call_cases (hI : SInv U P) (hS : ¬ Stuck P) (e : Entry) (he : e ≠ .phase) (inp msg : Bytes) :
    Fate U P e (call o U P e inp msg) (next o U (pub P) e inp msg) := by
  have hd := (alive hS).1
  unfold call next
  dsimp only
  rw [if_neg (show ¬ P.dead = true by rw [hd]; decide)]
  cases e <;> dsimp only <;> try rfl
  case first =>
    refine fate_if (fun _ => rfl) fun c => ?_
    rw [show (pub P).keyed.length = P.cts.length from List.length_map ..]
    split
    · exact .inl (dies_refuse ..)
    · exact first_cases hI hS (Option.not_isSome_iff_eq_none.1 c) ..
  case step =>
    rw [plan_pub (alive hS).2]
    cases hp : stepPlan U P with
    | none => rfl
    | some pl =>
      dsimp only [Option.bind]
      cases pl.read inp with
      | none => rfl
      | some y => exact step_cases hI hS hp y
  case begin | assist =>
    split
    · next rid cs k hr hc hk =>
      have u := up hI hS (by rw [hr]; rfl)
      rw [show (pub P).rid = some rid from hr, show (pub P).cs = some cs from hc, show (pub P).hd.kh = some k from hk]
      dsimp only
      by_cases z : inp.length % 2 = 0 ∧ msg ≠ []
      case neg => rw [if_neg z, if_neg fun c => z c.1]; rfl
      rw [if_pos z]
      unfold Spec.begin
      rw [ite_not]
      simp only [eq_true z, true_and]
      exact fate_if (fun c => .inr ⟨by simp only [pub, List.map_append, List.map_cons, List.map_nil, hr, hc]; rfl,
        ⟨_, _, _, rfl, text_ne _ _ _⟩, rfl, hd, u.live, u.join, u.seeds, by simp only [List.length_append, u.sums]; rfl⟩) fun _ => rfl
    · next h =>
      split
      · next a b c => exact (h _ _ _ a b c).elim
      · rfl
  case phase => exact absurd rfl he
  case free =>
    rw [openAt_pub]
    cases hp : phaseAt P (inp.headD 255) with
    | none => rfl
    | some y =>
      cases valsRead 10 (inp.drop 3) with
      | none => rfl
      | some x =>
        have r : P.rid.isSome := by
          cases r : P.rid with
          | some _ => rfl
          | none =>
            have m := List.mem_of_getElem? (openAt_get hp).1
            rw [(hI.idle fun ⟨_, x, _⟩ => by rw [(hI.fresh r).2.1] at x; cases x).2] at m; cases m
        have u := up hI hS r
        dsimp only [Option.map]
        refine fate_if (fun _ => ?_) fun _ => rfl
        unfold Spec.free
        dsimp only
        refine fate_if (fun _ => .inr (goes_phase u (by decide) _ _ P.unused (d := .quiet) rfl nofun)) fun _ => fate_if (fun _ => rfl) fun _ => ?_
        split
        · rw [show (pub P).ph.flatMap (·.I) = P.phases.flatMap (·.I) from List.flatMap_map ..]
          exact .inr (goes_phase u (by decide) _ _ _ (is_msg (by decide) ..) nofun)
        · exact .inl (dies_refuse ..)
  case close =>
    have hl : (pub P).tr.length = (P.t.tr P.i).length := List.length_map ..
    rw [hl]
    split
    · next rid hr hc =>
      have u := up hI hS (by rw [hr]; rfl)
      by_cases c : inp = [] ∧ P.hd.kind = .batch ∧ (P.t.tr P.i).length < (U.par P.hd).k + 6
      · rw [if_pos c.1, if_pos ⟨by rw [show (pub P).rid = some rid from hr]; rfl, hc, c⟩]
        unfold Spec.close
        dsimp only
        rw [if_neg (not_not.2 ⟨c.2.1, by rw [u.live hc]; decide, c.2.2⟩)]
        exact .inr ⟨rfl, ⟨_, _, _, rfl, text_ne _ _ _⟩, rfl, rfl, u.live, u.join, u.seeds, u.sums⟩
      · refine Eq.mpr (congrArg (Fate U P .close _) (if_neg fun z => c z.2.2)) ?_
        split
        · next h => unfold Spec.close; exact if_pos fun z => c ⟨h, z.1, z.2.2⟩
        · rfl
    · next h =>
      rw [if_neg fun z => by obtain ⟨rid, hr⟩ := Option.isSome_iff_exists.1 z.1; exact h rid hr z.2.1]
      rfl
  case handed =>
    by_cases c : (pub P).rid.isSome
    · rw [if_pos c]
      have u := up hI hS c
      have g : Goes U P .handed (Spec.still P) (pub P, .quiet, none) := ⟨rfl, rfl, rfl, hd, u.live, u.join, u.seeds, u.sums⟩
      split
      · unfold Spec.handed; split; exact .inr g; exact .inl (dies_refuse ..)
      · exact .inr g
    · rw [if_neg c]
      have : P.round = 1 := (hI.fresh (Option.not_isSome_iff_eq_none.1 c)).2.2
      split
      · unfold Spec.handed; exact if_pos fun z => by omega
      · rfl
end Threshold.Moulin.Ora

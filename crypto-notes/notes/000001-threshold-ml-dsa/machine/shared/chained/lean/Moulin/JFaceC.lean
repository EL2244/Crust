import Moulin.JFaceB
/-! The cases of a call. -/
namespace Threshold.Moulin
open E2E E2E.RO Fields MM Spec Classical
open MM.Share (groups)
variable {o : Ops} {U : Setup} {P : SP}

theorem goes_phase (u : Up U P) {e : Entry} (he : e ≠ .close) (t : Nat) (ψ : RPhase) (un : List Nat) {a : RAns K} {d : Kd} (h : Is P e d a)
    (hd : d ≠ .report) : Goes U P e (a, { P with phases := P.phases.set t ψ, unused := un }, none)
      ({ pub P with ph := (pub P).ph.set t (blankPh ψ), unused := un }, d, none) :=
  ⟨by simp only [pub, List.map_set], h, rfl, by simp [u.dead, hd, he], u.live, u.join, u.seeds, by
    show _ = (P.phases.set t ψ).length; rw [List.length_set]; exact u.sums⟩
theorem is_msg {e : Entry} (he : e ≠ .begin) (m : Msg) (tags : List (Place × Bytes)) : Is P e (.msg none) (.msg m tags []) :=
  ⟨m, tags, [], rfl, nofun, he⟩
theorem or_if {e : Entry} {c : Prop} [Decidable c] [d : Decidable c] {a b : Res} {x y : Nxt} (h : c → Dies P a ∨ Goes U P e a x)
    (h' : ¬ c → Dies P b ∨ Goes U P e b y) : Dies P (if c then a else b) ∨ Goes U P e (if c then a else b) (@ite _ c d x y) := by
  by_cases z : c
  · rw [if_pos z, if_pos z]; exact h z
  · rw [if_neg z, if_neg z]; exact h' z
attribute [local irreducible] form valV readLong evalH Spec.tagsFor picksOf in
theorem online_cases (u : Up U P) (cs : List Common) (k : Key) (t : Nat) (φ : RPhase) (x : RReply) (sum : Bytes) :
    Dies P (Spec.online o U P cs k t φ x sum) ∨
      Goes U P .phase (Spec.online o U P cs k t φ x sum) (phaseNext o U (pub P) cs k t (blankPh φ) x) := by
  unfold Spec.online phaseNext
  dsimp only [blankPh]
  refine or_if (fun _ => ?_) fun _ => ?_
  · split
    · exact .inl (dies_refuse ..)
    rcases echo_cases (o := o) (U := U) (P := P) φ.th .wListed _ (10, 0) x _ with ⟨j, e⟩ | e <;> rw [e]
    · exact .inl (dies_refuse ..)
    · refine .inr ?_
      rw [show (pub P).hd = P.hd from rfl, show (pub P).wh = P.wh from rfl, show ((pub P).sp.at U).G = (P.at U).G from rfl]
      cases evalH o.H (picksOf o.E (o.E.xa k.ρ) (U.par P.hd) cs P.wh φ.μ (valV (P.at U).G x.x.com.ents (10, 0)).p φ.I) with
      | none => exact goes_phase u (by decide) t _ P.unused (d := .quiet) rfl nofun
      | some L => exact goes_phase u (by decide) t _ P.unused (is_msg (by decide) ..) nofun
  · rcases echo_cases (o := o) (U := U) (P := P) φ.th _ φ.sent _ x _ with ⟨j, e⟩ | e <;> rw [e]
    · exact .inl (dies_refuse ..)
    · exact .inr (goes_phase u (by decide) t _ P.unused (is_msg (by decide) ..) nofun)

theorem join_step (R : Par) (ω : Om) {i : Place} (h : i ∈ R.places) (J : Join) : ∃ m t, (alone R i).step ω .init (.join i J) = (.msg m, t) ∧
    t.tr i = [] ∧ t.dead i = false ∧ (t.join i).isSome := by
  rw [Par.step, if_pos ⟨h, by simp [alone], rfl⟩]
  rcases emit_cases (alone R i) ω { RunSt.init with join := E2E.upd RunSt.init.join i (some J) } J i [] with ⟨c, -⟩ | ⟨-, m, g, e⟩
  · exact absurd c.1 (Nat.ne_of_lt (stop_pos _ i))
  · exact ⟨m, _, e, upd_at .., rfl, by dsimp only; rw [upd_at]; rfl⟩
attribute [local irreducible] Par.step Spec.fetch pairKey derive in
theorem first_cases (hI : SInv U P) (hS : ¬ Stuck P) (hr : P.rid = none) (ns : Place → Y) (cts : Place → Bytes) (rc : List Y) :
    Dies P (Spec.first o U P ns cts rc) ∨ Goes U P .first (Spec.first o U P ns cts rc)
      ({ pub P with rid := some (pubH o (.rid P.hd P.name ((U.par P.hd).places.map ns))), rc := rc, round := 2, tr := []
                    th := pubH o (.first (pubH o (.rid P.hd P.name ((U.par P.hd).places.map ns))) ((U.par P.hd).places.map ns) rc) },
        .msg none, none) := by
  unfold Spec.first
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
/-- The result r of a call whose public successor is n. -/
def Fate (U : Setup) (P : SP) (e : Entry) (r : Res) : Option Nxt → Prop
  | none => r = Spec.still P
  | some x => Dies P r ∨ Goes U P e r x
theorem fate_if {e : Entry} {c : Prop} [Decidable c] [d : Decidable c] {a b : Res} {x y : Option Nxt} (h : c → Fate U P e a x)
    (h' : ¬ c → Fate U P e b y) : Fate U P e (if c then a else b) (@ite _ c d x y) := by
  by_cases z : c
  · rw [if_pos z, if_pos z]; exact h z
  · rw [if_neg z, if_neg z]; exact h' z
theorem call_cases (hI : SInv U P) (hS : ¬ Stuck P) (e : Entry) (inp msg : Bytes) :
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
  case begin =>
    split
    · next rid cs k nm hr hc hk hn =>
      have u := up hI hS (by rw [hr]; rfl)
      rw [show (pub P).rid = some rid from hr, show (pub P).cs = some cs from hc, show (pub P).hd.kh = some k from hk,
        show (pub P).name = some nm from hn]
      dsimp only
      by_cases z : inp.length % 2 = 0
      case neg => rw [if_neg z, if_neg fun c => z c.1]; rfl
      rw [if_pos z]
      unfold Spec.begin
      rw [ite_not]
      simp only [z, true_and]
      exact fate_if (fun c => .inr ⟨by simp only [pub, List.map_append, List.map_cons, List.map_nil, hr, hc, hn]; rfl,
        ⟨_, _, _, rfl, text_ne _ _ _⟩, rfl, hd, u.live, u.join, u.seeds, by simp only [List.length_append, u.sums]; rfl⟩) fun _ => rfl
    · next h =>
      split
      · next a b c d => exact (h _ _ _ _ a b c d).elim
      · rfl
  case phase =>
    have e : (pub P).ph[inp.headD 255]? = P.phases[inp.headD 255]?.map blankPh := List.getElem?_map
    split
    · next cs k nm φ hc hk hn hp =>
      have u := up hI hS (rid_of_cs hI hc)
      rw [e, hp, show (pub P).cs = some cs from hc, show (pub P).hd.kh = some k from hk, show (pub P).name = some nm from hn]
      dsimp only [Option.map]
      refine fate_if (fun _ => rfl) fun _ => ?_
      rw [show phasePlan U (pub P).sp (blankPh φ) = phasePlan U P φ from rfl]
      cases (phasePlan U P φ).read inp.tail with
      | none => rfl
      | some y => exact online_cases u ..
    · next h =>
      split
      · next a b c d =>
        obtain ⟨ψ, hψ, -⟩ := Option.map_eq_some_iff.1 (e.symm.trans d)
        exact (h _ _ _ _ a b c hψ).elim
      · rfl
  case free =>
    have e : (pub P).ph[inp.headD 255]? = P.phases[inp.headD 255]?.map blankPh := List.getElem?_map
    rw [e]
    cases hp : P.phases[inp.headD 255]? with
    | none => rfl
    | some φ =>
      cases keyRead (inp.drop 2) with
      | none => rfl
      | some x =>
        have r : P.rid.isSome := by
          cases r : P.rid with
          | some _ => rfl
          | none =>
            have m := List.mem_of_getElem? hp
            rw [(hI.idle fun ⟨_, x, _⟩ => by rw [(hI.fresh r).2.1] at x; cases x).2] at m; cases m
        have u := up hI hS r
        dsimp only [Option.map]
        refine fate_if (fun _ => rfl) fun _ => ?_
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
end Threshold.Moulin

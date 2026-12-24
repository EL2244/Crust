import Moulin.JFaceB
import Moulin.JFaceD
/-! The cases of a call. -/
namespace Threshold.Moulin
open E2E E2E.RO Fields MM Spec Classical
open MM.Share (groups)
variable {o : Ops} {U : Setup} {P : SP}

theorem goes_phase (u : Up U P) {e : Entry} (he : e ≠ .close) (t : Nat) (ψ : RPhase) (un : List Nat) {a : RAns K} {d : Kd} (h : Is P e d a)
    (hd : d ≠ .report) (ps : List Bytes := P.psk) (hp : ps.length = P.psk.length := by rfl) :
    Goes U P e (a, { P with phases := P.phases.set t ψ, unused := un, psk := ps }, none)
      ({ pub P with ph := (pub P).ph.set t (blankPh ψ), unused := un }, d, none) :=
  ⟨by simp only [pub, List.map_set], h, rfl, by simp [u.dead, hd, he], u.live, u.join, u.seeds, by
    show ps.length = (P.phases.set t ψ).length; rw [List.length_set, hp]; exact u.sums⟩
theorem is_msg {e : Entry} (he : e ≠ .begin) (m : Msg) (tags : List (Place × Bytes)) (x : List Bytes) : Is P e (.msg none) (.msg m tags x) :=
  ⟨m, tags, x, rfl, nofun, he⟩
theorem nonces_pos {I : List Nat} (h : Shape I) : 0 < (nonces I).length := by
  have := h.2.1
  rw [nonces, List.length_map, List.length_dropLast]; omega
theorem v_ne (E : Env) (z key : Sec) (st : List FP) {I ts : List Nat} {L : List (Sig.NP Int)} (h : 0 < L.length) :
    (form E z key (.v st I (withKits I ts L))).p ≠ [] := fun c => by
  have := congrArg List.length c
  simp only [form, withKits, List.length_map, List.length_zipIdx, List.length_nil] at this
  omega
theorem row_ne (E : Env) (z key : Sec) (G : PartySlot) (I : List Nat) (L : List (Nat × FP)) : (form E z key (.row G I L)).p ≠ [] :=
  List.cons_ne_nil _ _
attribute [local irreducible] form evalH picksOf Counted Spec.tagsFor shuts valV in
theorem online_cases (u : Up U P) (cs : List Common) (k : Key) (t : Nat) {φ : RPhase} (hs : Shape φ.I) (x : RReply) (sum : Bytes) (lk : Nat)
    (inp : Bytes) : Same P .phase inp (Spec.online o U P cs k t φ x sum lk) ∨ (φ.r = 1 ∨ φ.r = 2) ∧
      Goes U P .phase (Spec.online o U P cs k t φ x sum lk) ({ pub P with ph := (pub P).ph.set t { blankPh φ with r := φ.r + 1 } }, .loud, none) := by
  unfold Spec.online
  dsimp only
  split
  · next r =>
    split
    · exact .inl (same_still ..)
    split
    · exact .inl ⟨_, rfl, .inr ⟨rfl, .inl rfl⟩⟩
    · next L z =>
      refine .inr ⟨.inl r, ?_⟩
      rw [r]
      exact goes_phase u (by decide) t _ P.unused (d := .loud)
        ⟨_, _, _, rfl, v_ne _ _ _ _ (by rw [length_picks z]; have := nonces_pos hs; omega)⟩ nofun
  split
  · next r =>
    split
    · exact .inl (same_still ..)
    refine .inr ⟨.inr r, ?_⟩
    rw [r]
    exact goes_phase u (by decide) t _ P.unused (d := .loud) ⟨_, _, _, rfl, row_ne _ _ _ _ _ _⟩ nofun
  · exact .inl (same_still ..)
theorem getD_step {inp : Bytes} {r : Nat} (h : inp.getD 1 255 = r) (n : r ≠ 255) : inp.getD 1 0 = r := by
  rw [List.getD_eq_getElem?_getD] at h ⊢
  cases e : inp[1]? with
  | none => rw [e] at h; exact absurd h.symm n
  | some y => rw [e] at h; exact h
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
end Threshold.Moulin

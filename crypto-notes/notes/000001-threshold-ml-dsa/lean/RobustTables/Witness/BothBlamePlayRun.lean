import RobustTables.Witness.BothBlamePlayRules

/-! # Blame with the run on messages: the order on the set `K` is played -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint Joined
open RobustTables.Both (Fns Hid)
open RobustTables.Sworn (Keys)
open RobustTools (Committing)
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {t : J.Streams C} {ε : ℝ} {n : Name} {K : Finset Name}
namespace Clerk
open RobustTables.Witness.Run (message entered blankKnown blankOffer own_put own_seat)
variable {μ : J.R.Masks} {G : J.R.Ground} {N : J.Net (mute J C).σ}

/-- The values of the batch stand, and nobody has passed. -/
abbrev Before (key : Key) (n : Name) (μ : J.R.Masks) (G : J.R.Ground) (K : Finset Name) (v : Run.World J.R C) : Prop := Run.Kept key n μ G v ∧ Run.Passed n (fun _ => K) ∅ v
/-- A second offer changes nothing. -/
theorem offered {o} {P : Run.World J.R C → Prop} (h : ∀ v, P v → v.1.2.1.offers n ≠ none) : Goes U w Q key g t P (turn (.offer n o)) fun _ => P :=
  Goes.step fun ⟨⟨s, T, br⟩, τ⟩ e => Run.turn_gives (x := .offer n o) (a := ()) (T' := T) (o := none) (τ' := τ) (by
    have : ¬ (T.known ≠ none ∧ T.offers n = none ∧ ∀ a ∈ X.attempts n, s.1.names (some (.attempt a)) ≠ none) := fun c => h _ e c.2.1
    simp only [Run.runningBy, Course.running, if_neg this]; rfl) e
/-- All honest preparers send their first message. -/
theorem started {Z : J.Cheats C} {N : J.Net Z.σ} {c} (hk : ∀ a, tell Z (.say n none a) N = pure (c, N)) : Goes U w Q key g t (fun v => Before key n μ G K v ∧ ∀ j ∈ X.crew n \ C, Run.own n v j = (none, fun _ => none, .ready))
    (Joint.gather Z (X.crew n) (fun j => Option.join <$> turn (.start j n [])) fun s => tell Z (.say n none s) N) fun r v =>
      r.2 = N ∧ Before key n μ G K v ∧ (∀ j ∈ X.crew n \ C, r.1 j = some (message C U G n w.1 ((fixedOf w g).opening n []) j) ∧
        Run.own n v j = (some ((fixedOf w g).opening n [], .talking), fun _ => none, .ready)) ∧ ∀ j ∈ X.crew n ∩ C, r.1 j = c j := by
  refine Goes.gather (Run.own n) (A := fun _ o => o = (none, fun _ => none, .ready)) (B := fun j x o => x = some (message C U G n w.1 ((fixedOf w g).opening n []) j) ∧
    o = (some ((fixedOf w g).opening n [], .talking), fun _ => none, .ready)) hk ?_
  rintro j - ⟨⟨s, T, br⟩, τ⟩ ⟨k, z⟩ o
  refine Goes.map (Goes.step ?_)
  rintro _ rfl
  refine Run.on_start (k.stands (congrArg (·.2.2) o)) ⟨congrArg (·.1) o, k.string⟩ ?_
  rw [if_pos trivial, k.ground]
  exact ⟨⟨⟨k.known, k.offers, k.ground, by simp, k.true⟩, z.first, z.done, z.broken⟩, ⟨rfl, Prod.ext (by simp [Run.own, Course.Track.put]) (congrArg (·.2) o)⟩,
    fun l hl => by simp [Run.own, Course.Track.put, hl]⟩
theorem before_of {v : Run.World J.R C} (h : Run.Prepared key n μ v) : Before key n μ (Run.groundOf key v.1.1 (blankKnown J.R) (blankOffer J.R, μ)) K v ∧
    ∀ j ∈ X.crew n \ C, Run.own n v j = (none, fun _ => none, .ready) := by
  obtain ⟨⟨s, T, br⟩, τ⟩ := v
  obtain rfl : T = _ := h.track
  obtain rfl : τ = _ := h.tallies
  exact ⟨⟨⟨rfl, by simp, rfl, by simp, h.true⟩, by simp [show s.1.chosen = _ from h.chosen], by simp, by simpa using h.whole⟩,
    fun j hj => Prod.ext rfl (Prod.ext rfl (h.ready j hj))⟩

section Free
variable (free : ∀ j ∈ X.crew n, j ∉ C) {u : J.R.Sight} {σ : p.Party → Salt}
include free
theorem all_honest : X.crew n \ C = X.crew n := sdiff_eq_self_of_disjoint (disjoint_left.2 free)
/-- The seat of `j` in the tally on the view `u`. -/
abbrev seatOf (U : Sets p.Party p.f) (w : Hid J C) (G : J.R.Ground) (n : Name) (u : J.R.Sight) (j : p.Party) (s : Salt) (ρ : Option J.R.Dg) (full : Prop) :
    (J.R.tallying C).commits.Seat := ⟨⟨X.crew n, univ, u.name⟩, entered C U G n w.2 u j, s, ρ, False, False, full⟩
/-- The list passes at all preparers. -/
theorem closed (sub : K ⊆ (X.attempts n).toFinset) (named : u.first.2 = K) (true' : ∀ x ∈ X.attempts n, u.first.1 x = Run.trueReply G.under x)
    (zero : ∑ j ∈ X.crew n, entered C U G n w.2 u j () = 0) {said} {E : p.Party → J.R.Shown C} (hE : ∀ j ∈ X.crew n, E j = (entered C U G n w.2 u j, σ j)) {ρ : J.R.Dg}
    (top : ρ = (fixedOf w g).hash (.root u.last fun l => if l ∈ X.crew n then some ((fixedOf w g).hash (.commit u.last l (E l).1 (E l).2)) else none)) :
    Goes U w Q key g t (fun v => Before key n μ G K v ∧ ∀ j ∈ X.crew n, (Run.own n v j).1 = some (u, .committed) ∧
        (∃ full, (Run.own n v j).2.1 u.last = some (seatOf U w G n u j (σ j) (some ρ) full)) ∧ (Run.own n v j).2.2 = .ready)
      (closing (mute J C) n ⟨u, said, E⟩ N) fun r v => r = (none, N) ∧ Run.Passed n (fun _ => K) (X.crew n) v := by
  have sum : ∑ l ∈ X.crew n, (E l).1 () = 0 := (sum_congr rfl fun l hl => by rw [hE l hl]).trans zero
  let I (l : List p.Party) (v : Run.World J.R C) : Prop := (l.Nodup ∧ ∀ j ∈ l, j ∈ X.crew n) ∧ Run.Kept key n μ G v ∧ Run.Passed n (fun _ => K) (X.crew n \ l.toFinset) v ∧
    ∀ j ∈ l, (Run.own n v j).1 = some (u, .committed) ∧ (∃ full, (Run.own n v j).2.1 u.last = some (seatOf U w G n u j (σ j) (some ρ) full)) ∧ (Run.own n v j).2.2 = .ready
  unfold closing
  simp only [all_honest free, if_pos sum]
  refine Goes.bind ((Goes.forM (I := I) (fun j l => Goes.map (Goes.step ?_)) _).mono
    (fun v e => ⟨⟨nodup_toList _, fun _ => mem_toList.1⟩, e.1.1, by simpa using e.1.2, fun j hj => e.2 j (mem_toList.1 hj)⟩) fun _ _ => id)
    fun _ => Goes.pure fun v e => ⟨rfl, by simpa using e.2.2.1⟩
  rintro ⟨⟨s, T, br⟩, τ⟩ ⟨⟨nd, mem⟩, k, z, o⟩
  obtain ⟨run, ⟨full, seat⟩, ready⟩ := o j List.mem_cons_self
  have hj := mem j List.mem_cons_self
  obtain ⟨new, nd⟩ := List.nodup_cons.1 nd
  refine Run.on_list (k.stands ready) run seat rfl ⟨id, id⟩ (hE j hj) top sum ?_
  simp only [Run.closing, named]
  have e : X.crew n \ l.toFinset = insert j (X.crew n \ (j :: l).toFinset) := by
    ext x; by_cases c : x = j <;> simp [c, hj, new]
  refine ⟨⟨nd, fun x hx => mem x (List.mem_cons_of_mem _ hx)⟩, ⟨k.known, k.offers, Eq.trans ?_ k.ground, k.string, k.true⟩, e ▸ z.step (by simp) ready sub ?_, fun l hl => ?_⟩
  · simp only [Run.groundOf, Front.at', (Run.note_pass ..).1]
  · rw [Course.Breaks, named]
    exact or_iff_right fun ⟨a, ha, ne⟩ => ne ((true' a ha).trans (k.true a ha).symm)
  · have ne : l ≠ j := fun c => new (c ▸ hl)
    rw [(own_seat ne).trans ((own_put ne).trans (by simp only [Run.own, (Run.note_pass s.1 j n K).2 l ne] : _ = Run.own n ((s, T, br), τ) l))]
    exact o l (List.mem_cons_of_mem _ hl)
/-- All preparers reveal, and each reveal opens its commitment. -/
theorem revealed {said} {h : p.Party → J.R.Dg} (hh : ∀ j ∈ X.crew n, h j = (fixedOf w g).hash (.commit u.last j (entered C U G n w.2 u j) (σ j))) :
    Goes U w Q key g t (fun v => Before key n μ G K v ∧ ∀ j ∈ X.crew n, Run.own n v j = (some (u, .committed), update (fun _ => none) u.last (some (seatOf U w G n u j (σ j) none False)), .ready))
      (reveals (mute J C) n u said h N) fun r v => ∃ E ρ, r = (.inr ⟨u, said, E⟩, N) ∧ (∀ j ∈ X.crew n, E j = (entered C U G n w.2 u j, σ j)) ∧
        ρ = (fixedOf w g).hash (.root u.last fun l => if l ∈ X.crew n then some ((fixedOf w g).hash (.commit u.last l (E l).1 (E l).2)) else none) ∧
        Before key n μ G K v ∧ ∀ j ∈ X.crew n, (Run.own n v j).1 = some (u, .committed) ∧ (∃ full, (Run.own n v j).2.1 u.last = some (seatOf U w G n u j (σ j) (some ρ) full)) ∧
          (Run.own n v j).2.2 = .ready := by
  refine Goes.bind (Goes.ask fun _ _ => nofun) fun ρ => Goes.fact fun v₀ e₀ => Goes.bind ((Goes.gather (Run.own n) (I := Before key n μ G K) (N := N)
    (A := fun j o => o = (some (u, .committed), update (fun _ => none) u.last (some (seatOf U w G n u j (σ j) none False)), .ready))
    (B := fun j x o => x = some (entered C U G n w.2 u j, σ j) ∧ o.1 = some (u, .committed) ∧ (∃ full, o.2.1 u.last = some (seatOf U w G n u j (σ j) (some ρ) full)) ∧ o.2.2 = .ready)
    (fun _ => rfl) ?_).mono (fun v e => ⟨e ▸ e₀.2.1, fun j hj => e ▸ e₀.2.2 j (mem_sdiff.1 hj).1⟩) fun _ _ => id) ?_
  · rintro j - ⟨⟨s, T, br⟩, τ⟩ ⟨k, z⟩ o
    refine Goes.map (Goes.step ?_)
    rintro _ rfl
    have seat := congrArg (·.2.1 u.last) o
    simp only [update_self] at seat
    refine Run.on_root (k.stands (congrArg (·.2.2) o)) (congrArg (·.1) o) seat ⟨rfl, id⟩ ?_
    refine ⟨⟨⟨k.known, k.offers, k.ground, k.string, k.true⟩, z.first, z.done, z.broken⟩, ⟨rfl, congrArg (·.1) o, ⟨τ.Others u.last (X.crew n) j, ?_⟩, congrArg (·.2.2) o⟩,
      fun l hl => own_seat hl⟩
    simp [Run.own, Committing.State.put]
  rintro ⟨a, M⟩
  refine Goes.fact fun v ⟨m, k, got, _⟩ => ?_
  obtain rfl : M = N := m
  rw [all_honest free] at got
  have hE (j) (hj : j ∈ X.crew n) : (a j).getD default = (entered C U G n w.2 u j, σ j) := by rw [show a j = _ from (got j hj).1]; rfl
  dsimp only
  rw [if_neg fun ⟨j, hj, c⟩ => Option.some_ne_none _ ((got j hj).1.symm.trans c)]
  refine Goes.bind ((Goes.each (fun _ _ => ()) (I := (· = v)) (A := fun _ _ => True) (e := id) injective_id
    (B := fun l x _ => x = (fixedOf w g).hash (.commit u.last l ((a l).getD default).1 ((a l).getD default).2))
    (fun l v' i _ => (Goes.ask (z := .inr (.commit u.last l ((a l).getD default).1 ((a l).getD default).2)) fun _ _ _ _ c => nomatch c).mono (fun _ => id) fun _ _ c => ⟨c.2.trans i, c.1, fun _ _ => rfl⟩) v).mono (fun _ c => ⟨c, c, fun _ => trivial⟩) fun _ _ => id)
    fun d => Goes.pure fun v' c => ⟨fun j => (a j).getD default, ρ, ?_, hE, ?_, c.1 ▸ k, fun j hj => c.1 ▸ (got j hj).2⟩
  · exact congrArg (·, M) (if_neg fun ⟨l, hl, ne⟩ => ne ((c.2.1 l).trans (by rw [id, hE l hl, hh l hl])))
  · refine e₀.1.trans (congrArg (fun x => (fixedOf w g).hash (.root u.last x)) (funext fun l => ?_))
    split_ifs with hl
    exacts [by dsimp only; rw [hE l hl, hh l hl], rfl]
end Free
/-- From the state after the offer, a corrupt preparer that stays silent is late. -/
theorem silent_goes (some' : (X.crew n ∩ C).Nonempty) : Goes U w Q key g t (Run.Prepared key n μ) (Joint.run (mute J C) n K N) fun r v =>
    (∃ j ∈ X.crew n ∩ C, r.1 = some (j, false)) ∧ r.2.off = N.off ∪ X.crew n ∩ C ∧ (r.2.stalled ↔ N.stalled) ∧ ¬ v.1.2.2 := by
  refine Goes.fact fun v₀ h => Goes.bind (c := pure _) (Goes.pure (post := fun r v => r = ((blankOffer J.R, []), N) ∧ v = v₀) fun _ e => ⟨rfl, e⟩) ?_
  rintro _
  refine Goes.fact ?_
  rintro v₁ ⟨rfl, e₁⟩
  subst v₁
  refine Goes.bind (offered fun v e => by rw [e, h.track]; simp) fun _ => Goes.bind (Goes.bind ((started (K := K) (μ := μ) (G := Run.groundOf key v₀.1.1 (blankKnown J.R) (blankOffer J.R, μ)) fun _ => rfl).mono
    (fun v e => by rw [e]; exact before_of h) fun _ _ => id)
    (post := fun r v => r = (.inl { late := X.crew n ∩ C }, { N with begun := insert n N.begun }) ∧ ¬ v.1.2.2) ?_) ?_
  · rintro ⟨a, M⟩
    refine Goes.fact fun v ⟨m, k, got, none'⟩ => ?_
    obtain rfl : M = _ := m
    obtain ⟨j, hj⟩ := some'
    dsimp only
    rw [if_pos ⟨j, (mem_inter.1 hj).1, none' j hj⟩]
    refine Goes.pure fun _ e => ⟨?_, by rw [e]; simpa using k.2.broken⟩
    congr 3
    ext l
    refine ⟨fun c => by_contra fun d => ?_, fun c => mem_filter.2 ⟨(mem_inter.1 c).1, none' l c⟩⟩
    have c := mem_filter.1 c
    exact nomatch c.2.symm.trans (got l (mem_sdiff.2 ⟨c.1, fun x => d (mem_inter.2 ⟨c.1, x⟩)⟩)).1
  · rintro _
    refine Goes.fact ?_
    rintro v ⟨rfl, br⟩
    refine Goes.pure fun _ e => ⟨⟨_, min'_mem _ some', ?_⟩, by simp [ending, Event.all], Iff.rfl, e ▸ br⟩
    simp only [ending, Finset.not_nonempty_empty, dif_neg, not_false_eq_true, dif_pos some']
/-- All honest preparers commit after the last reply. -/
theorem committed {Z : J.Cheats C} {N : J.Net Z.σ} {c} {u₀ u : J.R.Sight} {y} (hk : ∀ a, tell Z (.commit n y a) N = pure (c, N)) (hu : (fixedOf w g).next {} u₀ y = u)
    (due : u₀.Takes n y) (go : ¬ ∃ x, y = .level x) (last : Course.Sight.rounds J.R n ≤ u₀.said.length + 1) :
    Goes U w Q key g t (fun v => Before key n μ G K v ∧ ∀ j ∈ X.crew n \ C, Run.own n v j = (some (u₀, .talking), fun _ => none, .ready))
      (Joint.gather Z (X.crew n) (fun j => (·.join.bind Sum.getRight?) <$> turn (.reply j n y)) fun s => tell Z (.commit n y s) N) fun r v =>
        r.2 = N ∧ Before key n μ G K v ∧ (∀ j ∈ X.crew n \ C, ∃ s, r.1 j = some ((fixedOf w g).hash (.commit u.last j (entered C U G n w.2 u j) s)) ∧
          Run.own n v j = (some (u, .committed), update (fun _ => none) u.last (some (seatOf U w G n u j s none False)), .ready)) ∧ ∀ j ∈ X.crew n ∩ C, r.1 j = c j := by
  refine Goes.gather (Run.own n) (I := Before key n μ G K) (N := N) (A := fun _ o => o = (some (u₀, .talking), fun _ => none, .ready))
    (B := fun j x o => ∃ s, x = some ((fixedOf w g).hash (.commit u.last j (entered C U G n w.2 u j) s)) ∧
      o = (some (u, .committed), update (fun _ => none) u.last (some (seatOf U w G n u j s none False)), .ready)) hk ?_
  rintro j hj ⟨⟨s, T, br⟩, τ⟩ ⟨k, z⟩ o
  refine Goes.map (Goes.step ?_)
  rintro _ rfl
  refine Run.on_last (k.stands (congrArg (·.2.2) o)) (congrArg (·.1) o) due (fun c => go c.1) last trivial hj (congrFun (congrArg (·.2.1) o) _) fun salt => ?_
  dsimp only
  rw [k.ground, hu]
  refine ⟨⟨⟨k.known, k.offers, k.ground, k.string, k.true⟩, z.first, z.done, z.broken⟩, ⟨salt, rfl, Prod.ext (by simp [Run.own, Course.Track.put]) (Prod.ext (funext fun κ => ?_)
    (congrArg (·.2.2) o))⟩, fun l hl => (own_seat hl).trans (own_put hl)⟩
  by_cases c : κ = u.last
  · subst c; simp [Run.own, Committing.State.put]; rfl
  · simpa [Run.own, Committing.State.put, c] using congrArg (·.2.1 κ) o
/-- From the messages of round 1 to the pass. -/
theorem talked (fine : X.Fine C U.1 ε) (ok : J.R.Ok) (free : ∀ j ∈ X.crew n, j ∉ C) (flat : J.R.blocks n = none) (sub : K ⊆ (X.attempts n).toFinset) {d : J.R.Dg} {m}
    (hm : ∀ j ∈ X.crew n, m j = message C U G n w.1 ⟨d, d, []⟩ j) :
    Goes U w Q key g t (fun v => Before key n μ G K v ∧ ∀ j ∈ X.crew n, Run.own n v j = (some (⟨d, d, []⟩, .talking), fun _ => none, .ready))
      (talks (mute J C) n K 0 ⟨d, d, []⟩ [] m N >>= fun r => r.1.elim (fun e => pure (ending e r.2)) fun y => closing (mute J C) n y r.2) fun r v =>
        r = (none, N) ∧ Run.Passed n (fun _ => K) (X.crew n) v := by
  rw [talks, LawfulMonad.bind_assoc]
  refine Goes.bind (Goes.ask fun _ _ _ _ c => nomatch c) fun z => Goes.fact fun v₀ ⟨hz, k⟩ => ?_
  obtain ⟨due, go, named, true', zero⟩ := flat_passes fine ok flat sub hm z
  dsimp only at hz ⊢
  generalize replyTo n K ⟨d, d, []⟩ m = y at hz due go named true' zero ⊢
  have hu : (fixedOf w g).next {} ⟨d, d, []⟩ y = ⟨d, z.1, [] ++ [(y, z.2)]⟩ := by
    have e : Run.hashed {} y = y := by cases y <;> simp [Run.hashed]
    rw [hz, Run.Fixed.next, Run.Fixed.coins, e]
  generalize (⟨d, z.1, [] ++ [(y, z.2)]⟩ : J.R.Sight) = u at hu named true' zero ⊢
  rw [onward, LawfulMonad.bind_assoc]
  refine Goes.bind ((committed (fun _ => rfl) hu due go (by simp [Course.Sight.rounds, flat])).mono (pre' := (· = v₀))
    (fun _ e => by rw [e, all_honest free]; exact k) fun _ _ => id) ?_
  rintro ⟨c, M⟩
  refine Goes.fact fun v ⟨e, k, sat, _⟩ => ?_
  obtain rfl : M = N := e
  rw [all_honest free] at sat
  choose! σ hσ sat using sat
  dsimp only
  rw [if_neg fun ⟨j, hj, e⟩ => Option.some_ne_none _ ((hσ j hj).symm.trans e)]
  refine Goes.bind ((revealed (K := K) (μ := μ) (G := G) (u := u) (σ := σ) free fun j hj => by rw [show c j = _ from hσ j hj]; rfl).mono
    (pre' := (· = v)) (fun _ e => by rw [e]; exact ⟨k, sat⟩) fun _ _ => id) ?_
  rintro _
  refine Goes.fact ?_
  rintro v ⟨E, ρ, rfl, hE, top, k, o⟩
  exact (closed free sub named true' (zero w.2) hE top).mono (pre' := (· = v)) (fun _ e => by rw [e]; exact ⟨k, o⟩) fun _ _ => id
/-- With no corrupt preparer and no fold, the check passes. -/
theorem pass_goes (fine : X.Fine C U.1 ε) (ok : J.R.Ok) (free : ∀ j ∈ X.crew n, j ∉ C) (flat : J.R.blocks n = none) (sub : K ⊆ (X.attempts n).toFinset) :
    Goes U w Q key g t (Run.Prepared key n μ) (Joint.run (mute J C) n K N) fun r v =>
      r = (none, { N with begun := insert n N.begun }) ∧ Run.Passed n (fun _ => K) (X.crew n) v := by
  refine Goes.fact fun v₀ h => Goes.bind (c := pure _) (Goes.pure (post := fun r v => r = ((blankOffer J.R, []), N) ∧ v = v₀) fun _ e => ⟨rfl, e⟩) ?_
  rintro _
  refine Goes.fact ?_
  rintro _ ⟨rfl, rfl⟩
  refine Goes.bind (offered fun v e => by rw [e, h.track]; simp) fun _ => ?_
  have start := before_of (K := K) h
  generalize Run.groundOf key _ (blankKnown J.R) (blankOffer J.R, μ) = G at start
  generalize ({ N with begun := insert n N.begun } : J.Net (mute J C).σ) = M
  rw [Joint.opening, onward, LawfulMonad.bind_assoc]
  refine Goes.bind ((started fun _ => rfl).mono (fun v e => e ▸ start) fun _ _ => id) ?_
  rintro ⟨a, M'⟩
  refine Goes.fact fun v ⟨m, k, got, _⟩ => ?_
  obtain rfl : M' = M := m
  rw [all_honest free] at got
  dsimp only
  rw [if_neg fun ⟨j, hj, c⟩ => Option.some_ne_none _ ((got j hj).1.symm.trans c), LawfulMonad.bind_assoc]
  refine Goes.bind (Goes.ask fun _ e _ _ c => by cases c; rw [e, k.1.offers]; nofun) fun d => Goes.fact fun v' ⟨hd, e⟩ => ?_
  have o : (fixedOf w g).opening n [] = ⟨d, d, []⟩ := by rw [hd]; rfl
  rw [o] at got
  rw [show Course.Sight.rounds J.R n - 1 = 0 by simp [Course.Sight.rounds, flat]]
  exact (talked fine ok free flat sub fun j hj => by rw [show a j = _ from (got j hj).1]; rfl).mono (pre' := (· = v'))
    (fun _ c => by rw [c, e]; exact ⟨k, fun j hj => (got j hj).2⟩) fun _ _ => id
/-- The script up to the offer, and then the order. -/
theorem from_start (fine : X.Fine C U.1 ε) (hk : KeyTest key.2) {β : Type} {c : J.Player C β} {P} (h : ∀ μ, Goes U w Q key g t (Run.Prepared key n μ) c P) (b : Keys J.Y) :
    Ends U w Q key g t (fun a u _ => P a (outOf u.1)) (lifted (Run.prepare n) >>= fun _ => c) (State.first J C) b :=
  ends_seq (ends_lifted (s := Both.first J C) (plain_prepare n) ((Run.prepare_ends fine.ok hk n).mono fun _ v ⟨μ, e⟩ => h μ (into v, _, _) b e))
end Clerk
open Clerk

/-- **The order on the set `K` counts silent cheaters as late.** A script makes the key and a batch with a corrupt preparer and brings its honest preparers to *ready*. Beside cheaters that
answer nothing, the order then ends in an event on a late cheater. Just the corrupt preparers are noted, there is no stall, and the run is not broken. -/
theorem settle_late (fine : X.Fine C U.1 ε) (hk : KeyTest key.2) (some' : (X.crew n ∩ C).Nonempty) (K : Finset Name) (w : Hid J C) (Q : ℕ) (g : Fns J C) (t : J.Streams C)
    (b : Keys J.Y) : ∀ y ∈ (Joined.run U w Q key g t (lifted (Run.prepare n) >>= fun _ => network (mute J C) (.inr (.settle n (some K))) { own := () }) (State.first J C) b).support,
      (∃ j ∈ X.crew n ∩ C, y.1.1.1 = some (j, false)) ∧ y.1.1.2.off = X.crew n ∩ C ∧ ¬ y.1.1.2.stalled ∧ ¬ y.1.2.1.1.2.2 := fun y hy => by
  obtain ⟨a, c, d, e⟩ := from_start fine hk (fun μ => silent_goes (μ := μ) (K := K) (N := { own := () }) some') b y hy
  exact ⟨a, c.trans (empty_union _), d.1, e⟩
/-- **The order on the set `K` brings the run to a pass.** The same script on a batch with no corrupt preparer and no fold, for a set `K` of its attempts: the order reports no event,
notes nobody, and all preparers have passed with `K` in a run that is not broken. -/
theorem settle_passes (fine : X.Fine C U.1 ε) (ok : J.R.Ok) (hk : KeyTest key.2) (free : ∀ j ∈ X.crew n, j ∉ C) (flat : J.R.blocks n = none) (sub : K ⊆ (X.attempts n).toFinset)
    (w : Hid J C) (Q : ℕ) (g : Fns J C) (t : J.Streams C) (b : Keys J.Y) :
    ∀ y ∈ (Joined.run U w Q key g t (lifted (Run.prepare n) >>= fun _ => network (mute J C) (.inr (.settle n (some K))) { own := () }) (State.first J C) b).support,
      let F := y.1.2.1.1.1.1; y.1.1.1 = none ∧ y.1.1.2.off = ∅ ∧ ¬ y.1.1.2.stalled ∧ ¬ y.1.2.1.1.2.2 ∧ F.chosen n = some K ∧ ∀ j ∈ X.crew n, F.stage j n = .passed := fun y hy => by
  obtain ⟨a, h⟩ := from_start fine hk (fun μ => pass_goes (μ := μ) (N := { own := () }) fine ok free flat sub) b y hy
  obtain ⟨j₀, h₀⟩ := card_pos.1 (show 0 < #(X.crew n) by have := Passes.wide fine.ok U.2 (b := n); omega)
  obtain ⟨K₁, e⟩ := Option.ne_none_iff_exists'.1 (h.done j₀ h₀).1
  obtain ⟨_, -, rfl⟩ := h.first K₁ e
  exact ⟨congrArg (·.1) a, congrArg (·.2.off) a, fun c => (congrArg (·.2.stalled) a).mp c, fun c => (h.broken.1 c).elim fun _ x => x.2 e, e, fun j hj => (h.done j hj).2 e⟩

end RobustTables.Witness

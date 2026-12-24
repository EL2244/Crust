import DealtWrap.Protocol.Proof.LoadAlike
/-! # Loading: the second step -/
noncomputable section
namespace DealtWrap.Protocol
open Common Finset Classical Function
open scoped ENNReal
set_option synthInstance.maxSize 4096
variable {S : Setting} {g : Ctx S} {N k : ℕ} {j : Ideal S} {n : SetNo S} {G : Group S} {i : Party S} {D : Vec 5 Fq}
attribute [local irreducible] check lock onVec onDig

/-- The set after the message `m` of `i`. -/
abbrev Group.sent (G : Group S) (i : Party S) (m : Nine) : Group S := { G with check := update G.check i m }
variable (g) in
/-- The simulator's state after the first message of `i` in step 2. -/
def Ideal.checked (j : Ideal S) (n : SetNo S) (G : Group S) (i : Party S) (D : Vec 5 Fq) (m : Nine) : Ideal S :=
  ({ j.1 with
    table := if ∀ l ∈ honest G.members, (j.1.log.hold n i D).vector n l = some G.D then
      update j.1.table (.tag n (∑ l ∈ honest G.members, update G.check i m l + check g.A g.t D G.outside)) (some G.dg) else j.1.table
    sets := update j.1.sets n (some (G.sent i m)), log := j.1.log.hold n i D }, j.2)
theorem hold_vector (l : Log S) : (l.hold n i D).vector n = update (l.vector n) i (some D) := update_self ..
theorem hold_other (l : Log S) {m} (h : m ≠ n) : (l.hold n i D).vector m = l.vector m := update_of_ne h ..
theorem checked_ring (m) (h : Hid S) : (j.checked g n G i D m).ring h n = some ⟨G.sent i m, update (j.1.log.vector n) i (some D), h.1 n⟩ := by
  simp only [Ideal.ring, Ideal.checked, update_self, Option.map_some, hold_vector]
theorem checked_off (m) {h h' : Hid S} {b} (hb : b ≠ n) (e : h'.1 b = h.1 b) : (j.checked g n G i D m).ring h' b = j.ring h b := by
  simp only [Ideal.ring, Ideal.checked, update_of_ne hb, hold_other _ hb, e]
theorem checked_tag (m) {z : Oracle S} (hz : ∀ κ, z ≠ .tag n κ) : (j.checked g n G i D m).1.table z = j.1.table z := by
  simp only [Ideal.checked]
  split_ifs
  exacts [update_of_ne (hz _) .., rfl]

/-- All is ready for the first message of `i` in step 2. -/
structure Fresh (j : Ideal S) (n : SetNo S) (G : Group S) (i : Party S) (D : Vec 5 Fq) : Prop where
  set : j.1.sets n = some G
  member : i ∈ honest G.members
  loads : ¬ G.holds
  big : ∀ l, 8 ≤ (D l).val
  new : j.1.log.vector n i = none
namespace Fresh
variable (f : Fresh j n G i D)
theorem unloaded (f : Fresh j n G i D) : ¬ Loaded j.1.log n G := fun l => by cases (l i f.member).symm.trans f.new
theorem unrecorded (f : Fresh j n G i D) (inv : Inv g N k j) (a l) (ha : a.1 = n) (hl : j.1.log.records a l ≠ none) : l ≠ i := by
  rintro rfl
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hl
  rcases ((inv.records a l y hy).2.2.2.1 G (ha ▸ f.set)).2 with c | c
  · exact f.loads c
  · obtain ⟨G', hG, -, -, lo⟩ := inv.ready _ l c
    cases (show j.1.sets a.1 = some G' from hG).symm.trans (ha ▸ f.set)
    exact f.unloaded (ha ▸ lo)

/-- The message that the protocol sends keeps all shares. -/
theorem alike (f : Fresh j n G i D) (hs : SetHid S) : let p : Ring S := ⟨G, j.1.log.vector n, hs⟩
    Ring.Alike g p ⟨G.sent i (check g.A g.t D (p.share g i)), update (j.1.log.vector n) i (some D), hs⟩ := by
  intro p
  set m := check g.A g.t D (p.share g i) with hm
  let p' : Ring S := ⟨G.sent i m, update (j.1.log.vector n) i (some D), hs⟩
  have raw (l) (hl : l ≠ G.star) : p'.raw g l = p.raw g l := by
    refine congrArg ((p.bare g l).withKey ·) ?_
    by_cases e : l = i
    · subst e
      simp only [p', p, update_self, f.new, Option.elim_some, Option.elim_none]
      rw [hm, Ring.share, if_neg hl, Ring.raw_check]
      simp only [p, f.new, Option.elim_none]
      exact add_sub_cancel_right ..
    · simp only [p', p, update_of_ne e]; rfl
  have others : p'.others g = p.others g := Ring.Alike.others_of rfl rfl rfl raw
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, raw, congrArg (p.totalAt g) ?_⟩
  show p'.key g = p.key g
  rw [Ring.key, Ring.key, others]
  by_cases e : G.star = i
  · subst e
    simp only [p', p, update_self, f.new, Option.elim_some, Option.elim_none]
    rw [hm, show p.share g G.star = p.share g p.G.star from rfl, Ring.check_star, Ring.key]
    simp only [p, f.new, Option.elim_none]
    show _ + check g.A g.t D (p.totalAt g 0) - check g.A g.t D (p.others g) + check g.A g.t D (p.others g) -
      check g.A g.t D (p.totalAt g 0) = _
    abel
  · simp only [p', p, update_of_ne e]; rfl

theorem key_loaded (f : Fresh j n G i D) (good : g.Good) (star : G.star ∈ honest G.members) (m hs)
    (lo : ∀ l ∈ honest G.members, update (j.1.log.vector n) i (some D) l = some G.D) :
    Ring.key g ⟨G.sent i m, update (j.1.log.vector n) i (some D), hs⟩ =
      ∑ l ∈ honest G.members, update G.check i m l + check g.A g.t D G.outside := by
  have e : D = G.D := by simpa using lo i f.member
  subst e
  let p' : Ring S := ⟨G.sent i m, update (j.1.log.vector n) i (some G.D), hs⟩
  show p'.key g = _
  rw [Ring.key, show p'.vector p'.G.star = some G.D from lo _ star, Option.elim_some,
    show check g.A g.t G.D (p'.totalAt g 0) = 0 from p'.check_total good, Ring.others, check_add, check_sum, sub_zero,
    sum_congr rfl fun l hl => (p'.raw_check G.D l).trans (by
      rw [show p'.vector l = some G.D from lo l (mem_of_mem_erase hl), Option.elim_some, sub_add_cancel]),
    ← add_sum_erase _ _ star]
  show update G.check i m G.star + (check g.A g.t G.D G.outside + ∑ l ∈ (honest G.members).erase G.star, update G.check i m l) = _
  abel

theorem real (f : Fresh j n G i D) (good : g.Good) (inv : Inv g N k j) (h : Hid S) :
    (j.checked g n G i D (check g.A g.t D (Ring.share g ⟨G, j.1.log.vector n, h.1 n⟩ i))).real g h =
      ({ (j.real g h).1 with log := j.1.log.hold n i D }, (j.real g h).2) := by
  set m := check g.A g.t D (Ring.share g ⟨G, j.1.log.vector n, h.1 n⟩ i)
  have r : j.ring h n = some ⟨G, j.1.log.vector n, h.1 n⟩ := by simp only [Ideal.ring, f.set, Option.map_some]
  obtain ⟨a, b⟩ := real_alike (j' := j.checked g n G i D m) (f.alike (h.1 n)) r (checked_ring m h) (fun _ hb => checked_off m hb rfl)
    rfl rfl rfl rfl fun a l ha hl => update_of_ne (f.unrecorded inv a l ha hl) ..
  refine Prod.ext a (funext fun z => ?_)
  show ((j.checked g n G i D m).dealt g h z).or ((j.checked g n G i D m).1.table z) = (j.dealt g h z).or (j.1.table z)
  rw [b]
  by_cases lo : ∀ l ∈ honest G.members, (j.1.log.hold n i D).vector n l = some G.D
  · rw [show (j.checked g n G i D m).1.table = _ from if_pos lo]
    by_cases e : z = .tag n (∑ l ∈ honest G.members, update G.check i m l + check g.A g.t D G.outside)
    · subst e
      have : (j.checked g n G i D m).dealt g h (.tag n (∑ l ∈ honest G.members, update G.check i m l + check g.A g.t D G.outside)) =
          some G.dg := by
        simp only [Ideal.dealt, checked_ring, Option.bind_some]
        exact if_pos ⟨f.loads, (f.key_loaded good (inv.sets n G f.set).star m _ (by simpa only [hold_vector] using lo)).symm⟩
      rw [← b, this, Option.some_or, Option.some_or]
    · rw [update_of_ne e]
  · rw [show (j.checked g n G i D m).1.table = _ from if_neg lo]

theorem inv (f : Fresh j n G i D) (inv : Inv g N k j) (m) : Inv g N k (j.checked g n G i D m) := by
  have val (z : Oracle S) : (j.checked g n G i D m).1.table.value z = j.1.table.value z := by
    cases z <;> first | rfl | exact checked_tag m (by nofun)
  have sets {b G'} (h : G' ∈ (j.checked g n G i D m).1.sets b) : (b = n ∧ G' = G.sent i m) ∨ (b ≠ n ∧ G' ∈ j.1.sets b) := by
    by_cases c : b = n
    · subst c; exact .inl ⟨rfl, by simpa [Ideal.checked, eq_comm] using h⟩
    · exact .inr ⟨c, by simpa [Ideal.checked, update_of_ne c] using h⟩
  have up {b G'} (h : G' ∈ j.1.sets b) : ∃ G'' ∈ (j.checked g n G i D m).1.sets b, G''.members = G'.members ∧ G''.holds = G'.holds ∧
      G''.D = G'.D := by
    by_cases c : b = n
    · subst c
      cases (show j.1.sets b = some G' from h).symm.trans f.set
      exact ⟨G.sent i m, update_self .., rfl, rfl, rfl⟩
    · exact ⟨G', (update_of_ne c ..).trans h, rfl, rfl, rfl⟩
  have v := inv.sets n G f.set
  refine ⟨?_, fun z z' d a b => by rw [val, val]; exact inv.apart z z' d a b, fun b G' h => ?_, fun b l D' h => ?_, fun b l h => ?_,
    fun a h => ?_, inv.unstored, fun a l x h => ?_, fun a G' hG x hx => ?_, inv.spoils, inv.places, fun e he => ?_⟩
  · refine le_trans (add_le_add (Set.encard_le_encard ?_) le_rfl) inv.room
    rintro d (⟨z, h⟩ | h)
    exacts [.inl ⟨z, (val z).symm.trans h⟩, .inr h]
  · rcases sets h with ⟨rfl, rfl⟩ | ⟨c, h⟩
    · refine ⟨v.star, v.size, v.loads, v.sum, fun _ lo => ?_, fun _ lo κ => ?_⟩
      · have e : D = G.D := by simpa [Ideal.checked, hold_vector] using lo i f.member
        subst e
        exact (congrFun (if_pos lo) _).trans (update_self ..)
      · exact (congrFun (if_neg lo) _).trans_ne (v.shut f.loads f.unloaded κ)
    · have w := inv.sets b G' h
      have lo : Loaded (j.checked g n G i D m).1.log b G' ↔ Loaded j.1.log b G' := by
        simp only [Loaded, Ideal.checked, hold_other _ c]
      have t (κ) : (j.checked g n G i D m).1.table (.tag b κ) = j.1.table (.tag b κ) :=
        checked_tag m fun _ e => c (by cases e; rfl)
      exact ⟨w.star, w.size, w.loads, w.sum, fun a b => (t _).trans (w.set a (lo.1 b)), fun a b κ => (t κ).trans_ne (w.shut a (mt lo.2 b) κ)⟩
  · by_cases c : b = n ∧ l = i
    · obtain ⟨rfl, rfl⟩ := c
      have e : D = D' := by simpa [Ideal.checked, hold_vector] using h
      exact ⟨e ▸ f.big, G.sent l m, update_self .., f.member, f.loads⟩
    · have : j.1.log.vector b l = some D' := by
        by_cases c' : b = n
        · subst c'
          simpa [Ideal.checked, hold_vector, update_of_ne fun e => c ⟨rfl, e⟩] using h
        · simpa [Ideal.checked, hold_other _ c'] using h
      obtain ⟨big, G', hG, a, b'⟩ := inv.vectors b l D' this
      obtain ⟨G'', hG', e1, e2, -⟩ := up hG
      exact ⟨big, G'', hG', e1 ▸ a, e2 ▸ b'⟩
  · obtain ⟨G', hG, a, b', lo⟩ := inv.ready b l h
    have c : b ≠ n := by
      rintro rfl
      cases (show j.1.sets b = some G' from hG).symm.trans f.set
      exact f.unloaded lo
    exact ⟨G', (update_of_ne c ..).trans hG, a, b', by simpa only [Loaded, Ideal.checked, hold_other _ c] using lo⟩
  · obtain ⟨G', hG⟩ := Option.ne_none_iff_exists'.1 (inv.stores a h)
    obtain ⟨G'', hG', -⟩ := up hG
    exact Option.ne_none_iff_exists'.2 ⟨G'', hG'⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := inv.records a l x h
    refine ⟨a1, a2, (checked_tag m (by nofun)).trans a3, fun G' hG => ?_, a5⟩
    rcases sets hG with ⟨e, rfl⟩ | ⟨-, hG⟩
    exacts [a4 G (e ▸ f.set), a4 G' hG]
  · have carry {G₀} (t : TryInv g j a G₀ x) (m' : G'.members = G₀.members) (s : G'.star = G₀.star) (v : G'.vector = G₀.vector)
        (o : G'.outside = G₀.outside) : TryInv g (j.checked g n G i D m) a G' x :=
      t.carry (fun z hz => checked_tag m (by rintro κ rfl; exact hz)) ((checked_tag m (by nofun)).trans t.digV) rfl rfl m' s v o
    rcases sets hG with ⟨e, rfl⟩ | ⟨-, hG⟩
    exacts [carry (inv.tries a G (e ▸ f.set) x hx) rfl rfl rfl rfl, carry (inv.tries a G' hG x hx) rfl rfl rfl rfl]
  · obtain ⟨a, G', hG, x, hx, w, hw, all, r⟩ := inv.log e he
    obtain ⟨G'', hG', e1, -⟩ := up hG
    exact ⟨a, G'', hG', x, hx, w, hw, e1 ▸ all, r⟩

theorem potential (f : Fresh j n G i D) (m) : Ψ (j.checked g n G i D m) = Ψ j := by
  refine congrArg (fun E : Set (Oracle S) => E.encard * guess S) (Set.ext fun z => ?_)
  by_cases c : ∃ κ, z = .tag n κ
  · obtain ⟨κ, rfl⟩ := c
    simp [Sim.Early, Ideal.checked, f.set]
  · rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, checked_tag m fun κ e => c ⟨κ, e⟩]
    refine and_congr_right fun _ => ?_
    rcases z with _ | _ | _ | _ | _ | _ | ⟨b, κ⟩ <;> try rfl
    simp only [Sim.Early, Ideal.checked, update_of_ne fun e : b = n => c ⟨κ, by rw [e]⟩]
end Fresh

/-! ## The hidden part under the message -/
/-- The hidden values with another sum `κ_S`, or another share of it. -/
def Hid.putKey (h : Hid S) (n : SetNo S) (o : Option (Party S)) (b : Nine) : Hid S := h.putSet n (o.elim
  (((h.1 n).1.1, (h.1 n).1.2.1, (h.1 n).1.2.2.1, b, (h.1 n).1.2.2.2.2), (h.1 n).2)
  fun i => ((h.1 n).1, update (h.1 n).2 i (((h.1 n).2 i).withKey b)))
def Hid.getKey (h : Hid S) (n : SetNo S) (o : Option (Party S)) : Nine := o.elim (h.1 n).1.2.2.2.1 fun i => ((h.1 n).2 i).1.2.2.2.1
theorem Hid.key_back (h : Hid S) (n o b) : (h.putKey n o b).putKey n o (h.getKey n o) = h := by
  cases o <;> simp [Hid.putKey, Hid.getKey, Hid.putSet, SetShare.withKey]
theorem Hid.key_got (h : Hid S) (n o b) : (h.putKey n o b).getKey n o = b := by
  cases o <;> simp [Hid.putKey, Hid.getKey, Hid.putSet, SetShare.withKey]
/-- The part that hides the message of `i`. -/
def Group.under (G : Group S) (i : Party S) : Option (Party S) := if i = G.star then none else some i
theorem put_bare (G' : Group S) (v) (h : Hid S) (o b l) :
    Ring.bare g ⟨G', v, (h.putKey n o b).1 n⟩ l = Ring.bare g ⟨G', v, h.1 n⟩ l := by
  rcases o with _ | i
  · simp only [Hid.putKey, Hid.putSet, update_self, Option.elim_none]; rfl
  · simp only [Hid.putKey, Hid.putSet, update_self, Option.elim_some, Ring.bare]
    by_cases e : l = i
    · subst e; simp only [update_self]; rfl
    · simp only [update_of_ne e]
theorem put_raw (G' : Group S) (v) (h : Hid S) (o b l) (hl : o = some l → v l ≠ none) :
    Ring.raw g ⟨G', v, (h.putKey n o b).1 n⟩ l = Ring.raw g ⟨G', v, h.1 n⟩ l := by
  rw [Ring.raw, Ring.raw, put_bare]
  refine congrArg _ ?_
  rcases e : v l with _ | D'
  · rcases o with _ | i
    · simp only [e, Hid.putKey, Hid.putSet, update_self, Option.elim_none]
    · simp only [e, Hid.putKey, Hid.putSet, update_self, Option.elim_some, Option.elim_none,
        update_of_ne fun c : l = i => hl (by rw [c]) e]
  · simp only [e, Option.elim_some]
theorem put_totalAt (G' : Group S) (v) (h : Hid S) (o b κ) :
    Ring.totalAt g ⟨G', v, (h.putKey n o b).1 n⟩ κ = Ring.totalAt g ⟨G', v, h.1 n⟩ κ := by
  cases o <;> simp only [Hid.putKey, Hid.putSet, update_self, Option.elim] <;> rfl
theorem put_alike (G' : Group S) (v) (h : Hid S) (b) (hv : v i ≠ none) :
    Ring.Alike g ⟨G', v, h.1 n⟩ ⟨G', v, (h.putKey n (G'.under i) b).1 n⟩ := by
  have raw (l) : Ring.raw g ⟨G', v, (h.putKey n (G'.under i) b).1 n⟩ l = Ring.raw g ⟨G', v, h.1 n⟩ l :=
    put_raw _ _ _ _ _ _ fun e => by
      unfold Group.under at e
      split_ifs at e
      cases e; exact hv
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, fun l _ => raw l, ?_⟩
  · exact congrArg (·.1.1) (put_totalAt (g := g) G' v h _ b 0)
  · exact congrArg (·.1.2.1) (put_totalAt (g := g) G' v h _ b 0)
  · rw [Ring.total, Ring.total, put_totalAt, Ring.key, Ring.key, Ring.Alike.others_of (p := ⟨G', v, h.1 n⟩)
      (p' := ⟨G', v, (h.putKey n (G'.under i) b).1 n⟩) rfl rfl rfl fun l _ => raw l, put_totalAt]
    refine congrArg _ ?_
    rcases e : v G'.star with _ | D'
    · have c : i ≠ G'.star := fun c => hv (c ▸ e)
      simp only [e, Group.under, if_neg c, Hid.putKey, Hid.putSet, update_self, Option.elim]
    · simp only [e, Option.elim_some]
theorem put_message (v) (hv : v i = none) (h : Hid S) (b) :
    check g.A g.t D (Ring.share g ⟨G, v, (h.putKey n (G.under i) b).1 n⟩ i) = b + if i = G.star then
      check g.A g.t D (Ring.totalAt g ⟨G, v, h.1 n⟩ 0) - check g.A g.t D (Ring.others g ⟨G, v, h.1 n⟩)
      else check g.A g.t D (Ring.bare g ⟨G, v, h.1 n⟩ i) := by
  unfold Group.under
  split_ifs with c
  · subst c
    rw [show Ring.share g ⟨G, v, (h.putKey n none b).1 n⟩ G.star = Ring.share g _ (Ring.G ⟨G, v, (h.putKey n none b).1 n⟩).star from rfl,
      Ring.check_star, put_totalAt, Ring.Alike.others_of (p := ⟨G, v, h.1 n⟩) (p' := ⟨G, v, (h.putKey n none b).1 n⟩) rfl rfl rfl
        fun l _ => put_raw G v h none b l (by nofun),
      Ring.key]
    simp only [hv, Hid.putKey, Hid.putSet, update_self, Option.elim_none, add_sub_assoc]
  · rw [Ring.share, if_neg c, Ring.raw_check, put_bare]
    simp only [hv, Hid.putKey, Hid.putSet, update_self, Option.elim_none, Option.elim_some, SetShare.withKey]

theorem answers_check (i : Party S) (n D) : Answers (.check i n D) := by
  intro g N good k j inv F F' one H
  rcases e : j.1.sets n with _ | G
  · refine both_idle inv H none (fun h => ?_) (by simp only [simulate, e])
    simp only [answer, sets_real, e, Option.map_none]
  by_cases ok : i ∈ honest G.members ∧ ¬ G.holds ∧ j.1.log.Takes n i D
  swap
  · refine both_idle inv H none (fun h => ?_) (by simp only [simulate, e, if_neg ok])
    simp only [answer, sets_real, e, Option.map_some, real_log]
    exact congrArg pure (if_neg ok)
  have left (h) : answer g.H g.a₀ g.s g.points (.check i n D) (j.real g h).1 = pure (some (check g.A g.t D
      (Ring.share g ⟨G, j.1.log.vector n, h.1 n⟩ i)), { (j.real g h).1 with log := j.1.log.hold n i D }) := by
    simp only [answer, sets_real, e, Option.map_some, real_log]
    exact congrArg pure (if_pos ok)
  by_cases new : j.1.log.vector n i = none
  swap
  · have held : j.1.log.vector n i = some D := ok.2.2.2.resolve_left new
    have same : j.1.log.hold n i D = j.1.log := by rw [Log.hold, ← held, update_eq_self, update_eq_self]
    refine both_idle inv H (some (G.check i)) (fun h => ?_) (by simp only [simulate, e, if_pos ok, if_neg new, same])
    rw [left, same, Ring.check_held ⟨G, j.1.log.vector n, h.1 n⟩ held]
    rfl
  have f : Fresh j n G i D := ⟨e, ok.1, ok.2.1, ok.2.2.1, new⟩
  have right : mean (idealHost g (.check i n D) j) F' = mean (unif Nine) fun m => F' (some m, j.checked g n G i D m) := by
    rw [mean_idealHost]
    simp only [simulate, e, if_pos ok, if_pos new, mean_lawWith_sample_seq, mean_lawWith_pure]
    rfl
  rw [mean_reals, right, add_assoc, ← mean_add_const]
  have step (h) : mean (realHost g (.check i n D) (j.real g h)) F = F (some (check g.A g.t D (Ring.share g ⟨G, j.1.log.vector n, h.1 n⟩ i)),
      (j.checked g n G i D (check g.A g.t D (Ring.share g ⟨G, j.1.log.vector n, h.1 n⟩ i))).real g h) := by
    rw [mean_realHost, left, mean_lawWith_pure, f.real good inv]
  rw [mean_congr _ fun h _ => step h, mean_sent (fun h : Hid S => h.getKey n (G.under i)) (fun h => h.putKey n (G.under i)) (fun h => h.key_back _ _)
    (fun h => h.key_got _ _) (fun m h => F (some m, (j.checked g n G i D m).real g h)) (fun m h b => ?_)
    (fun h => check g.A g.t D (Ring.share g ⟨G, j.1.log.vector n, h.1 n⟩ i)) _ (put_message _ new)]
  · refine mean_mono _ fun m _ => ?_
    have := H (some m) _ (f.inv (inv.mono _ _ _ (Nat.le_add_right ..)) m)
    rw [mean_reals, f.potential] at this
    exact this.trans (add_le_add le_rfl le_self_add)
  · obtain ⟨a, b'⟩ := real_alike (j := j.checked g n G i D m) (j' := j.checked g n G i D m) (h := h)
      (h' := h.putKey n (G.under i) b) (put_alike (G.sent i m) (update (j.1.log.vector n) i (some D)) h b (by simp))
      (checked_ring m h) (checked_ring m _) (fun c hc => by
        simp only [Ideal.ring, Hid.putKey, Hid.putSet, update_of_ne hc]) rfl rfl rfl rfl fun _ _ _ _ => rfl
    refine congrArg (fun u => F (some m, u)) (Prod.ext a ?_)
    simp only [Ideal.real, b']
end DealtWrap.Protocol

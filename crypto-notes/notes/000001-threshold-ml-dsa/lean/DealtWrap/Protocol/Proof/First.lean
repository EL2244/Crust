import DealtWrap.Protocol.Proof.Second
/-! # Step 1: a party sends its share of `k_w`, and the attempt may be settled -/
noncomputable section
namespace DealtWrap.Protocol
open Common Finset Classical Function
open scoped ENNReal
set_option synthInstance.maxSize 4096
attribute [local irreducible] onVec onDig star check lock setValues Passes Test cOf muOf ctOf
variable {S : Setting} {g : Ctx S} {j : Ideal S} {i : Party S} {x : Stored S} {G : Group S} {N n : ℕ} {r : Request S} {rq : Dig}

/-- The state after the message `k`, with the outcome `s` of settling. -/
def firstAt (j : Ideal S) (i : Party S) (r : Request S) (rq : Dig) (G : Group S) (x : Stored S) (k : Bits)
    (s : (Option Settled × ℕ) × form.State × (Slot S → Option Coins)) : Ideal S :=
  let a := r.slot; let log := j.1.log.put a i ⟨r, rq, .opened⟩; let key := update x.key i k
  let kw := x.outside.1.1 + ∑ l ∈ honest G.members, key l; let e := (s.1.1.map Settled.early).getD (0, none)
  ({ j.1 with
      table := if log.All (honest G.members) a fun _ => True then
        update (update (update j.1.table (.padW a kw) (some (x.ctW - .of 4 fun l => (e.1 l).val)))
          (.padV a kw) (some (x.ctV - .of 19 fun l => (e.2.getD 0 l).val / 16))) (.dig a kw x.ctW x.dgV) (some x.dg) else j.1.table
      stores := update j.1.stores a (some { x with key := key, settled := s.1.1 }), spoils := s.1.2, log := log }, s.2)
variable {k : Bits} {s : (Option Settled × ℕ) × form.State × (Slot S → Option Coins)}
theorem first_table (z) : (firstAt j i r rq G x k s).1.table z = j.1.table z ∨
    ((j.1.log.put r.slot i ⟨r, rq, .opened⟩).All (honest G.members) r.slot fun _ => True) ∧
      let kw := x.outside.1.1 + ∑ l ∈ honest G.members, update x.key i k l
      z = .padW r.slot kw ∨ z = .padV r.slot kw ∨ z = .dig r.slot kw x.ctW x.dgV := by
  unfold firstAt
  dsimp only
  split_ifs with c
  · by_contra h
    simp only [not_or, c, true_and] at h
    exact h.1 ((update_of_ne h.2.2.2 ..).trans ((update_of_ne h.2.2.1 ..).trans (update_of_ne h.2.1 ..)))
  · exact .inl rfl
theorem near_first (ghost : ∀ b, b ≠ r.slot → s.2.2 b = j.2.2 b) (longer : j.2.1.held.length ≤ s.2.1.held.length)
    (held : ∀ b, b ≠ r.slot → ∀ y ∈ j.1.stores b, ∀ m e, y.settled = some (.spoiled m e) → s.2.1.held[m]? = j.2.1.held[m]?) :
    Near j (firstAt j i r rq G x k s) r.slot i ⟨r, rq, .opened⟩ { x with key := update x.key i k, settled := s.1.1 } :=
  ⟨rfl, rfl, rfl, fun z hz => (first_table z).resolve_right (by rintro ⟨-, rfl | rfl | rfl⟩ <;> exact hz rfl), ghost, longer, held⟩

/-- What the four ways of settling have in common. -/
structure Outcome (g : Ctx S) (j : Ideal S) (i : Party S) (r : Request S) (rq : Dig) (G : Group S) (x : Stored S)
    (s : (Option Settled × ℕ) × form.State × (Slot S → Option Coins)) : Prop where
  ghost : ∀ b, b ≠ r.slot → s.2.2 b = j.2.2 b
  longer : j.2.1.held.length ≤ s.2.1.held.length
  held : ∀ b, b ≠ r.slot → ∀ y ∈ j.1.stores b, ∀ m e, y.settled = some (.spoiled m e) → s.2.1.held[m]? = j.2.1.held[m]?
  kept : ∀ w ∈ j.2.2 r.slot, w ∈ s.2.2 r.slot
  spoils : s.1.2 = s.2.1.held.length
  places : ∀ m e, s.1.1 = some (.spoiled m e) → ∀ b, b ≠ r.slot → ∀ y ∈ j.1.stores b, ∀ e', y.settled ≠ some (.spoiled m e')
  log : ∀ e ∈ s.2.1.log, e ∈ j.2.1.log ∨ ∃ w ∈ s.2.2 r.slot,
    (j.1.log.put r.slot i ⟨r, rq, .opened⟩).All (honest G.members) r.slot (· = ⟨e.1, r.slot, x.dg⟩) ∧ e.2 = (g.signed e.1 w).2
  early : ((j.1.log.put r.slot i ⟨r, rq, .opened⟩).All (honest G.members) r.slot fun _ => True) → ∃ w ∈ s.2.2 r.slot,
    (s.1.1.map Settled.early).getD (0, none) = ((w.drawn g.A).w1, some (w.drawn g.A).V)
  waiting : s.1.1 = none → s.2.2 r.slot = none ∧
    ∀ y ∈ (j.1.log.put r.slot i ⟨r, rq, .opened⟩).records r.slot G.star, y.req.dg = x.dg ∧ y.step = .opened
  signed : ∀ y, s.1.1 = some (.signed y) → ∃ w ∈ s.2.2 r.slot,
    (j.1.log.put r.slot i ⟨r, rq, .opened⟩).All (honest G.members) r.slot (· = ⟨r.msg, r.slot, x.dg⟩) ∧ y = (g.signed r.msg w).1 ∧
      ∀ z ∈ (j.1.log.put r.slot i ⟨r, rq, .opened⟩).records r.slot G.star, z.step = .opened
  spoiled : ∀ m e, s.1.1 = some (.spoiled m e) → let l := j.1.log.put r.slot i ⟨r, rq, .opened⟩
    m < s.2.1.held.length ∧ (∀ msg, ¬ l.All (honest G.members) r.slot (· = ⟨msg, r.slot, x.dg⟩)) ∧
    ((∃ z ∈ l.records r.slot G.star, z.req.dg ≠ x.dg) ∨ l.All (honest G.members) r.slot fun _ => True) ∧
    ∃ w ∈ s.2.2 r.slot, let d := w.drawn g.A
      e = DealtWrap.early .V (d.view .V g.s 0) ∧ ∀ z ∈ l.records r.slot G.star,
        (z.step = .opened → s.2.1.held[m]? = some (some fun c : Fin 256 → ℤ => late .V (d.view .V g.s c))) ∧
        ∀ c, ((∃ k dgV w1, z.step = .picked k dgV w1 c) ∨ ∃ psi, z.step = .locked c psi) → x.psi = (d.view .V g.s c).2.1

theorem not_all (mem : i ∈ honest G.members) (new : j.1.log.records r.slot i = none) (p) :
    ¬ j.1.log.All (honest G.members) r.slot p := fun all => by
  obtain ⟨y, hy, -⟩ := all i mem
  cases new.symm.trans hy
theorem inv_first (I : Inv g N n j) (hG : j.1.sets r.slot.1 = some G) (hx : j.1.stores r.slot = some x)
    (c : i ∈ honest G.members ∧ j.1.log.Starts G.holds r.slot i) (has : j.1.table (.request r) = some rq)
    (o : Outcome g j i r rq G x s) : Inv g N n (firstAt j i r rq G x k s) := by
  have near := near_first (i := i) (rq := rq) (G := G) (x := x) (k := k) o.ghost o.longer o.held
  have t := I.tries _ G hG x hx
  have shut := t.shut (not_all c.1 c.2.2.1 _)
  refine near.inv I hG hx rfl (fun z d hz => ?_) rfl has ⟨c.1, c.2.1⟩ ?_ (fun y hy => by cases c.2.2.1.symm.trans hy) o.kept
    ⟨(near.table _ id).trans t.digV, fun no k' ct d => ?_, fun all => ?_, o.waiting, fun y e => ?_, o.spoiled,
      fun r' rq' c' v m d => ?_⟩ o.spoils o.places o.log
  · rcases first_table (j := j) (i := i) (r := r) (rq := rq) (G := G) (x := x) (k := k) (s := s) z with e | ⟨all, rfl | rfl | rfl⟩
    · left; cases z <;> first | exact hz | exact e.symm.trans hz
    · cases hz
    · cases hz
    · right
      simp only [Table.value, firstAt, if_pos all, update_self] at hz
      exact (Option.some.inj hz).symm
  · rintro c (⟨_, _, _, e⟩ | ⟨_, e⟩) <;> cases e
  · rw [(first_table _).resolve_right fun h => no h.1]; exact shut k' ct d
  · obtain ⟨w, hw, e⟩ := o.early all
    refine ⟨w, hw, ?_⟩
    have all' : (j.1.log.put r.slot i ⟨r, rq, .opened⟩).All (honest G.members) r.slot fun _ => True := all
    simp only [firstAt, if_pos all', e]
    refine ⟨by rw [update_of_ne (by simp), update_of_ne (by simp), update_self]; rfl,
      by rw [update_of_ne (by simp), update_self]; rfl, fun k' ct d => ⟨fun h => ?_, ?_⟩⟩
    · by_contra ne
      rw [update_of_ne (by simpa using ne), update_of_ne (by simp), update_of_ne (by simp)] at h
      exact shut k' ct d h
    · rintro ⟨rfl, rfl, rfl⟩; exact update_self ..
  · obtain ⟨w, hw, all, rfl, st⟩ := o.signed y e
    refine ⟨r.msg, w, hw, all, rfl, fun z hz => ?_⟩
    rw [st z hz]
    exact ⟨nofun, nofun⟩
  · exact (not_done c.1 (put_self j.1.log r.slot i _) (fun _ _ e => by cases e) _ _ _ _ d).elim

/-! ## The four ways -/
section Ways
variable (I : Inv g N n j) (hG : j.1.sets r.slot.1 = some G) (hx : j.1.stores r.slot = some x) (mem : i ∈ honest G.members)
  (new : j.1.log.records r.slot i = none)
include I hG hx mem new
theorem outcome_kept (h : x.settled.isSome) : Outcome g j i r rq G x ((x.settled, j.1.spoils), j.2) := by
  have t := I.tries _ G hG x hx
  have no (y) (e : x.settled = some (.signed y)) : False := let ⟨_, _, _, all, _⟩ := t.signed y e; not_all mem new _ all
  obtain ⟨m, e, s⟩ : ∃ m e, x.settled = some (.spoiled m e) := by
    rcases q : x.settled with _ | y | ⟨m, e⟩
    exacts [by simp [q] at h, (no y q).elim, ⟨m, e, rfl⟩]
  obtain ⟨l, -, why, w, hw, rfl, st⟩ := t.spoiled m e s
  obtain ⟨z, hz, ne⟩ := why.resolve_right (not_all mem new _)
  have star := put_ne j.1.log r.slot (i := i) (k := G.star) (fun q => by cases (q ▸ new :).symm.trans hz) ⟨r, rq, .opened⟩
  refine ⟨fun _ _ => rfl, le_rfl, fun _ _ _ _ _ _ _ => rfl, fun _ h => h, I.spoils, others_apart I hx, fun _ => .inl,
    fun _ => ⟨w, hw, by rw [s]; rfl⟩, fun q => (by cases q.symm.trans s), fun y q => (no y q).elim, fun m' e' q => ?_⟩
  cases q.symm.trans s
  refine ⟨l, fun msg all => ?_, .inl ⟨z, star.trans hz, ne⟩, w, hw, rfl, by rw [star]; exact st⟩
  obtain ⟨y, hy, q⟩ := all _ (I.sets _ G hG).star
  cases (star.trans hz).symm.trans hy
  exact ne (by rw [q])
omit mem new in
theorem star_opened (h : ¬ x.settled.isSome) : ∀ z ∈ (j.1.log.put r.slot i ⟨r, rq, .opened⟩).records r.slot G.star, z.step = .opened :=
  fun z hz => by
    by_cases c : G.star = i
    · rw [c, Option.mem_def, put_self] at hz; cases hz; rfl
    · exact (((I.tries _ G hG x hx).waiting (Option.not_isSome_iff_eq_none.1 h)).2 z ((put_ne _ _ c _).symm.trans hz)).2
omit mem new in
theorem outcome_none (h : ¬ x.settled.isSome) (h' : ¬ ((i = G.star ∧ r.dg ≠ x.dg) ∨
    (j.1.log.put r.slot i ⟨r, rq, .opened⟩).All (honest G.members) r.slot fun _ => True)) :
    Outcome g j i r rq G x ((none, j.1.spoils), j.2) := by
  have t := (I.tries _ G hG x hx).waiting (Option.not_isSome_iff_eq_none.1 h)
  refine ⟨fun _ _ => rfl, le_rfl, fun _ _ _ _ _ _ _ => rfl, fun _ h => h, I.spoils, nofun, fun _ => .inl,
    fun all => (h' (.inr all)).elim, fun _ => ⟨t.1, fun y hy => ⟨?_, star_opened I hG hx h y hy⟩⟩, nofun, nofun⟩
  by_cases c : G.star = i
  · rw [c, Option.mem_def, put_self] at hy; cases hy
    exact by_contra fun ne => h' (.inl ⟨c.symm, ne⟩)
  · exact (t.2 y ((put_ne _ _ c _).symm.trans hy)).1
/-- The outcome of Sign and of Spoil on the draw `w`. -/
abbrev afterSign (g : Ctx S) (j : Ideal S) (r : Request S) (w : Coins) : (Option Settled × ℕ) × form.State × (Slot S → Option Coins) :=
  ((some (.signed (g.signed r.msg w).1), j.1.spoils), ⟨(r.msg, (g.signed r.msg w).2) :: j.2.1.log, j.2.1.held⟩,
    update j.2.2 r.slot (some w))
abbrev afterSpoil (g : Ctx S) (j : Ideal S) (r : Request S) (w : Coins) : (Option Settled × ℕ) × form.State × (Slot S → Option Coins) :=
  ((some (.spoiled j.1.spoils (early .V ((w.drawn g.A).view .V g.s 0))), j.1.spoils + 1),
    ⟨j.2.1.log, j.2.1.held ++ [some fun c : Fin 256 → ℤ => late .V ((w.drawn g.A).view .V g.s c)]⟩, update j.2.2 r.slot (some w))
omit mem new in
theorem outcome_sign (h : ¬ x.settled.isSome)
    (all : (j.1.log.put r.slot i ⟨r, rq, .opened⟩).All (honest G.members) r.slot (· = ⟨r.msg, r.slot, x.dg⟩)) (w) :
    Outcome g j i r rq G x (afterSign g j r w) := by
  have t := (I.tries _ G hG x hx).waiting (Option.not_isSome_iff_eq_none.1 h)
  have at' : update j.2.2 r.slot (some w) r.slot = some w := update_self ..
  refine ⟨fun b c => update_of_ne c .., le_rfl, fun _ _ _ _ _ _ _ => rfl, fun _ h => (by cases t.1.symm.trans h), I.spoils, nofun,
    fun e he => ?_, fun _ => ⟨w, at', ?_⟩, nofun, fun y q => ?_, nofun⟩
  · rcases List.mem_cons.1 he with rfl | he
    exacts [.inr ⟨w, at', all, rfl⟩, .inl he]
  · change early .V (g.signed r.msg w).1.1 = _
    rw [signed_view]; rfl
  · cases q; exact ⟨w, at', all, rfl, star_opened I hG hx h⟩
omit new in
theorem outcome_spoil (h : ¬ x.settled.isSome)
    (no : ¬ (j.1.log.put r.slot i ⟨r, rq, .opened⟩).All (honest G.members) r.slot (· = ⟨r.msg, r.slot, x.dg⟩))
    (why : (i = G.star ∧ r.dg ≠ x.dg) ∨ (j.1.log.put r.slot i ⟨r, rq, .opened⟩).All (honest G.members) r.slot fun _ => True) (w) :
    Outcome g j i r rq G x (afterSpoil g j r w) := by
  have t := (I.tries _ G hG x hx).waiting (Option.not_isSome_iff_eq_none.1 h)
  have at' : update j.2.2 r.slot (some w) r.slot = some w := update_self ..
  have lt (b) (y) (hy : y ∈ j.1.stores b) (m e) (s : y.settled = some (.spoiled m e)) : m < j.2.1.held.length := by
    obtain ⟨G', hG'⟩ := Option.ne_none_iff_exists'.1 (I.stores b (by rw [hy]; nofun))
    exact ((I.tries b G' hG' y hy).spoiled m e s).1
  refine ⟨fun b c => update_of_ne c .., by simp, fun b _ y hy m e s => List.getElem?_append_left (lt b y hy m e s),
    fun _ h => (by cases t.1.symm.trans h), by simp [I.spoils], fun m e q b _ y hy e' s => ?_, fun _ => .inl, fun _ => ⟨w, at', rfl⟩,
    nofun, nofun, fun m e q => ?_⟩
  · cases q; exact (lt b y hy _ _ s).ne I.spoils
  · cases q
    refine ⟨by simp [I.spoils], fun msg all => ?_, why.imp (fun ⟨c, ne⟩ => ⟨⟨r, rq, .opened⟩, by rw [← c]; exact put_self .., ne⟩) id, w, at', rfl, fun z hz => ?_⟩
    · obtain ⟨y, hy, q⟩ := all i mem
      rw [Option.mem_def, put_self] at hy
      cases hy
      exact no (by rwa [show r.msg = msg from congrArg Request.msg q])
    · rw [star_opened I hG hx h z hz]
      exact ⟨fun _ => by simp [I.spoils], by rintro c (⟨_, _, _, e⟩ | ⟨_, e⟩) <;> cases e⟩
end Ways

/-! ## The hidden values that the step fixes -/
/-- The hidden values with another share of `k_w` at `i`, or with another draw. -/
def putKey (a : Slot S) (i : Party S) (h : Hid S) (k : Bits) : Hid S := h.putTry a ((h.2 a).1, update (h.2 a).2 i (k, ((h.2 a).2 i).2))
def putDraw (a : Slot S) (h : Hid S) (w : Coins) : Hid S := h.putTry a (((h.2 a).1.1, w), (h.2 a).2)
theorem putKey_at (a : Slot S) (i h k) : (putKey a i h k).2 a = ((h.2 a).1, update (h.2 a).2 i (k, ((h.2 a).2 i).2)) := update_self ..
theorem putDraw_at (a : Slot S) (h w) : (putDraw a h w).2 a = (((h.2 a).1.1, w), (h.2 a).2) := update_self ..
theorem mean_putKey (a : Slot S) (i) (φ : Hid S → ℝ≥0∞) :
    mean (unif (Hid S)) φ = mean (unif Bits) fun k => mean (unif (Hid S)) fun h => φ (putKey a i h k) :=
  mean_redraw (fun h : Hid S => ((h.2 a).2 i).1) (putKey a i)
    (fun _ _ => by simp only [putKey, Hid.putTry, update_idem, update_self, update_eq_self])
    (fun _ _ => by simp only [putKey_at, update_self]) φ
theorem mean_putDraw (a : Slot S) (φ : Hid S → ℝ≥0∞) :
    mean (unif (Hid S)) φ = mean (unif Coins) fun w => mean (unif (Hid S)) fun h => φ (putDraw a h w) :=
  mean_redraw (fun h : Hid S => (h.2 a).1.2) (putDraw a)
    (fun _ _ => by simp only [putDraw, Hid.putTry, update_idem, update_self, update_eq_self])
    (fun _ _ => by simp only [putDraw_at]) φ

theorem first_le (I : Inv g N n j) (hG : j.1.sets r.slot.1 = some G) (hx : j.1.stores r.slot = some x)
    (c : i ∈ honest G.members ∧ j.1.log.Starts G.holds r.slot i) (has : j.1.table (.request r) = some rq)
    (o : Outcome g j i r rq G x s) (put : Hid S → Hid S) (p1 : ∀ h, (put h).1 = h.1) (p2 : ∀ h b, b ≠ r.slot → (put h).2 b = h.2 b)
    (p3 : ∀ h, ((put h).2 r.slot).1.1 = (h.2 r.slot).1.1) (p4 : ∀ h, ((put h).2 r.slot).2 = (h.2 r.slot).2)
    (p5 : ∀ h : Hid S, (s.2.2 r.slot).getD (h.2 r.slot).1.2 = (j.2.2 r.slot).getD ((put h).2 r.slot).1.2)
    {F : Option Bits × Real S → ℝ≥0∞} {F' : Option Bits × Ideal S → ℝ≥0∞}
    (H : ∀ r j', Inv g N n j' → mean (j'.reals g) (fun s => F (r, s)) ≤ F' (r, j') + Ψ j') :
    (mean (unif (Hid S)) fun h => let u := j.real g (putKey r.slot i (put h) k)
      F (some k, { u.1 with log := j.1.log.put r.slot i ⟨r, rq, .opened⟩ }, u.2)) ≤ F' (some k, firstAt j i r rq G x k s) + Ψ j := by
  have near := near_first (i := i) (rq := rq) (G := G) (x := x) (k := k) o.ghost o.longer o.held
  refine moved_le near hx (inv_first I hG hx c has o) (fun h => putKey r.slot i (put h) k) (fun h => ?_) H _
  have part (l) : ((firstAt j i r rq G x k s).at h r.slot G { x with key := update x.key i k, settled := s.1.1 }).part l =
      (j.at (putKey r.slot i (put h) k) r.slot G x).part l := by
    by_cases q : l = i
    · subst q; simp only [Spot.part, near.log, put_self, c.2.2.1, putKey_at, update_self, Option.isSome_some, Option.isSome_none, if_true,
        Bool.false_eq_true, if_false]
    · simp only [Spot.part, near.log, put_ne _ _ q, putKey_at, update_of_ne q, p4]
  refine near.real hG hx (p1 h).symm (fun b q => ((update_of_ne q ..).trans (p2 h b q)).symm)
    (same_calm (i := i) ?_ rfl rfl rfl rfl rfl rfl rfl ?_ (put_same ..) part ?_ (fun l => ?_) ?_ nofun) fun z => ?_
  · exact congrArg (Ring.mk G _) (congrFun (p1 h).symm _)
  · exact (p5 h).trans (by simp only [putKey_at])
  · exact (p3 h).symm.trans (by simp only [putKey_at])
  · by_cases q : l = i
    · subst q; simp only [putKey_at, update_self, p4]
    · simp only [putKey_at, update_of_ne q, p4]
  · intro y hy; cases c.2.2.1.symm.trans hy
  · refine (first_table z).imp id fun ⟨all, hz⟩ => ?_
    have kw : x.outside.1.1 + ∑ l ∈ honest G.members, update x.key i k l = (j.at (putKey r.slot i (put h) k) r.slot G x).kw := by
      refine congrArg _ (sum_congr rfl fun l hl => Eq.trans ?_ (part l))
      obtain ⟨y, hy, -⟩ := all l hl
      exact (if_pos (Option.isSome_iff_exists.2 ⟨y, hy⟩)).symm
    rcases hz with rfl | rfl | rfl <;> simp only [Ideal.dealt, spot_of hG hx, Option.bind_some, kw, and_self, if_true, Option.isSome_some]

theorem low_sign (st gh) : low g (some r.slot) (.inr (.sign .V r.msg)) (st, gh) = (unif Coins).map fun w =>
    ((g.signed r.msg w).1, ⟨(r.msg, (g.signed r.msg w).2) :: st.log, st.held⟩, update gh r.slot (some w)) := rfl
theorem low_spoil (st gh) : low g (some r.slot) (.inr (.spoil .V)) (st, gh) = (unif Coins).map fun w =>
    (early .V ((w.drawn g.A).view .V g.s 0), ⟨st.log, st.held ++ [some fun c : Fin 256 → ℤ => late .V ((w.drawn g.A).view .V g.s c)]⟩,
      update gh r.slot (some w)) := rfl

/-! ## The call -/
theorem real_first {σ : State S} {T gr e} (h1 : σ.sets r.slot.1 = some gr) (h2 : σ.entries r.slot = some e)
    (c : i ∈ honest gr.members ∧ σ.log.Starts gr.holds r.slot i) (F) :
    mean (realHost g (.first i r) (σ, T)) F = mean (lawWith tab (call (Oracle.request r)) T) fun y =>
      F (some (e.share i).1.1, { σ with log := σ.log.put r.slot i ⟨r, y.1, .opened⟩ }, y.2) := by
  simp only [realHost, under, answer, h1, h2, if_pos c, mean_map, mean_lawWith_seq, mean_lawWith_pure]
theorem ideal_first (h1 : j.1.sets r.slot.1 = some G) (h2 : j.1.stores r.slot = some x)
    (c : i ∈ honest G.members ∧ j.1.log.Starts G.holds r.slot i) (F') :
    mean (idealHost g (.first i r) j) F' = mean (lawWith tab (call (Oracle.request r)) j.1.table) fun y => mean (unif Bits) fun k =>
      mean (lawWith (low g (some r.slot)) (settle G x i r (j.1.log.put r.slot i ⟨r, y.1, .opened⟩) j.1.spoils) j.2) fun s =>
        F' (some k, firstAt (j.withTable y.2) i r y.1 G x k s) := by
  simp only [idealHost, under, simulate, h1, h2, if_pos c, mean_map, lawWith_call]
  refine (mean_lawWith_seq ..).trans ?_
  rw [low_look, mean_map]
  refine congrArg _ (funext fun y => (mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun k => ?_)))
  exact (mean_lawWith_seq ..).trans (congrArg _ (funext fun s => mean_lawWith_pure ..))

theorem answers_first (rd : Reads) (i : Party S) (r : Request S) : Answers (.first i r) := fun g N good n j I F F' one H => by
  rcases hG : j.1.sets r.slot.1 with _ | G
  · exact quiet none I H (fun h => by simp only [answer, real_unset hG]) (by simp only [simulate, hG])
  rcases hx : j.1.stores r.slot with _ | x
  · exact quiet none I H (fun h => by simp only [answer, real_sets hG, real_unstored hx]) (by simp only [simulate, hG, hx])
  by_cases c : i ∈ honest G.members ∧ j.1.log.Starts G.holds r.slot i
  swap
  · exact quiet none I H (fun h => by simp only [answer, real_sets hG, real_entries hG hx]; exact if_neg c)
      (by simp only [simulate, hG, hx, if_neg c])
  let F₁ (y : Dig × Real S) : ℝ≥0∞ := (y.2.1.entries r.slot).elim 0 fun e =>
    F (some (e.share i).1.1, { y.2.1 with log := y.2.1.log.put r.slot i ⟨r, y.1, .opened⟩ }, y.2.2)
  have := Reads.run g rd good (N := N) (n := n) (k := 1) (p := call (Oracle.request r)) ⟨le_rfl, fun _ => trivial⟩ (j := j)
    (I.mono _ _ _ (Nat.add_le_add_left (by decide : 1 ≤ 5) n)) (F := F₁) (F' := fun y => mean (unif Bits) fun k =>
      mean (lawWith (low g (some r.slot)) (settle G x i r (j.1.log.put r.slot i ⟨r, y.1, .opened⟩) j.1.spoils) j.2) fun s =>
        F' (some k, firstAt (j.withTable y.2) i r y.1 G x k s))
    (fun y => by unfold F₁; cases y.2.1.entries r.slot; exacts [zero_le, one _]) fun ⟨rq, T⟩ hy I' => by
      have hG' : (j.withTable T).1.sets r.slot.1 = some G := hG
      have hx' : (j.withTable T).1.stores r.slot = some x := hx
      have has : T (.request r) = some rq := tab_holds (lawWith_call tab .. ▸ hy)
      simp only [mean_reals, F₁, real_entries hG' hx', Option.elim]
      rw [mean_putKey r.slot i, ← mean_add_const]
      refine mean_mono _ fun k _ => ?_
      have reply (h : Hid S) : ((((j.withTable T).at (putKey r.slot i h k) r.slot G x).real g).share i).1.1 = k :=
        (share_part _ (I'.sets _ G hG').star i).trans (by
          simp only [Spot.part, show j.1.log.records r.slot i = none from c.2.2.1, putKey_at, update_self]; rfl)
      simp only [reply]
      have drawn {s : Coins → _} (o : ∀ w, Outcome g (j.withTable T) i r rq G x (s w)) (gh : j.2.2 r.slot = none)
          (at' : ∀ w, (s w).2.2 r.slot = some w) := (mean_putDraw r.slot fun h => let u := (j.withTable T).real g (putKey r.slot i h k)
            F (some k, { u.1 with log := j.1.log.put r.slot i ⟨r, rq, .opened⟩ }, u.2)).trans_le ((mean_mono (unif Coins) fun w _ =>
            first_le (k := k) I' hG' hx' c has (o w) (putDraw r.slot · w) (fun _ => rfl) (fun _ _ q => update_of_ne q ..)
              (fun _ => by rw [putDraw_at]) (fun _ => by rw [putDraw_at])
              (fun _ => by rw [at', show (j.withTable T).2.2 r.slot = none from gh, putDraw_at]; rfl) H).trans_eq (mean_add_const ..))
      unfold settle
      split_ifs with h1 h2 h3
      · rw [mean_lawWith_pure]
        exact first_le I' hG' hx' c has (outcome_kept I' hG' hx' c.1 c.2.2.1 h1) id (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) H
      · rw [mean_lawWith_map, low_query, show j.2 = (j.2.1, j.2.2) from rfl, low_sign, mean_map]
        exact drawn (outcome_sign I' hG' hx' h1 h2) ((I'.tries _ G hG' x hx').waiting (Option.not_isSome_iff_eq_none.1 h1)).1
          fun _ => update_self ..
      · rw [mean_lawWith_map, low_query, show j.2 = (j.2.1, j.2.2) from rfl, low_spoil, mean_map]
        exact drawn (outcome_spoil I' hG' hx' c.1 h1 h2 h3) ((I'.tries _ G hG' x hx').waiting (Option.not_isSome_iff_eq_none.1 h1)).1
          fun _ => update_self ..
      · rw [mean_lawWith_pure]
        exact first_le I' hG' hx' c has (outcome_none I' hG' hx' h1 h3) id (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) H
  rw [← ideal_first hG hx c] at this
  refine le_of_eq_of_le ?_ (this.trans (add_le_add le_rfl (mul_le_mul' (Nat.cast_le.2 (by decide : 1 ≤ 5)) le_rfl)))
  simp only [mean_reals]
  refine congrArg _ (funext fun h => ?_)
  refine (real_first (real_sets hG h) (real_entries hG hx h) c F).trans ?_
  simp only [F₁, real_entries hG hx, Option.elim]
  rfl
end DealtWrap.Protocol

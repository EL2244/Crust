import DealtWrap.LowFirst.Proof.Near
/-! # Step 2: a party fixes the challenge and sends its share of `ψ` -/
noncomputable section
namespace DealtWrap.LowFirst
open Common Finset Classical Function DealtWrap.Protocol
open scoped ENNReal
set_option synthInstance.maxSize 4096
attribute [local irreducible] onVec onDig Protocol.star check lock setValues Passes Test cOf muOf ctOf
variable {S : Setting} {g : Ctx S} {j : Ideal S} {a : Slot S} {i : Party S} {x : Stored S} {G : Group S} {N n : ℕ}
  {r : Request S} {rq : Dig} {k : Bits} {ctW : Text 1536 4} {dgV : Dig}

/-- One state of the simulator follows, and the protocol's states follow with it. -/
theorem moved_le {β : Type} {j' : Ideal S} {rec x'} (H : Near j j' a i rec x') (hx : j.1.stores a = some x) (I' : Inv g N n j')
    (put : Hid S → Hid S) (real : ∀ h, j'.real g h = ({ (j.real g (put h)).1 with log := j.1.log.put a i rec }, (j.real g (put h)).2))
    {F : β × Real S → ℝ≥0∞} {F' : β × Ideal S → ℝ≥0∞}
    (HF : ∀ r j', Inv g N n j' → mean (j'.reals g) (fun s => F (r, s)) ≤ F' (r, j') + Ψ j') (v : β) :
    (mean (unif (Hid S)) fun h => F (v, { (j.real g (put h)).1 with log := j.1.log.put a i rec }, (j.real g (put h)).2)) ≤
      F' (v, j') + Ψ j := by
  have := HF v j' I'
  rw [H.potential hx, mean_reals] at this
  simpa only [real] using this

/-! ## A party other than the star -/
/-- The state after such a step. -/
abbrev noted (j : Ideal S) (a : Slot S) (i : Party S) (rec : Record S) : Ideal S := ({ j.1 with log := j.1.log.put a i rec }, j.2)
theorem near_noted (hx : j.1.stores a = some x) (rec) : Near j (noted j a i rec) a i rec x :=
  ⟨rfl, by rw [← hx, update_eq_self], rfl, fun _ _ => rfl, fun _ _ => rfl, le_rfl, fun _ _ _ _ _ _ _ => rfl⟩
theorem not_done {recs : Party S → Option (Record S)} (mem : i ∈ honest G.members) {rec : Record S} (e : recs i = some rec)
    (new : ∀ c psi, rec.step ≠ .locked c psi) (x : Stored S) (r rq c) : ¬ Done G x recs r rq c := fun d => by
  cases e.symm.trans (d i mem); exact new _ _ rfl
theorem others_apart (I : Inv g N n j) (hx : j.1.stores a = some x) (m e) (s : x.settled = some (.spoiled m e)) (b) (c : b ≠ a)
    (y) (hy : y ∈ j.1.stores b) (e') : y.settled ≠ some (.spoiled m e') := fun s' => c (I.places b a m e' e y hy x hx s' s)
theorem inv_noted (I : Inv g N n j) (hG : j.1.sets a.1 = some G) (hx : j.1.stores a = some x)
    (old : j.1.log.records a i = some ⟨r, rq, .opened⟩) (ne : i ≠ G.star) {w1 o} :
    Inv g N n (noted j a i ⟨r, rq, .picked k dgV w1 (sampleInBall o)⟩) := by
  obtain ⟨-, slot, has, mem, -⟩ := I.records a i _ old
  have t := I.tries a G hG x hx
  have all (p) := all_same (s := honest G.members) (p := p) (x := ⟨r, rq, .picked k dgV w1 (sampleInBall o)⟩) old rfl
  have star := put_ne j.1.log a ne.symm ⟨r, rq, .picked k dgV w1 (sampleInBall o)⟩
  have nd := not_done (mem G hG).1 (put_self j.1.log a i ⟨r, rq, .picked k dgV w1 (sampleInBall o)⟩) (fun _ _ e => by cases e) x
  have nd₀ := not_done (mem G hG).1 old (fun _ _ e => by cases e) x
  refine (near_noted hx _).inv I hG hx rfl rfl (fun _ _ => .inl) slot has (mem G hG) ?_ (fun y hy => by cases old.symm.trans hy; rfl)
    (fun _ h => h) ⟨t.digV, ?_, ?_, ?_, ?_, ?_, fun _ r' rq' c v m d => (nd _ _ _ d).elim, ?_,
      fun u _ => t.sealed u fun ⟨_, _, _, _, d, _⟩ => nd₀ _ _ _ d, fun _ _ _ _ _ d => (nd _ _ _ d).elim, ?_,
      fun u y s => let ⟨_, _, _, d, _⟩ := t.freed u y s; (nd₀ _ _ _ d).elim⟩ I.spoils (others_apart I hx) fun _ => .inl
  · rintro c (⟨_, _, _, e⟩ | ⟨_, e⟩) <;> cases e
    exact ⟨o, rfl⟩
  · simp only [all]; exact t.shut
  · simp only [all]; exact t.opened
  · simp only [star]; exact t.waiting
  · simp only [all, star]; exact t.signed
  · simp only [all, star]; exact t.spoiled
  · simp only [star, kept_ne _ _ ne.symm]; exact t.keeps
  · simp only [star]; exact t.late

/-! ## The star -/
/-- The state after the star's second message, with `ψ` and the state of the game below. -/
def pickedAt (j : Ideal S) (a : Slot S) (G : Group S) (x : Stored S) (rec : Record S) (psi : Vec 5 (ZMod M)) (st : form.State) : Ideal S :=
  ({ j.1 with stores := update j.1.stores a (some { x with psi := psi }), log := j.1.log.put a G.star rec }, st, j.2.2)
/-- The state of the game after the star's second message. -/
def named (j : Ideal S) (x : Stored S) : form.State := match x.settled with
  | some (.spoiled m _) => ⟨j.2.1.log, j.2.1.held.set m none⟩
  | _ => j.2.1
theorem near_picked (I : Inv g N n j) (hx : j.1.stores a = some x) (rec psi) :
    Near j (pickedAt j a G x rec psi (named j x)) a G.star rec { x with psi := psi } := by
  refine ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, fun b c y hy m e s => ?_⟩
  · unfold pickedAt named; split <;> simp
  · unfold pickedAt named
    split
    · rename_i m' e' s'
      exact List.getElem?_set_ne fun q : m' = m => others_apart I hx m' e' s' b c y hy e (q.symm ▸ s)
    · rfl
theorem signed_view (k) (msg : Bytes) (w : Coins) : (signedAt g k msg w).1.1 =
    (w.drawn g.A).view k g.s (cOf g.H (muOf g.H g.a₀ g.t msg) (w.drawn g.A).w1) := by
  unfold signedAt; dsimp only; split_ifs <;> rfl
/-- What the star meets at its second step: the attempt is settled, and on a true one its fields are true. -/
theorem star_meets (I : Inv g N n j) (hG : j.1.sets a.1 = some G) (hx : j.1.stores a = some x)
    (old : j.1.log.records a G.star = some ⟨r, rq, .opened⟩) (hd : j.1.table (.dig a k ctW dgV) = some r.dg) {p}
    (hp : j.1.table (.padW a k) = some p) : let w1 : Vec 6 (ZMod 16) := fun l => (ctW - p).vals l
    ∃ w ∈ j.2.2 a, (∃ m e, x.settled = some (.spoiled m e) ∧
      j.2.1.held[m]? = some (some fun c : Fin 256 → ℤ => late (kind G.lowFirst) ((w.drawn g.A).view (kind G.lowFirst) g.s c))) ∨
      x.settled = some (.signed (signedAt g (kind G.lowFirst) r.msg w).1) ∧ k = x.outside.1.1 + ∑ l ∈ honest G.members, x.key l ∧ dgV = x.dgV ∧
        w1 = (w.drawn g.A).w1 := by
  have t := I.tries a G hG x hx
  rcases s : x.settled with _ | y | ⟨m, e⟩
  · obtain ⟨gh, st⟩ := t.waiting s
    refine (t.shut (fun all => ?_) k ctW dgV (hd.trans (congrArg some (st _ old).1))).elim
    obtain ⟨w, hw, -⟩ := t.opened all
    cases gh.symm.trans hw
  · obtain ⟨msg, w, hw, all, rfl, -⟩ := t.signed y s
    obtain ⟨z, hz, e⟩ := all _ (I.sets _ G hG).star
    cases old.symm.trans hz
    cases (e : r = _)
    obtain ⟨w', hw', p1, -, p3⟩ := t.opened all.any
    cases hw.symm.trans hw'
    obtain ⟨rfl, rfl, rfl⟩ := (p3 _ _ _).1 hd
    cases hp.symm.trans p1
    exact ⟨w, hw, .inr ⟨rfl, rfl, rfl, by rw [sub_sub_cancel]; exact textW_vals _ w⟩⟩
  · obtain ⟨-, -, -, w, hw, -, st⟩ := t.spoiled m e s
    exact ⟨w, hw, .inl ⟨m, e, rfl, (st _ old).1 rfl⟩⟩
theorem inv_picked (I : Inv g N n j) (hG : j.1.sets a.1 = some G) (hx : j.1.stores a = some x)
    (old : j.1.log.records a G.star = some ⟨r, rq, .opened⟩) {w1 w} (hw : j.2.2 a = some w)
    (meets : (∃ m e, x.settled = some (.spoiled m e)) ∨ x.settled = some (.signed (signedAt g (kind G.lowFirst) r.msg w).1) ∧
      k = x.outside.1.1 + ∑ l ∈ honest G.members, x.key l ∧ dgV = x.dgV ∧ w1 = (w.drawn g.A).w1) :
    let c := cOf g.H (muOf g.H g.a₀ g.t r.msg) w1
    Inv g N n (pickedAt j a G x ⟨r, rq, .picked k dgV w1 c⟩ ((w.drawn g.A).view .V g.s c).2.1 (named j x)) := by
  intro c
  obtain ⟨-, slot, has, mem, -⟩ := I.records a _ _ old
  have t := I.tries a G hG x hx
  have all (p) := all_same (s := honest G.members) (p := p) (x := ⟨r, rq, .picked k dgV w1 c⟩) old rfl
  have near := near_picked (G := G) I hx ⟨r, rq, .picked k dgV w1 c⟩ ((w.drawn g.A).view .V g.s c).2.1
  have star := put_self j.1.log a G.star ⟨r, rq, .picked k dgV w1 c⟩
  have len : (named j x).held.length = j.2.1.held.length := by unfold named; split <;> simp
  have log : (named j x).log = j.2.1.log := by unfold named; split <;> rfl
  have nd := not_done (mem G hG).1 star (fun _ _ e => by cases e) { x with psi := ((w.drawn g.A).view .V g.s c).2.1 }
  have nd₀ := not_done (mem G hG).1 old (fun _ _ e => by cases e) x
  refine near.inv I hG hx rfl rfl (fun _ _ => .inl) slot has (mem G hG) ?_ (fun y hy => by cases old.symm.trans hy; rfl)
    (fun _ h => h) ⟨t.digV, ?_, ?_, fun s => ?_, fun y s => ?_, fun m e s => ?_,
      fun _ r' rq' c v m d => (nd _ _ _ d).elim, fun y s w' hw' _ _ _ => ?_, fun u _ => t.sealed u fun ⟨_, _, _, _, d, _⟩ => nd₀ _ _ _ d,
      fun _ _ _ _ _ d => (nd _ _ _ d).elim, fun u => ?_, fun u y s => let ⟨_, _, _, d, _⟩ := t.freed u y s; (nd₀ _ _ _ d).elim⟩
    (I.spoils.trans len.symm)
    (others_apart (x := x) I hx) fun _ h => .inl (log ▸ h)
  · rintro c (⟨_, _, _, e⟩ | ⟨_, e⟩) <;> cases e
    exact ⟨_, by unfold c cOf; rfl⟩
  · simp only [near.log, all]; exact t.shut
  · simp only [near.log, all]; exact t.opened
  · rcases meets with ⟨_, _, e⟩ | ⟨e, -⟩ <;> cases e.symm.trans s
  · obtain ⟨msg, w', hw', al, rfl, -⟩ := t.signed y s
    cases hw.symm.trans hw'
    obtain ⟨z, hz, e⟩ := al _ (I.sets _ G hG).star
    cases old.symm.trans hz
    cases (e : r = _)
    rcases meets with ⟨_, _, e⟩ | ⟨-, e1, e2, e3⟩; · cases e.symm.trans s
    refine ⟨msg, w, hw, (near.log ▸ (all _).2 al :), rfl, fun z hz => ?_⟩
    cases star.symm.trans hz
    refine ⟨fun _ _ _ _ e => ?_, nofun⟩
    cases e
    exact ⟨e1, e2, e3, by unfold c; rw [e3], by rw [signed_view]; unfold c; rw [e3]; rfl⟩
  · obtain ⟨l, no, why, w', hw', e', -⟩ := t.spoiled m e s
    cases hw.symm.trans hw'
    refine ⟨len ▸ l, by simpa only [near.log, all] using no, why.imp (fun ⟨z, hz, ne⟩ => ⟨_, star, by
      cases old.symm.trans hz; exact ne⟩) (near.log ▸ (all _).2 :), w, hw, e', fun z hz => ?_⟩
    cases star.symm.trans hz
    refine ⟨nofun, ?_⟩
    rintro c' (⟨_, _, _, e⟩ | ⟨_, e⟩) <;> cases e
    rfl
  · cases hw.symm.trans hw'
    rcases meets with ⟨_, _, e⟩ | ⟨-, -, e2, e3⟩; · cases e.symm.trans s
    rw [← e3]
    exact (congrFun (update_self a _ j.1.log.kept) _).trans ((update_self ..).trans (by rw [e2]))
  · obtain ⟨z, hz, _, _, e⟩ := t.late u
    cases old.symm.trans hz
    cases e

/-! ## The replies -/
/-- The product with the challenge, as a map of groups. -/
def scaleHom (c : Fin 256 → ℤ) : Vec 6 Fq →+ Vec 6 Fq := .mk' (scale c) (scale_add c)
theorem scaleHom_apply (c : Fin 256 → ℤ) (v) : scaleHom c v = scale c v := rfl
theorem response_raw (p : Spot S) (l) (c) : response p.ring.G.vector c (p.ring.raw g l) (p.raw g l) = part p.ring.G p.x c l := by
  unfold response part keyShare
  cases p.ring.G.vector <;> rfl
theorem reply_other (p : Spot S) (ne : i ≠ p.ring.G.star) (c) :
    response p.ring.G.vector c (p.ring.share g i) (p.share g i) = part p.ring.G p.x c i := by
  rw [Ring.share, Spot.share, if_neg ne, if_neg ne, response_raw]
theorem reply_star (good : g.Good) (p : Spot S) (big : ∀ D ∈ p.ring.G.vector, ∀ l, 8 ≤ (D l).val) (c) :
    response p.ring.G.vector c (p.ring.share g p.ring.G.star) (p.share g p.ring.G.star) =
      ((p.w.drawn g.A).view .V g.s c).2.1 - rest p.ring.G p.x c := by
  have fits : Fits p.ring.G.holds g.s (p.ring.total g).1 p.ring.G.vector := by
    unfold Fits
    split_ifs with h
    · exact if_pos h
    · exact ⟨_, if_neg h, big _ (if_neg h), rfl⟩
  have e := response_true g.A good.short.1 fits c (p.totalAt (p.key g))
  rw [Ring.share, Spot.share, if_pos rfl, if_pos rfl, response_sub, Ring.others, Spot.others, response_add, response_sum,
    sum_congr rfl fun l _ => response_raw p l c, rest, show p.ring.total g = ((p.ring.total g).1, setValues p.ring.G.holds g.A g.s (p.ring.total g).1) from rfl, eq_sub_of_add_eq e]
  exact (fun (u v y z : Vec 5 (ZMod M)) => (by abel : u - v - (y + z) = u - (y + v + z))) _ _ _ _
theorem low_other (p : Spot S) (ne : i ≠ p.ring.G.star) (c) :
    lowShare c (p.ring.lows g i) (p.more g i).1 = lowShare c (p.ring.G.lows i) (p.x.mores i).1 := by
  rw [Ring.lows, Spot.more, if_neg ne, if_neg ne]
theorem low_star (p : Spot S) (c) : lowShare c (p.ring.lows g p.ring.G.star) (p.more g p.ring.G.star).1 =
    ((p.w.drawn g.A).view .L g.s c).2.2 - restLow g.A g.t p.ring.G p.x c := by
  have e : g.t - g.A.app (p.ring.G.D - 4) = modq g.s.2 - g.A.app (p.ring.G.D - 4 - modq g.s.1) := by
    rw [app_sub g.A (p.ring.G.D - 4), show g.t = g.A.app (modq g.s.1) + modq g.s.2 from rfl]; abel
  have sum (s : Finset (Party S)) : ∑ l ∈ s, lowShare c (p.ring.G.lows l) (p.x.mores l).1 =
      ∑ l ∈ s, (p.x.mores l).1 + 16 • scale c (∑ l ∈ s, p.ring.G.lows l) := by
    simp only [lowShare, sum_add_distrib, ← smul_sum]
    exact congrArg (fun z => _ + 16 • z) (map_sum (scaleHom c) _ s).symm
  rw [Ring.lows, Spot.more, if_pos rfl, if_pos rfl, restLow, sum, e]
  change _ = (p.w.drawn g.A).x - 16 • scale c (modq g.s.2) - _
  simp only [lowShare, sub_eq_add_neg, ← scaleHom_apply c, map_add, map_neg, smul_add, smul_neg]
  abel

/-! ## The call -/
/-- The public code of the step: the test of the digest, and the pad. -/
def opens (a : Slot S) (k : Bits) (ctW : Text 1536 4) (dgV dg : Dig) : Prog (Oracle S) Oracle.Answer (Option (Text 1536 4)) := do
  if (← call (Oracle.dig a k ctW dgV)) = dg then some <$> call (Oracle.padW a k) else pure none
theorem calls_opens (dg) : Law.Calls (fun _ => true) (opens a k ctW dgV dg) 2 := ⟨Nat.le_succ 1, fun d => by
  change Law.Calls _ (if d = dg then _ else _) 1
  split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]⟩
theorem mean_opens (T : Table S) (dg) (φ : Option (Text 1536 4) × Table S → ℝ≥0∞) : mean (lawWith tab (opens a k ctW dgV dg) T) φ =
    mean (tab (.dig a k ctW dgV) T) fun y => if y.1 = dg then mean (tab (.padW a k) y.2) fun z => φ (some z.1, z.2) else φ (none, y.2) := by
  refine (mean_lawWith_call_seq ..).trans (congrArg _ (funext fun y => ?_))
  split_ifs
  · rw [mean_lawWith_map, lawWith_call]
  · exact mean_lawWith_pure ..
theorem opens_holds {T T' : Table S} {dg p} (h : (some p, T') ∈ (lawWith tab (opens a k ctW dgV dg) T).support) :
    T' (.dig a k ctW dgV) = some dg ∧ T' (.padW a k) = some p := by
  obtain ⟨y, hy, h⟩ := mem_lawWith_seq.1 h
  rw [lawWith_call] at hy
  split_ifs at h with c
  · obtain ⟨z, hz, e⟩ := mem_lawWith_map.1 h
    rw [lawWith_call] at hz
    cases e
    exact ⟨tab_grows hz _ _ (c ▸ tab_holds hy), tab_holds hz⟩
  · cases mem_lawWith_pure.1 h
/-- The record that the step writes. -/
abbrev picked (g : Ctx S) (r : Request S) (rq : Dig) (k : Bits) (ctW : Text 1536 4) (dgV : Dig) (p : Text 1536 4) : Record S :=
  ⟨r, rq, .picked k dgV (fun l => (ctW - p).vals l) (cOf g.H (muOf g.H g.a₀ g.t r.msg) fun l => (ctW - p).vals l)⟩
theorem real_second {σ : State S} {T gr e} (h1 : σ.sets a.1 = some gr) (h2 : σ.entries a = some e)
    (h3 : σ.log.records a i = some ⟨r, rq, .opened⟩) (F) :
    mean (realHost g (.second i a k ctW dgV) (σ, T)) F = mean (lawWith tab (opens a k ctW dgV r.dg) T) fun y =>
      y.1.elim (F (none, σ, y.2)) fun p => F (some (response (σ.log.vector a.1 i) (cOf g.H (muOf g.H g.a₀ g.t r.msg)
        fun l => (ctW - p).vals l) (gr.share i) (e.share i), if gr.lowFirst then lowShare (cOf g.H (muOf g.H g.a₀ g.t r.msg)
        fun l => (ctW - p).vals l) (gr.lows i) (e.more i).1 else 0), { σ with log := σ.log.put a i (picked g r rq k ctW dgV p) }, y.2) := by
  rw [mean_opens]
  simp only [realHost, under, answer, h1, h2, h3, mean_map]
  refine (mean_lawWith_call_seq ..).trans (congrArg _ (funext fun y => ?_))
  by_cases c : y.1 = r.dg
  · rw [if_pos c, if_pos c]; exact (mean_lawWith_call_seq ..).trans (congrArg _ (funext fun z => mean_lawWith_pure ..))
  · rw [if_neg c, if_neg c]; exact mean_lawWith_pure ..
/-- `ψ`, as the simulator gets it for the star. -/
def psiOf (j : Ideal S) (x : Stored S) (c : Fin 256 → ℤ) : Vec 5 (ZMod M) × Vec 6 Fq := match x.settled with
  | some (.signed y) => y.1.2
  | some (.spoiled m _) => ((((j.2.1.held[m]?.join).map (· c)).map fun l => (l.1, l.2.getD 0)).getD 0 :)
  | none => 0
theorem ideal_second (h1 : j.1.sets a.1 = some G) (h2 : j.1.stores a = some x) (h3 : j.1.log.records a i = some ⟨r, rq, .opened⟩) (F') :
    mean (idealHost g (.second i a k ctW dgV) j) F' = mean (lawWith tab (opens a k ctW dgV r.dg) j.1.table) fun y =>
      y.1.elim (F' (none, j.withTable y.2)) fun p => let c := cOf g.H (muOf g.H g.a₀ g.t r.msg) fun l => (ctW - p).vals l
        if i = G.star then F' (some ((psiOf j x c).1 - rest G x c, if G.lowFirst then (psiOf j x c).2 - restLow g.A g.t G x c else 0),
          pickedAt (j.withTable y.2) a G x (picked g r rq k ctW dgV p) (psiOf j x c).1 (named j x))
        else F' (some (part G x c i, if G.lowFirst then lowShare c (G.lows i) (x.mores i).1 else 0),
          noted (j.withTable y.2) a i (picked g r rq k ctW dgV p)) := by
  rw [mean_opens]
  simp only [idealHost, under, simulate, h1, h2, h3, mean_map]
  refine (mean_lawWith_seq ..).trans ?_
  rw [low_look, mean_map]
  refine congrArg _ (funext fun y => ?_)
  dsimp only
  by_cases c : y.1 = r.dg
  swap; · rw [if_neg c, if_neg c]; exact mean_lawWith_pure ..
  rw [if_pos c, if_pos c]
  by_cases c' : i = G.star
  · simp only [if_pos c']
    refine (mean_lawWith_seq ..).trans ?_
    rw [low_look, mean_map]
    refine congrArg _ (funext fun z => ?_)
    subst c'
    unfold psiOf named pickedAt
    rcases x.settled with _ | y | ⟨m, e⟩
    · exact mean_lawWith_pure ..
    · exact mean_lawWith_pure ..
    · refine (mean_lawWith_seq ..).trans ((mean_lawWith_map ..).trans ?_)
      rw [low_query]
      exact (mean_pure ..).trans (mean_lawWith_pure ..)
  · simp only [if_neg c']
    refine (mean_lawWith_seq ..).trans ?_
    rw [low_look, mean_map]
    exact congrArg _ (funext fun z => mean_lawWith_pure ..)
/-- A call that both sides refuse. -/
theorem quiet {y : Call S} (v : y.Reply) (I : Inv g N (n + y.cost) j) {F : y.Reply × Real S → ℝ≥0∞} {F' : y.Reply × Ideal S → ℝ≥0∞}
    (H : ∀ r j', Inv g N n j' → mean (j'.reals g) (fun s => F (r, s)) ≤ F' (r, j') + Ψ j')
    (e : ∀ h, answer g.H g.a₀ g.s g.points y (j.real g h).1 = pure (v, (j.real g h).1))
    (e' : (simulate g.H g.a₀ g.t g.points y j.1 : Code Empty (fun _ => Unit) _) = pure (v, j.1)) :
    mean (j.reals g) (fun u => mean (realHost g y u) F) ≤ mean (idealHost g y j) F' + Ψ j + y.cost * δ S N :=
  (show mean (j.reals g) (fun u => mean (realHost g y u) F) = mean (j.reals g) fun u => F (v, u) by
    simp only [mean_reals, realHost, under, e, lawWith_pure, PMF.pure_map, mean_pure]).trans_le ((idle I H v).trans_eq (by
      simp only [idealHost, under, e', lawWith_pure, PMF.pure_map, mean_pure]))

theorem answers_second (rd : Reads) (i : Party S) (a : Slot S) (k ctW dgV) : Answers (.second i a k ctW dgV) :=
    fun g N good n j I F F' one H => by
  have log (h) : (j.real g h).1.log = j.1.log := rfl
  rcases hG : j.1.sets a.1 with _ | G
  · exact quiet none I H (fun h => by simp only [answer, real_unset hG]) (by simp only [simulate, hG])
  rcases hx : j.1.stores a with _ | x
  · exact quiet none I H (fun h => by simp only [answer, real_sets hG, real_unstored hx]) (by simp only [simulate, hG, hx])
  rcases e : j.1.log.records a i with _ | ⟨r, rq, _ | _ | _⟩
  · exact quiet none I H (fun h => by simp only [answer, real_sets hG, real_entries hG hx, log, e]) (by simp only [simulate, hG, hx, e])
  rotate_left
  · exact quiet none I H (fun h => by simp only [answer, real_sets hG, real_entries hG hx, log, e]) (by simp only [simulate, hG, hx, e])
  · exact quiet none I H (fun h => by simp only [answer, real_sets hG, real_entries hG hx, log, e]) (by simp only [simulate, hG, hx, e])
  let F₁ (y : Option (Text 1536 4) × Real S) : ℝ≥0∞ := y.1.elim (F (none, y.2)) fun p => (y.2.1.sets a.1).elim 0 fun gr =>
    (y.2.1.entries a).elim 0 fun en => F (some (response (y.2.1.log.vector a.1 i) (cOf g.H (muOf g.H g.a₀ g.t r.msg)
      fun l => (ctW - p).vals l) (gr.share i) (en.share i), if gr.lowFirst then lowShare (cOf g.H (muOf g.H g.a₀ g.t r.msg)
      fun l => (ctW - p).vals l) (gr.lows i) (en.more i).1 else 0), { y.2.1 with log := y.2.1.log.put a i (picked g r rq k ctW dgV p) }, y.2.2)
  have := Reads.run g rd good (N := N) (n := n) (k := 2) (p := opens a k ctW dgV r.dg)
    (calls_opens _) (j := j)
    (I.mono _ _ _ (Nat.add_le_add_left (by decide : 2 ≤ 5) n)) (F := F₁) (F' := fun y =>
      y.1.elim (F' (none, j.withTable y.2)) fun p => let c := cOf g.H (muOf g.H g.a₀ g.t r.msg) fun l => (ctW - p).vals l
        if i = G.star then F' (some ((psiOf j x c).1 - rest G x c, if G.lowFirst then (psiOf j x c).2 - restLow g.A g.t G x c else 0),
          pickedAt (j.withTable y.2) a G x (picked g r rq k ctW dgV p) (psiOf j x c).1 (named j x))
        else F' (some (part G x c i, if G.lowFirst then lowShare c (G.lows i) (x.mores i).1 else 0),
          noted (j.withTable y.2) a i (picked g r rq k ctW dgV p)))
    (fun ⟨y, u⟩ => by
      unfold F₁; cases y; · exact one _
      dsimp only [Option.elim]; cases u.1.sets a.1; · exact zero_le
      cases u.1.entries a; exacts [zero_le, one _]) fun ⟨y, T⟩ hy I' => by
      rcases y with _ | p
      · exact H _ _ I'
      have hG' : (j.withTable T).1.sets a.1 = some G := hG
      have hx' : (j.withTable T).1.stores a = some x := hx
      have e' : (j.withTable T).1.log.records a i = some ⟨r, rq, .opened⟩ := e
      obtain ⟨-, -, -, mem, -⟩ := I'.records a i _ e'
      have vec : j.1.log.vector a.1 i = G.vector := I'.vector_eq hG' (mem G hG').1 (mem G hG').2
      have same (j' : Ideal S) (x' : Stored S) (h) (q : j'.at h a G x' = { (j.withTable T).at h a G x with
          x := { x with psi := x'.psi }, recs := update (j.1.log.records a) i (some (picked g r rq k ctW dgV p)) }) :
          (j'.at h a G x').view g = ((j.withTable T).at h a G x).view g := by
        rw [q]
        refine same_calm (i := i) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun l => ?_) rfl (fun _ => rfl)
          (fun y hy => by cases e.symm.trans hy; nofun) nofun rfl rfl rfl
        by_cases c : l = i
        · subst c; simp only [Spot.part, update_self, e, Option.isSome_some]
        · simp only [Spot.part, update_of_ne c]
      simp only [mean_reals, F₁, real_sets hG', real_entries hG' hx', Option.elim]
      by_cases c : i = G.star
      · rw [if_pos c]
        subst c
        obtain ⟨w, hw, meets⟩ := star_meets I' hG' hx' e' (opens_holds hy).1 (opens_holds hy).2
        have both (c) (hc : c = cOf g.H (muOf g.H g.a₀ g.t r.msg) fun l => (ctW - p).vals l) :
            (psiOf j x c).1 = ((w.drawn g.A).view .V g.s c).2.1 ∧ (G.lowFirst → (psiOf j x c).2 = ((w.drawn g.A).view .L g.s c).2.2) := by
          unfold psiOf
          rcases meets with ⟨m, e, s, held⟩ | ⟨s, -, -, e3⟩
          · simp only [s, show j.2.1.held[m]? = _ from held]
            exact ⟨rfl, fun u => by rw [u]; rfl⟩
          · simp only [s, signed_view, ← e3, ← hc]
            exact ⟨rfl, fun u => by rw [u]; rfl⟩
        have psi := (both _ rfl).1
        have near := near_picked (G := G) I' hx' (picked g r rq k ctW dgV p)
          (psiOf j x (cOf g.H (muOf g.H g.a₀ g.t r.msg) fun l => (ctW - p).vals l)).1
        refine le_of_eq_of_le (congrArg _ (funext fun h => ?_)) (moved_le near hx' ?_ id (fun h => near.real hG' hx' rfl
          (fun _ _ => rfl) (same _ _ h ?_) fun _ => .inl rfl) H _)
        · refine congrArg (fun v => F (some v, _)) (Prod.ext ?_ ?_)
          swap
          · refine if_ctx_congr Iff.rfl (fun u => (low_star ((j.withTable T).at h a G x) _).trans ?_) fun _ => rfl
            rw [(both _ rfl).2 u]; simp only [show j.2.2 a = some w from hw, Option.getD_some]
          refine (congrArg (response · _ _ _) vec).trans ((reply_star good ((j.withTable T).at h a G x) (fun D hD => ?_) _).trans ?_)
          · exact (I'.vectors _ _ D (vec.trans hD)).1
          · rw [psi]; simp only [show j.2.2 a = some w from hw, Option.getD_some]
        · rw [psi]; exact inv_picked I' hG' hx' e' hw (meets.imp (fun ⟨m, e, s, _⟩ => ⟨m, e, s⟩) id)
        · simp only [Ideal.at, pickedAt, put_same]; rfl
      · rw [if_neg c]
        have near := near_noted (i := i) hx' (picked g r rq k ctW dgV p)
        refine le_of_eq_of_le (congrArg _ (funext fun h => ?_)) (moved_le near hx' ?_ id (fun h => near.real hG' hx' rfl
          (fun _ _ => rfl) (same _ _ h ?_) fun _ => .inl rfl) H _)
        · refine congrArg (fun v => F (some v, _)) (Prod.ext ?_ ?_)
          · exact (congrArg (response · _ _ _) vec).trans (reply_other ((j.withTable T).at h a G x) c _)
          · exact if_ctx_congr Iff.rfl (fun _ => low_other ((j.withTable T).at h a G x) c _) fun _ => rfl
        · unfold picked cOf; exact inv_noted I' hG' hx' e' c
        · simp only [Ideal.at, put_same]; rfl
  rw [← ideal_second hG hx e] at this
  refine le_of_eq_of_le ?_ (this.trans (add_le_add le_rfl (mul_le_mul' (Nat.cast_le.2 (by decide : 2 ≤ 5)) le_rfl)))
  simp only [mean_reals]
  refine congrArg _ (funext fun h => ?_)
  refine (real_second (real_sets hG h) (real_entries hG hx h) e F).trans (congrArg _ (funext fun ⟨y, T⟩ => ?_))
  cases y <;> simp only [F₁, real_sets hG, real_entries hG hx, Option.elim]
end DealtWrap.LowFirst

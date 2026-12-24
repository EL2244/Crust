import DealtWrap.Protocol.Proof.LockSpot
/-! # Step 3 -/
noncomputable section
namespace DealtWrap.Protocol
open Common Finset Classical Function
open scoped ENNReal
set_option synthInstance.maxSize 4096
attribute [local irreducible] lock check Test Passes
namespace Lock
variable {S : Setting} {g : Ctx S} {N n : ℕ} {j : Ideal S} {a : Slot S} {i : Party S} {G : Group S} {x : Stored S} {r : Request S}
  {rq dgV : Dig} {k : Bits} {w1 : Vec 6 (ZMod 16)} {c : Fin 256 → ℤ} {psi : Vec 5 (ZMod M)} {m : K} {ctV : Text 1536 19}

variable (g j a i G x r rq c psi m) in
/-- The table after the lock `m`. -/
def table : Table S := match x.settled with
  | some (.signed (_, some mask)) =>
    if (∀ l ∈ honest G.members, (j.1.log.put a i ⟨r, rq, .locked c psi⟩).records a l = some ⟨r, rq, .locked c psi⟩) ∧ psi = x.psi then
      update j.1.table (.stream a (∑ l ∈ honest G.members, update x.sent i m l + lock G.vector rq r.dg c psi G.outside x.outside))
        (some mask) else j.1.table
  | _ => j.1.table
variable (g j a i G x r rq c psi m) in
def after : Ideal S := ({ j.1 with
  table := table j a i G x r rq c psi m, stores := update j.1.stores a (some { x with sent := update x.sent i m }),
  log := j.1.log.put a i ⟨r, rq, .locked c psi⟩ }, j.2)
theorem table_cases : table j a i G x r rq c psi m = j.1.table ∨ ∃ v mask, x.settled = some (.signed (v, some mask)) ∧
    ((∀ l ∈ honest G.members, (j.1.log.put a i ⟨r, rq, .locked c psi⟩).records a l = some ⟨r, rq, .locked c psi⟩) ∧ psi = x.psi) ∧
    table j a i G x r rq c psi m = update j.1.table (.stream a (∑ l ∈ honest G.members, update x.sent i m l +
      lock G.vector rq r.dg c psi G.outside x.outside)) (some mask) := by
  rcases hs : x.settled with _ | ⟨v, _ | mask⟩ | _
  · exact .inl (by simp only [table, hs])
  · exact .inl (by simp only [table, hs])
  · by_cases D : (∀ l ∈ honest G.members, (j.1.log.put a i ⟨r, rq, .locked c psi⟩).records a l = some ⟨r, rq, .locked c psi⟩) ∧
        psi = x.psi
    · exact .inr ⟨v, mask, rfl, D, by simp only [table, hs]; exact if_pos D⟩
    · exact .inl (by simp only [table, hs]; exact if_neg D)
  · exact .inl (by simp only [table, hs])
/-- The point is no stream of the attempt `a`. -/
def Off (a : Slot S) : Oracle S → Prop | .stream b _ => b ≠ a | _ => True
theorem keeps (z) (h : Off a z) : table j a i G x r rq c psi m z = j.1.table z := by
  rcases table_cases (j := j) (a := a) (i := i) (G := G) (x := x) (r := r) (rq := rq) (c := c) (psi := psi) (m := m) with
    e | ⟨_, _, -, -, e⟩ <;> rw [e]
  exact update_of_ne (fun q => by subst q; exact h rfl) ..
theorem value_keeps (z) : (table j a i G x r rq c psi m).value z = j.1.table.value z := by
  cases z <;> first | rfl | exact keeps _ trivial
theorem records_here : (after j a i G x r rq c psi m).1.log.records a = update (j.1.log.records a) i (some ⟨r, rq, .locked c psi⟩) :=
  update_self ..
theorem records_other {b} (ne : b ≠ a) : (after j a i G x r rq c psi m).1.log.records b = j.1.log.records b := update_of_ne ne ..

variable (hG : j.1.sets a.1 = some G) (hx : j.1.stores a = some x) (hr : j.1.log.records a i = some ⟨r, rq, .picked k dgV w1 c⟩)
theorem all_after (hr : j.1.log.records a i = some ⟨r, rq, .picked k dgV w1 c⟩) (hon b p) :
    (after j a i G x r rq c psi m).1.log.All hon b p ↔ j.1.log.All hon b p := by
  refine forall₂_congr fun l _ => ?_
  by_cases e : b = a
  · subst e
    rw [records_here]
    by_cases e : l = i
    · subst e; simp [hr]
    · rw [update_of_ne e]
  · rw [records_other e]
theorem vector_eq (I : Inv g N n j) (hG : j.1.sets a.1 = some G) {l y} (h : j.1.log.records a l = some y) :
    j.1.log.vector a.1 l = G.vector := by
  obtain ⟨-, rd⟩ := (I.records a l y h).2.2.2.1 G hG
  unfold Group.vector
  split_ifs with hb
  · refine Option.eq_none_iff_forall_not_mem.2 fun D hD => ?_
    obtain ⟨-, G', e, -, nb⟩ := I.vectors _ _ D hD
    cases hG.symm.trans e
    exact nb hb
  · obtain ⟨G', e, hl, -, ld⟩ := I.ready _ l (rd.resolve_left hb)
    cases hG.symm.trans e
    exact ld l hl

variable (j a G x) in
def spotAt (h : Hid S) : Spot S := ⟨⟨G, j.1.log.vector a.1, h.1 a.1⟩, x, j.1.log.records a, (j.2.2 a).getD (h.2 a).1.2, h.2 a⟩
variable (a i G) in
def putHid (h : Hid S) (b : K) : Hid S := h.putTry a (putPart i G (h.2 a) b)
theorem spot_eq (hG : j.1.sets a.1 = some G) (hx : j.1.stores a = some x) (h) : j.spot h a = some (spotAt j a G x h) := by
  simp only [Ideal.spot, Ideal.ring, hG, hx, Option.map_some, Option.bind_some, spotAt]
theorem spot_put (h b) : spotAt j a G x (putHid a i G h b) = withPart (spotAt j a G x h) i b := by
  simp only [spotAt, putHid, Hid.putTry, update_self, withPart, putPart_coins]

/-- On a released attempt the simulator sets the stream at `κ`. -/
theorem cover (good : g.Good) (I : Inv g N n j) (hG : j.1.sets a.1 = some G) (hx : j.1.stores a = some x)
    (hr : j.1.log.records a i = some ⟨r, rq, .picked k dgV w1 c⟩) (h κ)
    (ne : κ ≠ (judge (spotAt j a G x h) i r rq c psi m).key g) :
    table j a i G x r rq c psi m (.stream a κ) = j.1.table (.stream a κ) := by
  rcases table_cases (j := j) (a := a) (i := i) (G := G) (x := x) (r := r) (rq := rq) (c := c) (psi := psi) (m := m) with
    e | ⟨v, mask, hs, D, e⟩ <;> rw [e]
  refine update_of_ne (fun e => ne ((Oracle.stream.inj e).2.trans (Eq.symm ?_))) ..
  obtain ⟨all, rfl⟩ := D
  have S' := I.sets _ G hG
  obtain ⟨msg, w, hw, al, ey, st⟩ := (I.tries a G hG x hx).signed _ hs
  have old (l) (hl : l ∈ honest G.members) : ∃ y, j.1.log.records a l = some y := (al l hl).imp fun _ h => h.1
  have rec' (l) (hl : l ∈ honest G.members) : update (j.1.log.records a) i (some ⟨r, rq, .locked c x.psi⟩) l =
      some ⟨r, rq, .locked c x.psi⟩ := (congrFun (records_here (G := G) (x := x) (m := m)).symm l).trans (all l hl)
  refine key_done g c x.psi (judge (spotAt j a G x h) i r rq c x.psi m) S'.star
    (fun l hl => ⟨rec' l hl, (old l hl).elim fun y e => vector_eq I hG e⟩) ?_
  obtain ⟨y, hy, ry⟩ := al _ S'.star
  have facts : c = cOf g.H (muOf g.H g.a₀ g.t msg) (w.drawn g.A).w1 ∧ x.psi = v.2.1 ∧ r.dg = x.dg := by
    by_cases e : G.star = i
    · subst e
      cases hr.symm.trans hy
      have := (st _ hr).1 _ _ _ _ rfl
      exact ⟨this.2.2.2.1, this.2.2.2.2, congrArg Request.dg ry⟩
    · have := (update_of_ne e ..).symm.trans (rec' _ S'.star)
      cases this.symm.trans hy
      have := (st _ hy).2 _ _ rfl
      exact ⟨this.1, this.2.1, congrArg Request.dg ry⟩
  have ev : v = (w.drawn g.A).view .V g.s c := by
    have := congrArg Prod.fst ey
    rw [facts.1]
    unfold Ctx.signed at this
    dsimp only at this
    split_ifs at this <;> exact this
  have fits : Fits G.holds g.s ((judge (spotAt j a G x h) i r rq c x.psi m).ring.total g).1 G.vector := by
    unfold Fits Group.vector
    split_ifs with hb
    · rfl
    · refine ⟨_, rfl, (I.vectors a.1 G.star G.D ?_).1, rfl⟩
      rw [Option.mem_def, vector_eq I hG hy, Group.vector, if_neg hb]
  refine (lock_true g.A good.short.1 fits rq r.dg c x.psi _).trans ?_
  have xi : (judge (spotAt j a G x h) i r rq c x.psi m).w = w := by simp only [judge, spotAt, show j.2.2 a = some w from hw, Option.getD_some]
  rw [Spot.totalAt, xi, facts.2.2, facts.2.1, ev]
  dsimp only
  rw [zero_add, onVec_sub']
  have : ((w.drawn g.A).view .V g.s c).2.1 = w.2.1 + fun l => ((scale c g.s.1 l : ℤ) : ZMod M) := rfl
  rw [this, onVec_add']
  change onVec (h.1 a.1).1.1 _ + onDig (h.1 a.1).1.2.1 x.dg + (onVec (h.1 a.1).1.1 _ - (onVec (h.1 a.1).1.1 _ + onVec (h.1 a.1).1.1 _)) -
    onDig (h.1 a.1).1.2.1 x.dg = 0
  generalize onVec (h.1 a.1).1.1 w.2.1 = u; generalize onDig (h.1 a.1).1.2.1 x.dg = u'
  generalize onVec (h.1 a.1).1.1 (fun l => ((scale c g.s.1 l : ℤ) : ZMod M)) = u''
  abel

theorem real_after (good : g.Good) (I : Inv g N n j) (hG : j.1.sets a.1 = some G) (hx : j.1.stores a = some x)
    (hr : j.1.log.records a i = some ⟨r, rq, .picked k dgV w1 c⟩) (h b) (hm : m = b + known g (spotAt j a G x h) i r rq c psi) :
    (after j a i G x r rq c psi m).real g h = ({ (j.real g (putHid a i G h b)).1 with
      log := j.1.log.put a i ⟨r, rq, .locked c psi⟩ }, (j.real g (putHid a i G h b)).2) := by
  have here : (after j a i G x r rq c psi m).spot h a = some (judge (spotAt j a G x h) i r rq c psi m) := by
    rw [spot_eq (j := after j a i G x r rq c psi m) hG (update_self ..), spotAt, records_here]; rfl
  have e (b') : ((after j a i G x r rq c psi m).spot h b').map (view g) = (j.spot (putHid a i G h b) b').map (view g) := by
    by_cases ne : b' = a
    · subst ne
      rw [here, spot_eq hG hx, spot_put, hm, Option.map_some, (view_judge g c psi hr b).2]; rfl
    · refine congrArg _ ?_
      have st : (after j a i G x r rq c psi m).1.stores b' = j.1.stores b' := update_of_ne ne ..
      simp only [Ideal.spot, st, records_other ne, putHid, Hid.putTry, update_of_ne ne]; rfl
  refine Prod.ext (real_congr g (fun _ => rfl) e) (funext fun z => ?_)
  have d := dealt_congr g (j := j) (j' := after j a i G x r rq c psi m) (h := putHid a i G h b) (h' := h) (fun _ => rfl) e
  change ((after j a i G x r rq c psi m).dealt g h z).or (table j a i G x r rq c psi m z) =
    (j.dealt g (putHid a i G h b) z).or (j.1.table z)
  rw [← d]
  by_cases z1 : ∃ κ, z = .stream a κ
  · obtain ⟨κ, rfl⟩ := z1
    simp only [Ideal.dealt, here, Option.bind_some]
    split_ifs with e
    · rfl
    · rw [cover good I hG hx hr h κ e]
  rw [keeps z (by cases z <;> first | trivial | exact fun e => z1 ⟨_, by rw [e]⟩)]

theorem inv_after (I : Inv g N n j) (hG : j.1.sets a.1 = some G) (hx : j.1.stores a = some x)
    (hr : j.1.log.records a i = some ⟨r, rq, .picked k dgV w1 c⟩) {p} (h1 : j.1.table (.digV a ctV) = some dgV)
    (h2 : j.1.table (.padV a k) = some p) (test : Test g.A g.t c w1 psi (ctV - p).vals) : Inv g N n (after j a i G x r rq c psi m) := by
  have st {b y} (h : (after j a i G x r rq c psi m).1.stores b = some y) :
      (b = a ∧ y = { x with sent := update x.sent i m }) ∨ (b ≠ a ∧ j.1.stores b = some y) := by
    by_cases e : b = a
    · subst e; exact .inl ⟨rfl, (Option.some.inj ((update_self b _ j.1.stores).symm.trans h)).symm⟩
    · exact .inr ⟨e, (update_of_ne e ..).symm.trans h⟩
  have old {b y} (h : (after j a i G x r rq c psi m).1.stores b = some y) :
      ∃ y', j.1.stores b = some y' ∧ y'.dg = y.dg ∧ y'.settled = y.settled :=
    (st h).elim (fun e => ⟨x, e.1 ▸ hx, by rw [e.2], by rw [e.2]⟩) fun e => ⟨y, e.2, rfl, rfl⟩
  have tb (z) (h : Off a z) : (after j a i G x r rq c psi m).1.table z = j.1.table z := keeps z h
  have own := I.records a i _ hr
  refine ⟨le_trans (add_le_add (Set.encard_le_encard fun d hd => ?_) le_rfl) I.room, fun z z' d b b' e e' => I.apart z z' d b b'
    ((value_keeps z).symm.trans e) ((value_keeps z').symm.trans e'), fun n G' h => ?_, I.vectors, I.ready, fun b h => ?_, fun b h => ?_,
    fun b l y h => ?_, fun b G' hG' y hy => ?_, I.spoils, fun b b' n e e' y hy y' hy' s s' => ?_, fun e he => ?_⟩
  · rcases hd with ⟨z, h⟩ | ⟨b, y, h, rfl⟩
    · exact .inl ⟨z, (value_keeps z).symm.trans h⟩
    · obtain ⟨y', a1, a2, -⟩ := old h
      exact .inr ⟨b, y', a1, a2⟩
  · have := I.sets n G' h
    exact { this with set := fun u v => (tb _ (by trivial)).trans (this.set u v)
                      shut := fun u v κ => (tb _ (by trivial)).trans_ne (this.shut u v κ) }
  · obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨y', a1, -⟩ := old e
    exact I.stores b (by simp [a1])
  · by_cases e : b = a
    · subst e; cases (update_self ..).symm.trans h
    · exact I.unstored b ((update_of_ne e ..).symm.trans h)
  · have some' (b) (h : j.1.stores b ≠ none) : (after j a i G x r rq c psi m).1.stores b ≠ none := by
      by_cases e : b = a
      · subst e; exact (update_self ..).trans_ne nofun
      · exact (update_of_ne e ..).trans_ne h
    by_cases e : b = a ∧ l = i
    · obtain ⟨rfl, rfl⟩ := e
      cases ((congrFun records_here l).trans (update_self ..)).symm.trans h
      refine ⟨some' _ own.1, own.2.1, (tb _ (by trivial)).trans own.2.2.1, own.2.2.2.1, fun c' hc => ?_⟩
      rcases hc with ⟨_, _, _, hc⟩ | ⟨_, hc⟩ <;> cases hc
      exact own.2.2.2.2 c (.inl ⟨_, _, _, rfl⟩)
    · have : j.1.log.records b l = some y := by
        by_cases e' : b = a
        · subst e'; exact ((congrFun records_here l).trans (update_of_ne (fun q => e ⟨rfl, q⟩) ..)).symm.trans h
        · exact (congrFun (records_other e') l).symm.trans h
      have := I.records b l y this
      exact ⟨some' _ this.1, this.2.1, (tb _ (by trivial)).trans this.2.2.1, this.2.2.2⟩
  · rcases st hy with ⟨rfl, rfl⟩ | ⟨ne, hy⟩
    · cases hG.symm.trans hG'
      have T := I.tries b G hG x hx
      have star {z} (h : z ∈ (after j b i G x r rq c psi m).1.log.records b G.star) :
          (G.star = i ∧ z = ⟨r, rq, .locked c psi⟩) ∨ z ∈ j.1.log.records b G.star := by
        rw [records_here] at h
        by_cases e : G.star = i
        · rw [e, update_self] at h; exact .inl ⟨e, (Option.some.inj h).symm⟩
        · rw [update_of_ne e] at h; exact .inr h
      refine ⟨(tb _ (by trivial)).trans T.digV, fun u k ct d => (tb _ (by trivial)).trans_ne (T.shut (mt (all_after hr ..).2 u) k ct d),
        fun u => ?_, fun u => ⟨(T.waiting u).1, fun z hz => ?_⟩, fun y u => ?_, fun n e u => ?_, fun r' rq' c' v mask D u => ?_⟩
      · obtain ⟨w, hw, a1, a2, a3⟩ := T.opened ((all_after hr ..).1 u)
        exact ⟨w, hw, (tb _ (by trivial)).trans a1, (tb _ (by trivial)).trans a2, fun k ct d => by
          rw [tb (.dig _ k ct d) trivial]; exact a3 k ct d⟩
      · rcases star hz with ⟨e, -⟩ | hz
        · cases ((T.waiting u).2 _ (e ▸ hr)).2
        · exact (T.waiting u).2 z hz
      · obtain ⟨msg, w, hw, al, ey, f⟩ := T.signed y u
        refine ⟨msg, w, hw, (all_after hr ..).2 al, ey, fun z hz => ?_⟩
        rcases star hz with ⟨e, rfl⟩ | hz
        · refine ⟨nofun, fun c' psi' q => ?_⟩
          cases q
          obtain ⟨e1, e2, e3, e4, e5⟩ := (f _ (e ▸ hr)).1 _ _ _ _ rfl
          obtain ⟨w', hw', -, a2, -⟩ := T.opened fun l hl => (al l hl).imp fun _ h => ⟨h.1, trivial⟩
          cases hw.symm.trans hw'
          have ct : (Oracle.digV b ctV : Oracle S) = .digV b x.ctV := I.apart _ _ dgV trivial trivial h1 (e2 ▸ T.digV)
          cases (Oracle.digV.inj ct).2
          cases h2.symm.trans (e1 ▸ a2)
          rw [sub_sub_cancel, Coins.textV, Text.vals_of fun l => lt_of_le_of_lt (Nat.div_le_div_right (ZMod.val_lt _).le)
            (by norm_num [q]), e3] at test
          exact ⟨e4, e5, test⟩
        · exact f z hz
      · obtain ⟨a1, a2, a3, w, hw, ee, f⟩ := T.spoiled n e u
        refine ⟨a1, fun msg => mt (all_after hr ..).1 (a2 msg), a3.imp (fun q => ?_) (all_after hr ..).2, w, hw, ee,
          fun z hz => ?_⟩
        · obtain ⟨z, hz, ne⟩ := q
          by_cases e : G.star = i
          · rw [e, Option.mem_def, hr] at hz
            cases hz
            exact ⟨⟨r, rq, .locked c psi⟩, (congrFun records_here _).trans (e ▸ update_self ..), ne⟩
          · exact ⟨z, (congrFun records_here _).trans ((update_of_ne e ..).trans hz), ne⟩
        · rcases star hz with ⟨e, rfl⟩ | hz
          · refine ⟨nofun, fun c' q => ?_⟩
            rcases q with ⟨_, _, _, q⟩ | ⟨_, q⟩ <;> cases q
            exact (f _ (e ▸ hr)).2 c (.inl ⟨_, _, _, rfl⟩)
          · exact f z hz
      · have mine := D i (own.2.2.2.1 G hG).1
        rw [records_here, update_self] at mine
        cases mine
        have u' : x.settled = some (.signed (v, some mask)) := u
        change table j b i G x r rq c x.psi m _ = _
        simp only [table, u']
        exact (congrFun (if_pos ⟨D, trivial⟩) _).trans (update_self ..)
    · have T := I.tries b G' hG' y hy
      refine ⟨(tb _ (by trivial)).trans T.digV, fun u k ct d => (tb _ (by trivial)).trans_ne (T.shut (mt (all_after hr ..).2 u) k ct d),
        fun u => ?_, ?_, ?_, ?_, fun r' rq' c' v mask D u => (tb _ (by exact ne)).trans (T.released r' rq' c' v mask (records_other ne ▸ D) u)⟩
      · obtain ⟨w, hw, a1, a2, a3⟩ := T.opened ((all_after hr ..).1 u)
        exact ⟨w, hw, (tb _ (by trivial)).trans a1, (tb _ (by trivial)).trans a2, fun k ct d => by
          rw [tb (.dig _ k ct d) trivial]; exact a3 k ct d⟩
      · rw [records_other ne]; exact T.waiting
      · simp only [records_other ne, all_after hr]; exact T.signed
      · simp only [records_other ne, all_after hr]; exact T.spoiled
  · obtain ⟨z, a1, -, a2⟩ := old hy
    obtain ⟨z', a1', -, a2'⟩ := old hy'
    exact I.places b b' n e e' z a1 z' a1' (a2.trans s) (a2'.trans s')
  · obtain ⟨b, G', hG', y, hy, w, hw, al, ee⟩ := I.log e he
    by_cases q : b = a
    · subst q
      cases hx.symm.trans hy
      exact ⟨b, G', hG', _, update_self .., w, hw, (all_after hr ..).2 al, ee⟩
    · exact ⟨b, G', hG', y, (update_of_ne q ..).trans hy, w, hw, (all_after hr ..).2 al, ee⟩

theorem potential_after (hx : j.1.stores a = some x) : Ψ (after j a i G x r rq c psi m) ≤ Ψ j := by
  refine mul_le_mul' (ENat.toENNReal_le.2 (Set.encard_le_encard fun z hz => ?_)) le_rfl
  obtain ⟨h1, h2⟩ := hz
  have st (b) (h : (after j a i G x r rq c psi m).1.stores b = none) : b ≠ a ∧ j.1.stores b = none := by
    by_cases e : b = a
    · subst e; cases (update_self ..).symm.trans h
    · exact ⟨e, (update_of_ne e ..).symm.trans h⟩
  rcases z with ⟨b, _⟩ | ⟨b, _⟩ | _ | ⟨b, _⟩ | ⟨b, _⟩ | _ | _
  exacts [⟨(keeps _ (by trivial)).symm.trans_ne h1, (st b h2).2⟩, ⟨(keeps _ (by trivial)).symm.trans_ne h1, (st b h2).2⟩, h2.elim,
    ⟨(keeps _ (by trivial)).symm.trans_ne h1, (st b h2).2⟩,
    ⟨(keeps _ (by exact (st b h2).1)).symm.trans_ne h1, (st b h2).2⟩, h2.elim,
    ⟨(keeps _ (by trivial)).symm.trans_ne h1, h2⟩]
end Lock
open Lock
variable {S : Setting}

theorem answers_third (rd : Reads) (i : Party S) (a : Slot S) (psi ctV) : Answers (.third i a psi ctV) :=
  fun g N good n j I F F' one H => by
  by_cases go : ∃ G x r rq k dgV w1 c, j.1.sets a.1 = some G ∧ j.1.stores a = some x ∧
      j.1.log.records a i = some ⟨r, rq, .picked k dgV w1 c⟩
  · obtain ⟨G, x, r, rq, k, dgV, w1, c, hG, hx, hr⟩ := go
    let p : Prog (Oracle S) Oracle.Answer (Dig × Text 1536 19) := do pure (← call (.digV a ctV), ← call (.padV a k))
    let ok (y : Dig × Text 1536 19) : Prop := y.1 = dgV ∧ Test g.A g.t c w1 psi (ctV - y.2).vals
    let tail (y : Dig × Text 1536 19) (u : Real S) : Option K × Real S := match u.1.sets a.1, u.1.entries a with
      | some G', some e => if ok y then (some (lock (j.1.log.vector a.1 i) rq r.dg c psi (G'.share i) (e.share i)),
          { u.1 with log := j.1.log.put a i ⟨r, rq, .locked c psi⟩ }, u.2) else (none, u)
      | _, _ => (none, u)
    have at' (T h) : ((j.withTable T).real g h).1.sets a.1 = some ((spotAt j a G x h).ring.real g) ∧
        ((j.withTable T).real g h).1.entries a = some ((spotAt j a G x h).real g) := by
      simp only [Ideal.real, spot_eq (j := j.withTable T) hG hx, Ideal.ring, hG, Option.map_some]; exact ⟨rfl, rfl⟩
    have e1 (h) : mean (realHost g (.third i a psi ctV) (j.real g h)) F =
        mean (lawWith tab p (j.real g h).2) fun y => F (tail y.1 ((j.real g h).1, y.2)) := by
      have l : (j.real g h).1.log = j.1.log := rfl
      have s := at' j.1.table h
      change (j.real g h).1.sets _ = _ ∧ (j.real g h).1.entries _ = _ at s
      simp only [realHost, under, answer, s.1, s.2, l, hr, mean_map, p, mean_lawWith_call_seq, mean_lawWith_pure, tail, ok]
      refine congrArg _ (funext fun y => congrArg _ (funext fun y' => ?_))
      split_ifs <;> rfl
    have e2 : mean (idealHost g (.third i a psi ctV) j) F' = mean (lawWith tab p j.1.table) fun y => if ok y.1 then
        mean (unif K) fun m => F' (some m, after (j.withTable y.2) a i G x r rq c psi m) else F' (none, j.withTable y.2) := by
      simp only [idealHost, under, simulate, hG, hx, hr, mean_map, p, mean_lawWith_seq, lawWith_call, mean_lawWith_pure, ok]
      simp only [low_look g, mean_map]
      refine congrArg _ (funext fun y => congrArg _ (funext fun y' => ?_))
      by_cases o : y.1 = dgV ∧ Test g.A g.t c w1 psi (ctV - y'.1).vals
      · rw [if_pos o, if_pos o, mean_lawWith_sample_seq]; simp only [mean_lawWith_pure]; rfl
      · rw [if_neg o, if_neg o, mean_lawWith_pure]
    have := rd.run g good (p := p) (k := 2) (n := n) ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
      (I.mono _ _ _ (by simp [Call.cost, Call.isOracle])) (F := fun y => F (tail y.1 y.2))
      (F' := fun y => if ok y.1 then mean (unif K) fun m => F' (some m, after (j.withTable y.2) a i G x r rq c psi m)
        else F' (none, j.withTable y.2)) (fun _ => one _) fun y hy I' => by
      rw [mean_reals]
      by_cases o : ok y.1
      · obtain ⟨y1, h1, hy⟩ := mem_lawWith_seq.1 hy
        obtain ⟨y2, h2, hy⟩ := mem_lawWith_seq.1 hy
        cases mem_lawWith_pure.1 hy
        rw [lawWith_call] at h1 h2
        have t1 : y2.2 (.digV a ctV) = some dgV := tab_grows h2 _ _ (o.1 ▸ tab_holds h1)
        rw [if_pos o, ← mean_add_const]
        refine le_trans (le_of_eq ?_) (mean_mono _ fun m _ => (H (some m) _ (inv_after I' hG hx hr t1 (tab_holds h2) o.2)).trans
          (add_le_add le_rfl (potential_after hx)))
        simp only [mean_reals, tail, (at' _ _).1, (at' _ _).2, if_pos o]
        refine mean_shown (fun h : Hid S => Lock.part i G (h.2 a)) (fun h b => putHid a i G h b) (fun h b => ?_) (fun h b => ?_)
          (fun h => known g (spotAt j a G x h) i r rq c psi) _ _ fun h b => ?_
        · simp only [putHid, Hid.putTry, update_self, update_idem, part_back, update_eq_self]
        · simp only [putHid, Hid.putTry, update_self, part_got]
        · rw [spot_put]
          exact congrArg F (Prod.ext (congrArg some (view_judge g c psi (p := spotAt j a G x h) hr b).1)
            (real_after (j := j.withTable y2.2) good I' hG hx hr h b rfl).symm)
      · rw [if_neg o]
        refine le_trans (le_of_eq ?_) (H none _ I')
        rw [mean_reals]
        exact congrArg _ (funext fun h => by simp only [tail]; rw [(at' _ h).1, (at' _ h).2]; exact congrArg F (if_neg o))
    rw [mean_reals] at this ⊢
    simp only [e1, e2]
    exact this.trans (add_le_add le_rfl (mul_le_mul' (by simp [Call.cost, Call.isOracle]; norm_num) le_rfl))
  have e1 (h) : realHost g (.third i a psi ctV) (j.real g h) = .pure (none, j.real g h) := by
    have l : (j.real g h).1.log = j.1.log := rfl
    have s1 : (j.real g h).1.sets a.1 = (j.ring h a.1).map (·.real g) := rfl
    have s2 : (j.real g h).1.entries a = (j.spot h a).map (·.real g) := rfl
    simp only [realHost, under, answer, l, s1, s2, Ideal.spot, Ideal.ring]
    rcases hG : j.1.sets a.1 with _ | G; · exact PMF.pure_map ..
    rcases hx : j.1.stores a with _ | x; · exact PMF.pure_map ..
    rcases hr : j.1.log.records a i with _ | ⟨r, rq, _ | ⟨k, dgV, w1, c⟩ | _⟩ <;>
      first | exact (go ⟨G, x, r, rq, k, dgV, w1, c, hG, hx, hr⟩).elim | exact PMF.pure_map ..
  have e2 : idealHost g (.third i a psi ctV) j = .pure (none, j) := by
    simp only [idealHost, under, simulate]
    rcases hG : j.1.sets a.1 with _ | G; · exact PMF.pure_map ..
    rcases hx : j.1.stores a with _ | x; · exact PMF.pure_map ..
    rcases hr : j.1.log.records a i with _ | ⟨r, rq, _ | ⟨k, dgV, w1, c⟩ | _⟩ <;>
      first | exact (go ⟨G, x, r, rq, k, dgV, w1, c, hG, hx, hr⟩).elim | exact PMF.pure_map ..
  have := idle I H none
  simp only [mean_reals, e1, e2, mean_pure] at this ⊢
  exact this
end DealtWrap.Protocol

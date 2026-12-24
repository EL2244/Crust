import GyreHelped.Links.Proof.Follow.BatchStart
/-! # The steps of a signing batch's process -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ} {w : St p L κ} {s u : State p L}

theorem Rel.up (h : Rel X w s u) {a r z} (e : w.I.keyProc a r = some z) : w.Up r a := by
  obtain ⟨m, e1, e2⟩ := keyProc_mem e
  rw [h.keys] at m
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
  exact e1 ▸ e2 ▸ (h.key x hx).linked
theorem counted_of_ideal {k : ℕ} {x : Proc p L k} {ns} (h : Engine.Counted (x.ideal ns)) : Engine.Counted x.core :=
  ⟨h.got, by simpa [Proc.face] using h.takeNamed, by simpa [Proc.face] using h.dealNamed, h.counts,
    fun e => by simpa [Proc.face] using h.deals e⟩
/-- The data of a step of batch process `n`. -/
def batchPlace (X : Ctx p L κ) (I : Engine.State p L) (n : ℕ) (j : Fin p.M) (x : Proc p L p.κ) (rid : Digest)
    (ns : Fin p.M → Nonce p) : Place p L p.κ (Fin x.core.task.val → Circuit.Out p.κ Fq) where
  n := .inl n
  j := j
  node := .next
  echo := .echo rid x.dg
  sent y cnt := (List.finRange p.M).map (Deal.sent p.toGeometry cnt (y.core.streams y.table (.inr ()) x.core.dealNamed.length) j)
  last := []
  c := x.signAt X.E x.core.view
  mk' := { echo := .echo ⟨x.core.run, x.core.task, ns⟩, sealOf := none, coin := fun V t => (.inl (⟨x.core.run, x.core.task, ns⟩, V), t) }
  cv k := ((x.ideal (some ns)).held X.ω (.inl (x.core.task, ns)) x.core.view k).2
  sentI k nm cnt := (List.finRange p.M).map (Deal.sent p.toGeometry cnt (Engine.Proc.streams X.ω
    { x.ideal (some ns) with dealNamed := (x.ideal (some ns)).dealNamed ++ [nm] } (.inl (x.core.task, ns)) k) j)
  mean := .batch ⟨x.core.run, x.core.task, ns⟩
  d := .inl (x.core.task, ns)
  ns := some ns
  put y l := { I with batches := I.batches.set n y, said := l }
  putS y l := { I with batches := I.batches.set n y, said := l }
  said := I.said
  extra := []
theorem proc_batch {I : Engine.State p L} {n j} {x : Proc p L p.κ} {rid ns} (hj : x.core.party = .inl j) (lt : n < I.batches.length)
    (hc : x.signAt X.E x.core.view = (x.ideal (some ns)).signAt X.E X.ω x.core.view) (mv l) :
    let P := batchPlace X I n j x rid ns
    X.proc mv P.n (P.put (x.ideal P.ns) l) = let y := X.planned P.mk' P.j P.cv P.sentI P.c mv (x.ideal P.ns) l; (y.1, P.put y.2.1 y.2.2) := by
  have hp : (x.ideal (some ns)).party = .inl j := hj
  simp only [batchPlace, Ctx.proc, Engine.procStep, List.getElem?_set_self lt, hc]
  split
  · next j' ns' e1 e2 =>
    cases hp.symm.trans e1
    cases e2
    simp only [via_map, eval_map, List.set_set]
    rfl
  · next hn => exact (hn _ _ hp rfl).elim

theorem spot_batch (F : Facts X) (h : Rel X w s u) {n j x rid ns} (hx : s.batches[n]? = some x) (hj : x.core.party = .inl j)
    (hr : x.rid = some rid) (g : w.c.get rid = some (.batch ⟨x.core.run, x.core.task, ns⟩ [])) :
    Spot X w (batchPlace X w.I n j x rid ns) x := by
  have tie := h.batch x (List.mem_of_getElem? hx)
  obtain ⟨ns', g', gd, ts, own⟩ := tie.joined rid hr
  obtain rfl : ns = ns' := by simpa using g.symm.trans g'
  have hxI : w.I.batches[n]? = some (x.ideal (some ns)) := by
    rw [h.batches, List.getElem?_map, hx, Option.map_some, batchProc_joined hr g]
  obtain ⟨B, C⟩ := F.basic _ h.reached
  obtain ⟨⟨j', e1, good, -, num, -, o, ho, -⟩, cnt, -⟩ := C.batch n _ hxI
  obtain rfl : j = j' := Sum.inl.inj (hj.symm.trans e1)
  have cnt := counted_of_ideal cnt
  have left : x.core.party.isLeft := by rw [hj]; rfl
  have nb : ¬ x.core.party.Bad := by rw [hj]; exact good
  have hc := F.signAt x ns x.core.view ts left nb cnt le_rfl
  have lt := (List.getElem?_eq_some_iff.1 hxI).1
  have hI : w.I = (batchPlace X w.I n j x rid ns).put (x.ideal (some ns)) w.I.said := by
    obtain ⟨lt', e⟩ := List.getElem?_eq_some_iff.1 hxI
    simp only [batchPlace, ← e, List.set_getElem_self]
  have mem : w.I.member ⟨x.core.run, x.core.task, ns⟩ j = some (x.ideal (some ns)) :=
    member_iff.2 ⟨by rw [show (ns j).val = n from num ns rfl]; exact hxI, hj, rfl, rfl, rfl⟩
  obtain ⟨z, hz, -⟩ := Option.bind_eq_some_iff.1 ho
  refine ⟨h.wire, h.reached, h.coins, hj, good, h.up hz, ts, .inr ⟨rid, _, ns, hr, g, rfl⟩, tie.made,
    fun c dg W i e => by simp [batchPlace, Core.meaning, e], fun c dg W t e => by simp [batchPlace, Core.coin, e], gd,
    by simp [batchPlace, Core.runIn, g, Meaning.run], fun y nm cnt' ey er ty _ => ?_, fun a => ?_, by simp [hr, batchPlace],
    fun _ _ => rfl, fun hm ⟨c', e⟩ ev a ha => ?_, fun f e => by simp [batchPlace] at e, hI, fun _ _ => rfl, fun _ _ => rfl,
    fun mv l _ _ => proc_batch hj lt hc mv l, fun c' e hh => ?_, fun v c' e hh => ?_⟩
  · refine List.map_congr_left fun b _ => congrFun (F.sentLocal _ _ _ _ j fun b' => ?_) b
    have := F.sent y (.inl (x.core.task, ns)) (some ns) x.core.dealNamed.length j b' ty (by rw [ey]; exact hj) good (by simp [ey])
    rw [this]
    simp only [Proc.face, ey, List.map_append, List.map_cons, List.map_nil]
  · exact congrArg Prod.snd (F.held x _ (some ns) x.core.view a ts left nb cnt le_rfl)
  · by_cases e' : a = j
    · exact e' ▸ own hm j hj
    obtain ⟨a', -, pa, R, V, g1, g2, sd⟩ := h.made _ _ _ _ (ev a ha e')
    obtain rfl := F.partyInl _ _ pa
    obtain rfl : ⟨x.core.run, x.core.task, ns⟩ = R := by simpa using g.symm.trans g1
    have hv : Input.hashed V = Input.hashed x.core.view := by simpa using g2.symm.trans gd
    obtain ⟨y, hy, pre, ky⟩ := (B.said _ _ sd).2
    obtain rfl := F.sameBatch _ h.reached h.coins _ _ _ _ _ V x.core.view hy mem pre List.prefix_rfl hv ky ⟨c', hc ▸ e⟩
    exact sd
  · refine (congrArg (X.proc _ _) hI).trans ((proc_batch hj lt hc _ _).trans ?_)
    simp only [Ctx.planned, stepPlan, e, Proc.face, hh, Bool.false_eq_true, if_false, via_pure, eval_pure]
    rfl
  · exact (congrArg (X.proc _ _) hI).trans (proc_batch hj lt hc _ _)

theorem moves_batch (O : Ops X) (F : Facts X) (n st) : Moves X (.step (.inl n) st) := fun w s u h => by
  simp only [answerWith, procStep, h.shadow.batches, List.getElem?_map]
  cases hx : s.batches[n]? with
  | none => exact .pure fun _ => ⟨rfl, h⟩
  | some x =>
    simp only [Option.map_some]
    have mem := List.mem_of_getElem? hx
    have tie := h.batch x mem
    have e1 : x.face.core.party = x.core.party := rfl
    have e2 : x.face.rid = x.rid := rfl
    rw [e1, e2]
    cases hj : x.core.party with
    | inr _ => exact .pure fun _ => ⟨rfl, h⟩
    | inl j =>
    cases hr : x.rid with
    | none => exact .pure fun _ => ⟨rfl, h⟩
    | some rid =>
    obtain ⟨ns, g, -, -, own⟩ := tie.joined rid hr
    have sp := spot_batch F h hx hj hr g
    refine .map ((stepProc_sim O F sp _ [] (alike_of_map (F.signShape x x.core.view)) st).mono ?_)
    rintro ⟨a, y⟩ ⟨b, _⟩ w' ⟨rfl, rfl, o⟩
    refine ⟨rfl, ?_⟩
    obtain ⟨s1, s2, s3, -, -, s6, s7, s8⟩ := o.same
    obtain ⟨l, hI⟩ := o.I
    have hI : w'.I = (batchPlace X w.I n j x rid ns).put (y.ideal (some ns)) l := by rw [hI]; split <;> rfl
    have g' := o.le.get _ _ g
    have := h.batchMove F o.wire o.le o.nonces o.kids o.ends o.after (s.batches.set n y) (l := l) ?_ ?_ (by simpa using h.caps.1) ?_ ?_
    · rwa [List.map_set] at this
    · rw [hI, map_set_congr (f := w.c.batchProc) fun y hy => (h.batch y hy).batchProc o.le, ← h.batches,
        batchProc_joined (s7.trans hr) g']
      rfl
    · rw [o.starts, h.starts, map_set_same (y := y) hx (by rw [s1, s2, s6])]
    · intro z hz
      rcases List.mem_or_eq_of_mem_set hz with hz | rfl
      · exact (h.batch z hz).later o.le o.after.ext.said
      obtain ⟨k, k1, k2⟩ := tie.kid
      refine ⟨⟨k, s2 ▸ o.le.kids _ _ k1, s8 ▸ k2⟩, o.short, fun e => absurd ((s7.trans hr).symm.trans e) (by simp), fun v e => ?_⟩
      obtain rfl : rid = v := Option.some.inj ((s7.trans hr).symm.trans e)
      refine ⟨ns, by rw [s2, s3]; exact g', by rw [s2, s3]; exact o.dg, by rw [s3]; exact o.streams, fun hm j' e => ?_⟩
      obtain rfl : j = j' := Sum.inl.inj (hj.symm.trans (s1.symm.trans e))
      rw [s2, s3]
      rcases o.view with ⟨v, m⟩ | ⟨i, v, m, -⟩
      · have v : z.core.view = x.core.view := by rcases v with v | v <;> rw [v]
        rw [v]
        rcases m hm with m | ⟨-, _, -, m⟩ | ⟨_, _, -, f, e, -⟩
        · exact o.after.ext.said.subset (own m j hj)
        · exact m
        · simp [batchPlace] at e
      · have := tie.made _ (m ▸ hm)
        rw [v] at this; simp at this
    · intro r a b z e
      refine (o.made _ e).imp id ?_
      rintro (⟨b', e, sd⟩ | ⟨_, _, -, f, e, -⟩)
      · cases e
        exact ⟨j, sp.good, rfl, _, x.core.view, g', o.le.get _ _ sp.dg, sd⟩
      · simp [batchPlace] at e
end GyreHelped.Links

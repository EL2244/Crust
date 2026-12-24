import Gyre.Async.Proof.Keygen.CoverVals
set_option linter.unusedSectionVars false
namespace Gyre.Async.Coupling.Cover
open Gyre.Async.Base.Cover
open Filter Gyre.Async Gyre.Async.Ctx
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c d d' : Ctx K A P} {s : Sid P A}

theorem serves_pos (c : Ctx K A P) (η msgOf L V) : ∀ k j, c.serves .none s η msgOf L V k = some j → 1 ≤ j
  | 0, _, h => by cases h; exact le_rfl
  | k + 1, j, h => by
    simp only [Ctx.serves, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨i, hi, m, -, rfl⟩ := h
    have := serves_pos c η msgOf L V k i hi
    split <;> omega
theorem needs_zero {c : Ctx K A P} {η msgOf look st L} (h : c.needs .none s η msgOf look st = some (0, L)) :
    st.attemptNo = none := by
  cases e : st.attemptNo with
  | none => rfl
  | some r =>
    simp only [Ctx.needs, Ctx.servedBy, e] at h
    split at h
    · split at h
      · obtain ⟨j, hj, e⟩ := Option.map_eq_some_iff.1 h
        have := serves_pos _ _ _ _ _ _ _ hj
        cases e
        omega
      · cases h
    · cases h
theorem needs_free {η msgOf look st} (h : st.attemptNo = none) :
    (orc c d).needs .none s η msgOf look st = (orc c d').needs .none s η msgOf look st := by
  simp only [Ctx.needs, Ctx.servedBy, Ctx.needList, h]
  rfl

def Pre (d d' : Ctx K A P) : Prop := d.circ.prods = d'.circ.prods ∧
  (∀ s η m vals j, d.circ.forms s η m vals (.pre j) = d'.circ.forms s η m vals (.pre j)) ∧
  d.circ.omega = d'.circ.omega ∧ d.circ.tee = d'.circ.tee ∧ d.circ.bits = d'.circ.bits
theorem Pre.symm (h : Pre d d') : Pre d' d :=
  ⟨h.1.symm, fun s η m vals j => (h.2.1 s η m vals j).symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩
theorem reshare_free (h : Pre d d') (s : Sid P A) (η pub st) :
    (orc c d).reshareVals .none s η pub st = (orc c d').reshareVals .none s η pub st := by
  have e (d : Ctx K A P) : (orc c d).reshareVals .none s η pub st = ({ c with circ := { c.circ with
      omega := d.circ.omega, tee := d.circ.tee, bits := d.circ.bits } } : Ctx K A P).reshareVals .none s η pub st := by
    cases st <;> rfl
  rw [e, e, h.2.2.1, h.2.2.2.1, h.2.2.2.2]
def trueW (c d : Ctx K A P) (s : Sid P A) (Ds : List (Stmts P A)) (x : ℕ) : Wire → A :=
  c.wires .none s ⟨Ds, [], none, []⟩ ((orc c d).truePt s x)
theorem wires_trueW (pub : Pub P A) (x : ℕ) :
    (orc c d).wires .none s pub ((orc c d).truePt s x) = trueW c d s pub.deals x := wires_orc ..
theorem vals_free (h : Pre d d') {st : Step} (ht : st.attemptNo = none) (pub : Pub P A) {x : ℕ}
    (hw : trueW c d s pub.deals x = trueW c d' s pub.deals x) :
    (orc c d).stepVals .none s pub st ((orc c d).truePt s x) = (orc c d').stepVals .none s pub st ((orc c d').truePt s x) := by
  cases st with
  | w | psi | lam => cases ht
  | give => rfl
  | pre k =>
    simp only [Ctx.stepVals, wires_trueW, hw, Ctx.preVals]
    have e1 : (orc c d).circ.prods = (orc c d').circ.prods := h.1
    have e2 : ∀ s η m vals, (orc c d).circ.forms s η m vals (.pre k) = (orc c d').circ.forms s η m vals (.pre k) :=
      fun s η m vals => h.2.1 s η m vals k
    rw [e1, e2]
    rfl
  | _ =>
    simp only [Ctx.stepVals, wires_trueW, hw]
    exact congrFun (reshare_free h s _ pub _) _
theorem trueOpen_free (h : Pre d d') {D : Stmts P A} (hw : trueW c d s [D] 0 = trueW c d' s [D] 0) {st xs}
    (ho : (orc c d).TrueOpen .none s D [] none st xs) : (orc c d').TrueOpen .none s D [] none st xs := by
  induction ho with
  | @mk st vals j xs hn hj _ hx ih =>
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    have ht := needs_zero hn
    exact .mk ((needs_free ht).trans hn) hj ih (hx.trans (congrArg _ (vals_free h ht _ hw)))
theorem mulTrue_free (h : Pre d d') {D : Stmts P A} (hw : trueW c d s [D] 0 = trueW c d' s [D] 0) {st vals}
    (hm : (orc c d).MulTrue s D st vals) : (orc c d').MulTrue s D st vals :=
  ⟨(needs_free (needs_zero hm.1)).trans hm.1, fun y hy => trueOpen_free h hw (hm.2.1 y hy), hm.2.2⟩
theorem luckySums_free (h : Pre d d') {dg : Digest P A} (hw : trueW c d dg.sid [dg.deal] 0 = trueW c d' dg.sid [dg.deal] 0)
    (hd : d.digestW dg = d'.digestW dg) : (orc c d).LuckySums dg → (orc c d').LuckySums dg := by
  rintro ⟨vals, hm, hx⟩
  refine ⟨vals, mulTrue_free h hw hm, ?_⟩
  rw [← vals_free h (needs_zero hm.1) ⟨[dg.deal], [], none, vals⟩ hw]
  exact (show (orc c d').digestW dg = (orc c d).digestW dg from hd.symm) ▸ hx
theorem luckyCheck_free (h : Pre d d') {st j} {pf : Proof P A} (hd : ∀ dg ∈ pf.dg,
      trueW c d s [dg.deal] 0 = trueW c d' s [dg.deal] 0 ∧ trueW c d s [dg.deal] j = trueW c d' s [dg.deal] j ∧
      d.digestW dg = d'.digestW dg ∧ ∀ e < 3, ∀ pub,
        d.chkForms s (c.shape .none s 1 dg.deal) pub st j pf e = d'.chkForms s (c.shape .none s 1 dg.deal) pub st j pf e) :
    (orc c d).LuckyCheck s st j pf → (orc c d').LuckyCheck s st j pf := by
  rintro ⟨dg, vals, h1, h2, h3, hm, h4, h5, h6⟩
  obtain ⟨w0, wj, e1, e2⟩ := hd dg h1
  refine ⟨dg, vals, h1, h2, h3, mulTrue_free h w0 hm, h4, ?_, ?_⟩
  · have e : (orc c d').endsOn .none s ⟨[dg.deal], [], none, vals⟩ st 1 j pf ((orc c d').truePt s j) =
        (orc c d).endsOn .none s ⟨[dg.deal], [], none, vals⟩ st 1 j pf ((orc c d).truePt s j) := by
      simp only [Ctx.endsOn, if_true, wires_trueW, wj, Ctx.chkEnds]
      exact List.map_congr_left fun e he => congrArg (Form.ev · _) (e2 e (List.mem_range.1 he) _).symm
    exact e ▸ h5
  · have e : (orc c d').chkOn .none s ⟨[dg.deal], [], none, vals⟩ st j dg ((orc c d').truePt s j) =
        (orc c d).chkOn .none s ⟨[dg.deal], [], none, vals⟩ st j dg ((orc c d).truePt s j) := by
      simp only [Ctx.chkOn, wires_trueW, wj, vals_free h (needs_zero hm.1) ⟨[dg.deal], [], none, vals⟩ wj, Ctx.chkPoint]
      exact congrArg (weighted · _ + _) e1.symm
    exact e ▸ h6
theorem luckyVec_free (h : Pre d d') {st j k Ds xs} {pf : Proof P A} (hm' : ∀ e < 3, ∀ vals,
      d.mulForms s (c.shapes .none s Ds) ⟨Ds, [], none, vals⟩ st j pf e = d'.mulForms s (c.shapes .none s Ds) ⟨Ds, [], none, vals⟩ st j pf e)
    (hw : d.weight s Ds st j pf.hashes = d'.weight s Ds st j pf.hashes)
    (w0 : trueW c d s [Ds.headD []] 0 = trueW c d' s [Ds.headD []] 0) (wj : trueW c d s Ds j = trueW c d' s Ds j) :
    (orc c d).LuckyVec s st j k Ds pf xs → (orc c d').LuckyVec s st j k Ds pf xs := by
  rintro ⟨vals, hm, h1, h2, h3, h4, h5, h6⟩
  have e1 : (orc c d').endsOn .none s ⟨Ds, [], none, vals⟩ st 2 j pf ((orc c d').truePt s j) =
      (orc c d).endsOn .none s ⟨Ds, [], none, vals⟩ st 2 j pf ((orc c d).truePt s j) := by
    simp only [Ctx.endsOn, wires_trueW, wj, Ctx.endVals, show (2 : ℕ) ≠ 1 by decide, if_false]
    exact List.map_congr_left fun e he => congrArg (Form.ev · _) (hm' e (List.mem_range.1 he) vals).symm
  have e2 : (orc c d').mulVals .none s ⟨Ds, [], none, vals⟩ st j k ((orc c d').truePt s j) =
      (orc c d).mulVals .none s ⟨Ds, [], none, vals⟩ st j k ((orc c d).truePt s j) := by
    simp only [Ctx.mulVals, Ctx.colsOn, Ctx.masksOn, wires_trueW, wj,
      vals_free h (needs_zero hm.1) ⟨Ds, [], none, vals⟩ wj]
    rfl
  have e3 : (orc c d').sumMeets s Ds st j k pf xs := by
    unfold Ctx.sumMeets at h4 ⊢
    exact (show (orc c d').weight s Ds st j pf.hashes = (orc c d).weight s Ds st j pf.hashes from hw.symm) ▸ h4
  exact ⟨vals, mulTrue_free h w0 hm, h1, e1 ▸ h2, h3, e3, h5, e2 ▸ h6⟩

variable {T : Type} {l : Filter T} {t₀ : T} {o : T → Ctx K A P} {sup : Sid P A → List Shape → List Val}
theorem Reads.trueW_loc (h : Reads l t₀ sup o) (Ds x) : Loc l t₀ fun t => trueW c (o t) s Ds x :=
  wires_loc c s _ fun i H v => h.truePt x i H v
theorem leafOk_mem {c : Ctx K A P} {i H j k lf} (e : c.leafOk .none s i H j k lf = true) :
    (j, k, lf) ∈ s.members.flatMap fun j => s.members.flatMap fun k => (rootOf H j).map (j, k, ·) := by
  simp only [Ctx.leafOk, Ctx.stubOk, Faults.none, Bool.and_eq_true, decide_eq_true_eq, Bool.false_or] at e
  obtain ⟨⟨⟨⟨⟨h1, -, h2⟩, h3⟩, -⟩, -⟩, -⟩ := e
  simp only [List.mem_flatMap, List.mem_map]
  rw [Ctx.leafAt, if_pos h2] at h3
  exact ⟨j, h1, k, h2, lf, List.mem_of_getElem? h3, rfl⟩
theorem Reads.falseLeaf (h : Reads l t₀ sup o) (i H) : Loc l t₀ fun t => (orc c (o t)).FalseLeaf s i H := by
  let q (t : T) (y : ℕ × ℕ × Leaf P A) : Prop := (orc c (o t)).leafOk .none s i H y.1 y.2.1 y.2.2 = true ∧
    (orc c (o t)).agree s i H y.1 (hashedKey s H y.1) = true ∧ y.2.2.frag ≠ (orc c (o t)).slice s H.prev (fun v =>
      (orc c (o t)).truePt s y.1 i H v - (orc c (o t)).stream s H.b i y.1 [hashedKey s H y.1] (.point v)) y.2.1
  have one (y) : Loc l t₀ fun t => q t y :=
    Loc.comp₂ (fun (a : Bool × Bool) (cs : List (List A)) =>
        a.1 = true ∧ a.2 = true ∧ y.2.2.frag ≠ cs.map (evalCol · y.2.1))
      (Loc.comp₂ Prod.mk (h.leafOk i H y.1 y.2.1 y.2.2) (h.agree i H y.1 _))
      (colVals_loc c s H.prev fun v => Loc.comp₂ (· - ·) (h.truePt y.1 i H v) (h.strm _ _ _ _ _ _))
  filter_upwards [Loc.list (L := s.members.flatMap fun j => s.members.flatMap fun k => (rootOf H j).map (j, k, ·))
    fun y _ => one y] with t e
  exact propext ⟨fun ⟨j, k, lf, hq⟩ => ⟨j, k, lf, (e _ (leafOk_mem hq.1)).mp hq⟩,
    fun ⟨j, k, lf, hq⟩ => ⟨j, k, lf, (e _ (leafOk_mem hq.1)).mpr hq⟩⟩
theorem Reads.lucky (h : Reads l t₀ sup o) (i H) : Loc l t₀ fun t => (orc c (o t)).Lucky s i H := by
  have e1 : ∀ᶠ t in l, ∀ j ∈ (orc c (o t₀)).passers s i H, ∀ v ∈ c.layout s H.prev,
      (orc c (o t)).boundPt s i H j v = (orc c (o t₀)).boundPt s i H j v ∧
        (orc c (o t)).truePt s j i H v = (orc c (o t₀)).truePt s j i H v :=
    (eventually_all_finite (List.finite_toSet _)).2 fun j _ => (eventually_all_finite (List.finite_toSet _)).2 fun v _ =>
      (h.boundPt i H j v).ev.and (h.truePt j i H v).ev
  have e2 : ∀ᶠ t in l, ∀ k ∈ Set.Iio s.chunks,
      (orc c (o t)).truePt s 0 i H (.opn k) = (orc c (o t₀)).truePt s 0 i H (.opn k) ∧
        (orc c (o t)).truePt s 0 i H (.share k) = (orc c (o t₀)).truePt s 0 i H (.share k) :=
    (eventually_all_finite (Set.finite_Iio _)).2 fun k _ => (h.truePt 0 i H _).ev.and (h.truePt 0 i H _).ev
  filter_upwards [(h.passers (c := c) (s := s) i H).ev, e1, e2, (h.falseLeaf (c := c) (s := s) i H).ev] with t e e1 e2 e3
  simp only [Ctx.Lucky, Ctx.Claims, e, e3]
  refine propext (and_congr_right fun _ => or_congr (exists_congr fun j => and_congr_right fun hj => exists_congr fun v =>
    and_congr_right fun hv => ?_) (or_congr_left (not_congr (imp_congr_right fun _ => forall₂_congr fun k hk => ?_))))
  · rw [(e1 j hj v hv).1, (e1 j hj v hv).2]
  · rw [(e2 k hk).1, (e2 k hk).2]
    rfl
theorem had_loc (σ : State P A) {q : T → Fact P A → Prop} (h : ∀ y, Loc l t₀ fun t => q t y) :
    Loc l t₀ fun t => ∀ y, σ.Had y → q t y := by
  filter_upwards [Loc.list (L := σ.procs.flatMap (·.mem)) fun y _ => h y] with t e
  refine propext (forall₂_congr fun y ⟨x, hx, hy⟩ => ?_)
  rw [e y (List.mem_flatMap.2 ⟨x, hx, hy⟩)]
def Clean (c : Ctx K A P) : Fact P A → Prop
  | .echoed (.deal s b sts) => ∀ d ∈ counted .none s b sts, ¬ c.Lucky s d.1 d.2
  | .tookSums dg => ¬ c.LuckySums dg
  | .tookCheck s st j pf => ¬ c.LuckyCheck s st j pf
  | .took s st j k Ds pf xs => ¬ c.LuckyVec s st j k Ds pf xs
  | _ => True
theorem noLuck_iff (c : Ctx K A P) (σ : State P A) : c.NoLuck σ = ∀ y, σ.Had y → Clean c y := by
  refine propext ⟨fun ⟨h1, h2, h3, h4⟩ y hy => ?_, fun h => ⟨fun _ _ _ e => h _ e, fun _ e => h _ e,
    fun _ _ _ _ e => h _ e, fun _ _ _ _ _ _ _ e => h _ e⟩⟩
  unfold Clean
  split
  exacts [h1 _ _ _ hy, h2 _ hy, h3 _ _ _ _ hy, h4 _ _ _ _ _ _ _ hy, trivial]
theorem Reads.noLuck (h : Reads l t₀ sup o) (hp : ∀ t, Pre (o t) (o t₀))
    (hm : ∀ s ys ds st j pf e, Loc l t₀ fun t (vals : List (Step × List A)) => (o t).mulForms s ys ⟨ds, [], none, vals⟩ st j pf e)
    (hc : ∀ s η st j pf e, Loc l t₀ fun t pub => (o t).chkForms s η pub st j pf e) (σ : State P A) :
    Loc l t₀ fun t => (orc c (o t)).NoLuck σ := by
  simp only [noLuck_iff]
  refine had_loc σ fun y => ?_
  unfold Clean
  split
  · rename_i s b sts
    filter_upwards [Loc.list (L := counted .none s b sts) fun d _ => h.lucky (c := c) (s := s) d.1 d.2] with t e
    exact propext (forall₂_congr fun d hd => by rw [e d hd])
  · rename_i dg
    filter_upwards [(h.trueW_loc (c := c) (s := dg.sid) [dg.deal] 0).ev, (h.digestW dg).ev] with t e1 e2
    exact propext (not_congr ⟨luckySums_free (hp t) e1 e2, luckySums_free (hp t).symm e1.symm e2.symm⟩)
  · rename_i s st j pf
    have e : ∀ᶠ t in l, ∀ dg ∈ pf.dg, trueW c (o t) s [dg.deal] 0 = trueW c (o t₀) s [dg.deal] 0 ∧
        trueW c (o t) s [dg.deal] j = trueW c (o t₀) s [dg.deal] j ∧ (o t).digestW dg = (o t₀).digestW dg ∧ ∀ e < 3, ∀ pub,
        (o t).chkForms s (c.shape .none s 1 dg.deal) pub st j pf e =
          (o t₀).chkForms s (c.shape .none s 1 dg.deal) pub st j pf e := by
      cases pf.dg with
      | none => simp
      | some dg =>
        filter_upwards [(h.trueW_loc (c := c) (s := s) [dg.deal] 0).ev, (h.trueW_loc (c := c) (s := s) [dg.deal] j).ev,
          (h.digestW dg).ev, Loc.set (Set.finite_Iio 3) fun e _ => hc s (c.shape .none s 1 dg.deal) st j pf e]
          with t e1 e2 e3 e4
        rintro _ ⟨⟩
        exact ⟨e1, e2, e3, fun e he pub => congrFun (e4 e he) pub⟩
    filter_upwards [e] with t e
    exact propext (not_congr ⟨luckyCheck_free (hp t) e, luckyCheck_free (hp t).symm fun dg hd =>
      ⟨(e dg hd).1.symm, (e dg hd).2.1.symm, (e dg hd).2.2.1.symm, fun k hk pub => ((e dg hd).2.2.2 k hk pub).symm⟩⟩)
  · rename_i s st j k Ds pf xs
    filter_upwards [(h.trueW_loc (c := c) (s := s) [Ds.headD []] 0).ev, (h.trueW_loc (c := c) (s := s) Ds j).ev,
      (h.weight s Ds st j pf.hashes).ev, Loc.set (Set.finite_Iio 3) fun e _ => hm s (c.shapes .none s Ds) Ds st j pf e]
      with t e1 e2 e3 e4
    exact propext (not_congr ⟨luckyVec_free (hp t) (fun e he vals => congrFun (e4 e he) vals) e3 e1 e2,
      luckyVec_free (hp t).symm (fun e he vals => (congrFun (e4 e he) vals).symm) e3.symm e1.symm e2.symm⟩)
  · exact .const _
end Gyre.Async.Coupling.Cover

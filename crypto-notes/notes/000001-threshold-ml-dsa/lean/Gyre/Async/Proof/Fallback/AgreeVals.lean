import Gyre.Async.Proof.Fallback.ActsMem
import Gyre.Async.Proof.Fallback.Patch
import Gyre.Async.Proof.Model.WholeM
import Gyre.Async.Proof.Signing.AgreeVals
import Gyre.Async.Proof.Signing.StageRows
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Fallback
open Gyre.Async.Base Gyre.Async.Both Gyre.Async.Opening Classical
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c c' : Ctx K A P} {σ : State P A} {x : Proc P A} {s : Sid P A} {j run : ℕ} {sh : Share A} {st : Step}
variable {pub : Pub P A} {pt pt' : ℕ → Header P A → Val → A} {μ : Move₂ K A P}

structure AtStep₂ (c : Ctx K A P) (σ : State P A) (x : Proc P A) (s : Sid P A) (j : ℕ) (st : Step) (run : ℕ)
    (pub : Pub P A) : Prop where
  pres : (run = 1 ∧ c.Prescribed .none σ s st pub) ∨ (run = 2 ∧ c.PrescribedM .none σ s st pub)
  gate : Ctx.gateDeal .none x s 1 = some pub.deal
  dealt : ∀ d ∈ Ctx.counted .none s 1 pub.deal, d.2.prev = [] ∧ (c.honest s d.1 → Dealing.Dealt σ s d.1 d.2)
  pts : ∀ b, ∀ d ∈ (Ctx.countedAll .none s pub.deals).getD b [], d.2.prev = (c.shapes .none s pub.deals).take b ∧
    x.ptsOn s d.1 d.2 = some ((c.layout s d.2.prev).map (c.truePt s j d.1 d.2))
theorem atStep₂ (hG : c.Good) (hR : c.From .none σ) (hN : c.NoLuck σ) (hx : x ∈ σ.procs)
    (hl : c.live x s = some (j, sh)) (hg : c.gate .none x s st run = some pub ∨ x.startedOn s st run = some pub) :
    AtStep₂ c σ x s j st run pub := by
  have H := Rows.premises hG hR hN
  have hj := (Basic.live_some hl).2
  obtain ⟨hu, hds⟩ : FactOk c σ x (.used s st run pub) ∧
      ∀ (b : ℕ) D, pub.deals[b]? = some D → .held (.deal s (b + 1) D) ∈ x.mem := by
    rcases hg with hg | hg
    · exact ⟨gate_used H hx hg, (dealsFor_spec (pubFor_spec (gate_spec hg).1).1).1⟩
    · have hu := startedOn_mem hg
      exact ⟨H.inv.facts x hx _ hu, (c.always_afterHoldF hG σ hR x hx s _ _ pub hu).2.2.1⟩
  have h0 : pub.deals[0]? = some pub.deal := by
    have : pub.deals ≠ [] := hu.1.elim (fun k => presc_ne k.2) fun k e => presc_ne k.2.1.1 (by simp [Pub.first, e])
    obtain ⟨D, r, e⟩ := List.exists_cons_of_ne_nil this
    simp [Pub.deal, e]
  have hh := hds 0 _ h0
  have hD := Dealing.inv_reachF hG hR
  refine ⟨hu.1, by simp [Ctx.gateDeal, Ctx.gateDec, Rows.heldDec_of_mem hG hR hx hh rfl, Faults.none], fun d hd => ?_,
    fun b d hd => ?_⟩
  · obtain ⟨hok, hr⟩ := hD.facts x hx _ hh s 1 pub.deal rfl
    refine ⟨Output.counted_prev hd, ?_⟩
    obtain ⟨i, hi, e⟩ := List.mem_filterMap.1 hd
    obtain ⟨H', hc, rfl⟩ := Option.map_eq_some_iff.1 e
    exact Dealing.counted_dealt hD hok hr (Dealing.members_bounds hi).1 hc
  have hb : b < pub.deals.length := by
    by_contra hb
    rw [List.getD_eq_default _ _ (by simpa [Ctx.countedAll] using hb)] at hd
    cases hd
  have e : (Ctx.countedAll Faults.none s pub.deals).getD b [] = Ctx.counted Faults.none s (b + 1) pub.deals[b] := by
    rw [List.getD_eq_getElem _ _ (by simpa [Ctx.countedAll] using hb)]
    simp [Ctx.countedAll]
  obtain ⟨ys, hys⟩ := hu.2 _ (by
    rw [List.getD_eq_getElem _ _ (by simpa [Ctx.countedAll] using hb)]
    exact List.getElem_mem _) d hd
  rw [e] at hd
  obtain ⟨xs, hxs⟩ := ptsOn_some hys
  have e1 := (H.family s _ _ (echoed_of_held H.inv _ ⟨x, hx, hds b _ (List.getElem?_eq_getElem hb)⟩) d hd).2 x hx j sh xs hj
    (ptsOn_mem hxs)
  obtain ⟨ds, h1, h2⟩ := H.onHeld x hx s d.1 d.2 ys hys
  have hl : ds.length = b := by
    have k := counted_b hd
    simp only [Header.b, h2, Ctx.shapes, List.length_map, List.length_zipIdx] at k
    omega
  have e2 : ds = pub.deals.take b := by
    apply List.ext_getElem (by simp only [List.length_take]; omega)
    intro i k1 k2
    rw [List.getElem_take]
    exact (Entry.deal.inj (H.oneDec _ _ ⟨x, hx, h1 i _ (List.getElem?_eq_getElem k1)⟩
      ⟨x, hx, hds i _ (List.getElem?_eq_getElem (by omega))⟩ rfl)).2.2
  exact ⟨by rw [← shapes_take, ← e2, ← h2], e1 ▸ hxs⟩
theorem AtStep₂.agree (h : AtStep₂ c σ x s j st run pub) : c.wires .none s pub (c.myPt x s) = c.wires .none s pub (c.truePt s j) :=
  Values.wire_congr fun b d hd v hv => by
    obtain ⟨e, hp⟩ := h.pts b d hd
    simp only [Ctx.myPt, hp, Option.getD_some]
    exact getD_map_idxOf _ (e ▸ hv)
theorem AtStep₂.moved (h : AtStep₂ c σ x s j st run pub) (hl : c.live x s = some (j, sh)) (μ : Move₂ K A P)
    (hlay : μ.lay = c.layout) : c.wires .none s pub (c.myPt (μ.proc x) s) =
      c.wires .none s pub fun i H v => c.truePt s j i H v + μ.lag s j • μ.Δ s H.b i v :=
  Values.wire_congr fun b d hd v hv => by
    obtain ⟨e, hp⟩ := h.pts b d hd
    rw [← e] at hv
    have hi := List.idxOf_lt_length_iff.2 hv
    simp only [Ctx.myPt, μ.ptsOn_proc, hp, Option.map_some, Option.getD_some, Move₂.pts, hlay, Move.position_live x c hl,
      List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem_idxOf]
theorem AtStep₂.one (h : AtStep₂ c σ x s j st 1 pub) : c.Prescribed .none σ s st pub ∧ pub.deals = [pub.deal] := by
  have hp := (h.pres.resolve_right fun k => absurd k.1 (by decide)).2
  obtain ⟨D, e⟩ := List.length_eq_one_iff.1 hp.1
  exact ⟨hp, by simp [Pub.deal, e]⟩

structure SameAt₂ (c c' : Ctx K A P) (s : Sid P A) : Prop extends SameAt c c' s where
  mulMasked : c'.mulMasked s = c.mulMasked s
  mulForms : c'.mulForms s = c.mulForms s
theorem SameAt₂.refl : SameAt₂ c c s := ⟨SameAt.refl, rfl, rfl⟩
theorem SameAt₂.endsOn (h : SameAt₂ c c' s) (hw : c.wires .none s pub pt' = c.wires .none s pub pt) (st : Step) (run j : ℕ)
    (pf : Proof P A) : c'.endsOn .none s pub st run j pf pt' = c.endsOn .none s pub st run j pf pt := by
  simp only [Ctx.endsOn, Ctx.chkEnds, Ctx.endVals, same_wires h.same, hw, same_shapeOn h.same, same_shapes h.same, h.ends,
    h.mulForms]
theorem SameAt₂.proofOn (h : SameAt₂ c c' s) (hw : c.wires .none s pub pt' = c.wires .none s pub pt) (k j : ℕ)
    {salts salts' : List ℕ} (hs : ∀ l ∈ s.positions, salts'.getD (l - 1) 0 = salts.getD (l - 1) 0) :
    c'.proofOn .none s pub (.pre k) j pt' salts' = c.proofOn .none s pub (.pre k) j pt salts := by
  have h1 : c'.weight = c.weight := by obtain ⟨d, rfl⟩ := h.same.eq; rfl
  have h2 : c'.mulCols = c.mulCols := by obtain ⟨d, rfl⟩ := h.same.eq; rfl
  have h3 : c'.mulMasks = c.mulMasks := by obtain ⟨d, rfl⟩ := h.same.eq; rfl
  have h4 (v : ℕ → List A) : (s.positions.map fun l => (v l, salts'.getD (l - 1) 0)) = s.positions.map fun l => (v l, salts.getD (l - 1) 0) :=
    List.map_congr_left fun l hl => by rw [hs l hl]
  simp only [Ctx.proofOn, Ctx.colsOn, Ctx.masksOn, Ctx.mkProof, h.toSameAt.stepVals hw, same_wires h.same, hw,
    same_shapes h.same, h.mulMasked, h1, h2, h3, h4]

theorem sum_moved (hS : Same c c') (hw : ∀ hs, c.weight s pub.deals st j (μ.hashes s st j hs) = c.weight s pub.deals st j hs)
    {salts salts' : List ℕ} {pf : Proof P A} (h : pf = c.proofOn .none s pub st j pt salts)
    (h' : c'.proofOn .none s pub st j pt' salts' = μ.proof s st j pf) {k : ℕ} (hk : 1 ≤ k) {xs salt}
    (hx : pf.hashes[k - 1]? = some (xs, salt)) :
    let w := c.weight s pub.deals st j pf.hashes; let xs' := μ.vec s st j k xs
    weighted w xs'.dropLast + xs'.getLastD 0 = weighted w xs.dropLast + xs.getLastD 0 := by
  have h1 : c'.weight = c.weight := by obtain ⟨d, rfl⟩ := hS.eq; rfl
  have get (v : ℕ → List A × ℕ) {y} (e : (s.positions.map v)[k - 1]? = some y) : y = v k := by
    rw [List.getElem?_map, Option.map_eq_some_iff] at e
    obtain ⟨l, hl, rfl⟩ := e
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hl
    simp only [Sid.positions, List.getElem_range', one_mul]
    rw [show 1 + (k - 1) = k by omega]
  have e1 : xs = Ctx.vecFor (c.colsOn .none s pub st j pt) (c.masksOn .none s pub st j pt) k :=
    congrArg Prod.fst (get _ (h ▸ hx))
  have e2 : μ.vec s st j k xs = Ctx.vecFor (c'.colsOn .none s pub st j pt') (c'.masksOn .none s pub st j pt') k := by
    have := μ.hashes_get s st j (k - 1) pf.hashes
    rw [hx, Option.map_some, show k - 1 + 1 = k by omega, show μ.hashes s st j pf.hashes = (μ.proof s st j pf).hashes from rfl,
      ← h'] at this
    exact congrArg Prod.fst (get _ this)
  have e3 := congrArg Proof.ts h'
  have e4 := congrArg Proof.hashes h'
  rw [Ctx.proofOn, Hiding.mkProof_ts, ← Ctx.proofOn, e4, h1] at e3
  have e5 : pf.ts = Hiding.tsOf s.f (c.weight s pub.deals st j pf.hashes) (c.colsOn .none s pub st j pt)
    (c.masksOn .none s pub st j pt) := by subst h; rfl
  intro w xs'
  simp only [xs', e2]
  rw [e1]
  exact Gap.sum_same k w (Whole.mulCols_length _ _ _ _ _ _ _) (Whole.mulCols_length _ _ _ _ _ _ _) (by simp [Ctx.masksOn, Ctx.mulMasks])
    (by simp [Ctx.masksOn, Ctx.mulMasks]) ((congrArg (Hiding.tsOf s.f · _ _) (hw _).symm).trans (e3.trans e5))
theorem vec_getD {k g : ℕ} {xs : List A} (hg : g < xs.length) : (μ.vec s st j k xs).getD g 0 =
    xs.getD g 0 + if μ.hon s j && μ.hon s k then μ.δ s st j k g else 0 := by
  unfold Move₂.vec
  split_ifs
  · simp [List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem hg]
  · rw [add_zero]
theorem mulVals_len (k : ℕ) : (c.mulVals .none s pub st j k pt).length = Whole.ncols s.f (c.stepVals .none s pub st 0).length + 1 := by
  simp [Ctx.mulVals, Ctx.vecFor, Ctx.colsOn, mulCols_eq, stepVals_length c .none s pub st pt 0, Whole.ncols]
end Gyre.Async.Fallback

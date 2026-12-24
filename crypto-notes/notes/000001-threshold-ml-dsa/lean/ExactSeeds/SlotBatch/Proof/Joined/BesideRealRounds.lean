import ExactSeeds.SlotBatch.Proof.Joined.BesideRealHost
import ExactSeeds.SlotBatch.Proof.Joined.PointsFill
/-! # The batch beside corrupt preparers on the real engine: rounds, Verdict and points -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Aside
open Classical Finset Function Common Setup OnEngine
open SlotRuns (Engine Wire)
open SeedEngine.Setting (Call Hash Plan Live Run Program advance)
open SeedEngine.Proof.Honest
open SeedEngine.Proof.Game (Tb Grown grows_update wire_shares)
open Prep.Design (program)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair}
  {streams : J.State → G.H → G.Streams} {x : J.Session} {ν : J.E.H → J.E.Dg} {src : (s : J.E.S) → J.E.Car s → J.E.Dg × J.E.Out s}
  {lead : J.E.H} {k k' : ℕ} {hid : J.E.Table} {u : Top J} {T₀ : Tb J.E} {v : J.E.View} {e : J.E.Replies} {rid : J.E.Dg}
  {A : Mat} (M : Meets x A C k k') {o : G.H → J.E.Sent}

variable (C x ν src lead hid rid) in
/-- The view is a last one on replies of honest code, and all honest preparers have passed on it. -/
def Over (v : J.E.View) (st : J.State) : Prop := v.len = (program x.y).last ∧ v.rid = rid ∧
  ∀ j ∈ J.preparers x.y \ C, ∃ B, (st.party j).books = [B] ∧ B.rid = rid ∧
    B.out = some (((plan x ν src lead).live ν (J.holder j) v).result (hid.mix x.table) (J.holder j))
include M

/-- The points of all preparers on an output lie on one polynomial. -/
theorem passed_of {st : J.State} (h : Over C x ν src lead hid rid v st) (name) :
    Passed C x (fun j => ⟨name, 0, rid, x.y.r, some ((live ⟨program x.y, ν, src⟩ v).result x.table (J.holder j))⟩) st := by
  refine ⟨rid, v.now, fun j => ⟨rfl, _, rfl, rfl⟩, fun j hj => (h.2.2 j hj).imp fun B b => ⟨b.1, b.2.1, _, b.2.2, rfl⟩, fun c w t hw => ?_⟩
  let res (j : G.H) := ((plan x ν src lead).live ν (J.holder j) v).result (tab (plan x ν src lead) hid (J.holder j)) (J.holder j)
  have mine j (hj : j ∈ J.preparers x.y) : held C (fun j => (⟨name, 0, rid, x.y.r,
      some ((live ⟨program x.y, ν, src⟩ v).result x.table (J.holder j))⟩ : J.Book)) st j c w t =
      J.spread (fun s y => ((res j).held s y).elim 0 (·.point)) c w t := by
    unfold held points
    rw [hw]
    split_ifs with hc
    · simp only [res, tab_corrupt (M.corrupt.2 hc), ← live_eq]; rfl
    · obtain ⟨B, b, -, out⟩ := h.2.2 j (mem_sdiff.2 ⟨hj, hc⟩)
      simp only [res, tab_honest (mt M.corrupt.1 hc), b, List.getElem?_cons_zero, Option.bind_some, out]; rfl
  have zero (j : G.H) : (0 : G.P c) = (G.pts c).fill ((G.slots c).a t) G.plus.1 0 0 j := by simp [SeedEngine.Points.fill]
  cases ad : J.address c w with
  | none => exact ⟨0, 0, fun j hj => (mine j hj).trans (by rw [Setup.spread, ad]; exact zero j)⟩
  | some y =>
    cases out : (program x.y).out (ring c) (y, J.slot t) with
    | none =>
      refine ⟨0, 0, fun j hj => (mine j hj).trans ?_⟩
      rw [Setup.spread, ad, Option.elim_some, show (res j).held (ring c) (y, J.slot t) = none from by
        show ((program x.y).out (ring c) (y, J.slot t)).map _ = _
        rw [out]; rfl, Option.elim_none, ← zero j]
      cases c <;> exact map_zero _
    | some z =>
      have sh := (wire_shares (SeedEngine.Proof.Honest.spread (hid := hid) M.setup.design.setting
        (fits (ν := ν) (src := src) (lead := lead) M.setup M.session) ν v) (M.shape.outputs _ _ z out).1
        ((program x.y).replies v.seen)).1
      have slot : z.wire.slot = J.slot t := by
        rw [out_eq] at out
        obtain ⟨w', -, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 out).2
        rfl
      rw [slot, ← J.E.plus.2] at sh
      refine ⟨_, _, fun j hj => (mine j hj).trans (Eq.trans ?_ ((congrArg (J.into c)
        (sh.eq_fill ((J.E.kind (ring c)).isSlot _) (Set.subset_univ _) (j := J.holder j) trivial)).trans (into_fill M.setup c t _ _ j)))⟩
      rw [Setup.spread, ad, Option.elim_some]
      refine congrArg (J.into c) ?_
      show (((program x.y).out (ring c) (y, J.slot t)).map _).elim 0 _ = _
      rw [out]; rfl

/-- At the last view all honest preparers pass. -/
theorem verdicts_over {l : G.H} (last : v.len = (program x.y).last) (name : v.rid = rid) (al : Along (plan x ν src lead) hid v e)
    (hs : Glob (plan x ν src lead) hid T₀ u.2.2) (rd : Spoke C x ν src lead hid v e rid o u) :
    ∀ r ∈ (lawWith (OnEngine.top H C a s streams) (x.roundsBeside C l ⟨program x.y, ν, src⟩ 0 v o) u).support,
      r.1 = some v ∧ Over C x ν src lead hid rid v r.2.1 := by
  intro r hr
  obtain ⟨r, hr', rfl⟩ := mem_lawWith_map.1 hr
  have good : (program x.y).Good x.y.matching (profile x ν src lead) :=
    Prep.Proof.matched _ _ M.setup.design _ _ (shape' M.shape) M.separates
  have gap := gap_zero M.setup.design M.shape (follows_span (p := plan x ν src lead) M.shape al last)
  refine ⟨rfl, last, name, fun j hj => ?_⟩
  refine ((toAll_support (p := plan x ν src lead) (hid := hid) (T₀ := T₀) _ _
    (fun j l => Holding rid l.1 ∧ ∃ w, l.2.2.2 1 = .live { (plan x ν src lead).live ν (J.holder j) v with sent := w })
    (fun j _ l _ => ∃ B, l.1.books = [B] ∧ B.rid = rid ∧
      B.out = some (((plan x ν src lead).live ν (J.holder j) v).result (hid.mix x.table) (J.holder j))) (fun _ _ _ _ _ _ => id)
    (fun j hj u hs ⟨w, m, hu⟩ r hr => ?_) hs (fun j hj => ⟨rd.1 j hj, ((rd.2 _).2 (M.honest.2 hj)).imp fun _ h => h.1⟩)
    r hr').2 j).1 hj
  obtain ⟨K, eq, hK⟩ := host_verdicts (H := H) (C := C) (a := a) (s := s) (streams := streams) w (∑ i, (o i).toward (J.holder j))
  obtain ⟨z, hz, y, hy, rfl⟩ := put_engine eq hr
  have hu : u.2.2.1.runs (J.holder j) 1 = _ := hu
  have hon := M.honest (ν := ν) (src := src) (lead := lead).2 hj
  have zero := along_verdict (ν := ν) (o := byHolder o) M.setup.design.setting good (fits M.setup M.session) al last (fun _ => gap)
    hon.1 fun l => by
      have := (rd.2 l).1
      unfold Said at this
      rw [if_neg (show ¬ v.len < (plan x ν src lead).prog.last from last.not_lt)] at this
      split_ifs at this with ht
      · rw [this]; simp only [SeedEngine.Setting.Sent.toward, hon.1, true_and]
        rfl
      · rw [this, if_neg fun c => ht (M.shape.preparers.1 c.1)]; rfl
  rw [tab_honest hon.2, ← hs.table (P := program x.y), ← J.holder.sum_comp] at zero
  simp only [byHolder_holder] at zero
  simp only [SeedEngine.Setting.engine, hu] at hz
  rw [if_pos ⟨last, fun p c => (nomatch (no_target x.y p).symm.trans c), fun c _ => zero c⟩] at hz
  obtain rfl := mem_lawWith_pure.1 hz
  obtain ⟨z, hz, hy⟩ := mem_engine hy
  obtain rfl := mem_lawWith_pure.1 hz
  simp only [put_self, Run.result] at hy
  obtain ⟨b, q, B, eK, books, named, out⟩ := hK (some _)
  rw [eK] at hy
  obtain rfl := mem_lawWith_pure.1 hy
  refine ⟨⟨hs.hid, hs.known, hs.store, .refl _⟩, ⟨B, by simpa only [here, put_party] using books, named, out.trans ?_⟩,
    fun l ne => here_ne ne fun i ne => Prod.ext rfl (Prod.ext rfl (put_ne _ ne _ _))⟩
  rw [hs.table]; rfl

theorem beside_rounds_le {l : G.H} (φ : Option J.E.View × Top J → ℝ≥0∞) (h1 : ∀ r, φ r ≤ 1)
    (h0 : ∀ v u, Over C x ν src lead hid rid v u.1 → φ (some v, u) = 0) (n : ℕ)
    (len : v.len + n = (program x.y).last) (name : v.rid = rid) (al : Along (plan x ν src lead) hid v e)
    (hs : Glob (plan x ν src lead) hid u.2.2.2 u.2.2) (rd : Spoke C x ν src lead hid v e rid o u)
    (new : ∀ r g e, v.len < r → u.2.2.2 (.chain r g e) = none) :
    mean (lawWith (OnEngine.top H C a s streams) (x.roundsBeside C l ⟨program x.y, ν, src⟩ n v o) u) φ ≤
      SeedEngine.Proof.Honest.left (program x.y) v.len := by
  induction n generalizing v o e u with
  | zero =>
    refine mean_le _ fun r hr => ?_
    obtain ⟨e₁, done⟩ := verdicts_over M len name al hs rd r hr
    rw [show r = (some v, r.2) from Prod.ext e₁ rfl, h0 v r.2 done]
    exact zero_le
  | succ n ih =>
    have lt : v.len < (program x.y).last := by omega
    have ok := M.setup.design.setting
    have ft := fits (ν := ν) (src := src) (lead := lead) M.setup M.session
    obtain ⟨z, hz, tz⟩ := rd.2.coins lt
    set m := (program x.y).keep (v.len + 1) (sums (plan x ν src lead) v e (byHolder o)) with hm
    have adv (j : G.H) : advance call J.X (program x.y) (J.holder j) v (o j).msg (x.write (v.len + 1) m) =
        call (Hash.chain (v.len + 1) v.now (x.write (v.len + 1) m)) >>= SeedEngine.Proof.Honest.tail (program x.y) (J.holder j) v m :=
      advance_eq (M.session.read _ _ (Nat.le_add_left ..) lt (keep_keep ..)) (keep_keep ..) fun y a b =>
        (lists_stand (p := plan x ν src lead) M.shape hz a b).trans (by rw [byHolder_holder])
    have free := new (v.len + 1) v.now (x.write (v.len + 1) m) (Nat.lt_succ_self _)
    rw [Session.roundsBeside, ← M.sums (ν := ν) (src := src) (lead := lead) (v := v) (e := e), ← hm]
    refine (mean_lawWith_seq _ _ _ _ _).le.trans ?_
    rw [law_hashing, mean_map, adv, mean_lawWith_call_seq, show orc J.E _ _ = _ from ro_none _ free, mean_map]
    refine le_trans (mean_mono _ (g' := fun b : J.E.Dg × J.E.Coins × J.E.Tail =>
      ind (Hits (program x.y) (v.len + 1) ((program x.y).coins (v.len + 1) b.2)) +
      SeedEngine.Proof.Honest.left (program x.y) (v.len + 1)) fun b hb => ?_) ((mean_add_const _ _ _).le.trans (mean_hits M.shape.fair _))
    by_cases hit : Hits (program x.y) (v.len + 1) ((program x.y).coins (v.len + 1) b.2)
    · rw [ind_pos hit]
      exact (mean_le_one _ fun _ => mean_le_one _ h1).trans le_self_add
    refine le_trans (mean_le _ fun y hy => ?_) le_add_self
    obtain ⟨ky, ex, z', tz', ey⟩ := tail_support _ _ _ _ _ y hy
    have gy : SeedEngine.Proof.Game.Grows u.2.2.2 y.2 := (grows_update fun _ c => by rw [free] at c; cases c).trans ky.1
    rw [if_neg fun c => c.elim (fun c => c.2 trivial) fun c => hit c.2] at ey
    set v' : J.E.View := ⟨v.rid, v.steps ++ [(⟨m, (program x.y).coins (v.len + 1) b.2, ex, z'⟩, b.1)]⟩ with hv'
    have len' : v'.len = v.len + 1 := len_snoc ..
    have mem (j : J.E.H) : y ∈ (lawWith (orc J.E) (call (Hash.chain (v.len + 1) v.now (x.write (v.len + 1) m)) >>=
        SeedEngine.Proof.Honest.tail (program x.y) j v m) u.2.2.2).support := by
      rw [lawWith_call_seq, show orc J.E _ _ = _ from ro_none _ free, PMF.bind_map]
      exact (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, by rw [comp_apply, tail_eq hit j (J.holder l)]; exact hy⟩
    dsimp only
    rw [ey]
    refine (mean_lawWith_seq _ _ _ _ _).le.trans (mean_le _ fun r hr' => ?_)
    obtain ⟨g', rd'⟩ := sendAll_support (T₀ := y.2) (v := v') (e := more (plan x ν src lead) v e (byHolder o)) (hid := hid)
      (u := (u.1, u.2.1, u.2.2.1, y.2)) (rid := rid) M _
      (fun j l => Keeping (plan x ν src lead) ν v (J.holder j) (o j) (l.2.2 1))
      (fun j hj u' hs' w ⟨w', hu, eu⟩ => by
        obtain ⟨K, eq, hK⟩ := host_round (H := H) (C := C) (a := a) (s := s) (streams := streams) w.waits (x.write (v.len + 1) m)
        refine ⟨_, K, eq, fun z hz => ?_⟩
        have hu' : u'.2.2.1.runs (J.holder j) 1 = .live { (plan x ν src lead).live ν (J.holder j) v with sent := (o j).msg } := eu lt ▸ hu
        simp only [SeedEngine.Setting.engine, hu'] at hz
        rw [if_pos (show ((plan x ν src lead).live ν (J.holder j) v).view.len <
          ((plan x ν src lead).live ν (J.holder j) v).req.prog.last from lt)] at hz
        obtain ⟨x1, h1, hz⟩ := mem_lawWith_seq.1 hz
        have := replay (noDraw_bind (c := call _) (fun _ => trivial) (tail_noDraw _ _ _ _)) (mem (J.holder j)) hs'.keeps.1
        rw [← adv j, ey] at this
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 (this ▸ h1)
        obtain ⟨r, hr, hz⟩ := mem_lawWith_seq.1 hz
        obtain rfl := mem_lawWith_pure.1 hz
        exact ⟨(o j).msg, u'.2.2.1.joined, r, hr, hK _, rfl, rfl⟩)
      ⟨hs.hid, hs.known, hs.store, .refl _⟩ (fun j hj => ⟨rd.1 j hj, byHolder_holder (o := o) j ▸ (rd.2 _).2 (M.honest.2 hj)⟩) r hr'
    refine (ih (v := v') (by omega) name (along_step ok (shape' M.shape) ft al hz _ ex (fun e4 j hj => ?_) b.1) g'.now rd'
      fun k g e lt' => ?_).trans (by rw [len'])
    · have ht := M.shape.preparers.1 (M.shape.dealers j hj).1
      obtain ⟨d, w⟩ := tz j ht e4 hj
      obtain ⟨d', w'⟩ := tz' e4 j hj
      refine (w'.unique (w.mono gy) fun i hi => ?_).2
      unfold SeedEngine.Setting.Msg.part
      split_ifs with hd
      · exact lists_stand (p := plan x ν src lead) M.shape hz (by
          simp only [Program.when, show j ∈ (plan x ν src lead).prog.dealers from hj,
            show i < SeedEngine.parts ((plan x ν src lead).prog.layers j) from hi, and_self, if_true, e4]) rfl
      · rfl
    · rw [g'.keeps.2, ky.2]
      exact (update_of_ne (fun c => by cases c; omega) _ _).trans (new _ _ _ (by omega))
end ExactSeeds.SlotBatch.Joined.Proof.Aside

import Refine.Nunatak.Proof.Whole.Inv
/-! # Runs of one name: they are unique by role, and two honest ones open the same values -/
noncomputable section
namespace Refine.Nunatak.Whole
open Common _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Plan Request Sid B32 Body toCap)
open _root_.Nunatak.Engine.Inputs (halvesOf)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire

theorem role_apply (c : Corruption) (ρ : Roles) : ρ (c.role ρ) = c.party := by simp [Corruption.role]
theorem honest_at {c : Corruption} {ρ : Roles} {k : Role} : Code.Honest c (ρ k) ↔ ¬ c.At ρ k := by
  unfold Code.Honest Corruption.At
  refine not_congr (and_congr_right fun _ => ⟨fun e => ρ.injective ((role_apply c ρ).trans e), fun e => ?_⟩)
  rw [← e, role_apply]
variable {Y : Scene} {z : Z} {r r' : ERun} {rq rq' : Request} {sid : Sid}
theorem request_plan (h : r.request = some rq) : rq.plan = r.plan := by
  unfold Nunatak.Engine.Run.request at h
  obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.1 h
  split <;> rfl
theorem request_own (h : r.request = some rq) : r.own = if r.me = 0 then rq.n₁ else rq.n₂ := by
  unfold Nunatak.Engine.Run.request at h
  obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.1 h
  split <;> rfl
theorem Runs.request (R : Runs Y z) (hr : r ∈ z.runs) (s : r.sid = some sid) (n : (rq, sid) ∈ z.names) :
    r.request = some rq := by
  obtain ⟨q, hq, m⟩ := R.named r hr sid s
  rw [hq, show q = rq from R.names.2 _ m _ n rfl]
theorem Runs.name (R : Runs Y z) (hr : r ∈ z.runs) (s : r.sid = some sid) (q : r.request = some rq) : (rq, sid) ∈ z.names := by
  obtain ⟨q', hq, m⟩ := R.named r hr sid s
  rwa [show q' = rq from Option.some.inj (hq.symm.trans q)] at m
/-- One run for each name and role. -/
theorem Runs.unique (R : Runs Y z) (hr : r ∈ z.runs) (hr' : r' ∈ z.runs) (s : r.sid = some sid) (s' : r'.sid = some sid)
    (e : r.me = r'.me) : r = r' := by
  obtain ⟨q, hq, m⟩ := R.named r hr sid s
  have hq' := R.request hr' s' m
  exact List.inj_on_of_nodup_map R.own hr hr' (by rw [request_own hq, request_own hq', e])
/-- One run for each name and party. -/
theorem Runs.unique_party (R : Runs Y z) (hr : r ∈ z.runs) (hr' : r' ∈ z.runs) (s : r.sid = some sid) (s' : r'.sid = some sid)
    (e : r.party = r'.party) : r = r' := by
  obtain ⟨q, hq, m⟩ := R.named r hr sid s
  have hq' := R.request hr' s' m
  refine R.unique hr hr' s s' (signer_unique (ρ := q.plan.roles) (p := r.party) ?_ ?_)
  · rw [request_plan hq]; exact (R.honest r hr).1.symm
  · rw [request_plan hq', e]; exact (R.honest r' hr').1.symm
theorem Runs.index (R : Runs Y z) {a b : ℕ} (ha : z.runs[a]? = some r) (hb : z.runs[b]? = some r) : a = b := by
  obtain ⟨la, ea⟩ := List.getElem?_eq_some_iff.1 ha
  obtain ⟨lb, eb⟩ := List.getElem?_eq_some_iff.1 hb
  exact (List.Nodup.getElem_inj_iff (R.own.of_map _)).1 (ea.trans eb.symm)
theorem halves_prefix {a b : List (Body gfField)} (h : a <+: b) (l : (b.flatMap (·.halves)).length ≤ (a.flatMap (·.halves)).length) :
    a.flatMap (·.halves) = b.flatMap (·.halves) := by
  obtain ⟨c, rfl⟩ := h
  rw [List.flatMap_append, List.length_append] at l
  rw [List.flatMap_append, List.eq_nil_of_length_eq_zero (l := c.flatMap (·.halves)) (by omega), List.append_nil]
theorem ended_prefix {a b : List (Body gfField)} (h : a <+: b) (e : Ended a) : Ended b := by
  obtain ⟨c, rfl⟩ := h
  unfold Ended at *
  rw [List.filterMap_append]; exact fun x => e (List.append_eq_nil_iff.1 x).1
/-- The values opened read the plan and the sums of the halves alone. -/
theorem opens_congr {I I' : In} {st st' : St} (p : I.rq.plan = I'.rq.plan)
    (h : halvesOf st true = halvesOf st' true ∧ halvesOf st false = halvesOf st' false ∨
      halvesOf st true = halvesOf st' false ∧ halvesOf st false = halvesOf st' true) :
    I.gFresh st = I'.gFresh st' ∧ I.w1Hat st = I'.w1Hat st' := by
  have o : Nunatak.Engine.Inputs.opened st = Nunatak.Engine.Inputs.opened st' := by
    funext a k c
    unfold Nunatak.Engine.Inputs.opened
    rcases h with h | h <;> rw [h.1, h.2]
    exact add_comm _ _
  have w : I.openedOn st = I'.openedOn st' := by
    funext s k c q
    unfold Nunatak.Engine.Inputs.openedOn
    rw [o]
    cases s <;> simp only [Nunatak.Engine.Inputs.openingOf, Nunatak.Engine.Inputs.nonceOpenings, p]
  constructor <;> funext k c
  · unfold Nunatak.Engine.Inputs.gFresh; rw [w]
  · unfold Nunatak.Engine.Inputs.w1Hat; rw [w]
theorem full_of {S I P x} (A : SignerAt S I P r.st x) (p : I.rq.plan = r.plan) : Full r := by
  have t : I.total = totalOf r.plan := by rw [← p]; rfl
  obtain ⟨-, -, a, -, b⟩ := A.adding.counts
  obtain ⟨-, -, -, -, -, c, -, d, -⟩ := A.proving.counts
  refine ⟨t ▸ b, t ▸ a.trans b, fun e => ?_⟩
  have := (A.linked.flags.2.2.2 e).2.1
  have := d (by omega)
  omega
/-- A run that has sent its end takes and sends no more halves. -/
theorem halves_stay {st' : St} (F : Full r) (F' : Full { r with st := st' }) (e : Ended r.st.mine) (a : r.st.mine <+: st'.mine)
    (b : r.st.theirs <+: st'.theirs) : halvesOf r.st true = halvesOf st' true ∧ halvesOf r.st false = halvesOf st' false := by
  obtain ⟨x, y⟩ := F.2.2 e
  exact ⟨halves_prefix a (le_trans F'.1 x.ge), halves_prefix b (le_trans F'.2.1 y.ge)⟩
theorem Agrees.grow {M : Names} {st : MState} {st' : St} {d : Bool} (A : Agrees Y M st r rq sid) (F : Full r)
    (F' : Full { r with st := st' }) (part : st'.part = r.st.part) (a : r.st.mine <+: st'.mine) (b : r.st.theirs <+: st'.theirs) :
    Agrees Y M st { r with st := st', done := d } rq sid := by
  obtain ⟨g, w⟩ := opens_congr (I := Y.inputs r rq sid) (I' := Y.inputs { r with st := st', done := d } rq sid) rfl
    (.inl (halves_stay F F' A.ended a b))
  exact ⟨ended_prefix a A.ended, part ▸ A.tags, fun j hj n hn => g ▸ A.rounding j hj n hn, fun t ht x hx => w ▸ A.masked t ht x hx⟩
/-- Two honest runs of one name that have sent their ends open the same values. -/
theorem Runs.opens (R : Runs Y z) (full : ∀ r ∈ z.runs, Full r) (hr : r ∈ z.runs) (hr' : r' ∈ z.runs) (s : r.sid = some sid)
    (s' : r'.sid = some sid) (n : (rq, sid) ∈ z.names) (e : Ended r.st.mine) (e' : Ended r'.st.mine) :
    (Y.inputs r rq sid).gFresh r.st = (Y.inputs r' rq sid).gFresh r'.st ∧
      (Y.inputs r rq sid).w1Hat r.st = (Y.inputs r' rq sid).w1Hat r'.st := by
  by_cases m : r.me = r'.me
  · rw [R.unique hr hr' s s' m]; exact ⟨rfl, rfl⟩
  have p := request_plan (R.request hr s n)
  have p' := request_plan (R.request hr' s' n)
  have m₁ : r'.me = 1 - r.me := by revert m; generalize r.me = a; generalize r'.me = b; revert a b; decide
  have m₂ : r.me = 1 - r'.me := by revert m; generalize r.me = a; generalize r'.me = b; revert a b; decide
  have side {a b : ERun} (ha : a ∈ z.runs) (hb : b ∈ z.runs) (sa : a.sid = some sid) (sb : b.sid = some sid)
      (pa : rq.plan = a.plan) (pb : rq.plan = b.plan) (mb : b.me = 1 - a.me) (ea : Ended a.st.mine) :
      halvesOf a.st false = halvesOf b.st true := by
    obtain ⟨-, y⟩ := (full a ha).2.2 ea
    have ne : a.st.theirs ≠ [] := by
      intro o
      simp [theirsN, halvesOf, o, totalOf] at y
    have hon : ¬ Y.c.At a.plan.roles (roleOf (1 - a.me)) := by
      intro c
      obtain ⟨u, v, -⟩ := R.honest b hb
      refine v ⟨c.1, ?_⟩
      rw [u, mb, ← pb, pa, ← c.2]; exact (role_apply _ _).symm
    obtain ⟨b', hb', s₁, m', -, pre⟩ := R.faithful a ha sid sa hon ne
    obtain rfl := R.unique hb' hb s₁ sb (m'.trans mb.symm)
    refine halves_prefix pre (le_trans (full b' hb).1 ?_)
    rw [← pb, pa]; exact y.ge
  exact opens_congr rfl (.inr ⟨(side hr' hr s' s p' p m₂ e').symm, side hr hr' s s' p p' m₁ e⟩)

end Refine.Nunatak.Whole

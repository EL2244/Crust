import ExactSeeds.Shares.Proof.SpeaksSound
/-! The two games send one message, and neither host sees a foul. -/
noncomputable section
namespace ExactSeeds.Shares.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt Reach Going Passed HasSent Has)
variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {st st₀ : X.St} {L : BoxLog X.G} {x : X.G.Log} {W : VaultLog X.G}
  {i j : X.G.H} {n a a' : ℕ} {u u' u₀ v : X.G.Sight} {y : X.G.Spot} {k : Check} {c : Rg}

theorem Ready.message (R : Ready μ p st₀ L x W i n v) {τ : X.G.Msg} (h : TrueAt μ p x i v τ) (d : X.G.Msg) (d' : X.G.H → X.G.Ver) :
    L.message X.C v.g i (X.frame v) (X.own μ p.m p.st v i) d d' = (forms X.C X.A X.t p.m x v i τ d d').1 := by
  have ft := R.order.fits
  refine Prod.ext (funext fun a => funext fun y => ?_) (funext fun l => funext fun c => ?_)
  · show (if i ∈ v.senders X.t a y then
        if Others X.C (v.senders X.t a y) i (L.sent v.g) then
          (X.own μ p.m p.st v i).t a y + L.total X.C v.g (v.senders X.t a y) i fun s => s.1.t a y - s.2.1 a y
        else d a y
      else 0) =
      if x.Ends X.C X.t v i a y then
        τ a y + offset X.C X.A X.t p.m v a y - ∑ l ∈ (v.senders X.t a y \ X.C).erase i, ((x.sent v.g l).map (·.1 a y)).getD 0
      else if i ∈ v.senders X.t a y then d a y else 0
    by_cases hs : i ∈ v.senders X.t a y
    · by_cases ho : Others X.C (v.senders X.t a y) i (x.sent v.g)
      · have e : x.Ends X.C X.t v i a y := ⟨hs, ho⟩
        rw [if_pos hs, if_pos (R.others_box.2 ho), if_pos e, h a y e,
          ← sum_terms (Leads.grown R.order.leads) ft.1 (holds_of_mem hs),
          ← add_sum_erase _ _ (mem_sdiff.2 ⟨hs, R.order.honest⟩), add_sub_assoc, ← sum_sub_distrib]
        refine congrArg _ (sum_congr rfl fun l hl => ?_)
        obtain ⟨s, hl⟩ := R.tied.entries R.order.leads ho l hl
        rw [← R.tied.sent, hl]
        rfl
      · rw [if_pos hs, if_neg fun k => ho (R.others_box.1 k), if_neg fun k : x.Ends X.C X.t v i a y => ho k.2, if_pos hs]
    · rw [if_neg hs, if_neg fun k : x.Ends X.C X.t v i a y => hs k.1, if_neg hs]
  · show (if l ∈ v.req.O.erase i ∧ v.Tests X.t c then
        if l ∈ X.C ∧ Others X.C v.req.O i (L.sent v.g) ∧ L.Cancels X.C v.g i (X.frame v) (X.own μ p.m p.st v i) c then
          (X.own μ p.m p.st v i).b l c + L.total X.C v.g v.req.O i fun s => s.1.b l c - s.2.2 l c
        else d' l c
      else 0) =
      if l ∈ v.req.O.erase i ∧ v.Tests X.t c then
        if l ∈ X.C ∧ Others X.C v.req.O i (x.sent v.g) ∧ x.Sound X.t v c then
          offsetTo X.C X.A X.t p.m v l c - x.toward X.C v l i c
        else d' l c
      else 0
    by_cases hs : l ∈ v.req.O.erase i ∧ v.Tests X.t c
    · rw [if_pos hs, if_pos hs]
      by_cases ho : l ∈ X.C ∧ Others X.C v.req.O i (x.sent v.g) ∧ x.Sound X.t v c
      · have k := R.cancels ho.2.1 hs.2
        rw [if_pos ho, if_pos ⟨ho.1, R.others_box.2 ho.2.1, k.1.2 ho.2.2⟩, k.2 ho.2.2]
      · rw [if_neg ho, if_neg fun k => ho ⟨k.1, R.others_box.1 k.2.1, (R.cancels (R.others_box.1 k.2.1) hs.2).1.1 k.2.2⟩]
    · rw [if_neg hs, if_neg hs]
/-- An entry of the log of pads belongs to a view of the table. -/
theorem Ready.entry (R : Ready μ p st₀ L x W i n v) {g l s} (h : L.sent g l = some s) :
    ∃ u, p.Leads u ∧ u.g = g ∧ p.said g l ∧ s.1 = X.frame u := by
  have sd : p.said g l := (R.said _ _).2 (by rw [← R.tied.sent, h]; simp)
  obtain ⟨u, lu, rfl, -⟩ := R.order.said _ _ sd
  exact ⟨u, lu, rfl, sd, (R.tied.data u l s lu h).1⟩
theorem Ready.fair_box (R : Ready μ p st₀ L x W i n v) : ¬ L.Fouls X.C (.send v.g i (X.frame v) (X.own μ p.m p.st v i)) := by
  have o := R.order
  rintro (k | k | ⟨l, s, hl, k⟩ | ⟨ho, ⟨c, k, a, q, -⟩, g, l, s, ne, hl, lab, ⟨c', rings⟩, all⟩)
  · exact o.silent ((R.said _ _).2 (by rw [← R.tied.sent]; simpa using k))
  · exact k o.fits.2
  · exact k (R.tied.data v l s o.leads hl).1
  · obtain ⟨u, lu, rfl, sd, e⟩ := R.entry hl
    rw [e] at lab rings all
    obtain ⟨k', a', q', -⟩ := rings
    have wu : p.Whole u := ⟨lu, (o.fit lu sd).1.1, fun j hj => (R.said _ _).2 (by rw [← R.tied.sent]; simpa using all j hj)⟩
    have wv : (p.after i n v p.st).Whole v := R.whole.1 (R.others_box.1 ho)
    have gu := Leads.grown lu
    have gv := Leads.grown o.leads
    have la := (gv.check_lt q).1.1
    have la' := (gu.check_lt q').1.1
    simp only [frame, q, q', Option.map_some, Option.getD_some, Prod.mk.injEq] at lab
    obtain ⟨rfl, path | path⟩ := o.after'.chain wu.after wv la' la (tag_inj o.tidy lu o.leads la' la lab.1)
    · exact ne (congrArg _ (check_once gu (path_after path) q' q lab.2))
    · exact ne (congrArg _ (check_once gv (path_after path) q q' lab.2.symm).symm)
theorem Ready.fair_vault (R : Ready μ p st₀ L x W i n v) (st : X.St) : ¬ (W.note (X.showing ⟨p.m, v, opens x v i⟩ st)).foul := by
  have o := R.order
  have gv := Leads.grown o.leads
  rintro (k | ⟨a, y, s, k | k | ⟨a', ne, e, s'⟩⟩)
  · exact R.tied.fair.2 k
  · obtain ⟨u, b, du, e⟩ := R.tied.vault _ _ k
    have dv : (p.after i n v p.st).Done v a y := R.done s.1
    have nm := tag_inj o.tidy du.1 o.leads ((Leads.grown du.1).holds_lt du.2.1).1 (gv.holds_lt dv.2.1).1 e
    obtain ⟨rfl, rfl⟩ := o.after'.done_once du.after dv nm (by rintro j z rfl; exact s.2)
    exact R.not_done s.1.1 du
  · exact k (hides p.m _ st gv (holds_of_mem s.1.1) s.2)
  · have l := (gv.holds_lt (holds_of_mem s.1.1)).1
    have l' := (gv.holds_lt (holds_of_mem s'.1.1)).1
    exact ne (Fin.ext (Leads.name_inj o.leads l' l (tag_inj o.tidy o.leads o.leads l' l e)))
end ExactSeeds.Shares.Proof.Setup

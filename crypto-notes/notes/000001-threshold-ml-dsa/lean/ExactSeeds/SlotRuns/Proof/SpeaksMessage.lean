import ExactSeeds.SlotRuns.Proof.SpeaksSound
import ExactSeeds.SlotRuns.Proof.SpeaksTiedCore
import ExactSeeds.SlotRuns.Proof.BoxPacket
/-! The two games send one message, and neither host sees a foul. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt Reach Going Passed HasSent Has)
open SeedEngine (lagrange)
variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {st st₀ : X.St} {L : BoxLog X.G} {x : X.G.Log} {W : VaultLog X.G}
  {i j : X.G.H} {n a a' : ℕ} {u u' u₀ v : X.G.Sight} {y : X.G.Spot} {k : Check} {c : Rg}

section Message
variable (R : Ready μ p st₀ L x W i n v) {τ : X.G.Msg} (h : TrueAt μ p x i v τ) (d : X.G.Msg) (d' : X.G.H → X.G.Ver) (d'' : X.G.Packet)
include R h
/-- The values at places under pads. -/
theorem Ready.message_round (a : Fin X.G.most) (y : X.G.Spot) :
    (L.message X.C v.g i (X.frame v) (X.own μ p.m p.st v i) d d' d'').1 a y = (forms X.C X.A X.t p.m x v i τ d d' d'').1.1 a y := by
  show (if i ∈ (X.frame v).S a y then
      if Others X.C ((X.frame v).S a y) i (L.sent v.g) then
        (X.own μ p.m p.st v i).t a y + L.total X.C v.g ((X.frame v).S a y) i fun s => s.1.t a y - s.2.1 a y
      else d a y
    else 0) =
    if i ∈ v.senders X.t a y ∧ ¬ y.Packed then
      if x.Ends X.C X.t v i a y then
        τ a y + offset X.C X.A X.t p.m v a y - ∑ l ∈ (v.senders X.t a y \ X.C).erase i, ((x.sent v.g l).map (·.1 a y)).getD 0
      else d a y
    else 0
  by_cases w : y.Packed
  · rw [show (X.frame v).S a y = ∅ from if_pos w, if_neg (notMem_empty i), if_neg fun k => k.2 w]
  rw [show (X.frame v).S a y = v.senders X.t a y from if_neg w]
  by_cases hs : i ∈ v.senders X.t a y
  · rw [if_pos hs, if_pos (And.intro hs w)]
    by_cases ho : Others X.C (v.senders X.t a y) i (x.sent v.g)
    · have e : x.Ends X.C X.t v i a y := ⟨hs, (if_neg w).mpr ho⟩
      rw [if_pos (R.others_box.2 ho), if_pos e, h a y e, ← sum_terms (Leads.grown R.order.leads) R.order.fits.1 (holds_of_mem hs) w,
        ← add_sum_erase _ _ (mem_sdiff.2 ⟨hs, R.order.honest⟩), add_sub_assoc, ← sum_sub_distrib]
      refine congrArg _ (sum_congr rfl fun l hl => ?_)
      obtain ⟨s, hl⟩ := R.tied.entries R.order.leads ho l hl
      rw [← R.tied.sent, hl]
      rfl
    · rw [if_neg fun k => ho (R.others_box.1 k), if_neg fun k : x.Ends X.C X.t v i a y => ho (ends_all k w)]
  · rw [if_neg hs, if_neg fun k => hs k.1]
omit h in
/-- The values of Verdict. -/
theorem Ready.message_verdict (l : X.G.H) (c : Rg) :
    (L.message X.C v.g i (X.frame v) (X.own μ p.m p.st v i) d d' d'').2.1 l c = (forms X.C X.A X.t p.m x v i τ d d' d'').1.2.1 l c := by
  show (if l ∈ v.req.O.erase i ∧ v.Tests X.t c then
      if l ∈ X.C ∧ Others X.C v.req.O i (L.sent v.g) ∧ L.Cancels X.C v.g i (X.frame v) (X.own μ p.m p.st v i) c then
        (X.own μ p.m p.st v i).b l c + L.total X.C v.g v.req.O i fun s => s.1.b l c - s.2.2.1 l c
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
/-- From the completing message on, the new record holds the true replies of all places of a bundle. -/
theorem Ready.joined_record (c : Rg) (b : Fin X.G.room) (w : ¬ #(x.earlier X.C v) + X.G.kappa < #(v.req.O \ X.C)) (s : X.G.Sl) :
    v.joined X.t c b (fun a y => X.G.up c ((forms X.C X.A X.t p.m x v i τ d d' d'').2.record (v.seen a).name (.plain c y))) s =
      v.joined X.t c b (fun a y => X.G.up c ((X.vals μ p.m p.st).truth (v.seen a) v.one (.plain c y))) s := by
  refine sum_congr rfl fun z hz => ?_
  have k := (mem_filter.1 (mem_filter.1 (mem_filter.1 hz).1).1).2
  simp only [R.record_after R.order.after' h (R.done_packed (y := .plain c z.2) k.1 k.2 w)]
/-- The points for bundles. -/
theorem Ready.message_points (c : Rg) (b : Fin X.G.room) :
    (L.message X.C v.g i (X.frame v) (X.own μ p.m p.st v i) d d' d'').2.2 c b = (forms X.C X.A X.t p.m x v i τ d d' d'').1.2.2 c b := by
  show (if i ∈ v.req.O ∧ (X.frame v).B c b then
      if #(L.earlier X.C v.g v.req.O) + X.G.kappa < #(v.req.O \ X.C) then d'' c b else
        (X.own μ p.m p.st v i).p c b + lagrange (Sum.elim (X.G.slots c).a (X.G.pts c).x)
          (univ.disjSum (v.req.O ∩ X.C ∪ L.earlier X.C v.g v.req.O))
          (Sum.elim 0 fun l => if l ∈ X.C then 0 else ((L.sent v.g l).map fun y => y.2.2.2.2 c b - y.2.1.p c b).getD 0) ((X.G.pts c).x i)
    else 0) =
    if i ∈ v.req.O ∧ (v.bundle X.t c b).Nonempty then
      if #(x.earlier X.C v) + X.G.kappa < #(v.req.O \ X.C) then d'' c b else
        lagrange (Sum.elim (X.G.slots c).a (X.G.pts c).x) (univ.disjSum (v.req.O ∩ X.C ∪ x.earlier X.C v))
          (Sum.elim (v.joined X.t c b fun a y => X.G.up c ((forms X.C X.A X.t p.m x v i τ d d' d'').2.record (v.seen a).name (.plain c y)))
            fun l => if l ∈ X.C then packet X.A X.t (p.m.named l) p.m.streams v l c b else ((x.sent v.g l).map (·.2.2 c b)).getD 0)
          ((X.G.pts c).x i)
    else 0
  rw [R.earlier_box]
  by_cases hs : i ∈ v.req.O ∧ (v.bundle X.t c b).Nonempty
  swap
  · exact (if_neg hs).trans (if_neg hs).symm
  refine (if_pos hs).trans (Eq.trans ?_ (if_pos hs).symm)
  by_cases w : #(x.earlier X.C v) + X.G.kappa < #(v.req.O \ X.C)
  · rw [if_pos w, if_pos w]
  rw [if_neg w, if_neg w]
  obtain ⟨g, deg, onS, at_⟩ := packet_poly (μ := μ) (m := p.m) (st := p.st) (Leads.grown R.order.leads) R.order.fits.1 hs.2
  have sub : x.earlier X.C v ⊆ v.req.O \ X.C := filter_subset _ _
  have own : (X.own μ p.m p.st v i).p c b = g.eval ((X.G.pts c).x i) := by rw [at_ i hs.1, if_neg R.order.honest]
  rw [own, ← lagrange_online (X.G.slots c) sub w deg (fun _ => rfl) (fun _ _ => rfl), ← lagrange_add]
  refine lagrange_congr _ ?_ _
  rintro (s | l) hl
  · simp only [Sum.elim_inl, Pi.zero_apply, add_zero]
    rw [onS, R.joined_record h d d' d'' c b w]
  · simp only [Sum.elim_inr]
    rcases mem_union.1 (inr_mem_disjSum.1 hl) with k | k
    · rw [at_ l (mem_inter.1 k).1, if_pos (mem_inter.1 k).2, if_pos (mem_inter.1 k).2, if_pos (mem_inter.1 k).2, add_zero]
    · have c' := (mem_sdiff.1 (sub k)).2
      have ne := (mem_filter.1 k).2
      rw [← R.tied.sent] at ne
      obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 (show L.sent v.g l ≠ none from fun e => ne (by rw [e]; rfl))
      rw [at_ l (mem_sdiff.1 (sub k)).1, if_neg c', if_neg c', if_neg c', ← R.tied.sent, e, ← (R.tied.data v l z R.order.leads e).2]
      exact add_sub_cancel _ _
theorem Ready.message :
    L.message X.C v.g i (X.frame v) (X.own μ p.m p.st v i) d d' d'' = (forms X.C X.A X.t p.m x v i τ d d' d'').1 :=
  Prod.ext (funext₂ (R.message_round h d d' d''))
    (Prod.ext (funext₂ (R.message_verdict d d' d'')) (funext₂ (R.message_points h d d' d'')))
end Message
/-- An entry of the log of pads belongs to a view of the table. -/
theorem Ready.entry (R : Ready μ p st₀ L x W i n v) {g l s} (h : L.sent g l = some s) :
    ∃ u, p.Leads u ∧ u.g = g ∧ p.said g l ∧ s.1 = X.frame u := by
  have sd : p.said g l := (R.said _ _).2 (by rw [← R.tied.sent, h]; simp)
  obtain ⟨u, lu, rfl, -⟩ := R.order.said _ _ sd
  exact ⟨u, lu, rfl, sd, (R.tied.data u l s lu h).1⟩
theorem Ready.fair_box (R : Ready μ p st₀ L x W i n v) : ¬ L.Fouls X.C (.send v.g i (X.frame v) (X.own μ p.m p.st v i)) := by
  have o := R.order
  rintro (k | k | ⟨l, s, hl, k⟩ | ⟨ho, ⟨c, k, a, q, -⟩, g, l, s, ne, hl, lab, ⟨c', rings⟩, all⟩ | ⟨⟨c, b, w⟩, k⟩)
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
  · have sp := spare_of_bundle (u := v) w
    exact k ⟨sp, o.fits.1.1.trans sp.all⟩
theorem Ready.fair_vault (R : Ready μ p st₀ L x W i n v) (st : X.St) : ¬ (W.note (X.showing ⟨p.m, v, opens x v i⟩ st)).foul := by
  have o := R.order
  have gv := Leads.grown o.leads
  rintro (k | ⟨a, y, s, k | k | ⟨a', ne, e, s'⟩⟩)
  · exact R.tied.fair.2 k
  · obtain ⟨u, b, du, e⟩ := R.tied.vault _ _ k
    have dv : (p.after i n v p.st).Done v a y := R.done s.1
    have nm := tag_inj o.tidy du.1 o.leads ((Leads.grown du.1).holds_lt du.2.1).1 (gv.holds_lt dv.2.1).1 e
    obtain ⟨rfl, rfl⟩ := o.after'.done_once du.after dv nm (by rintro j z rfl; exact s.2)
    exact R.not_done s.1 du
  · exact k (hides p.m _ st gv (holds_of_mem s.1.1) s.2)
  · have l := (gv.holds_lt (holds_of_mem s.1.1)).1
    have l' := (gv.holds_lt (holds_of_mem s'.1.1)).1
    exact ne (Fin.ext (Leads.name_inj o.leads l' l (tag_inj o.tidy o.leads o.leads l' l e)))
end ExactSeeds.SlotRuns.Proof.Setup

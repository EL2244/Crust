import Refine.Freshet.Proof.Carry.Echo.Decide
import Refine.Freshet.Proof.Carry.Echo.Open
/-! # Both echoes, and the openings -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals numbers)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
variable [Lock] {Y : Setting}

namespace Echo
open _root_.Refine.Freshet.Whole.Frame
variable {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {κ : Fin Y.U} {l : Party Y} {mm : Members} {t : Kept Y} {m : Dealing.State Y.G}
  {z x : PlanEchoed} {π : Dealing.Plan Y.G}
theorem ready_of (ok : Y.Ok) (L : SparedRel T a (Y.group mm a) κ l t m z.earlier x.earlier) (e : z.plan = x.plan ∧ z.digest = x.digest)
    (good : x.earlier.earlier.Ok (Y.group mm a)) (hd : (t.notes κ l).deal = some π.deal) (is : PlanIs x π.deal π) (pok : π.Ok) :
    Ready T a (Y.group mm a) κ l (t.notes κ) (m.proc κ l) π z x ∧ π.deal.Ok := by
  obtain ⟨d, d1, -, d3, d4, -⟩ := L.earlier.deal
  obtain rfl : π.deal = d := Option.some.inj (hd.symm.trans d1)
  refine ⟨⟨L.earlier.held, L.earlier.session.1, good.2.2.1, ⟨L.earlier.session.2, L.same.1, L.same.2, e⟩, L.sorted.2, is, pok, fun i => ⟨(d4 i).1, fun hi => ?_⟩⟩, d3⟩
  obtain ⟨c1, c2, c3, c4⟩ := d4 i
  have mem := c1.1 hi
  have st : x.earlier.sorted[i.val]! = sort Y.O (Y.group mm a) Y.shape x.earlier.earlier.deal (i.val + 1) := by
    rw [L.sorted.1]; exact Laying.sortAll_get _ (fun j hj => mem_parties.2 (good.2.2.1.2 j hj)) mem
  obtain ⟨v, ev⟩ := Option.ne_none_iff_exists'.1 fun c => good.2.2.2.2 _ mem ((low_nil ok rfl L.earlier.held i).1.2 c)
  rw [if_pos hi, ev] at c2
  refine ⟨ev.trans (congrArg some c2.symm), fun c => ⟨(d3.2 i).1 c, st ▸ (c3 c).symm⟩, fun n hn => ?_⟩
  have len := (sort_facts ok (g := Y.group mm a) rfl x.earlier.earlier.deal (i.val + 1)).2.1
  rw [st, Dealing.Deal.kept, c4]
  dsimp only
  rw [min_eq_left hn.le, List.getD_eq_getElem _ _ (len ▸ hn), getElem!_pos _ n (len ▸ hn)]
theorem opened_of (ok : Y.Ok) (h : Ready T a (Y.group mm a) κ l (t.notes κ) (m.proc κ l) π z x) (hπ : (t.notes κ l).plan = some π)
    (plan : m.HoldsPlan κ l π) (deal : m.HoldsDeal κ l π.deal) (dok : π.deal.Ok) (len : x.digest.length = 64)
    (out : ∀ i e, e ∈ (t.notes κ i).links l → (t.out κ i).isSome) (early : Before (m.proc κ l) true true) :
    OpenedRel T (Y.group mm a) κ l t m (openState Y.O (Y.group mm a) z) (openState Y.O (Y.group mm a) x) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := h.same
  refine ⟨h.session, ⟨s1, h.held.same.2.2.1, h.held.same.1, s2, s3, s4, s5, ?_, ?_⟩,
    ⟨π, hπ, plan, deal, h.ok, dok, h.sorted, ?_, len, fun c => ⟨h.plan.2.2.1 c, h.plan.2.2.2.1 c, fun j => ?_⟩, h.keys ok, h.nonces ok,
      fun b => ⟨(h.columns ok b).1, (h.columns ok b).2, fun hb c => ?_⟩, ?_, early.2.2⟩, fun j c hj => ?_, h.held.linked⟩
  · simp only [openState, s1, List.length_flatMap, List.length_ofFn]
  · simp only [openState, s1, s4, List.map_map, comp_def, PlanEchoed.nonce, List.length_ofFn]
  · simp only [openState, List.length_map, List.length_range, h.count ok]
  · obtain ⟨k1, k2, -⟩ := (h.deal _).2 (h.maker c j)
    exact ⟨(k2 c).2, digest_part ok h.held (h.got (h.maker c j)) k1 _ (k2 c).1⟩
  · obtain ⟨k1, e, k2⟩ := (rows_parts ok rfl h.held (h.got (Finset.mem_filter.1 hb).1)).2.2.2 c
    exact ⟨k1, out _ e k2⟩
  · split_ifs with hl
    · have me : x.earlier.earlier.session.me = l.val + 1 := by rw [h.session]
      simp only [openState, s1, s3, me, h.mem_base, if_pos hl]
      exact h.held.rows
    · exact h.rows ok hl
  · have hj : x.earlier.earlier.held.links.heard[j.val]! = true := hj
    obtain ⟨y, ey⟩ := Option.ne_none_iff_exists'.1 fun e => by rw [(h.held.none j e).2.2.2.2.2] at hj; cases hj
    obtain ⟨u, _, -, -, -, -, -, -, a7⟩ := h.held.some j y ey
    have ne := h.held.linked j
    rw [if_pos hj] at ne
    rw [if_neg c] at a7
    obtain ⟨e, e1, e2, -, e3⟩ := a7.2.2.2.2.2
    exact ⟨e, e1, e2, e3 ne.1⟩
theorem follows_open (tags) : Follows T a k (.ask κ l (.open tags)) := by
  refine follows_mine trivial fun s t m grp h hg hl => ?_
  intro g p o R p' r good e sound
  have L := lifts h hg κ hl
  have F := facts h hg κ
  have o' := o
  obtain ⟨xr, hp⟩ : ∃ xr, p = .planned xr := by
    revert o'; cases p <;> first | exact fun _ => ⟨_, rfl⟩ | exact False.elim
  have fit : (plannedOf xr).earlier.earlier.Ok g := by
    have := Frame.good h hg κ l
    rw [show s.hall.proc κ l = _ from hp] at this
    exact this.2.1.1.1
  have hx : p.read = .planned (plannedOf xr) := by rw [hp]; rfl
  generalize plannedOf xr = x at fit hx
  rw [show (s.hall.proc κ l).read = _ from hx] at L
  cases hz : t.hall.proc κ l <;> rw [hz] at L <;> try exact L.elim
  rename_i z
  obtain ⟨L, l1, l2, ⟨π, b1, b2, b3, b4, b5, b6, b7, b8, -, req, b9, b10, -⟩, l4⟩ := L
  obtain ⟨rd, dok⟩ := ready_of h.ok L ⟨l1, l2⟩ fit b4 ⟨rfl, b5, b6, b7, b8⟩ b3
  have ez := open_eq Y.O g z (bytes tags.val)
  rw [L.earlier.session.2, L.earlier.held.same.2.2.1, l2] at ez
  rw [hx, under, step, open_eq] at e
  cases ex : x.earlier.earlier.session.on g >>= fun _ => x.earlier.earlier.held.links.hold Y.O g x.digest (bytes tags.val) with
  | error err =>
    rw [ex] at e ez
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    refine ⟨_, ?_, quiet (z := .gone) h hg hl trivial good (.inl o) rfl (fun _ _ => after_same (by trivial) _ _ _ (.inr e1) _)
      (fun _ _ => after_same (by trivial) _ _ _ (.inr rfl) _) (by rw [e1]; trivial)⟩
    simp only [serves, under, step, ez]
    rfl
  | ok u =>
    rw [ex] at e ez
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    have hold : x.earlier.earlier.held.links.hold Y.O g x.digest (bytes tags.val) = .ok () := by
      cases c : x.earlier.earlier.session.on g <;> rw [c] at ex
      · cases ex
      · exact ex
    have gen := (closed_sound sound).2.1
    rw [hx, h.notes] at gen
    have plan := holdsPlan_of_echoes F rfl hl (fun _ _ => rfl) L.earlier.held.out.1 b10 b9 hold gen π b1
    refine ⟨_, ?_, quiet (z := .opened (openState Y.O g z)) h hg hl trivial good (.inl o) rfl (fun _ _ => ?_) (fun _ _ => ?_) ?_⟩
    · have keys := below_ask T a k κ hl .openKeys m
      have masters := below_ask T a k κ hl .openMasters m
      simp only [Dealing.act, b2, if_pos plan, Fix.pure] at keys masters
      simp only [serves, under, step, ez]
      show below T a k (ask κ l .openKeys >>= fun _ => ask κ l .openMasters >>= fun _ => pure _) m = _
      rw [below_bind, keys, PMF.pure_bind, below_bind, masters, PMF.pure_bind, below_pure]
      exact congrArg (fun y => PMF.pure (plainly (.opened (openState Y.O g z), some (.ok ([y], none))) t, m)) (rd.reply h.ok).plus
    · rw [show (s.hall.proc κ l).read = _ from hx]; rfl
    · rw [hz]; rfl
    · rw [e1]
      exact opened_of h.ok rd b1 plan (L.holds _ b4) dok (b9 ▸ dig_length ..) (fun i e he => by rw [(F.links i l e he).2.2.1]; rfl) l4
end Echo

variable {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {κ : Fin Y.U} {l : Party Y}
theorem follows_echoDeal (req) : Follows T a k (.ask κ l (.echoDeal req)) := Echo.follows_echoDeal req
theorem follows_echoPlan (req) : Follows T a k (.ask κ l (.echoPlan req)) := Echo.follows_echoPlan req
theorem follows_open (tags) : Follows T a k (.ask κ l (.open tags)) := Echo.follows_open tags

end Refine.Freshet.Whole

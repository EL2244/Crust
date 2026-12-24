import Refine.Freshet.Proof.Carry.Echo.Values
import Refine.Freshet.Proof.Carry.Echo.Quiet
/-! # Both echoes -/
noncomputable section
namespace Refine.Freshet.Whole.Echo
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals numbers)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
open _root_.Refine.Freshet.Whole.Frame
variable [Lock] {Y : Setting} {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {κ : Fin Y.U} {l : Party Y} {g : Group} {O : Oracles}

omit [Lock] in
theorem echo_eq {z x : Checked} (s : z.session = x.session) (hd : z.held.headers = x.held.headers) (lk : z.held.links = x.held.links)
    (low : ∀ i ∈ g.s.parties, z.held.low[i - 1]! = [] ↔ x.held.low[i - 1]! = []) (req : Bytes) :
    z.echo O g req = (fun y => ({ y.1 with held := z.held }, y.2)) <$> x.echo O g req := by
  have c (S : List ℕ) : (S.length < g.s.t ∨ ¬ g.s.Rising S ∨ ∃ i ∈ S, z.held.low[i - 1]! = []) ↔
      (S.length < g.s.t ∨ ¬ g.s.Rising S ∨ ∃ i ∈ S, x.held.low[i - 1]! = []) := by
    refine or_congr_right ?_
    by_cases r : g.s.Rising S
    · exact or_congr_right (exists_congr fun i => and_congr_right fun hi => low i (mem_parties.2 (r.2 i hi)))
    · exact iff_of_true (.inl r) (.inl r)
  unfold Checked.echo
  rw [s, hd, lk]
  cases x.session.on g with
  | error e => rfl
  | ok u => simp only [Bind.bind, Except.bind, c]; split_ifs <;> rfl
omit [Lock] in
theorem echo_ok {x : Checked} {req : Bytes} {y : DealEchoed × Bytes} (h : x.echo O g req = .ok y) : let S := numbers (req.drop 32)
    32 ≤ req.length ∧ g.s.t ≤ S.length ∧ g.s.Rising S ∧ (∀ i ∈ S, x.held.low[i - 1]! ≠ []) ∧
      y.1 = ⟨x.session, x.held, S, dealDig O x.session.sid req (S.flatMap (x.held.headers[· - 1]!))⟩ := by
  unfold Checked.echo at h
  cases e : x.session.on g with
  | error => rw [e] at h; cases h
  | ok u =>
    simp only [e, Bind.bind, Except.bind] at h
    split_ifs at h with c d
    cases h
    exact ⟨not_lt.1 c, not_lt.1 fun e => d (.inl e), not_not.1 fun e => d (.inr (.inl e)), fun i hi e => d (.inr (.inr ⟨i, hi, e⟩)), rfl⟩
theorem follows_echoDeal (req) : Follows T a k (.ask κ l (.echoDeal req)) := by
  refine follows_mine trivial fun s t m grp h hg hl => ?_
  intro g p o R p' r good e sound
  have L := lifts h hg κ hl
  have F := facts h hg κ
  have o' := o
  obtain ⟨xr, hp⟩ : ∃ xr, p = .checked xr := by
    revert o'; cases p <;> first | exact fun _ => ⟨_, rfl⟩ | exact False.elim
  have sid : (checkedOf xr).session.sid.length = 64 := by simp [checkedOf, sessionOf]
  have hx : p.read = .checked (checkedOf xr) := by rw [hp]; rfl
  generalize checkedOf xr = x at sid hx
  rw [show (s.hall.proc κ l).read = _ from hx] at L
  cases hz : t.hall.proc κ l <;> rw [hz] at L <;> try exact L.elim
  rename_i z
  obtain ⟨l1, l2, l3, l4⟩ := L
  have ez := echo_eq (O := Y.O) (g := g) l1 l3.same.2.1 l3.same.2.2.1 (fun i hi => by
    obtain ⟨j, rfl⟩ : ∃ j : Party Y, j.val + 1 = i := have := mem_parties.1 hi; ⟨⟨i - 1, by have : i ≤ Y.s.n := this.2; omega⟩, by show i - 1 + 1 = i; omega⟩
    exact (low_nil h.ok rfl l3 j).2.trans (low_nil h.ok rfl l3 j).1.symm) (bytes req.val)
  rw [hx, under, step] at e
  cases ex : x.echo Y.O g (bytes req.val) with
  | error err =>
    rw [ex] at e ez
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    refine ⟨_, ?_, quiet (z := .gone) h hg hl trivial good (.inl o) rfl (fun _ _ => after_same (by trivial) _ _ _ (.inr e1) _)
      (fun _ _ => after_same (by trivial) _ _ _ (.inr rfl) _) (by rw [e1]; trivial)⟩
    simp only [serves, under, step, ez]
    rfl
  | ok y =>
    rw [ex] at e ez
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    obtain ⟨a1, a2, a3, a4, a5⟩ := echo_ok ex
    obtain ⟨y, tags⟩ := y
    generalize hS : numbers ((bytes req.val).drop 32) = S at a2 a3 a4 a5
    dsimp only at a5 e1
    have es : x.session.sid = (t.notes κ l).sid := by rw [l2]
    obtain ⟨d, hd, dis⟩ := chosen_spec (deal_exists h.ok (g := g) rfl y (t.notes κ l).got)
    have dok := deal_ok h.ok rfl dis (a5 ▸ a3) (a5 ▸ a2)
    have got (i : Party Y) (hi : i.val + 1 ∈ S) : (t.notes κ l).got i ≠ none := fun c => a4 _ hi ((low_nil h.ok rfl l3 i).1.2 c)
    have early := F.decided l
    rw [DecidedAt, l4.1 rfl, l4.2.1 rfl] at early
    refine ⟨_, ?_, decides (z := .echoed { y with held := z.held }) (d := some d) (π := (m.proc κ l).plan)
      (n := { t.notes κ l with
        deal := some d, echoed := y.deal :: (t.notes κ l).echoed
        hashed := ("freshet/deal", (t.notes κ l).sid ++ bytes req.val ++ y.counted.flatMap (x.held.headers[· - 1]!)) :: (t.notes κ l).hashed })
      h hg hl (by trivial) good (.inl o) rfl sound (fun u e => absurd ((l4.1 rfl).symm.trans e) nofun) (fun _ => id) (fun _ => ?_) (fun _ => ?_)
      ⟨rfl, rfl, rfl, rfl⟩ fun t' m' hn links _ hm _ => ?_⟩
    · simp only [serves, under, step, ez]
      show below T a k ((fun _ => _) <$> (chosen (DealIs g y (t.notes κ l).got)).elim _ _) m = _
      rw [below_map, hd, Option.elim, below_ask T a k κ hl, Dealing.act, if_pos, Fix.pure, PMF.pure_map]
      · rfl
      · refine ⟨l4.1 rfl, dok, fun i hi => ?_⟩
        obtain ⟨v, ev⟩ := Option.ne_none_iff_exists'.1 (got i (a5 ▸ (dis i).1.1 hi : _ ∈ (⟨_, _, S, _⟩ : DealEchoed).counted))
        obtain ⟨u, _, c, -⟩ := l3.some i v ev
        have := (dis i).2.1
        rw [if_pos hi, ev] at this
        exact ⟨u, by rw [c, (Prod.mk.inj this).1, (Prod.mk.inj this).2]⟩
    · rw [show (s.hall.proc κ l).read = _ from hx, e1, ← hd]; rfl
    · rw [hz, ← hd, ← l3.same.2.1]; rfl
    subst a5
    have held := held_mono (N' := t'.notes κ) (p' := m'.proc κ l) l3 (by rw [hn]) (by rw [hn]) (by rw [hn]; exact List.subset_cons_self _ _) links (by rw [hm])
    refine ⟨?_, fun w hw => ?_, ?_⟩
    · rw [e1]
      refine ⟨⟨⟨by rw [SessionRel, hn]; exact l2, rfl⟩, ⟨rfl, rfl⟩, held, ?_⟩, by rw [hm]; exact ⟨nofun, l4.2⟩⟩
      rw [hn, hm]
      exact ⟨d, rfl, rfl, dok, dis, List.mem_cons_self, _, hS, a1, by rw [es], List.mem_cons_self⟩
    · rw [hn] at hw ⊢
      rcases List.mem_cons.1 hw with rfl | hw
      · exact ⟨_, List.mem_cons_self, by rw [es]; rfl, .inl ⟨rfl, by rw [hm], rfl⟩⟩
      · obtain ⟨_, -, -, ⟨-, c1, c2⟩ | ⟨-, c1, c2⟩⟩ := F.echoed l w hw
        · rw [← c1, l4.1 rfl] at c2; cases c2
        · rw [← c1, l4.2.1 rfl] at c2; cases c2
    · rw [DecidedAt, hn, hm]
      refine ⟨fun w hw => ?_, fun w hw => ?_⟩ <;> rcases List.mem_cons.1 hw with c | c
      · obtain rfl := (Prod.mk.inj c).2
        refine ⟨d, rfl, rfl, es ▸ sid, _, _, _, a1, hS.symm, a3, rfl, by rw [es]; rfl, dis, fun i hi => ?_⟩
        exact took_mono (took_of l3 (got i hi)) rfl rfl (List.subset_cons_self _ _)
      · obtain ⟨_, _, c, _⟩ := early.1 w c; cases c
      · exact absurd (Prod.mk.inj c).1 (by decide)
      · obtain ⟨_, _, c, _⟩ := early.2 w c; cases c

omit [Lock] in
theorem plan_eq {z x : Spared} (s : z.earlier.session = x.earlier.session) (c : z.earlier.counted = x.earlier.counted)
    (d : z.earlier.deal = x.earlier.deal) (lk : z.earlier.held.links = x.earlier.held.links) (req : Bytes) :
    z.echo O g req = (fun y => ({ y.1 with earlier := z }, y.2)) <$> x.echo O g req := by
  unfold Spared.echo
  simp only [s, c, d, lk]
  cases x.earlier.session.on g with
  | error e => rfl
  | ok u => cases readPlan g x.earlier.session.shape x.earlier.counted req <;> rfl
omit [Lock] in
theorem planned_ok {x : Spared} {req : Bytes} {y : PlanEchoed × Bytes} (h : x.echo O g req = .ok y) :
    readPlan g x.earlier.session.shape x.earlier.counted req = .ok y.1.plan ∧ y.1 = ⟨x, y.1.plan, planDig O x.earlier.deal req⟩ := by
  unfold Spared.echo at h
  dsimp only at h
  cases e : x.earlier.session.on g with
  | error => rw [e] at h; cases h
  | ok u =>
    cases e' : readPlan g x.earlier.session.shape x.earlier.counted req with
    | error => rw [e, e'] at h; cases h
    | ok π => rw [e, e'] at h; cases h; exact ⟨rfl, rfl⟩
theorem follows_echoPlan (req) : Follows T a k (.ask κ l (.echoPlan req)) := by
  refine follows_mine trivial fun s t m grp h hg hl => ?_
  intro g p o R p' r good e sound
  have L := lifts h hg κ hl
  have F := facts h hg κ
  have o' := o
  obtain ⟨xr, hp⟩ : ∃ xr, p = .spared xr := by
    revert o'; cases p <;> first | exact fun _ => ⟨_, rfl⟩ | exact False.elim
  have rising : g.s.Rising (sparedOf xr).earlier.counted := by
    have := Frame.good h hg κ l
    rw [show s.hall.proc κ l = _ from hp] at this
    exact this.2.1.1.2.2.1
  have hx : p.read = .spared (sparedOf xr) := by rw [hp]; rfl
  generalize sparedOf xr = x at rising hx
  rw [show (s.hall.proc κ l).read = _ from hx] at L
  cases hz : t.hall.proc κ l <;> rw [hz] at L <;> try exact L.elim
  rename_i z
  obtain ⟨L, l4⟩ := L
  have E := L.earlier
  have ez := plan_eq (O := Y.O) (g := g) E.session.2 E.same.1 E.same.2 E.held.same.2.2.1 (bytes req.val)
  rw [hx, under, step] at e
  cases ex : x.echo Y.O g (bytes req.val) with
  | error err =>
    rw [ex] at e ez
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    refine ⟨_, ?_, quiet (z := .gone) h hg hl trivial good (.inl o) rfl (fun _ _ => after_same (by trivial) _ _ _ (.inr e1) _)
      (fun _ _ => after_same (by trivial) _ _ _ (.inr rfl) _) (by rw [e1]; trivial)⟩
    simp only [serves, under, step, ez]
    rfl
  | ok y =>
    rw [ex] at e ez
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    obtain ⟨a1, a2⟩ := planned_ok ex
    obtain ⟨y, tags⟩ := y
    dsimp only at a1 a2 e1
    rw [E.session.1, readPlan_keys ((Oracle.sizes h.ok (g := g) rfl κ).keys.trans (Oracle.sizes_shape h.ok (g := g) rfl).keys.symm)] at a1
    obtain ⟨d, d1, d2, d3, d4, d5, w, d6, d7, d8, d9⟩ := E.deal
    have d1 := Option.mem_def.1 d1
    obtain ⟨π, hπ, pis⟩ := chosen_spec (plan_exists (Y := Y) rfl rising a1 d)
    obtain rfl : π.deal = d := pis.1
    have pok := plan_ok a1 pis fun i => (d4 i).1
    have dg : y.digest = planDig Y.O x.earlier.deal (bytes req.val) := by rw [a2]
    refine ⟨_, ?_, decides (z := .planned { y with earlier := z }) (d := (m.proc κ l).deal) (π := some π)
      (n := { t.notes κ l with
        plan := some π, echoed := y.digest :: (t.notes κ l).echoed
        hashed := ("freshet/plan", x.earlier.deal ++ bytes req.val) :: (t.notes κ l).hashed })
      h hg hl (by trivial) good (.inl o) rfl sound (fun _ => id) (fun u e => absurd ((l4.2.1 rfl).symm.trans e) nofun) (fun _ => ?_) (fun _ => ?_)
      ⟨rfl, rfl, rfl, rfl⟩ fun t' m' hn links filled hm model => ?_⟩
    · simp only [serves, under, step, ez]
      show below T a k ((fun _ => _) <$> ((t.notes κ l).deal.bind fun d => chosen (PlanIs y d)).elim _ _) m = _
      rw [below_map, d1, Option.bind_some, hπ, Option.elim, below_ask T a k κ hl, Dealing.act, if_pos ⟨l4.2.1 rfl, L.holds _ d1, pok⟩,
        Fix.pure, PMF.pure_map]
      rfl
    · rw [show (s.hall.proc κ l).read = _ from hx, e1, ← hπ, ← Option.bind_some (f := fun d => chosen (PlanIs y d)), ← d1]; rfl
    · rw [hz, ← hπ, ← Option.bind_some (f := fun d => chosen (PlanIs y d)), ← d1, ← E.same.2]; rfl
    have sub : (t.notes κ l).hashed ⊆ (t'.notes κ l).hashed := by rw [hn]; exact List.subset_cons_self _ _
    have held := held_mono (N' := t'.notes κ) (p' := m'.proc κ l) E.held (by rw [hn]) (by rw [hn]) sub links (by rw [hm])
    refine ⟨?_, fun u hu => ?_, ?_⟩
    · rw [e1, a2]
      refine ⟨⟨⟨⟨by rw [SessionRel, hn]; exact E.session.1, E.session.2⟩, E.same, held, ?_⟩, L.same, L.sorted, fun u hu => ?_, filled ▸ L.filled⟩,
        rfl, rfl, ?_, by rw [hm]; exact ⟨nofun, nofun, l4.2.2⟩⟩
      · rw [hn, hm]
        exact ⟨_, d1, d2, d3, d4, List.mem_cons_of_mem _ d5, w, d6, d7, d8, List.mem_cons_of_mem _ d9⟩
      · rw [hn] at hu; exact model.holdsDeal (L.holds u hu)
      · rw [hn, hm]
        exact ⟨π, rfl, rfl, pok, d1, pis.2.1, pis.2.2.1, pis.2.2.2.1, dg ▸ pis.2.2.2.2, dg ▸ List.mem_cons_self, _, rfl, List.mem_cons_self, _, a1⟩
    · rw [hn] at hu ⊢
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ⟨_, List.mem_cons_self, dg, .inr ⟨rfl, by rw [hm], rfl⟩⟩
      · obtain ⟨e, c0, c, ⟨c1, c2⟩ | ⟨-, c1, c2⟩⟩ := F.echoed l u hu
        · exact ⟨e, List.mem_cons_of_mem _ c0, c, .inl ⟨c1, by rw [hm]; exact c2⟩⟩
        · rw [← c1, l4.2.1 rfl] at c2; cases c2
    · rw [DecidedAt, hn, hm]
      refine ⟨fun u hu => ?_, fun u hu => ?_⟩ <;> rcases List.mem_cons.1 hu with c | c
      · exact absurd (Prod.mk.inj c).1 (by decide)
      · obtain ⟨v, c1, c2, c3, q, hd, y, c4, c5, c6, c7, c8, c9, c10⟩ := (F.decided l).1 u c
        exact ⟨v, c1, c2, c3, q, hd, y, c4, c5, c6, c7, c8, c9, fun i hi => took_mono (c10 i hi) rfl rfl (List.subset_cons_self _ _)⟩
      · obtain rfl := (Prod.mk.inj c).2
        exact ⟨π, rfl, rfl, d1, _, _, _, y, List.mem_cons_of_mem _ d9, congrArg (· ++ _) d8, a1, dg, pis⟩
      · obtain ⟨_, _, c, _⟩ := (F.decided l).2 u c
        rw [l4.2.1 rfl] at c; cases c

end Refine.Freshet.Whole.Echo

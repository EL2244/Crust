import GyreHelped.Links.Proof.Follow.RoundsBase
/-! # The end of the game: a win against the parties is a win in the ideal game -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
open scoped BigOperators
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ} {w : St p L κ} {s t : State p L}

theorem forall₂_right {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') {b : β} (hb : b ∈ l') :
    ∃ a ∈ l, R a b := forall₂_left (R := fun b a => R a b) h.flip hb
theorem Rel.keyProc (h : Rel X w s t) (a : Role p) (r : Run p) : w.I.keyProc a r = (s.keyProc a r).map (·.face.core) := by
  unfold Engine.State.keyProc State.keyProc
  rw [h.keys, List.find?_map]; rfl
theorem Rel.keyOf (F : Facts X) (h : Rel X w s t) (r : Run p) : s.keyOf X.E r = keyOf X.E X.ω w.I r := by
  have e (j : Fin p.M) : ((s.keyProc (.inl j) r).bind fun x =>
      (lastOut (fun W => (keyBatch1 x.table x.core j W).run (W.drop 2)) x.core.view).join) = batch1Out X.ω w.I j r := by
    unfold batch1Out
    rw [h.keyProc, Option.bind_map]
    refine Option.bind_congr fun x hx => ?_
    have m := List.mem_of_find?_eq_some hx
    have k := List.find?_some hx
    simp only [decide_eq_true_eq] at k
    have ok := (F.basic _ h.reached).2.key x.face.core (by rw [h.keys]; exact List.mem_map_of_mem m)
    have c : Engine.Counted x.core := by
      obtain ⟨c1, c2, c3, c4, c5⟩ := ok.counted
      simp only [Proc.face, List.length_map] at c1 c2 c3 c4 c5
      exact ⟨c1, c2, c3, c4, c5⟩
    refine congrArg Option.join (findSome_congr fun W hW => ?_)
    dsimp only
    rw [(F.keyAt w x W (h.key x m) ok.honest c (takesIn_mono ((List.mem_inits _ _).1 hW))).2 j k.1]
  simp only [State.keyOf, Engine.keyOf, e]
/-- A take of the ideal game is a take of a party. -/
theorem Rel.real (h : Rel X w s t) {j : Fin p.N} {lb : Label p} {named} (e : (j, lb, named) ∈ w.I.takes) :
    ∃ y ∈ s.takes, y.i = j ∧ TakeTie X w y lb := by
  obtain ⟨y, hy, h1, h2, -⟩ := forall₂_right h.takes e
  exact ⟨y, hy, h1.symm, h2⟩
theorem Rel.signed (F : Facts X) (h : Rel X w s t) {r : Run p} {m : Bytes} (e : w.I.Signed r m) : s.Signed r m := by
  obtain ⟨⟨lb, g, l⟩, hr, ⟨j₀, hj₀⟩, hm⟩ := e
  have take (j) (hj : j ∈ lb.req.signers \ p.Cs) : ∃ y ∈ s.takes, y.i = j ∧ TakeTie X w y lb := by
    obtain ⟨named, hn⟩ := Option.isSome_iff_exists.1 ((F.basic _ h.reached).2.sent (lb, g, l) j (by rw [hm j hj]; rfl)).2
    obtain ⟨⟨j', lb', named'⟩, he, -⟩ := Option.map_eq_some_iff.1 hn
    have k := List.find?_some he
    simp only [decide_eq_true_eq] at k
    obtain ⟨rfl, rfl⟩ := k
    exact h.real (List.mem_of_find?_eq_some he)
  obtain ⟨y, hy, -, tie⟩ := take j₀ hj₀
  refine ⟨y, hy, tie.run.symm.trans hr, g, l, fun j hj => ?_⟩
  rw [← tie.signers] at hj
  obtain ⟨y', hy', rfl, tie'⟩ := take j hj
  have := (h.rounds y' hy' lb tie'.label g l).1
  rw [hm _ hj, ← tie'.run, h.wire.label_inj tie'.label tie.label] at this
  exact hr ▸ this.symm
theorem Rel.lanes (F : Facts X) (h : Rel X w s t) (r : Run p) : (w.I.lanes r).length ≤ #(s.lanes r) := by
  have mem {lb : Label p} (e : lb ∈ (w.I.takes.map (·.2.1)).reverse.dedup.reverse.filter (·.rid.run = r)) :
      lb.rid.run = r ∧ ∃ j named, (j, lb, named) ∈ w.I.takes := by
    simp only [List.mem_filter, List.mem_reverse, List.mem_dedup, List.mem_map, decide_eq_true_eq] at e
    obtain ⟨⟨⟨j, _, named⟩, e, rfl⟩, hr⟩ := e
    exact ⟨hr, j, named, e⟩
  have nd : (w.I.lanes r).Nodup := by
    refine List.nodup_flatMap.2 ⟨fun lb e => List.nodup_flatMap.2 ⟨fun g _ => ?_, ?_⟩, ?_⟩
    · exact ((List.nodup_finRange _).filter _).map fun _ _ e => by simpa using e
    · obtain ⟨-, j, named, e⟩ := mem e
      refine ((F.basic _ h.reached).1.takes j lb named e).2.1.2.1.imp fun {g g'} ne a h1 h2 => ne ?_
      simp only [List.mem_map] at h1 h2
      obtain ⟨_, -, rfl⟩ := h1; obtain ⟨_, -, e⟩ := h2
      exact (congrArg (·.2.1) e).symm
    · refine ((List.nodup_reverse.2 (List.nodup_dedup _)).filter _).imp fun {lb lb'} ne a h1 h2 => ne ?_
      simp only [List.mem_flatMap, List.mem_map] at h1 h2
      obtain ⟨_, -, _, -, rfl⟩ := h1; obtain ⟨_, -, _, -, e⟩ := h2
      exact (congrArg (·.1) e).symm
  let name (lb : Label p) : Digest := epsilon fun d => w.c.label d = some lb
  have named {y : Take p L} {lb} (tie : TakeTie X w y lb) : name lb = y.lab :=
    h.wire.label_inj (epsilon_spec (p := fun d => w.c.label d = some lb) ⟨_, tie.label⟩) tie.label
  have each {a : Name p} (ha : a ∈ w.I.lanes r) : ∃ y ∈ s.takes, TakeTie X w y a.1 ∧ y.run = r ∧ a.2.1 ∈ y.rq.groups ∧
      (Name.pub a).map (·.1) = some false := by
    simp only [Engine.State.lanes, List.mem_flatMap, List.mem_map] at ha
    obtain ⟨lb, e, g, hg, l, hl, rfl⟩ := ha
    obtain ⟨hr, j, named, e⟩ := mem e
    obtain ⟨y, hy, -, tie⟩ := h.real e
    exact ⟨y, hy, tie, tie.run.symm.trans hr, tie.groups ▸ hg, by simpa using hl⟩
  rw [← List.toFinset_card_of_nodup nd]
  refine card_le_card_of_injOn (fun a => (name a.1, a.2)) (fun a ha => ?_) fun a ha b hb e => ?_
  · obtain ⟨y, hy, tie, hr, hg, hp⟩ := each (List.mem_toFinset.1 ha)
    simp only [State.lanes, coe_biUnion, mem_coe, Set.mem_iUnion, mem_image, mem_filter, List.mem_toFinset, List.mem_filter,
      decide_eq_true_eq, mem_product, mem_univ, and_true]
    refine ⟨y, ⟨hy, hr⟩, a.2, ⟨hg, ?_⟩, by rw [named tie]⟩
    obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (xs := s.takes)
      (p := fun z => z.i = y.i ∧ z.run = r ∧ z.lab = y.lab) |>.2 ⟨y, hy, decide_eq_true ⟨rfl, hr, rfl⟩⟩)
    have k := List.find?_some hy'
    simp only [decide_eq_true_eq] at k
    obtain ⟨e, -, -, tie', -⟩ := forall₂_left h.takes (List.mem_of_find?_eq_some hy')
    have el : e.2.1 = a.1 := Option.some.inj (tie'.label.symm.trans (k.2.2 ▸ tie.label))
    obtain ⟨P, h1, h2⟩ := Option.map_eq_some_iff.1 hp
    obtain ⟨i, h3, h4⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨P', h5, rfl⟩ := Option.map_eq_some_iff.1 h4
    simp only [State.took, hy', Option.bind_some, ← tie'.groups, ← tie'.pub, el, h3, h5, h2]
    rfl
  · obtain ⟨y, -, tie, -⟩ := each (List.mem_toFinset.1 ha)
    obtain ⟨y', -, tie', -⟩ := each (List.mem_toFinset.1 hb)
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [named tie, named tie'] at e1
    exact Prod.ext (Option.some.inj (tie.label.symm.trans (e1 ▸ tie'.label))) e2

/-- **A win against the parties is a win in the ideal game.** -/
theorem wins_of_rel (F : Facts X) {count n : ℕ} {y : Result p} (h : Rel X w s t) (e : Wins X.H X.E count n y s) :
    IdealWins X.H X.E count n X.ω y w.I := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := e
  refine ⟨h.keyOf F _ ▸ e1, h.born ▸ e2, fun k => e3 (h.signed F k), h.born ▸ e4, fun r hr => ?_⟩
  exact (h.lanes F r).trans (e5 r (h.born ▸ hr))
/-- There is no clash. -/
theorem Wire.noClash (h : Wire X w) : ¬ w.b.Clash := fun ⟨x, hx, x', hx', e, ne⟩ =>
  ne (Option.some.inj ((h.used x hx).symm.trans (e ▸ h.used x' hx')))
end GyreHelped.Links

import Refine.Freshet.Witness.Blame.UnnamedSteps
import Refine.Freshet.Witness.Blame.Exposed
/-! # An honest party stays unnamed -/
noncomputable section
namespace Refine.Freshet.Prepare.Unnamed
open Common Rust Spec Classical Honest Blame
open Refine.RangeKeys (cut_length range_map_get)
open Refine.RangeKeys.Code (Lengths)
open Refine.RangeKeys.Honest (Curve cut_flatMap length_flatMap)
open Refine.RangeKeys.Spec (Vals cut seedBytes)
open Refine.Nilas (byteList bodyBytes)
variable {O : Oracles} {g : Group} {y : Drawn} {out : Deal} {d : ℕ → ℕ → Vals} {c : Checking} {x : Dealt} {req salt seed : Bytes}
  {replies : List Bytes} {k : Counted} {j₀ j : Judging} {es : List Examined}

theorem result_at {m : ℕ} (hm : m < j.counted.dealers.length) : (results O g j)[m]! = j.examine O g m := range_map_get _ hm
theorem results_length : (results O g j).length = j.counted.dealers.length := by rw [results, List.length_map, List.length_range]
theorem results_dealers : (results O g j).map (·.dealer) = j.counted.dealers :=
  Refine.RangeKeys.list_ext! (by rw [List.length_map, results_length]) fun m hm => by
    have hm : m < j.counted.dealers.length := by rwa [List.length_map, results_length] at hm
    rw [Refine.RangeKeys.Honest.map_at _ (results_length.symm ▸ hm), result_at hm]; rfl
theorem mem_at {α : Type} [Inhabited α] {L : List α} {a : α} (h : a ∈ L) : ∃ m < L.length, L[m]! = a := by
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem h
  exact ⟨m, hm, getElem!_pos L m hm⟩
theorem examine_ops (ok : j.Ok g) {m : ℕ} (hm : m < j.counted.dealers.length) (L : y.dealing.Ok g y.joined.session.shape)
    (esh : j.counted.dealt.shape = y.joined.session.shape) (esid : j.counted.dealt.sid = y.joined.session.sid)
    (ei : j.counted.dealers[m]! = me y) (dec : Decoded g j m y) : (j.examine O g m).openings =
      j.counted.sorted[me y - 1]!.spare.flatMap fun a => if a < j.counted.dealt.shape.keyLots then [] else (lotOf O g y a).op := by
  have tok : j.counted.sorted[me y - 1]!.Ok g j.counted.dealt.shape := ok.1.2.2.2.2.2 _ (ei ▸ Laying.pick_mem hm)
  have l0 : y.dealing.low[0]!.length = j.counted.dealt.shape.low g := esh ▸ row_at L.1 (Nat.succ_pos _)
  rw [← flat_places]
  simp only [Judging.examine, ei]
  refine List.flatMap_congr fun a ha => ?_
  have ha := List.mem_range.1 ha
  rw [← cut_cut (m := j.counted.dealt.shape.opened) _ (by have := tok.2.1; unfold Shape.opened; omega), dec, (opens_at tok l0 ha).1, lotOf,
    ← esh, ← esid]

/-- Round 6 has passed, and the rows were decoded. -/
structure Opened6 (O : Oracles) (g : Group) (y : Drawn) (out : Deal) (d : ℕ → ℕ → Vals) (x : Dealt) (req : Bytes) (replies : List Bytes)
    (j₀ : Judging) (c : Checking) (salt : Bytes) (k : Counted) (seed : Bytes) : Prop extends Counts O g y out d x req c salt k where
  (spares : k.spares O g replies seed = .ok j₀) (seeds : j₀.seeds = spareRow g d k 0)
  few : me y ∈ k.dealers → (falseSums O g y j₀).length ≤ g.s.f
namespace Opened6
variable (h : Opened6 O g y out d x req replies j₀ c salt k seed)
include h
theorem opens (more : List ℕ) : Blame.Opens O g c req replies { j₀ with counted := j₀.counted.noted more } :=
  ⟨salt, k, seed, j₀, more, h.len, h.count, h.spares, rfl⟩
theorem parts : (∃ N, j₀.counted = k.noted N) ∧ j₀.Ok g := by
  have e := h.spares
  have s := h.seeds
  obtain ⟨v1, v2, v3⟩ := vectors_facts (g := g) replies (k.dealt.shape.opened * k.dealers.length + 2 * k.dealers.length)
  unfold Counted.spares at e
  dsimp only at e
  split at e <;> cases e
  refine ⟨⟨_, rfl⟩, noted_ok h.ok _, s ▸ h.spare_curve.1 0, v1, (List.length_map _).trans v2, fun r hr => ?_⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr
  rw [List.length_drop, v3 u hu]
  exact Nat.add_sub_cancel_left ..
theorem dealers : j₀.counted.dealers = k.dealers := by obtain ⟨⟨N, e⟩, -⟩ := h.parts; rw [e]; rfl
theorem place {m : ℕ} (hm : m < k.dealers.length) (ei : k.dealers[m]! = me y) : k.dealers.idxOf (me y) = m := by
  rw [← ei, getElem!_pos _ m hm, (rising_nodup h.ok.2.1).idxOf_getElem]
theorem decoded {m : ℕ} (hm : m < k.dealers.length) (ei : k.dealers[m]! = me y) : Decoded g j₀ m y := by
  obtain ⟨⟨N, en⟩, -⟩ := h.parts
  have sh : j₀.counted.dealt.shape = c.shape := by rw [en, ← h.dealt]; rfl
  have so : j₀.counted.sorted = k.sorted := by rw [en]; rfl
  unfold Decoded
  dsimp only
  rw [h.seeds, sh, so, spareRow, h.dealt, cut_flatMap (fun i hi => (h.piece hi).1 0) hm, ei]
  beta_reduce
  rw [h.zero]
/-- The result of examine for the party, and the showings against it. -/
theorem own {m : ℕ} (hm : m < k.dealers.length) (ei : k.dealers[m]! = me y) : let e := j₀.examine O g m; let F := falseSums O g y j₀
    e.caught = false ∧ (e.passes = true ↔ F.length + 2 * g.s.f ≤ j₀.senders.length) ∧ (e.passes = true → e.misfits = F) ∧
    (∀ s, Sends O g x req replies s → me y ∉ F) ∧ (∀ l ∈ F, ∀ w, let spare := j₀.counted.sorted[me y - 1]!.spare
      (∀ v ∈ shown O g c.shape (pair c.sid (me y) l) (cut out.front (g.rootsAt + 48 * (l - 1)) 48) spare w,
        v = gather g (y.dealing.highAt g (me y) l) spare) → ¬ j₀.Stands O g m l w) ∧
    e.openings = k.sorted[me y - 1]!.spare.flatMap fun a => if a < c.shape.keyLots then [] else (lotOf O g y a).op := by
  intro e F
  obtain ⟨⟨N, en⟩, ok⟩ := h.parts
  have mem : me y ∈ k.dealers := ei ▸ Laying.pick_mem hm
  have sh : j₀.counted.dealt.shape = c.shape := by rw [en, ← h.dealt]; rfl
  have so : j₀.counted.sorted = k.sorted := by rw [en]; rfl
  have dec := h.decoded hm ei
  have ei' : j₀.counted.dealers[m]! = me y := h.dealers ▸ ei
  obtain ⟨a, b, s, t⟩ := (checked h.hs h.hL ok (h.dealers ▸ hm)).clears y out c x req replies h.face (h.opens []) ei' dec
  have eF : F = j₀.senders.filter fun l => ¬ Gave O g j₀ m l (y.dealing.highAt g (me y) l) := by
    simp only [F, falseSums, h.dealers, h.place hm ei]
  rw [← eF] at b s t
  obtain ⟨b1, b2⟩ := b (h.few mem)
  refine ⟨a, ⟨fun p => ?_, b1⟩, b2, fun z hz => s y out x z h.face hz ?_, t, ?_⟩
  · have two : 2 * g.s.f ≤ j₀.senders.length - e.misfits.length := (of_decide_eq_true p).2
    have : F.length ≤ j₀.senders.length := List.length_filter_le ..
    rw [b2 p] at two
    omega
  · rw [(spared_of h.hs h.inv h.len h.count hz).1]; exact h.inv.own.2.1
  · rw [← so, ← sh]
    exact examine_ops ok (h.dealers ▸ hm) (lots_of h.inv.seat.drew).ok (sh.trans h.inv.seat.shape)
      (by rw [en, ← h.inv.seat.sid, ← h.dealt]; rfl) ei' dec
end Opened6

/-- The results es are those of examine, but that dealers other than the party may have failed since. -/
def Like (y : Drawn) (rs es : List Examined) : Prop :=
  es.length = rs.length ∧ ∀ m : ℕ, es[m]! = rs[m]! ∨ rs[m]!.dealer ≠ me y ∧ es[m]! = { rs[m]! with passes := false }
theorem Like.dealer {rs : List Examined} (h : Like y rs es) (m : ℕ) : es[m]!.dealer = rs[m]!.dealer := (h.2 m).elim (· ▸ rfl) (·.2 ▸ rfl)
theorem Like.dealers {rs : List Examined} (h : Like y rs es) : es.map (·.dealer) = rs.map (·.dealer) :=
  Refine.RangeKeys.list_ext! (by simp [h.1]) fun m hm => by
    have hm : m < es.length := by rwa [List.length_map] at hm
    rw [Refine.RangeKeys.Honest.map_at _ hm, Refine.RangeKeys.Honest.map_at _ (h.1 ▸ hm), h.dealer]
/-- The hearings so far. -/
structure Heard (O : Oracles) (g : Group) (y : Drawn) (j₀ j : Judging) (es : List Examined) : Prop where
  (more : ∃ more, j = { j₀ with counted := j₀.counted.noted more }) (free : me y ∉ j.counted.dealt.named) (like : Like y (results O g j₀) es)
section
variable (h : Opened6 O g y out d x req replies j₀ c salt k seed) (z : Heard O g y j₀ j es)
include h z
theorem Heard.fit : es.map (·.dealer) = j.counted.dealers ∧ j₀.counted.dealers = j.counted.dealers ∧ j.Ok g := by
  obtain ⟨more, rfl⟩ := z.more
  exact ⟨z.like.dealers.trans results_dealers, rfl, noted_ok h.parts.2.1 _, h.parts.2.2⟩
theorem Heard.mine {e : Examined} (he : e ∈ es) (ed : e.dealer = me y) :
    ∃ m < k.dealers.length, k.dealers[m]! = me y ∧ es[m]! = e ∧ e = j₀.examine O g m := by
  obtain ⟨m, hm, rfl⟩ := mem_at he
  have lt : m < j₀.counted.dealers.length := by rwa [z.like.1, results_length] at hm
  have same := (z.like.2 m).resolve_right fun a => a.1 ((z.like.dealer m).symm.trans ed)
  rw [result_at lt] at same
  exact ⟨m, h.dealers ▸ lt, by rw [← h.dealers, ← ed, same]; rfl, rfl, same⟩
theorem Heard.unnamed : me y ∉ j.named es := fun m => (mem_notes.1 m).elim z.free fun m => by
  obtain ⟨e, he, ed⟩ := List.mem_map.1 m
  obtain ⟨m, hm, ei, -, rfl⟩ := z.mine h (List.mem_of_mem_filter he) ed
  exact Bool.false_ne_true ((h.own hm ei).1.symm.trans (List.mem_filter.1 he).2)
theorem Heard.settles {l : ℕ} {D : List ℕ} {w : Bytes} (s : Shows O g y out x req replies j₀ l D w) :
    Heard O g y j₀ (j.settle O g es l D w).1 (j.settle O g es l D w).2 := by
  obtain ⟨fit, -, ok⟩ := z.fit h
  obtain ⟨more, rfl⟩ := z.more
  obtain ⟨sub, fair⟩ := s
  obtain ⟨⟨N, en⟩, -⟩ := h.parts
  have asked : ∀ e ∈ es, e.dealer = me y → ∃ m < k.dealers.length, k.dealers[m]! = me y ∧ es[m]! = e ∧
      (j₀.Fixed g e → e.misfits = falseSums O g y j₀) ∧ (¬ j₀.Fixed g e → e.passes = false) := fun e he ed => by
    obtain ⟨m, hm, ei, a, rfl⟩ := z.mine h he ed
    exact ⟨m, hm, ei, a, fun f => (h.own hm ei).2.2.1 (examine_passes.2 ⟨(h.own hm ei).1, f⟩),
      fun f => Bool.eq_false_iff.2 fun p => f (examine_passes.1 p).2⟩
  have miss : ∀ m : ℕ, w.length = j₀.counted.dealt.shape.showingLen g * D.length →
      Hit O g { j₀ with counted := j₀.counted.noted more } es l D w m → es[m]!.dealer = me y →
        ¬ j₀.Fixed g es[m]! ∧ es[m]!.passes = false := fun m len ⟨hD, mis, st⟩ ed => by
    have hm : m < es.length := by_contra fun n => by rw [getElem!_neg es m n] at mis; cases mis
    obtain ⟨m', hm', ei, a, b, b'⟩ := asked _ (by rw [getElem!_pos es m hm]; exact List.getElem_mem hm) ed
    obtain rfl : m = m' := dealer_inj (fit ▸ rising_nodup ok.1.2.1) hm (by rwa [z.like.1, results_length, h.dealers]) (by rw [a])
    obtain ⟨-, -, -, o1, o2, -⟩ := h.own hm' ei
    suffices ¬ j₀.Fixed g es[m]! from ⟨this, b' this⟩
    intro firm
    rw [b firm] at mis
    split at fair
    · rcases fair with out | ⟨s, hs, -⟩
      · exact out (‹l = me y› ▸ st.1)
      exact o1 s hs (‹l = me y› ▸ mis)
    · have pos := List.length_pos_of_mem hD
      have le := Nat.mul_le_mul_left (j₀.counted.dealt.shape.showingLen g)
        (show D.length - 1 - D.reverse.idxOf es[m]!.dealer + 1 ≤ D.length by omega)
      rw [Nat.mul_succ] at le
      have bind := fair _ ((List.take_prefix ..).isInfix.trans (List.drop_suffix ..).isInfix)
        (show (cut w (j₀.counted.dealt.shape.showingLen g * (D.length - 1 - D.reverse.idxOf es[m]!.dealer))
          (j₀.counted.dealt.shape.showingLen g)).length = _ by rw [cut_length]; omega)
      have sh : j₀.counted.dealt.shape = c.shape := by rw [en, ← h.dealt]; rfl
      have sid : j₀.counted.dealt.sid = c.sid := by rw [en, ← h.dealt]; rfl
      exact o2 l mis _ (sh ▸ sid ▸ bind) st
  obtain ⟨T, e₁, e₂, e₃, e₄⟩ := settle_any (O := O) (g := g) { j₀ with counted := j₀.counted.noted more } es l D w
  refine ⟨⟨more ++ T, by rw [e₁, ← noted_twice]⟩, ?_, e₂.trans z.like.1, fun m => ?_⟩
  · split at fair
    · rcases fair with out | ⟨s, hs, shows⟩
      · rw [e₁]
        refine fun m => (mem_notes.1 m).elim z.free fun m => (e₃ _ m).elim (fun ⟨_, a, ha, mis⟩ => out (‹l = me y› ▸ ?_))
          fun ⟨a, _, len, hit, firm, ed⟩ => (miss a len hit ed).1 firm
        have lt : a < j₀.counted.dealers.length := by rwa [z.like.1, results_length] at ha
        refine misfit_sends (O := O) (g := g) (k := a) ?_
        rw [← result_at lt]
        rcases z.like.2 a with b | ⟨-, b⟩ <;> rwa [b] at mis
      obtain ⟨w', a, -, b⟩ := (settled h.hs h.hL ok fit l D w).stands y out c x req replies s h.face (h.opens more) hs ‹_› sub
      intro m
      refine (((b (Except.ok.inj (shows.symm.trans a))).2 _).1 m).elim z.free fun ⟨e, he, ⟨⟨_, mis⟩, firm⟩, ed⟩ => ?_
      obtain ⟨m, hm, ei, -, f, -⟩ := asked e he ed
      exact (h.own hm ei).2.2.2.1 s hs (‹l = me y› ▸ f firm ▸ mis)
    · rw [e₁]
      exact fun m => (mem_notes.1 m).elim z.free fun m => (e₃ _ m).elim (fun a => Ne.symm ‹_› a.1) fun ⟨a, _, len, hit, firm, ed⟩ =>
        (miss a len hit ed).1 firm
  · rcases e₄ m with a | ⟨⟨len, hit⟩, a⟩
    · rw [a]; exact z.like.2 m
    by_cases ed : es[m]!.dealer = me y
    · rw [a.trans (show _ = es[m]! by rw [← (miss m len hit ed).2])]; exact z.like.2 m
    · refine .inr ⟨z.like.dealer m ▸ ed, a.trans ?_⟩
      rcases z.like.2 m with b | ⟨-, b⟩ <;> rw [b]
theorem Heard.exposes {m : ℕ} {W : List Bytes} (s : Bares O g y out x req replies j₀ m W) : Heard O g y j₀ (j.expose O g m W) es := by
  obtain ⟨-, -, ok⟩ := z.fit h
  obtain ⟨more, rfl⟩ := z.more
  obtain ⟨hm, own, bind⟩ := s
  obtain ⟨⟨N, en⟩, -⟩ := h.parts
  refine ⟨⟨_, congrArg (fun c => { j₀ with counted := c }) (noted_twice ..)⟩, fun n => ?_, z.like⟩
  have sh : j₀.counted.dealt.shape = c.shape := by rw [en, ← h.dealt]; rfl
  have sid : j₀.counted.dealt.sid = c.sid := by rw [en, ← h.dealt]; rfl
  have E := Caught.exposed h.hs h.hL ok hm W
  have pos : 0 < c.shape.showingLen g := by
    have := h.inv.ok.1.sizes h.hs; have := h.inv.ok.1.2.2.2; unfold Shape.showingLen Shape.lots Shape.keyLots; omega
  have mine : ¬ (me y ∈ Judging.came g { j₀ with counted := j₀.counted.noted more } W ∧
      ¬ Judging.Stands O g { j₀ with counted := j₀.counted.noted more } m (me y) W[me y - 1]!) := fun ⟨a, b⟩ => by
    rcases own with e | e | ⟨s, hs, p⟩
    · have := of_decide_eq_true (List.mem_filter.1 a).2
      rw [e, show (j₀.counted.noted more).dealt.shape = c.shape from sh] at this
      exact pos.ne this
    · exact e (List.mem_filter.1 a).1
    · exact b (E.stands y out c x req replies s h.face (h.opens more) hs p).2
  rcases Caught.mem_expose.1 n with a | a | ⟨ei, many, bad⟩
  · exact z.free a
  · exact mine a
  have ek : k.dealers[m]! = me y := h.dealers ▸ ei.symm
  refine bad (narrowed_true h.hs h.hL ok hm h.face (h.opens more) ei.symm (h.decoded (h.dealers ▸ hm) ek) Caught.stood_sub many fun l hl => ?_)
  obtain ⟨came, st⟩ := List.mem_filter.1 hl
  have st := of_decide_eq_true st
  by_cases n : l = me y
  · subst n
    rcases own with e | e | ⟨s, hs, -⟩
    · exact absurd ⟨came, fun _ => by
        have := of_decide_eq_true (List.mem_filter.1 came).2
        rw [e, show (j₀.counted.noted more).dealt.shape = c.shape from sh] at this
        exact pos.ne this⟩ mine
    · exact absurd st.1 e
    · have := (h.own (h.dealers ▸ hm) ek).2.2.2.1 s hs
      refine by_contra fun bad => this (List.mem_filter.2 ⟨st.1, decide_eq_true ?_⟩)
      rwa [h.dealers, h.place (h.dealers ▸ hm) ek]
  · obtain ⟨sender, v, hv, sums⟩ := st
    have fr := (h.inv.mine ((read_of (h.opens more)).mem.1 (ei ▸ Laying.pick_mem hm)).2).1
    have fronts : (j₀.counted.noted more).dealt.fronts = c.fronts := by rw [en, ← h.dealt]; rfl
    rw [← ei, fronts, fr] at hv
    rw [Gave, ← sums, ← ei, bind l (mem_parties.2 (ok.2.2.1.2 l sender)) n (of_decide_eq_true (List.mem_filter.1 came).2) v hv]
    rfl
theorem Heard.serves {seed' : Bytes} {p : Planned × Bytes} (e : j.plan O g es seed' = .ok p) :
    me y ∈ p.1.plan.passing ↔ me y ∈ j₀.counted.dealers ∧ (falseSums O g y j₀).length + 2 * g.s.f ≤ j₀.senders.length := by
  rw [(planned e).1.mem_iff, List.mem_map, h.dealers]
  refine ⟨fun ⟨a, ha, ed⟩ => ?_, fun ⟨mem, many⟩ => ?_⟩
  · obtain ⟨m, hm, ei, -, rfl⟩ := z.mine h (List.mem_of_mem_filter ha) ed
    exact ⟨ei ▸ Laying.pick_mem hm, (h.own hm ei).2.1.1 (List.mem_filter.1 ha).2⟩
  · obtain ⟨a, ha, ed⟩ := List.mem_map.1 ((z.like.dealers.trans (results_dealers.trans h.dealers)).symm ▸ mem)
    obtain ⟨m, hm, ei, -, rfl⟩ := z.mine h ha ed
    exact ⟨_, List.mem_filter.2 ⟨ha, (h.own hm ei).2.1.2 many⟩, ed⟩
end

/-- The plan, beside an honest party that is not named. -/
structure Plans (O : Oracles) (g : Group) (y : Drawn) (c : Checking) (k : Counted) (p : Planned) (plan : Bytes) : Prop where
  (noted : ∃ N, p.counted = k.noted N) (free : me y ∉ p.counted.dealt.named) (ok : p.plan.Ok g c.shape k.dealers)
  bytes : plan = p.plan.sums.flatMap bodyBytes ++ byteList p.plan.makers ++ byteList p.plan.passing
  ops : me y ∈ p.plan.passing → p.openings[me y - 1]! =
    k.sorted[me y - 1]!.spare.flatMap fun a => if a < c.shape.keyLots then [] else (lotOf O g y a).op
theorem Plans.same {p plan} (h : Counts O g y out d x req c salt k) (z : Plans O g y c k p plan) :
    p.counted.sorted = k.sorted ∧ p.counted.dealt.shape = c.shape ∧ p.counted.dealers = k.dealers ∧ p.counted.Ok g := by
  obtain ⟨N, e⟩ := z.noted
  rw [e, ← h.dealt]
  exact ⟨rfl, rfl, rfl, noted_ok h.ok N⟩
theorem Heard.plans (h : Opened6 O g y out d x req replies j₀ c salt k seed) (z : Heard O g y j₀ j es) {seed' plan : Bytes} {p : Planned}
    (e : j.plan O g es seed' = .ok (p, plan)) : Plans O g y c k p plan := by
  obtain ⟨fit, dl, ok⟩ := z.fit h
  obtain ⟨a, b, pl, ops⟩ := plan_facts ok.1 fit e
  obtain ⟨more, ej⟩ := z.more
  obtain ⟨⟨N, en⟩, -⟩ := h.parts
  refine ⟨⟨_, by rw [a, ej]; dsimp only; rw [en, noted_twice, noted_twice]⟩, (planned e).2 ▸ z.unnamed h, ?_, pl, fun mem => ?_⟩
  · rwa [← dl, h.dealers, show j.counted.dealt.shape = c.shape by rw [ej, en, ← h.dealt]; rfl] at b
  · obtain ⟨u, hu, ed⟩ := List.mem_map.1 ((planned e).1.subset mem)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := (·.dealer = me y)).2 ⟨u, hu, decide_eq_true ed⟩)
    obtain ⟨m, hm, ei, -, rfl⟩ := z.mine h (List.mem_of_mem_filter (List.mem_of_find?_eq_some hv)) 
      (by simpa using List.find?_some hv)
    rw [ops, parties_at _ h.inv.mem, hv]
    exact (h.own hm ei).2.2.2.2.2

/-- What each stage of a run keeps. -/
def Keeps (O : Oracles) (g : Group) (y : Drawn) (out : Deal) (d : ℕ → ℕ → Vals) : Stage → Prop
  | .checking c x => Facing O g y out c x ∧ me y ∉ c.named
  | .counted x req k => ∃ c salt, Counts O g y out d x req c salt k
  | .judging x req replies j₀ j es => ∃ c salt k seed, Opened6 O g y out d x req replies j₀ c salt k seed ∧ Heard O g y j₀ j es
  | .planned x req p plan => ∃ c salt k, Counts O g y out d x req c salt k ∧ Plans O g y c k p plan
  | .opened r => me y ∉ (Stage.opened r).names
theorem Reached.keeps' (hs : g.s.Ok) (hL : Lengths O.toRange) {s : Stage} (h : Reached O g y out d s) : Keeps O g y out d s := by
  induction h with
  | starts f n => exact ⟨f, n⟩
  | keeps i front back _ a ih => exact ⟨.keeps i front back ih.1 a, by unfold Checking.take; split <;> exact ih.2⟩
  | takes i pc _ e ih => exact ⟨.takes i pc ih.1 e, ih.2⟩
  | hears l b _ a ih => exact ⟨.hears l b ih.1, judge_free hs hL ih.1 ih.2 a⟩
  | drops i _ ih => exact ⟨.drops i ih.1, ih.2⟩
  | counts salt _ len e a ih => exact ⟨_, salt, hs, hL, ih.1, ih.2, len, e, a⟩
  | sifts replies seed _ e a ih =>
    obtain ⟨c, salt, h⟩ := ih
    obtain ⟨own, near, apart, few⟩ := a
    obtain ⟨j', e', names, -, b⟩ := (decodings O g hs replies seed _).1 _ h.ok (onCurve_iff.2 h.spare_curve) near
    obtain rfl := Except.ok.inj (e.symm.trans e')
    exact ⟨c, salt, _, seed, ⟨h, e, (b apart).1, few⟩, ⟨[], rfl⟩,
      fun m => (names _ m).elim (h.dealt ▸ h.free) (h.free_six seed own), rfl, fun _ => .inl rfl⟩
  | settles l D w _ a ih =>
    obtain ⟨c, salt, k, seed, h, z⟩ := ih
    exact ⟨c, salt, k, seed, h, z.settles h a⟩
  | exposes m W _ a ih =>
    obtain ⟨c, salt, k, seed, h, z⟩ := ih
    exact ⟨c, salt, k, seed, h, z.exposes h a⟩
  | plans seed _ e ih =>
    obtain ⟨c, salt, k, _, h, z⟩ := ih
    exact ⟨c, salt, k, h.toCounts, z.plans h e⟩
  | @opens x req p plan replies seed _ a ih =>
    obtain ⟨c, salt, k, h, z⟩ := ih
    obtain ⟨own, near, apart⟩ := a
    obtain ⟨so, sh, dl, ok⟩ := z.same h
    have t := (decodings O g hs replies seed _).2 p ok (sh.symm ▸ dl.symm ▸ z.ok) (onCurve_iff.2 (h.key_curve so sh z.ok)) near
    have pos : 0 < p.plan.passing.length := List.length_pos_of_mem (z.ok.2.2.2.1 (Laying.pick_mem (i := 0) (by rw [z.ok.1]; omega)))
    have row : me y ∉ (eighth O p replies seed (keyRow g d p)).liars g := not_liar (own.imp
      (fun e => row_none e (by show 0 < 17 * (_ + _); omega)) fun a => h.row_eight so sh z.ok z.bytes a seed)
    show me y ∉ (Stage.opened _).names
    rcases e : p.open O g replies seed with ⟨f, N⟩ | t' <;> rw [e] at t
    · obtain ⟨i, -, rfl, -, bad⟩ := t
      exact fun m => (List.mem_cons.1 m).elim (fun m => h.good_lot so sh z.ok z.noted (m ▸ (bad apart).1)) fun m =>
        (((bad apart).2 _).1 m).elim z.free fun m => m.elim row fun m => m.2 (h.good_list so sh z.ok z.noted m.1 (z.ops m.1))
    · exact fun m => (((t.2 apart).2 _).1 m).elim z.free fun m => m.elim row fun m =>
        m.2 (h.good_list so sh z.ok z.noted m.1 (z.ops m.1))

theorem Reached.checking_ok (hs : g.s.Ok) (hL : Lengths O.toRange) {c : Checking} (h : Reached O g y out d (.checking c x)) : c.Ok g :=
  (inv hs hL (h.keeps' hs hL).1).ok
theorem Reached.counted_ok (hs : g.s.Ok) (hL : Lengths O.toRange) {k : Counted} (h : Reached O g y out d (.counted x req k)) : k.Ok g :=
  have ⟨_, _, h⟩ := h.keeps' hs hL; h.ok
theorem Reached.judging_fit (hs : g.s.Ok) (hL : Lengths O.toRange) {replies j₀ j es}
    (h : Reached O g y out d (.judging x req replies j₀ j es)) :
    es.map (·.dealer) = j.counted.dealers ∧ j₀.counted.dealers = j.counted.dealers ∧ j.Ok g :=
  have ⟨_, _, _, _, h, z⟩ := h.keeps' hs hL; z.fit h
theorem Reached.planned_curve (hs : g.s.Ok) (hL : Lengths O.toRange) {p plan} (h : Reached O g y out d (.planned x req p plan))
    (replies : List Bytes) (seed : Bytes) : p.counted.Ok g ∧ p.plan.Ok g p.counted.dealt.shape p.counted.dealers ∧
      OnCurve g (eighth O p replies seed (keyRow g d p)).len (keyRow g d p) :=
  have ⟨_, _, _, h, z⟩ := h.keeps' hs hL; have ⟨so, sh, dl, ok⟩ := z.same h
  ⟨ok, sh.symm ▸ dl.symm ▸ z.ok, onCurve_iff.2 (h.key_curve so sh z.ok)⟩

theorem stays : Stays := fun O g hs hL y out d => by
  refine ⟨fun s h => ?_, fun x req k replies seed s h a => ?_, fun x req p plan replies seed h a => ?_,
    fun x req replies j₀ j es seed p h e => ?_⟩ <;> have i := h.keeps' hs hL
  · cases s with
    | checking => exact i.2
    | counted => obtain ⟨_, _, h⟩ := i; exact fun m => h.free (h.dealt ▸ m)
    | judging => obtain ⟨_, _, _, _, h, z⟩ := i; exact z.unnamed h
    | planned => obtain ⟨_, _, _, _, z⟩ := i; exact z.free
    | opened => exact i
  · obtain ⟨_, _, h⟩ := i; exact h.row_six a seed
  · obtain ⟨_, _, _, h, z⟩ := i
    obtain ⟨so, sh, -⟩ := z.same h
    exact h.row_eight so sh z.ok z.bytes a seed
  · obtain ⟨_, _, _, _, h, z⟩ := i; exact z.serves h e

end Refine.Freshet.Prepare.Unnamed

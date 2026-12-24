import RobustTools.Proof.BatchToValuesActs
/-! The log of entries against values: totals, the goal of a last entry, and the test on blinds at an opening. -/
noncomputable section
namespace RobustTools.Proof.Batch.Values
open Finset Function Classical Common
open SeedEngine (Setting)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching} {c : Courses G} {h : E.Sim}
  {R : G.Real} {i : G.H} {n : ℕ} {L : E.tallies.Log} {m : E.commits.State} {κ : E.tallies.Key} {a : E.tallies.Frame}

theorem others_iff {P} : L.Others κ P i ↔ ∀ l ∈ (P \ G.corrupt).erase i, L.made κ l ≠ none := by
  simp only [Tallying.Log.Others, mem_erase, mem_sdiff]
theorem total_eq {P} : m.total κ P i = ∑ l ∈ (P \ G.corrupt).erase i, ((m.seat κ l).map (·.m)).getD 0 := by
  unfold Committing.State.total
  congr!

section Log
variable (k : Kept X c h R m.seat L)
include k
theorem Kept.none_iff {l} : L.made κ l = none ↔ m.seat κ l = none := by
  have := k.seats κ l
  cases e : L.made κ l <;> cases e' : m.seat κ l <;> simp_all
theorem Kept.others {P} : L.Others κ P i ↔ m.Others κ P i := forall₂_congr fun _ _ => not_congr k.none_iff
theorem Kept.seat {l z} (e : L.made κ l = some z) : ∃ x, m.seat κ l = some x ∧ x.frame = z.1 ∧ x.m = z.2.2 := by
  have := k.seats κ l
  rw [e] at this
  cases e' : m.seat κ l with
  | none => rw [e'] at this; cases this
  | some x => rw [e'] at this; exact ⟨x, rfl, (Prod.mk.inj (Option.some.inj this)).1.symm, (Prod.mk.inj (Option.some.inj this)).2.symm⟩
theorem Kept.made {l x} (e : m.seat κ l = some x) : ∃ z, L.made κ l = some z ∧ z.1 = x.frame := by
  cases e' : L.made κ l with
  | none => rw [k.none_iff.1 e'] at e; cases e
  | some z => obtain ⟨x', a, b, -⟩ := k.seat e'; exact ⟨z, rfl, by rw [← b, Option.some.inj (a.symm.trans e)]⟩
theorem Kept.alike (one : ¬ m.Split κ a) {l z} (e : L.made κ l = some z) : z.1 = a := by
  obtain ⟨x, s, f, -⟩ := k.seat e
  exact by_contra fun ne => one ⟨l, x, s, f ▸ ne⟩
theorem Kept.entry (l) : ((L.made κ l).map fun z => z.2.2).getD 0 = ((m.seat κ l).map (·.m)).getD 0 := by
  have := congrArg (Option.map Prod.snd) (k.seats κ l)
  simp only [Option.map_map] at this
  exact congrArg (·.getD 0) this
/-- A total runs over a set that holds all senders with an entry. -/
theorem total_on {A : Type} [AddCommMonoid A] (φ : E.tallies.Own × E.tallies.Entry → A) {S : Finset G.H}
    (hS : ∀ l z, L.made κ l = some z → l ∈ S) : L.total κ φ = ∑ l ∈ S, ((L.made κ l).map fun z => φ z.2).getD 0 :=
  (sum_subset (subset_univ _) fun l _ hl => by
    cases e : L.made κ l with
    | none => rfl
    | some z => exact absurd (hS l z e) hl).symm
theorem Kept.mem (same : ∀ l z, L.made κ l = some z → z.1 = a) (new : L.made κ i = none) (l z) (e : L.made κ l = some z) :
    l ∈ (a.P \ G.corrupt).erase i :=
  mem_erase.2 ⟨(by rintro rfl; rw [new] at e; cases e), same l z e ▸ (k.own κ l z.1 z.2.1 z.2.2 e).2.1⟩
theorem Kept.total (same : ∀ l z, L.made κ l = some z → z.1 = a) (new : L.made κ i = none) : L.total κ (·.2) = m.total κ a.P i :=
  (total_on k _ (k.mem same new)).trans ((sum_congr rfl fun l _ => k.entry l).trans total_eq.symm)
/-- With the part of the last sender, a total is a sum over all honest senders. -/
theorem Kept.sum_last {A : Type} [AddCommMonoid A] (same : ∀ l z, L.made κ l = some z → z.1 = a) (new : L.made κ i = none)
    (hi : i ∈ a.P \ G.corrupt) (d : E.tallies.Own) (φ : E.tallies.Own → A) : φ d + L.total κ (fun z => φ z.1) =
      ∑ l ∈ a.P \ G.corrupt, φ (if l = i then d else ((L.made κ l).map (·.2.1)).getD d) ∨ ¬ L.Others κ a.P i := by
  refine or_iff_not_imp_right.2 fun all => ?_
  rw [total_on k _ (k.mem same new), ← add_sum_erase _ _ hi, if_pos rfl]
  refine congrArg _ (sum_congr rfl fun l hl => ?_)
  obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 (others_iff.1 (not_not.1 all) l hl)
  simp only [if_neg (ne_of_mem_erase hl), e, Option.map_some, Option.getD_some]
end Log

/-- Parts of runs that are built from values sum to the tested values and the offset. -/
theorem built_sums (f : Fine E X M) {P : G.Program} (sh : P.Shape X) (rb : Robust P) {v : G.View} {car : G.Cars} {T : G.Track}
    (link : h.base.known = R.known) (kn : R.known.isSome) (mem : ∀ k b, car k b ∈ (G.kind k).W)
    (vals : T.vals = P.open' fun k b => (P.reads k b).map fun _ => car k b) (d : G.H → E.tallies.Own)
    (hd : ∀ l ∈ P.preparers \ G.corrupt, ∃ (Lv : G.Live) (x : G.Priv), Lv.req.prog = P ∧ Lv.view.rid = v.rid ∧
      d l = ownWith X h.bare true P v ((rebuilt T car l (copy Lv) x).world (R.table P)) l) (r : G.Rg) :
    (∑ l ∈ P.preparers \ G.corrupt, (d l).e r = testedOn (E := E) P v (R.table P, car) r) ∧ (r ∈ X.rings P →
      ∑ l ∈ P.preparers \ G.corrupt, (d l).t r = h.offset X T true P v r + h.blinded P v (R.table P, car) 0 r) := by
  obtain ⟨j, hj⟩ := card_pos.1 ((Nat.zero_le _).trans_lt (many_honest f.ok sh.preparers.2))
  have : Nonempty G.Live := let ⟨L, _⟩ := hd j hj; ⟨L⟩
  have : Nonempty G.Priv := let ⟨_, x, _⟩ := hd j hj; ⟨x⟩
  choose! Lv x p q e using hd
  obtain ⟨kt, hk⟩ := Option.isSome_iff_exists.1 kn
  have sp := spread_both (P := P) (rid := v.rid) T mem vals (t := R.table P) (t' := h.base.table P) (fun U hU => by
    simp only [Setting.Sim.table, Real.table, link, hk, Option.getD_some, Table.mix, Setting.pick, if_neg hU, and_self])
    (fun l => copy (Lv l)) x G.corrupt f.ok.within P.preparers fun l hl hc => ⟨p l (mem_sdiff.2 ⟨hl, hc⟩), q l (mem_sdiff.2 ⟨hl, hc⟩)⟩
  have each (l) (hl : l ∈ P.preparers \ G.corrupt) : d l = ownWith X h.bare true P v (if l ∈ G.corrupt then
      T.world (h.base.table P) v.rid 0 l else (rebuilt T car l (copy (Lv l)) (x l)).world (R.table P)) l := by
    rw [if_neg (mem_sdiff.1 hl).2, e l hl]
  refine ⟨funext fun t => ?_, fun hr => ?_⟩
  · rw [Finset.sum_apply, sum_congr rfl fun l hl => by rw [each l hl]]
    exact factors_sum f.ok sh rb.2.2.2 sp _ r t
  · rw [sum_congr rfl fun l hl => by rw [each l hl], terms_sum f.ok sh rb.2.2.2 sp _ hr]
    simp only [Sim.offset, Sim.blinded, Pi.neg_apply, Finset.sum_apply, Pi.zero_apply, add_zero, testedOn]
    rw [sum_congr rfl fun l hl => by rw [if_pos (mem_inter.1 hl).2]]

theorem blinded_add {P : G.Program} {v : G.View} (w β) (r : G.Rg) :
    h.blinded P v w β r = h.blinded P v w 0 r + ∑ t, β r t * testedOn (E := E) P v w r t := by
  simp only [Sim.blinded, Pi.zero_apply, add_zero, add_mul, sum_add_distrib]
theorem blinded_mem {P : G.Program} {v : G.View} (w) (r : G.Rg) :
    h.blinded P v w 0 r ∈ (Ideal.span (Set.range (testedOn (E := E) P v w r))).toAddSubgroup :=
  Ideal.mem_span_range_iff_exists_fun.2 ⟨_, rfl⟩

theorem Base.shape (f : Fine E X M) (b : Base X M c h R) {l k Lv} (e : living (R.runs l k) = some Lv) :
    Lv.req.prog.Shape X ∧ Robust Lv.req.prog ∧ R.known.isSome := by
  obtain ⟨T, s⟩ := b.firm
  obtain ⟨x, p, -, -, -, -, kn⟩ := s.run e
  exact ⟨(f.profile.good x _ p).1.shape, f.robust x _ p, kn⟩

/-- The run behind a course. -/
theorem Base.behind (b : Base X M c h R) {u : Course G} (k : Behind h i n u) :
    ∃ Lv, living (R.runs i n) = some Lv ∧ Lv.req = u.req ∧ Lv.view.rid = u.view.rid := by
  obtain ⟨⟨y, hy, p, q, -⟩, -⟩ := k
  obtain ⟨Lv, e, rfl⟩ := copied_mirror.1 (b.copies ▸ hy :)
  exact ⟨Lv, e, p, q⟩

/-- On a spoiled name, with one course for each honest preparer, each part at a check is that of a run which is built from values. -/
theorem built_part (f : Fine E X M) (b : Base X M c h R) {u : Course G} {t car T} (w : h.world u.view.rid = some (t, car, T))
    {Lv : G.Live} (e : living (R.runs i n) = some Lv) (p : Lv.req = u.req) (q : Lv.view.rid = u.view.rid) :
    t = R.table u.req.prog ∧ (∀ k b, car k b ∈ (G.kind k).W) ∧
    (T.vals = u.req.prog.open' fun k b => (u.req.prog.reads k b).map fun _ => car k b) ∧
    ∀ l ∈ u.req.prog.preparers \ G.corrupt, ∃ k u' Lr Lw x, c l k = some u' ∧ u'.view.rid = u.view.rid ∧ cur h R l k = some Lr ∧
      living (R.runs l k) = some Lw ∧ Lw.req.prog = u.req.prog ∧ Lw.view.rid = u.view.rid ∧
      ∀ t, Lr.world t = (rebuilt T car l (copy Lw) x).world t := by
  obtain ⟨P, k⟩ := b.world _ _ _ _ w
  obtain ⟨T', s⟩ := b.firm
  obtain ⟨j, hj⟩ := k.any
  obtain ⟨_, _, _, Lw, _, -, -, -, e', p', q', -⟩ := k.all j hj
  obtain rfl : P = u.req.prog := by rw [← p', ← p, Sane.same_req (s := (R, T')) s e' e (q'.trans q.symm)]
  refine ⟨k.table, k.mem, k.vals, fun l hl => ?_⟩
  obtain ⟨n', u', Lr, Lw, x, a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := k.all l hl
  exact ⟨n', u', Lr, Lw, x, a₁, a₂, by rw [cur, a₃]; rfl, a₄, a₅, a₆, a₇.world⟩

theorem tag_ne {v v' : G.View} : tag true v ≠ tag false v' := fun e => by simpa [tag] using congrArg Prod.snd e
theorem tag_rid {b b' : Bool} {v v' : G.View} (e : tag b v = tag b' v') : v.rid = v'.rid := congrArg Prod.fst e

/-- The test of the log at an opening is the test of the layer. -/
theorem open_iff (f : Fine E X M) (b : Base X M c h R) (k : Kept X c h R m.seat L) {u : Course G} (bh : Behind h i n u) (lone : Lone c u)
    (w : h.world u.view.rid ≠ none) (sh : h.shown u.view.rid = none) (β : E.tallies.Blinds) :
    (∀ κ r, L.Done κ (u.view.rid, true) r → ∑ t, β r t * L.total κ (·.1.e r t) = L.total κ fun y => y.2 r - y.1.t r) ↔
    ∀ v ok w y, h.verdict u.view.rid = some (v, ok) → h.world v.rid = some w → m.sum (tag true v) (u.view.rid, true) = some y →
      ∀ r ∈ X.rings u.req.prog, y r = h.offset X w.2.2 true u.req.prog v r + h.blinded u.req.prog v (w.1, w.2.1) β r := by
  obtain ⟨⟨t, car, T⟩, w⟩ := Option.ne_none_iff_exists'.1 w
  obtain ⟨Lv, e, p, q⟩ := b.behind bh
  obtain ⟨shp, rb, kn⟩ := p ▸ b.shape f e
  obtain ⟨rfl, mem, vals, all⟩ := built_part f b w e p q
  have main {v ok} (vd : h.verdict u.view.rid = some (v, ok)) {j z} (mz : L.made (tag true v) j = some z)
      (oth : L.Others (tag true v) z.1.P j) : z.1 = frame X true u.req.prog v ∧ ∀ r ∈ X.rings u.req.prog,
      ((∑ t, β r t * L.total (tag true v) (·.1.e r t) = L.total (tag true v) fun y => y.2 r - y.1.t r) ↔
        (∑ l, ((m.seat (tag true v) l).map Committing.Seat.m).getD 0) r = h.offset X T true u.req.prog v r +
          h.blinded u.req.prog v (R.table u.req.prog, car) β r) := by
    obtain ⟨vr, y, ⟨l₀, hl₀⟩, vs⟩ := b.verdict _ _ _ vd
    obtain rfl : y = u.req := by
      obtain ⟨n₀, u₀, a₁, a₂, a₃, -⟩ := vs l₀ hl₀
      exact a₃.symm.trans (lone _ _ _ a₁ (a₂ ▸ vr)).1
    have part {l z} (mz : L.made (tag true v) l = some z) : ∃ n' u', c l n' = some u' ∧ u'.view.rid = u.view.rid ∧ u'.req = u.req ∧
        z.1 = frame X true u.req.prog u'.view ∧ ∀ L', cur h R l n' = some L' →
          z.2.1 = ownWith X h.bare true u.req.prog u'.view (L'.world (R.table u.req.prog)) l := by
      rcases (k.own _ l z.1 z.2.1 z.2.2 mz).2.2.2 with ⟨_, _, _, a, -⟩ | ⟨n', u', a₁, -, a₂, a₃, a₄⟩
      · exact absurd a tag_ne
      · have r := (tag_rid a₂).symm.trans vr
        have s := (lone _ _ _ a₁ r).1
        exact ⟨n', u', a₁, r, s, s ▸ a₃, s ▸ a₄⟩
    have fr : z.1 = frame X true u.req.prog v := by
      obtain ⟨n', u', -, r, -, a, -⟩ := part mz
      rw [a]; simp only [frame, r, vr]
    have same (l z') (e' : L.made (tag true v) l = some z') : z'.1 = frame X true u.req.prog v :=
      ((k.own _ j z.1 z.2.1 z.2.2 mz).2.2.1 l z' e').trans fr
    have inside (l z') (e' : L.made (tag true v) l = some z') : l ∈ u.req.prog.preparers \ G.corrupt := by
      have := (k.own _ l z'.1 z'.2.1 z'.2.2 e').2.1
      rwa [same l z' e'] at this
    have has (l) (hl : l ∈ u.req.prog.preparers \ G.corrupt) : ∃ z', L.made (tag true v) l = some z' := by
      by_cases a : l = j
      · exact ⟨z, a ▸ mz⟩
      · exact Option.ne_none_iff_exists'.1 (others_iff.1 oth l (mem_erase.2 ⟨a, by rwa [fr]⟩))
    refine ⟨fr, fun r hr => ?_⟩
    have sums := built_sums f shp rb (v := v) (T := T) b.known.1 kn mem vals (fun l => ((L.made (tag true v) l).map (·.2.1)).getD ⟨0, 0⟩)
      (fun l hl => by
        obtain ⟨z', e'⟩ := has l hl
        obtain ⟨n₁, u₁, a₁, r₁, -, -, a₂⟩ := part e'
        obtain ⟨n₂, u₂, Lr, Lw, x, b₁, b₂, b₃, -, b₅, b₆, b₇⟩ := all l hl
        obtain ⟨n₃, u₃, c₁, c₂, -⟩ := vs l hl
        obtain rfl := (lone _ _ _ a₁ r₁).2 _ _ b₁ b₂
        obtain rfl := (lone _ _ _ a₁ r₁).2 _ _ c₁ (c₂ ▸ vr)
        obtain rfl := Option.some.inj (a₁.symm.trans c₁)
        exact ⟨Lw, x, b₅, b₆.trans vr.symm, by simp only [e', Option.map_some, Option.getD_some, a₂ _ b₃, b₇, c₂]⟩) r
    have tot {A : Type} [AddCommMonoid A] (φ : E.tallies.Own → A) : L.total (tag true v) (fun z => φ z.1) =
        ∑ l ∈ u.req.prog.preparers \ G.corrupt, φ (((L.made (tag true v) l).map (·.2.1)).getD ⟨0, 0⟩) :=
      (total_on k _ inside).trans (sum_congr rfl fun l hl => by
        obtain ⟨z', e'⟩ := has l hl
        simp only [e', Option.map_some, Option.getD_some])
    have e₁ (t) : L.total (tag true v) (·.1.e r t) = testedOn (E := E) u.req.prog v (R.table u.req.prog, car) r t := by
      rw [tot fun d => d.e r t, ← sums.1, Finset.sum_apply]
    have e₂ : L.total (tag true v) (·.2) = ∑ l, ((m.seat (tag true v) l).map Committing.Seat.m).getD 0 := sum_congr rfl fun l _ => k.entry l
    simp only [e₁]
    rw [Entries.total_sub, tot fun d => d.t r, sums.2 hr, ← e₂, Entries.total_apply, blinded_add _ β, eq_sub_iff_add_eq, eq_comm, add_comm,
      add_assoc]
  constructor
  · rintro H v ok w' y vd w₁ sm r hr
    obtain rfl := Option.some.inj ((b.verdict _ _ _ vd).1 ▸ w₁ |>.symm.trans w)
    unfold Committing.State.sum at sm
    split_ifs at sm with ex
    obtain ⟨j, x, s, bl, oth⟩ := ex
    obtain ⟨z, mz, fz⟩ := k.made s
    obtain ⟨fr, key⟩ := main vd mz (k.others.2 (fz ▸ oth))
    cases sm
    exact (key r hr).1 (H _ r ⟨j, z, mz, fz ▸ bl, by rwa [fr], k.others.2 (fz ▸ oth)⟩)
  · intro H κ r dn
    obtain ⟨v, ok, vd, rfl⟩ := k.done κ _ r dn sh
    obtain ⟨j, z, mz, bl, hr, oth⟩ := dn
    obtain ⟨fr, key⟩ := main vd mz oth
    obtain ⟨x, s, fx, -⟩ := k.seat mz
    rw [fr] at hr
    rw [← fx] at bl oth
    have w' : h.world v.rid = some (R.table u.req.prog, car, T) := by rw [(b.verdict _ _ _ vd).1]; exact w
    refine (key r hr).2 (H v ok _ _ vd w' ?_ r hr)
    unfold Committing.State.sum
    rw [if_pos ⟨j, x, s, bl, k.others.1 oth⟩]

end RobustTools.Proof.Batch.Values

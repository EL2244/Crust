import Refine.SeedEngineFirm.Proof.Honest.Whole.Turn
/-! # The claims in work share the claims on the values of the table -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Whole
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit members
open seed_engine.program.firm (Test Last)
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of batch_of IsRing now_eq Good At key levelAt)
open Refine.SeedEngine.Batch.Check (ListOn keptAt)
open Refine.SeedEngineFirm.Desk (shownAt)
open Refine.SeedEngineFirm.Proof.Safe (moves mem_moves flows)
open Slots (Claims)
variable {R T' : Type} [CommRing R] {C : Field R T'} {pt slot : ℕ → R} {mk : Claims R → Spread} {t : Test} {c : ℕ × ℕ}
  {aes : Cipher} {k : ℕ → keys.Keys} {P Q : Plan} {T : Table} {x y z w : ℕ → Member} {d : ℕ} {m : ℕ → Bytes}

/-- The claims in work for ring c share claims τ on the values, and the places of Open up to round d show the left entries of τ. -/
def Tracked (C : Field R T') (pt slot : ℕ → R) (mk : Claims R → Spread) (P : Plan) (t : Test) (T : Table) (c : ℕ × ℕ) (x : ℕ → Member) (d : ℕ) : Prop :=
  ∃ σ τ, (∀ j ∈ members (preparers P), ∀ u ∈ (x j).works, key u = c → u.claims = mk (σ j)) ∧
    Tracks C pt slot P t (min (d - t.weighed.val) t.blocks.val.length) σ τ (valued C P t T) ∧
    ∀ a ∈ t.lasts.val, (step P a.place.val).round.val ≤ d → Slots.opened C P T.mem a = Slots.left C τ (valued C P t T) a.slot.val
/-- The test t is ring c of the plan P, and the table is sound for its rows. -/
structure Holds (C : Field R T') (pt slot : ℕ → R) (mk : Claims R → Spread) (P : Plan) (t : Test) (T : Table) (c : ℕ × ℕ) : Prop where
  ring : Ringed P t C pt slot mk
  firm : FirmOk P
  sited : Sited P
  test : testAt P c.1 c.2 = t
  rows : RowsOn C pt slot P t (pointsOf T) (valued C P t T)
  hold : RowsHold C P t (valued C P t T)
theorem test_key {u : Work} (et : testAt Q c.1 c.2 = t) (e : key u = c) : testAt Q u.check u.ring = t := by subst e; exact et
theorem handed_facts (F : FirmOk Q) {p kind ring n U s} (h : SeedEngineFirm.Handed Q p kind ring n U s) : (step Q p).parts.val = [] ∧ (step Q p).packed = none := by
  have ⟨_, _, _, _, _, _, _, _, _, _, pa, _, _, _, _, _, pk, _⟩ := F.steps p h.1.1
  exact ⟨List.eq_nil_iff_forall_not_mem.2 fun a ha => by simpa [h.2.2.1] using (pa.2 a ha).2.2.1,
    Option.eq_none_iff_forall_not_mem.2 fun u hu => by simpa [h.2.2.1] using (pk u hu).2.2.2.1⟩
theorem narrow_card (F : FirmOk Q) : Q.terms.f.val < (members Q.parties.narrow.val).card := by
  have := two_f F
  cases r : Q.run
  · rw [← Batch.Proof.listed_length, (batch_of F r).narrow, List.length_take, Batch.Proof.listed_length]; omega
  · rw [(online_of F r).unlinked.2.2.2.2.2]; exact lt_of_le_of_lt (by omega) this
section
variable (G : Holds C pt slot mk P t T c) (L : Later Q P) (r : IsRing Q c) (s : Steady aes k T Q x d) (S : Sends aes k T Q d x z y m)
include G L r
theorem test_at : testAt Q c.1 c.2 = t := (L.test r.1 _).symm.trans G.test
theorem test_in (F : FirmOk Q) : TestIn Q (tallies Q)[c.1]! t := test_at G L r ▸ r.test F
include s S
theorem in_work (a : t.weighed.val ≤ d) (b : d < (tallies Q)[c.1]!.commit.val) {j} (hj : j ∈ members (preparers Q)) : ∃ u ∈ (z j).works, key u = c := by
  have M := mid s S hj
  have D := M.pre.after.works
  rw [M.ready.1, M.start.2.2] at D
  exact List.mem_map.1 ((D.keys c).2 ⟨r, by rw [test_at G L r]; omega, b⟩)
/-- The weights. -/
theorem weighed (a : t.weighed.val ≤ d) (b : d < (tallies Q)[c.1]!.commit.val) (h : t.weighed.val < d → Tracked C pt slot mk P t T c x d) :
    Tracked C pt slot mk P t T c z d := by
  have F := s.common.firm
  have et := test_at G L r
  have I := test_in G L r F
  have new j (hj : j ∈ members (preparers Q)) u (hu : u ∈ (z j).works) (e : key u = c) : u ∈ (x j).works ∧ t.weighed.val < d ∨ t.weighed.val = d ∧
      Slots.RowsThere Q t (z j).mem ∧ Spread.first Q t (z j).mem (coinsOf (x j).views[d]! c.1 t.ring) = some u.claims := by
    have M := mid s S hj
    subst e
    refine (M.pre.works u hu).imp (fun q => ⟨q, ?_⟩) fun q => ?_
    · have := (M.pre.before.works.has q).2.1
      rwa [M.start.1, M.start.2.2, et] at this
    · obtain ⟨-, q1, -, q2, q3⟩ := q
      rw [M.ready.1] at q1 q2 q3
      rw [M.ready.2.2.1] at q1 q3
      rw [M.ready.2.2.2] at q3
      exact et ▸ ⟨q1, q2, q3⟩
  rcases a.lt_or_eq with a | a
  · obtain ⟨σ, τ, h1, h2⟩ := h a
    exact ⟨σ, τ, fun j hj u hu e => h1 j hj u ((new j (L.prep ▸ hj) u hu e).resolve_right fun q => by omega).1 e, h2⟩
  obtain ⟨j0, h0⟩ := someone F
  have all j (hj : j ∈ members (preparers Q)) u hu e := ((new j hj u hu e).resolve_left fun q => by omega).2
  have fst j (hj : j ∈ members (preparers Q)) (u : Work) (hu : u ∈ (z j).works) (e : key u = c) :
      (Slots.first C P t (z j).mem false (coinsOf (x j0).views[d]! c.1 t.ring) 0).map (mk ·.1) = some u.claims := by
    have := (all j hj u hu e).2
    rw [(G.ring.spread Q L.deg_eq.symm _).1, ((S.all.state j hj).2.2.2 j0 h0).2] at this
    rwa [show (fun a : Claims R × ℕ => mk a.1) = mk ∘ (·.1) from rfl, ← Option.map_map, ← first_later L F I, Option.map_map]
  have := G.ring.first (fun j => (z j).mem) _ (coinsOf (x j0).views[d]! c.1 t.ring) 0 (rowsOn_congr G.rows (fun j hj => by
    obtain ⟨u, hu, e⟩ := in_work G L r s S a.le b (L.prep ▸ hj)
    exact near_twins L F I (mid s S (L.prep ▸ hj)).near (all j (L.prep ▸ hj) u hu e).1) ⟨fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩) G.hold
  split at this
  · obtain ⟨u, hu, e⟩ := in_work G L r s S a.le b h0
    have f0 := fst j0 h0 u hu e
    rw [this j0] at f0; cases f0
  obtain ⟨σ, h1, h2⟩ := this
  refine ⟨σ, _, fun j hj u hu e => ?_, by rw [a, Nat.sub_self, Nat.zero_min]; exact h2, fun u hu le => ?_⟩
  · have := fst j (L.prep ▸ hj) u hu e
    rw [h1 j] at this
    exact (Option.some.inj this).symm
  · have := (I.lasts u hu).2.1
    rw [(L.step _ (I.lasts u hu).1.1.1).2] at le
    omega
variable (W : Words64) {X : Ext} (A : Aes X aes) (Al : Aligns X) (K : Keys k Q) (Tk : Takes T Q d y w m)
include W A Al K Tk
/-- A level. -/
theorem levelled (a : t.weighed.val ≤ d) (lt : d - t.weighed.val < t.blocks.val.length) (b : d + 1 < (tallies Q)[c.1]!.commit.val)
    (h : Tracked C pt slot mk P t T c z d) : Tracked C pt slot mk P t T c w (d + 1) := by
  have F := s.common.firm
  have et := test_at G L r
  have I := test_in G L r F
  have B := G.ring
  have len := (Safe.test_facts I).2.1
  obtain ⟨σ, τ, h1, h2, -⟩ := h
  rw [min_eq_left lt.le] at h2
  obtain ⟨l, el⟩ : ∃ l, d - t.weighed.val = l := ⟨_, rfl⟩
  rw [el] at h2 lt
  obtain ⟨H, ro⟩ := I.levels l lt
  obtain ⟨parts, pk⟩ := handed_facts F H
  obtain ⟨⟨lp, kind, ring, cnt⟩, sd, form, sl⟩ := H
  generalize ep : (nats t.levels.val)[l]! = p at lp kind ring cnt sd form sl ro parts pk
  obtain ⟨u, o, eu, eo⟩ := Safe.masked_of (F.steps p lp) (.inl kind)
  have hp : p ∈ places Q (d + 1) := (F.mem_places (by omega) (by obtain ⟨j, hj⟩ := someone F; exact (mid s S hj).sent.2.2)).2 ⟨lp, by omega⟩
  obtain ⟨wa, wo, -, rd, early⟩ := (flows F).wires p lp (u, o) (mem_moves.2 (.inl ⟨eu, eo⟩))
  dsimp only at wa wo rd early
  replace early := early.resolve_right fun q => by
    have := (Batch.Proof.Safe.local_bit (F.nodes _ wa.1) q.1).symm.trans (wa.2.1.trans (ring.trans B.ok.ring))
    rcases I.rules with q | q | q | ⟨-, q⟩ <;> cases this.trans (B.ok.ring.symm.trans q.ring)
  have hand j (hj : j ∈ members (preparers Q)) : Slots.GroupsThere Q t (z j).mem l ∧ (z j).mem.handed p = C.wrap (Slots.values C P t (σ j) (z j).mem l j) := by
    obtain ⟨v, hv, e⟩ := in_work G L r s S a (by omega) hj
    have M := mid s S hj
    have := (M.pre.hands (M.start.1 ▸ apart_of G.sited L) v hv).1
    rw [M.start.1, M.start.2.1, M.start.2.2, test_key et e, el, ep, h1 j (L.prep ▸ hj) v hv e,
      ((B.spread Q L.deg_eq.symm _).2 _).1, values_later L] at this
    exact this (len ▸ lt)
  obtain ⟨sum, -⟩ := B.level l lt (fun j => (z j).mem) _ σ τ h2 (groups_of B.ok G.rows fun wt j hj _ f =>
    near_factor L F I (mid s S (L.prep ▸ hj)).near (hand j (L.prep ▸ hj)).1 wt f)
  obtain ⟨μ, mask⟩ := s.early _ wa.1 early
  have slot0 : (node Q u.val).slot.val = 0 := by
    obtain ⟨q, hq, e⟩ := List.mem_map.1 (ep ▸ bang_mem (l := nats t.levels.val) (by simpa [len] using lt))
    rw [← (L.node _ wa.1).2]
    refine (G.sited.tests _ (bang_mem (L.ring r).1) t (G.test ▸ bang_mem (by simpa [ringsOf] using (L.ring r).2))).1 q hq u ?_
    rw [e, (L.step p lp).2]; exact eu
  rw [wa.2.1, wa.2.2, ring, slot0, ← shared_terms L.fixed.1, ← L.prep, ← L.fixed.1] at mask
  obtain ⟨m1, m2, m3⟩ := B.reads.lists (F.toFramed.sized lp).pos mask
  obtain ⟨v1, v2⟩ := level_lists B G.firm m3 (by rw [m2, cnt]; simp) (fun j => by rw [m2, cnt]; simp [Slots.values]) sum
  have held j (hj : j ∈ members (preparers Q)) : (z j).mem.points u.val = T.points j u.val ∧ (y j).mem.points u.val = T.points j u.val := by
    have M := mid s S hj
    have ow := M.post.owed p (by rw [M.ready.1, M.ready.2.2.1]; exact hp)
    have := M.near.1 _ (early_off early) (ow.1.1 (M.ready.1 ▸ kind) u (M.ready.1 ▸ eu))
    exact ⟨this.symm, (M.post.mem.2 _ (M.ready.1 ▸ early_off early)).trans this.symm⟩
  generalize he : C.wrap (List.zipWith _ _ _) = e at v1 v2
  have shown := Round.place_shows (v := e) S.all hp pk (by
    rw [Worth, if_pos (.inl kind), decoded, pk, parts, sd, ring, sl, ← m2]
    refine ⟨e, fun _ => .none, ?_, nofun, rfl⟩
    rw [L.prep] at v1 m1
    refine (shared_terms L.fixed.1).1 (shared_more v1 (fun _ => id) le_rfl fun j hj => ?_)
    simp only [masked, form, eu, Option.elim_none, Option.elim_some, (hand j hj).2, (held j hj).1, ← m1 j hj]) (lengths W A Al K s S)
  obtain ⟨e', he', after⟩ := replied s S Tk hp
  cases shown.symm.trans he'
  have kept j (hj : j ∈ members (preparers P)) : (w j).mem.points o.val = (C.wrap (C.values (T.points j u.val))).add e ∧ T.points j o.val = (w j).mem.points o.val := by
    have q := (after j (L.prep ▸ hj)).2 (oneOut_of G.sited L) u eu o eo
    rw [(held j (L.prep ▸ hj)).2, m1 j hj] at q
    exact ⟨q, (Tk.each j (L.prep ▸ hj)).2.1.1 _ (by rw [q, ← he, B.reads.add]; exact B.reads.there _)⟩
  have eoP : (step P p).out = some o := (L.step p lp).2 ▸ eo
  have : Nonempty Member := ⟨x 0⟩
  choose! v p1 p2 p3 back fore using fun j hj => carried (j := j) s S Tk hj
  obtain ⟨j0, h0⟩ := someone F
  have folds j (hj : j ∈ members (preparers Q)) u (hu : u ∈ (z j).works) (e : key u = c) u' (f : Folds (v j) (d + 1) u u') :
      Slots.GroupsThere Q t (w j).mem l ∧ (Slots.fold C P t (σ j) (w j).mem l (coinsOf (w j0).views[d + 1]! c.1 t.ring) 0).map (·.1.map mk) =
        some (some u'.claims) := by
    have := f.2.1
    rw [p1 j hj, p2 j hj, p3 j hj, Tk.views j hj j0 h0, test_key et e, show d + 1 - t.weighed.val - 1 = l by omega,
      h1 j (L.prep ▸ hj) u hu e, ((B.spread Q L.deg_eq.symm _).2 _).2.2, fold_later L I lt, show u.check = c.1 from congrArg (·.1) e] at this
    exact (this (by omega)).imp_right (·.2)
  have op : Safe.Open Q (d + 1) (d + 1) c := ⟨by rw [et]; omega, b⟩
  have := (B.level l lt (fun j => (w j).mem) _ σ τ h2 (groups_of B.ok G.rows fun wt j hj _ f => by
    obtain ⟨u, hu, e, u', q⟩ := fore j (L.prep ▸ hj) c r op
    have cv := (Tk.each j (L.prep ▸ hj)).2.1
    exact near_factor L F I ⟨fun a _ => cv.1 a, cv.2⟩ (folds j (L.prep ▸ hj) u hu e u' q).1 wt f)).2 (coinsOf (w j0).views[d + 1]! c.1 t.ring) 0 (by
      simp only [keptAt, ep, eoP, Option.elim_some, valued, (L.node _ wo.1).2, rd, ro]
      rw [if_pos (by omega)]
      exact interp_eq B G.firm (Check.Proof.on_congr v2 fun j hj => by rw [(kept j hj).2, (kept j hj).1]) (by rw [(L.node _ wo.1).2, wo.2.2, cnt]; simp))
    (Check.Proof.on_congr v2 fun j hj => by simp only [keptAt, ep, eoP, Option.elim_some, (kept j hj).1])
  obtain ⟨u0, hu0, e0, u0', q0⟩ := fore j0 h0 c r op
  have f0 := (folds j0 h0 u0 hu0 e0 u0' q0).2
  split at this
  · rw [this j0] at f0; cases f0
  · rw [this j0] at f0; cases f0
  obtain ⟨σ', g1, g2⟩ := this
  refine ⟨σ', _, fun j hj u' hu e => ?_, by rw [show min (d + 1 - t.weighed.val) t.blocks.val.length = l + 1 by omega]; exact g2, fun u hu le => ?_⟩
  · obtain ⟨u, hu, f⟩ := back j (L.prep ▸ hj) u' hu
    have := (folds j (L.prep ▸ hj) u hu (f.1.symm.trans e) u' f).2
    rw [g1 j] at this
    exact (Option.some.inj (Option.some.inj this)).symm
  · have := (I.lasts u hu).2.1
    rw [(L.step _ (I.lasts u hu).1.1.1).2] at le
    omega
/-- The rounds after the last level. -/
theorem opened (a : t.weighed.val ≤ d) (lt : t.blocks.val.length ≤ d - t.weighed.val) (h : Tracked C pt slot mk P t T c z d) :
    Tracked C pt slot mk P t T c w (d + 1) := by
  have F := s.common.firm
  have et := test_at G L r
  have I := test_in G L r F
  have B := G.ring
  have len := (Safe.test_facts I).2.1
  obtain ⟨σ, τ, h1, h2, h3⟩ := h
  rw [min_eq_right lt] at h2
  refine ⟨σ, τ, fun j hj u' hu e => ?_, by rw [min_eq_right (by omega)]; exact h2, fun u hu le => ?_⟩
  · obtain ⟨v, p1, -, -, back, -⟩ := carried s S Tk (L.prep ▸ hj)
    obtain ⟨u, hu, f⟩ := back u' hu
    have e' := f.1.symm.trans e
    rw [f.2.2 (by rw [p1, test_key et e']; omega)]
    exact h1 j hj u hu e'
  refine le.lt_or_eq.elim (fun q => h3 u hu (by omega)) fun q => ?_
  obtain ⟨H, -, before, -⟩ := I.lasts u hu
  obtain ⟨parts, pk⟩ := handed_facts F H
  obtain ⟨⟨lp, kind, ring, cnt⟩, sd, form, sl⟩ := H
  rw [(L.step _ lp).2] at q
  have hp : u.place.val ∈ places Q (d + 1) := (F.mem_places (by omega) (by obtain ⟨j, hj⟩ := someone F; exact (mid s S hj).sent.2.2)).2 ⟨lp, q⟩
  have st := (F.steps _ lp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp only [kind] at st
  have sub := fun j => Round.sender_mem (j := j) F.toFramed lp
  have shown := Round.place_shows (v := C.wrap [Slots.left C τ (valued C P t T) u.slot.val]) S.all hp pk (by
    rw [Worth, if_pos (.inr kind), decoded, pk, parts, ring, sl, cnt]
    refine ⟨_, fun _ => .none, ?_, nofun, rfl⟩
    have on' := (B.last (fun j => (z j).mem) _ σ τ h2).1 u hu
    refine (shared_terms L.fixed.1).1 (shared_more (B.reads.shared (Y := fun j => [Slots.left C (σ j) (z j).mem u.slot.val]) (V := [_])
      (Check.Proof.on_map [()] fun _ _ => on')) (L.prep ▸ sub) (by have := narrow_card F; rw [sd, L.fixed.1]; simp; omega) fun j hj => ?_)
    obtain ⟨v, hv, e⟩ := in_work G L r s S a (by omega) (sub j hj)
    have M := mid s S (sub j hj)
    have := (M.pre.hands (M.start.1 ▸ apart_of G.sited L) v hv).2
    rw [M.start.1, M.start.2.1, M.start.2.2, test_key et e, h1 j (L.prep ▸ sub j hj) v hv e] at this
    simp only [masked, form, st.1.1, Option.elim_none, this u hu q (SeedEngine.Proof.mem_members.1 hj).2, ((B.spread Q L.deg_eq.symm _).2 _).2.1])
    (lengths W A Al K s S)
  obtain ⟨e', he', after⟩ := replied s S Tk hp
  cases shown.symm.trans he'
  obtain ⟨j0, h0⟩ := someone F
  obtain ⟨v, ev⟩ := Option.isSome_iff_exists.1 st.1.2.2
  have q := (after j0 h0).1 v ev
  have := ((Tk.each j0 h0).2.1.2 _ (q ▸ B.reads.there _)).trans q
  rw [← opened_later L I hu, Slots.opened, Check.shownAt, ev, Option.elim_some, show T.mem.publics v.val = _ from this, B.reads.back]
  rfl
end
/-- **The claims are tracked** from their weights to their commit. -/
theorem tracked (G : Holds C pt slot mk P t T c) (W : Words64) {X : Ext} (A : Aes X aes) (Al : Aligns X) (K : Keys k P) (s : Steady aes k T Q x d) :
    Later Q P → IsRing Q c → t.weighed.val < d → d < (tallies Q)[c.1]!.commit.val → Tracked C pt slot mk P t T c x d := by
  induction s with
  | first => exact fun _ _ a => absurd a (Nat.not_lt_zero _)
  | round Q x d z y m w s S Tk _ ih =>
    intro L r a b
    have K' : Keys k Q := by rwa [Keys, L.prep, L.fixed.1] at K
    have h := weighed G L r s S (by omega) (by omega) fun q => ih L r q (by omega)
    exact (Nat.lt_or_ge _ _).elim (levelled G L r s S W A Al K' Tk (by omega) · b h) (opened G L r s S W A Al K' Tk (by omega) · h)
  | calm Q x d Q' y s o _ _ cm ih =>
    intro L r a b
    have r' := o.rings c r (by rwa [test_at G L r])
    obtain ⟨σ, τ, h1, h2⟩ := ih (o.later _ L) r' a (((o.later _ .refl).tally _ r'.1).2.2 ▸ b)
    exact ⟨σ, τ, fun j hj u hu => h1 j hj u ((cm j ((o.later _ L).prep ▸ hj)).2.1 ▸ hu), h2⟩

end Refine.SeedEngineFirm.Honest.Whole

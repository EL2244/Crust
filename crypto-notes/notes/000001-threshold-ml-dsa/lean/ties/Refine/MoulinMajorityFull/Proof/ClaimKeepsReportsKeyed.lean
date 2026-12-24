import Refine.MoulinMajorityFull.Proof.ClaimTie
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type} {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {pq : QParts B W} {n : ℕ} {hist : List Point}
  {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}

theorem wire_rec_report (ht : Tied k N fin out last X pq n hist w t) {z} (hz : z ∈ t.below.1.1.stored) :
    ∃ rep, (z.1, rep) ∈ t.held.disk ∧ rep.name = z.2.1 ∧ z.2.2.1.rho = rep.rho ∧ z.2.2.1.t = rep.t ∧
      ∃ xr ∈ w.committees, xr.1 = z.2.2.1.committee ∧ hashOf X xr.2 = rep.committee := by
  obtain ⟨e, he, e1, e2, e3, e4, x, hx, x1, x2⟩ := ht.wire.recsOf z hz
  obtain ⟨rep, r1, r2, r3, r4, r5, -⟩ := ht.ledger.storedRep e he
  refine ⟨rep, by rw [e1]; exact r1, by rw [r3, e2], by rw [e3, r4], by rw [e4, r5], (x.1, x.2.1), ?_, x2.symm, ?_⟩
  · rw [← ht.committees.world]; exact List.mem_map_of_mem hx
  · rw [r2, ← x1]; exact (ht.committees.hashes x hx).symm

theorem disk_report_rec (ht : Tied k N fin out last X pq n hist w t) (hnd : (t.state.stored.map (·.1)).Nodup)
    {y : Party G × KeyInfo × Vals} (hy : y ∈ t.state.stored) {rep} (hd : (y.1, rep) ∈ t.held.disk) :
    ∃ a r, w.HoldsShare k (k.host y.1) a r ∧ r.report X = rep ∧ r.party = G.point y.1 ∧ r.share = y.2.2 := by
  obtain ⟨a, r, hr, hrep⟩ := ht.ledger.dutyRec y.1 rep hd
  have hD := ht.disks (k.host y.1)
  obtain ⟨e, he, e1, e2, e3⟩ := hD.ofDuty (y.1, rep) hd rfl
  have hr' := hr
  obtain ⟨-, ha, b, hb, hs⟩ := hr'
  have hhome : e.committee = List.ofFn a := by rw [e2, ha, ← hrep]; rfl
  obtain ⟨e', he', f1, -, f3, r', hs', -⟩ := hD.toStored a b hb
  obtain rfl : e' = e := ht.stored.once e' he' e he (f1.trans e3.symm) (f3.trans hhome.symm)
  obtain ⟨g1, c1, n1, b1⟩ := savedIn_eq_some.1 hs
  obtain ⟨g2, c2, n2, b2⟩ := savedIn_eq_some.1 hs'
  obtain rfl : r' = r := Saved.bytes_inj g2 g1 c2 c1 (b2.trans b1.symm)
  refine ⟨a, r', hr, hrep, ?_, ?_⟩
  · have h := hD.keyShares (List.ofFn a) r'.called (by simp) g1.called
    obtain ⟨e4, h4⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨e', he', decide_eq_true ⟨hhome, n2.symm, e3⟩⟩ :
      (t.st.stored.find? fun e => e.committee = List.ofFn a ∧ e.called = r'.called ∧ e.host = k.host y.1).isSome)
    have p4 := List.find?_some h4
    simp only [decide_eq_true_eq] at p4
    obtain rfl : e4 = e' := ht.stored.once e4 (List.mem_of_find?_eq_some h4) e' he' (p4.2.2.trans e3.symm) (p4.1.trans hhome.symm)
    rw [h4] at h
    unfold diskKeyShare at h
    rw [show digOf (List.ofFn a) = a from by
      funext i; unfold digOf; rw [List.getD_eq_getElem _ _ (by simp)]; exact List.getElem_ofFn _, hb] at h
    simp only [hs] at h
    rw [← e1]
    split at h
    · split_ifs at h
      · simpa using congrArg (Option.map (·.1)) h
      · simp at h
    · simpa using congrArg (Option.map (·.1)) h
  · obtain ⟨y', hy', s1, -⟩ := ht.ledger.shares _ a r' hr
    have hex : ∃ x ∈ t.st.stored, decide (x.host = k.host y.1 ∧ x.committee = List.ofFn a) = true := ⟨e', he', decide_eq_true ⟨e3, hhome⟩⟩
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (List.findIdx?_isSome.trans (List.any_eq_true.2 hex) :
      (t.st.stored.findIdx? fun x => decide (x.host = k.host y.1 ∧ x.committee = List.ofFn a)).isSome = true)
    obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
    simp only [decide_eq_true_eq] at hp
    have e5 : t.st.stored[i] = e' := ht.stored.once _ (List.getElem_mem hlt) e' he' (hp.1.trans e3.symm) (hp.2.trans hhome.symm)
    obtain ⟨y2, h2, s2, -⟩ := ht.ledger.recs.2 i e' (by rw [List.getElem?_eq_getElem hlt, e5])
    have hpl : t.st.placeOf (k.host y.1) a = i := by unfold St.placeOf; rw [hi]; rfl
    rw [hpl, h2] at hy'
    obtain rfl := Option.some_inj.1 hy'
    rw [← s1, List.inj_on_of_nodup_map hnd (List.mem_of_getElem? h2) hy (s2.trans e1)]

theorem reportsKeyed_of_named (ht : Tied k N fin out last X pq n hist w t) (hrn : ReportsNamed k t.below t.held w)
    (hm : NamesMatch t.below) (hnd : (t.state.stored.map (·.1)).Nodup) : ReportsKeyed k X t.state w := by
  have H : ∀ rep, w.Reported rep → ∃ x : Party G × KeyInfo, rep.Reads ∧ (∃ keys, (x.1, rep.name, x.2, keys) ∈ t.below.1.1.stored) ∧
      x ∈ t.state.reports ∧ (x.1, rep) ∈ t.held.disk ∧
      (rep.origin ≠ [] → ∃ y ∈ t.below.1.1.stored, y.2.1 = rep.origin ∧ y.2.2.1.keyNo = x.2.keyNo) := by
    rintro rep ⟨e, he, rb, h1, h2⟩
    obtain ⟨j, key, keys, -, a, b, c, d⟩ := hrn e he rb rep h1 h2
    exact ⟨(j, key), (reportIn_eq_some.1 h2).1, ⟨keys, a⟩, b, c, d⟩
  choose f hf using H
  have link : ∀ rep rep' (h : w.Reported rep) (h' : w.Reported rep'), rep.origin = rep'.name → (f rep h).2.keyNo = (f rep' h').2.keyNo := by
    intro rep rep' h h' e
    obtain ⟨r', ⟨keys, a⟩, -⟩ := hf rep' h'
    obtain ⟨y, hy, y1, y2⟩ := (hf rep h).2.2.2.2 (by rw [e]; intro u; have := r'.2.1; rw [u] at this; cases this)
    rw [← y2, (hm.2 y hy _ a).1.1 (y1.trans e)]
  refine ⟨fun rep => if h : w.Reported rep then some (f rep h) else none, fun rep h => ⟨f rep h, dif_pos h, (hf rep h).2.2.1, ?_⟩,
    fun rep rep' x x' h h' hl e e' => ?_⟩
  · obtain ⟨-, ⟨keys, a⟩, -, c, -⟩ := hf rep h
    obtain ⟨rep0, d0, n0, r0, t0, xr, hxr, x1, x2⟩ := wire_rec_report ht a
    obtain rfl : rep0 = rep := ht.grantFacts.names _ d0 _ c rfl n0
    refine ⟨r0, t0, ⟨xr, hxr, x1, x2⟩, fun y hy hkey _ => ?_⟩
    have hmem : (y.1, y.2.1) ∈ t.below.1.1.stored.map fun x => (x.1, x.2.2.1) := by
      rw [hm.1]; exact List.mem_map_of_mem (f := fun y => (y.1, y.2.1)) hy
    obtain ⟨z, hz, ez⟩ := List.mem_map.1 hmem
    obtain ⟨z1, z2⟩ := Prod.mk.inj ez
    have zn : z.2.1 = rep0.name := (hm.2 z hz _ a).1.2 (z2.trans hkey)
    obtain ⟨rep1, d1, n1, -, -, xr', hxr', x1', x2'⟩ := wire_rec_report ht hz
    obtain rfl : xr' = xr := ht.ledger.committeesOnce xr' hxr' xr hxr (Or.inl (by rw [x1', x1, z2, hkey]))
    obtain rfl : rep1 = rep0 := ht.ledger.diskNames _ d1 _ c (x2'.symm.trans x2) (n1.trans zn)
    exact disk_report_rec ht hnd hy (z1 ▸ d1)
  · simp only [dif_pos h] at e; simp only [dif_pos h'] at e'
    obtain rfl := Option.some_inj.1 e; obtain rfl := Option.some_inj.1 e'
    exact hl.elim (link rep rep' h h') fun u => (link rep' rep h' h u).symm
theorem reportsKeyed_of_matches (ht : Tied k N fin out last X pq n hist w t) (hm : NamesMatch t.below)
    (hnd : (t.state.stored.map (·.1)).Nodup) : ReportsKeyed k X t.state w := reportsKeyed_of_named ht ht.reports hm hnd
end Refine.MoulinMajorityFull

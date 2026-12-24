import Refine.MoulinMajorityFull.Proof.ClaimSide
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {pq : QParts B W} {X : Tables}
  {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}

theorem endedL_one {s : OnState G} {c : ℕ} {H H' : Here G} {keep keep' : OutputShares} {y y' : ReadyBatch}
    (h : EndedL s c H keep (some y)) (h' : EndedL s c H' keep' (some y')) : H.l.task = H'.l.task ∧ H.l.n = H'.l.n ∧ y = y' := by
  obtain ⟨l, e, a, hl, hS, -, hat, ha, -, -, -, hk, -⟩ := h
  obtain ⟨l', e', a', hl', hS', -, hat', ha', -, -, -, hk', -⟩ := h'
  obtain rfl : l = l' := Option.some_inj.mp (hl.symm.trans hl')
  obtain rfl : e = e' := Sum.inr.inj (hat.symm.trans hat')
  obtain rfl : a = a' := Option.some_inj.mp (ha.symm.trans ha')
  exact ⟨hS.t.symm.trans hS'.t, hS.n.symm.trans hS'.n, by simpa using hk.symm.trans hk'⟩

theorem committee_of_number (ht : Tied k N fin out last X pq n hist w t) {x y : ℕ × Bytes × Bytes} (hx : x ∈ t.st.committees)
    (hy : y ∈ t.st.committees) (e : x.1 = y.1) : x.2.2 = y.2.2 := by
  have m : ∀ z ∈ t.st.committees, (z.1, z.2.1) ∈ w.committees := fun z hz => ht.committees.world ▸ List.mem_map_of_mem hz
  have := ht.ledger.committeesOnce _ (m x hx) _ (m y hy) (Or.inl e)
  rw [ht.committees.hashes x hx, ht.committees.hashes y hy, (Prod.mk.inj this).2]

theorem partiesOf_listed (ht : Tied k N fin out last X pq n hist w t) {r : RunOf G} {tk : MoulinMajority.Task G} (hk : r.kind = 2)
    (hl : r.Listed t.st.committees tk) {d : Bytes} (hd : decodeParts d = some r.parts) (h4 : r.parts.getD 1 [] ≠ [4])
    (j : Party G) : w.SignsIn d j ↔ j ∈ tk.parties := by
  obtain ⟨S, key, K, rfl, ⟨x, hx, x1, x2⟩, rfl, -⟩ := hl (Or.inl hk)
  simp only [Task.parties, Finset.mem_filter, Setup.members, Finset.mem_univ, true_and, List.contains_iff_mem]
  constructor
  · rintro ⟨p, hp, z, hz, z1, z2, z3⟩
    obtain rfl : r.parts = p := Option.some_inj.mp (hd.symm.trans hp)
    rw [if_neg h4] at z3
    rw [← ht.committees.world] at hz
    obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
    obtain rfl : z' = x := ht.committees.inj z' hz' x hx (by rw [ht.committees.hashes z' hz', x2]; exact z1)
    exact ⟨z2.trans x1, z3⟩
  · rintro ⟨a, b⟩
    exact ⟨r.parts, hd, (x.1, x.2.1), ht.committees.world ▸ List.mem_map_of_mem hx,
      by rw [← x2, ht.committees.hashes x hx], a.trans x1.symm, by rw [if_neg h4]; exact b⟩

theorem partiesOf_packed (hG : G.Ok) (ht : Tied k N fin out last X pq n hist w t) {r : RunOf G} {tk : MoulinMajority.Task G} (hk : r.kind = 2)
    (hl : r.ListedAll t.st.committees tk) (hs : r.slots ≠ 0) (hp : r.passed = true) {d : Bytes}
    (hd : decodeParts d = some r.parts) (h4 : r.parts.getD 1 [] = [4]) (hw : r.w = ((r.parts.getD 6 []).getD 1 0).val)
    (hsort : ∀ x ∈ t.st.committees, x.2.2 = r.parts.getD 3 [] → (r.parts.getD 4 []).tail =
      ((((G.members x.1).filter fun i => (r.parts.getD 4 []).tail.contains (.ofNat 256 (G.point i))).sort (· ≤ ·)).map
        fun i => (.ofNat 256 (G.point i) : Fin 256)))
    (j : Party G) : w.SignsIn d j ↔ j ∈ tk.parties := by
  obtain ⟨S, key, K, e, ⟨x, hx, x1, x2⟩, hS, hK⟩ := hl (Or.inl hk)
  rw [if_pos hp] at e
  rw [if_neg hs] at hK
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hs
  subst e; subst hK
  have hold : ((Task.batch S key ⟨((r.parts.getD 2 []).headD 0).val, r.slots, r.w⟩).afterCommit).parties =
      ((S.sort (· ≤ ·)).take r.w).toFinset := by
    rw [hk']; rfl
  rw [hold]
  have hL := hsort x hx x2
  rw [x1, ← hS] at hL
  have inj : ∀ i ∈ G.members key.committee, ∀ i' ∈ G.members key.committee,
      (.ofNat 256 (G.point i) : Fin 256) = .ofNat 256 (G.point i') → i = i' := by
    intro i hi i' hi' e
    have a := (hG.1 i).2; have b := (hG.1 i').2
    have v := congrArg Fin.val e
    simp only [Fin.val_ofNat] at v
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at v
    exact ((hG.2 key.committee).1).injOn hi hi' v
  constructor
  · rintro ⟨p, hp', z, hz, z1, z2, z3⟩
    obtain rfl : r.parts = p := Option.some_inj.mp (hd.symm.trans hp')
    rw [if_pos h4, ← hw, hL, ← List.map_take] at z3
    rw [← ht.committees.world] at hz
    obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
    obtain rfl : z' = x := ht.committees.inj z' hz' x hx (by rw [ht.committees.hashes z' hz', x2]; exact z1)
    obtain ⟨i, hi, hij⟩ := List.mem_map.1 z3
    have hiS : i ∈ S := (Finset.mem_sort _).1 (List.mem_of_mem_take hi)
    have hiH : i ∈ G.members key.committee := by rw [hS] at hiS; exact (Finset.mem_filter.1 hiS).1
    have hjH : j ∈ G.members key.committee := by simp only [Setup.members, Finset.mem_filter, Finset.mem_univ, true_and]; exact z2.trans x1
    obtain rfl := inj i hiH j hjH hij
    exact List.mem_toFinset.2 hi
  · intro hj
    have hj' := List.mem_toFinset.1 hj
    have hjS : j ∈ S := (Finset.mem_sort _).1 (List.mem_of_mem_take hj')
    have hjH : G.committee j = key.committee := by
      rw [hS] at hjS
      simpa only [Setup.members, Finset.mem_filter, Finset.mem_univ, true_and] using (Finset.mem_filter.1 hjS).1
    refine ⟨r.parts, hd, (x.1, x.2.1), ht.committees.world ▸ List.mem_map_of_mem hx,
      by rw [← x2, ht.committees.hashes x hx], hjH.trans x1.symm, ?_⟩
    rw [if_pos h4, ← hw, hL, ← List.map_take]
    exact List.mem_map_of_mem hj'

theorem partiesOf_listedAll (hG : G.Ok) (ht : Tied k N fin out last X pq n hist w t) {r : RunOf G} {tk : MoulinMajority.Task G} (hk : r.kind = 2)
    (hl : r.ListedAll t.st.committees tk) (hsp : r.slots = 0 ∨ r.passed = true) {d : Bytes} (hd : decodeParts d = some r.parts)
    (h4 : r.parts.getD 1 [] = [4] ↔ r.slots ≠ 0) (hw : r.slots ≠ 0 → r.w = ((r.parts.getD 6 []).getD 1 0).val)
    (hsort : r.slots ≠ 0 → ∀ x ∈ t.st.committees, x.2.2 = r.parts.getD 3 [] → (r.parts.getD 4 []).tail =
      ((((G.members x.1).filter fun i => (r.parts.getD 4 []).tail.contains (.ofNat 256 (G.point i))).sort (· ≤ ·)).map
        fun i => (.ofNat 256 (G.point i) : Fin 256)))
    (j : Party G) : w.SignsIn d j ↔ j ∈ tk.parties := by
  by_cases hs : r.slots = 0
  · exact partiesOf_listed ht hk (hl.k0 hs) hd (fun e => h4.1 e hs) j
  · exact partiesOf_packed hG ht hk hl hs (hsp.resolve_left hs) hd (h4.2 hs) (hw hs) (hsort hs) j

theorem stored_file (ht : Tied k N fin out last X pq n hist w t) {e : KeptShare G} (he : e ∈ t.st.stored) :
    k.host e.party = e.host ∧ ∃ a b r, List.ofFn a = e.committee ∧ w.disk e.host a = some b ∧ savedIn X r.called b = some r ∧
      r.called = e.called ∧ hashOf X r.committee = e.committee := by
  obtain ⟨a, b, ha, hb⟩ := (ht.disks e.host).ofStored e he rfl
  obtain ⟨e', he', hh', hk', hho', r, hr, hro, -⟩ := (ht.disks e.host).toStored a b hb
  obtain rfl : e = e' := ht.stored.once e he e' he' hh'.symm (by rw [hho', ha])
  have hc : r.called = e.called := (savedIn_eq_some.1 hr).2.2.1
  exact ⟨hk', a, b, r, ha, hb, hc ▸ hr, hc, hro⟩

theorem rec_at_place (ht : Tied k N fin out last X pq n hist w t) (hs : RelaySide t.st) {x : KeptShare G}
    (hx : x ∈ t.st.stored) (hh : k.host x.host = x.host) {z : Party G × KeyInfo × Vals} (hz : z ∈ t.state.stored) (hseat : z.1 = x.party) :
    ∃ a' rec, w.HoldsShare k x.host a' rec ∧ List.ofFn a' = x.committee ∧ rec.called = x.called ∧
      t.state.stored[t.st.placeOf x.host a']? = some z := by
  obtain ⟨hhost, a, b, r, ha, hb, hr, hc, hro⟩ := stored_file ht hx
  refine ⟨a, r, ⟨hh, by rw [ha, hro], b, hb, hr⟩, ha, hc, ?_⟩
  obtain ⟨i, hi, hzi⟩ := List.getElem_of_mem hz
  have hi' : i < t.st.stored.length := by rw [ht.ledger.recs.1]; exact hi
  obtain ⟨y, hy, y1, -⟩ := ht.ledger.recs.2 i _ (List.getElem?_eq_getElem hi')
  have hzi' : t.state.stored[i]? = some z := by rw [List.getElem?_eq_getElem hi, hzi]
  obtain rfl : z = y := Option.some_inj.mp (hzi'.symm.trans hy)
  have hm : t.st.stored[i] ∈ t.st.stored := List.getElem_mem hi'
  have es : t.st.stored[i].party = x.party := y1.symm.trans hseat
  have eh : t.st.stored[i].host = x.host := by rw [← (stored_file ht hm).1, es, hhost]
  have eo : t.st.stored[i].committee = List.ofFn a := by
    obtain ⟨u, hu, u1, u2⟩ := hs.homes _ hm
    obtain ⟨v, hv, v1, v2⟩ := hs.homes _ hx
    rw [ha, ← u2, ← v2]; exact committee_of_number ht hu hv (by rw [u1, v1, es])
  have hp : t.st.placeOf x.host a = i := by
    unfold St.placeOf
    rw [(List.findIdx?_eq_some_iff_getElem (i := i)).2 ⟨hi', by simp [eh, eo], fun j hj hc => ?_⟩]; · rfl
    simp only [decide_eq_true_eq] at hc
    exact List.pairwise_iff_getElem.1 hs.once j i (hj.trans hi') hi' hj ⟨hc.1.trans eh.symm, hc.2.trans eo.symm⟩
  rw [hp]; exact hzi'
end Refine.MoulinMajorityFull

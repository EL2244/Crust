import Refine.MoulinMajorityFull.Proof.ClaimCombinedVerdict
import Refine.MoulinMajorityFull.Proof.ClaimKeys
open MoulinMajority MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {B W : Type}

theorem keys_digOf_ofFn (a : Dig) : digOf (List.ofFn a) = a := by
  funext i
  simp only [digOf, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Option.getD_some, i.isLt, dite_true]

section
variable {k : Kit G} {N : ℕ} {X : Tables} {pq : QParts B W} {n : ℕ} {hist : List Point}
  {w : World (partyQ (G := G) pq) X} {t : Beside k N (finEnd (G := G)) outEnd (lost 0)}

theorem rec_stored (ht : Tied k N finEnd outEnd (lost 0) X pq n hist w t) {h : Party G} {a : Dig} {r : Saved}
    (hr : w.HoldsShare k h a r) : ∃ e ∈ t.st.stored, e.host = h ∧ k.host e.party = h ∧ e.committee = List.ofFn a ∧ e.called = r.called ∧
      r.party = G.point e.party := by
  obtain ⟨-, -, b, hb, hs⟩ := hr
  obtain ⟨e, he, ehost, eseat, ehome, r0, hs0, -⟩ := (ht.disks h).toStored a b hb
  have hsr := savedIn_eq_some.1 hs
  have hs0r := savedIn_eq_some.1 hs0
  have hr0 : r0 = r := Saved.bytes_inj hs0r.1 hsr.1 hs0r.2.1 hsr.2.1 (hs0r.2.2.2.trans hsr.2.2.2.symm)
  subst hr0
  have ecalled : e.called = r0.called := hs0r.2.2.1.symm
  refine ⟨e, he, ehost, eseat, ehome, ecalled, ?_⟩
  have hfind : (t.st.stored.find? fun e' => decide (e'.committee = List.ofFn a ∧ e'.called = r0.called ∧ e'.host = h)) = some e := by
    cases hf : t.st.stored.find? (fun e' => decide (e'.committee = List.ofFn a ∧ e'.called = r0.called ∧ e'.host = h)) with
    | none =>
      have := List.find?_eq_none.1 hf e he
      simp only [decide_eq_true_eq, not_and] at this
      exact absurd ehost (this ehome ecalled)
    | some e1 =>
      have hp := List.find?_some hf
      have hm := List.mem_of_find?_eq_some hf
      simp only [decide_eq_true_eq] at hp
      rw [ht.stored.once e1 hm e he (hp.2.2.trans ehost.symm) (hp.1.trans ehome.symm)]
  have hrec := (ht.disks h).keyShares (List.ofFn a) r0.called (List.length_ofFn) hsr.1.called
  rw [hfind] at hrec
  simp only [diskKeyShare, keys_digOf_ofFn, hb, hs] at hrec
  rcases hseat : partyOf r0.committee (t.st.pk h) with _ | s
  · simp only [hseat, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrec; exact hrec.1
  · by_cases hss : s = r0.party
    · simp only [hseat, hss, if_true, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrec; exact hrec.1
    · simp [hseat, hss] at hrec

theorem keys_not_untied (ht : Tied k N finEnd outEnd (lost 0) X pq n hist w t) : ¬ NamesDiffer k w := by
  rintro ⟨h, a, r, h', a', r', hr, hr', hc, hne⟩
  exact hne (ht.ledger.oneReport h a r h' a' r' hr hr' hc)

theorem won_of_unkeyed (ht : Tied k N finEnd outEnd (lost 0) X pq n hist w t)
    (hs : Side k N finEnd outEnd (lost 0) pq X w t) (hu : PairKeysDiffer k w) (o : Named G) :
    (besideFedCombined k (relayPlain k N finEnd) outEnd).won X o t := by
  obtain ⟨aim, hfin⟩ := finEnd_pure o t.1
  by_cases hm : NamesMatch t.below
  · refine won_of_unmatched k N finEnd outEnd X o t _ hfin (small_tested _ t.2.1).2.1 (Or.inl ?_)
    obtain ⟨h, a, r, h', a', r', hr, hr', hc, hne, hp⟩ := hu
    obtain ⟨e, he, eh, es, ea, ec, rs⟩ := rec_stored ht hr
    obtain ⟨e', he', eh', es', ea', ec', rs'⟩ := rec_stored ht hr'
    obtain ⟨x, hx, x1, x2, -, -, xr, hxr, xr2, xhome⟩ := ht.wire.recs e he
    obtain ⟨y, hy, y1, y2, -, -, yr, hyr, yr2, yhome⟩ := ht.wire.recs e' he'
    have hname : x.2.1 = y.2.1 := by rw [x2, y2, ec, ec', hc]
    have hrec : x.2.2.1 = y.2.2.1 := ((hm.2 x hx y hy).1).1 hname
    have hhome : ∀ e'' ∈ t.st.stored, ∀ z ∈ t.st.committees, z.2.2 = e''.committee → z.1 = G.committee e''.party := by
      intro e'' he'' z hz hz2
      obtain ⟨z', hz', z'1, z'2⟩ := hs.relay.homes e'' he''
      rw [ht.committees.inj z hz z' hz' (hz2.trans z'2.symm), z'1]
    have hyh : y.2.2.1.committee = G.committee e'.party := by rw [yhome]; exact hhome e' he' yr hyr yr2
    have hxh : x.2.2.1.committee = G.committee e.party := by rw [xhome]; exact hhome e he xr hxr xr2
    have hsne : e.party ≠ e'.party := fun hq => hne (by rw [← es, ← es', hq])
    obtain ⟨b, hb, hsv⟩ := hr.2.2
    obtain ⟨b', hb', hsv'⟩ := hr'.2.2
    have p1 := (ht.recPairs x hx e he x1 x2 a b r (by rw [eh]; exact hb) ea.symm (by rw [ec]; exact hsv) e'.party
      (by rw [hrec, hyh]; simp [Setup.members]) (by rw [x1]; exact hsne.symm)).1
    have p2 := (ht.recPairs y hy e' he' y1 y2 a' b' r' (by rw [eh']; exact hb') ea'.symm (by rw [ec']; exact hsv') e.party
      (by rw [← hrec, hxh]; simp [Setup.members]) (by rw [y1]; exact hsne)).1
    refine ⟨x, hx, y, hy, ⟨?_, ?_, ?_, hname⟩, ?_⟩
    · rw [x1]; exact ht.stored.honest e he
    · rw [y1]; exact ht.stored.honest e' he'
    · rw [x1, y1]; exact hsne
    · rw [y1, x1]
      show t.below.2.1.pairs.getD (x.2.2.2 e'.party) [] ≠ t.below.2.1.pairs.getD (y.2.2.2 e.party) []
      rw [p1, p2, ← rs, ← rs']
      exact hp
  · exact won_of_unmatched k N finEnd outEnd X o t _ hfin (small_tested _ t.2.1).2.1 (Or.inr hm)

theorem win_oneK (ht : Tied k N finEnd outEnd (lost 0) X pq n hist w t)
    (hs : Side k N finEnd outEnd (lost 0) pq X w t) (o : Named G) (hl : LostKeys k X o w) :
    (besideFedCombined k (relayPlain k N finEnd) outEnd).won X o t := by
  rcases hl with hl | hu | hu
  · exact win_combined k N X pq n hist w t ht hs o hl
  · exact absurd hu (keys_not_untied ht)
  · exact won_of_unkeyed ht hs hu o
end
end Refine.MoulinMajorityFull

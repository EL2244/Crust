import Refine.Seed.Witness
import Refine.Seed.Proof.PairTr
import Refine.Seed.Proof.Session.Names
/-! # Each party passes the test of its place -/
noncomputable section
namespace Refine.Seed.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result varve Rust

/-- On the code as it runs, each identity of a session that Identity::new and Setup::new founded passes at its own place, where Member::at is
Member::new, and Voter::on is Voter::new on a head of the setup's name whose run the list gives. An identity is refused at a place outside the
committee, and at a place that lists another ML-KEM key or a signature key with another hash. -/
theorem placed (kem : varve_keys.Ext) (H : Setup.Calls) (hH : @Setup.CallsAre (running kem).toExt H) (hL : Setup.Laws H)
    {caller pl ls st seed secret id} (hF : @Founded (running kem).toExt caller pl ls st seed secret id) (j : U16) (fresh) :
    letI := (running kem).toExt
    (1 ≤ j.val → j.val ≤ st.n.val → setup.Setup.lists st (id j.val) j = ok true ∧
      session.Member.at st (id j.val) j fresh = some <$> session.Member.new st (id j.val) j fresh ∧
      ∀ (hd : table.Head) c (l : Slice U8), hd.sid = st.sid → H.run (dig hd.sid) (nats l.val) = dig hd.run →
        table.Voter.on st (id j.val) j hd c l = table.Voter.new (id j.val) j hd c) ∧
    ∀ x : setup.Identity, j.val = 0 ∨ st.n.val < j.val ∨
      (∀ k ∈ st.encapsulation.val[j.val - 1]?, nats k.val ≠ H.kemKey (H.kemSeed (Session.wide x.secret))) ∨
      (∀ k ∈ ((nats st.keys.parties.val).idxOf? j.val).bind (st.keys.keys.val[·]?), k.tr ≠ x.signing.1.parts.tr) → session.Member.at st x j fresh = ok none := by
  letI := (running kem).toExt
  obtain ⟨a1, a2⟩ := post (Setup.Proof.setups H caller pl ls hH hL) hF.1
  have ad := a1.1 rfl
  have md := a2 st rfl
  have hk := (Setup.Proof.in_range H _ pl _ st hL ad md).2
  have hn : st.n.val = ls.val.length := by simpa using md.2.1
  obtain ⟨p1, -, p2⟩ := Setup.Proof.places H hH
  refine ⟨fun j1 j2 => ?_, fun x out => ?_⟩
  · obtain ⟨l, e1, e2⟩ := hF.2 j.val j1 (j2.trans hn.le)
    obtain ⟨b1, b2⟩ := post ((Setup.Proof.identities H hH).1 _ _) e2
    obtain ⟨r, er, tr⟩ := spec_imp_exists (Refine.Seed.Proof.pair_tr .MlDsa65 (seed j.val))
    have pair := post (hH.2.2.2.2.1 (seed j.val)) er
    obtain ⟨a, rfl⟩ : ∃ a, r = some a := by
      have := pair ▸ b1.1 rfl
      cases r
      · cases this
      · exact ⟨_, rfl⟩
    have o := b2 _ rfl _ pair.symm
    have at' : (ls.val.map Setup.listed)[j.val - 1]? = some (Setup.listed l) := by rw [List.getElem?_map, e1]; rfl
    obtain ⟨v, ev, hv⟩ := spec_imp_exists (hH.2.2.2.2.2 a.2.slice)
    obtain ⟨k, hk'⟩ := Option.isSome_iff_exists.1 (ad.2.2.2 _ (List.mem_of_getElem? at')).2
    rw [show Setup.listed l = _ from o.2.2.2] at hk'
    have here := p2 _ pl _ st _ _ _ j.val md o j1 at' ⟨k, hk', tr a rfl k (lasting_some (ev.trans (congrArg ok (hv.trans hk'))))⟩
    obtain ⟨c, ec, hc⟩ := spec_imp_exists (p1 st (id j.val) j fresh hk).1
    refine ⟨by rw [ec, hc.2 here], (p1 st (id j.val) j fresh hk).2.trans (if_pos here), fun hd c l h1 h2 => ?_⟩
    obtain ⟨s, es, hs⟩ := spec_imp_exists (hH.2.2.2.1 (id j.val).secret)
    rw [(Session.Proof.names H.toSession hH.1).2.1 st _ j hd c l s hk es, if_pos ⟨h1, hs ▸ here, h2⟩]
  · refine (p1 st x j fresh hk).2.trans (if_neg fun ⟨h1, ⟨k, a, b⟩, v, h, e⟩ => ?_)
    rcases out with out | out | out | out
    rotate_left 2
    · exact out v h e
    · exact out k a b
    all_goals
    have := (List.getElem?_eq_some_iff.1 h).1
    have := congrArg List.length md.2.2.2.2.2.2.2
    simp only [List.length_map] at this
    omega

/-- After an honest run each member gives its join list, and the head of its table passes on it. -/
theorem honest_joins [varve.Ext] {H : Setup.Calls} (hH : Setup.CallsAre H) (hL : Setup.Laws H) (hC : Correct H)
    (big : 2 ^ 63 ≤ Usize.max) {caller pl ls st seed secret id fresh} (hF : Founded caller pl ls st seed secret id)
    (hl : Lucky H.toSession st id fresh) : ∃ r bs, Ran st id fresh 8 r bs ∧ ∀ j : U16, Of st j →
      ∃ l, ∃ x ∈ (r j.val).table, session.Member.joins (r j.val) = ok (some l) ∧ count.names x.head.sid x.head.run l = ok true := by
  obtain ⟨hs, signer, vk, h⟩ := smooth hH hL hC big hF hl
  obtain ⟨r, bs, ran, g⟩ := stages hs h hH.1
  refine ⟨r, bs, ran, fun j hj => ?_⟩
  obtain ⟨p, e⟩ := of_iff hs hH.1 hj
  obtain ⟨o, eo, l, hl, -, h2⟩ := spec_imp_exists ((Session.Proof.names H.toSession hH.1).2.2.2.2.2.2 st _ _ _ (g.reached _ p) (g.holds _ p)
    (by rw [number_at]; decide))
  obtain rfl : o = some l := hl
  obtain ⟨t, ht, tis⟩ : ∃ x ∈ (r (pt j).val).table, Session.TableIs H.toSession
      (Honest.final (Session.plan H.toSession st st.n.val) (es H.toSession st id fresh)) x :=
    (g.holds _ p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨l, t, e ▸ ht, e ▸ eo, h2 _ rfl _ tis⟩

end Refine.Seed.Witness

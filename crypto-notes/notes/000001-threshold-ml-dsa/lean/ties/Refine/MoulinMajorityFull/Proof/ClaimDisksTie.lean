import Refine.MoulinMajorityFull.Proof.ClaimCombinedVerdict
import Refine.MoulinMajorityFull.Proof.ClaimDisks
import Refine.MoulinMajorityFull.Proof.ClaimKeepsAll
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}

theorem disks_savedIn {X : Tables} {nm nm' b : Bytes} {r r' : Saved} (h1 : savedIn X nm b = some r)
    (h2 : savedIn X nm' b = some r') : r = r' := by
  obtain ⟨a1, b1, -, d1⟩ := savedIn_eq_some.1 h1
  obtain ⟨a2, b2, -, d2⟩ := savedIn_eq_some.1 h2
  exact Saved.bytes_inj a1 a2 b1 b2 (d1.trans d2.symm)
theorem disks_digOf (a : Dig) : digOf (List.ofFn a) = a := by
  funext i
  simp only [digOf, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Option.getD_some, i.isLt, dite_true]
theorem disks_committeeBy {s : St G} {y : Bytes} {v : ℕ × Bytes} (h : s.committeeBy y = some v) : (v.1, v.2, y) ∈ s.committees := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  have e : x.2.2 = y := by simpa using List.find?_some hx
  rw [← e]; exact List.mem_of_find?_eq_some hx
theorem diskKeyShare_some {X : Tables} {ek : Bytes} {disk : Dig → Option Bytes} {y nm : Bytes} {v : Saved × Bytes}
    (h : diskKeyShare X ek disk y nm = some v) : disk (digOf y) = some v.2 ∧ savedIn X nm v.2 = some v.1 := by
  unfold diskKeyShare at h
  split at h
  · cases h
  · rename_i b hd
    split at h
    · cases h
    · rename_i r hs
      split at h
      · split_ifs at h; cases h; exact ⟨hd, hs⟩
      · cases h; exact ⟨hd, hs⟩

theorem misfiled_not {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
    {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {pq : QParts B W} {n : ℕ} {hist : List Point}
    {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    (ht : Tied k N fin out last X pq n hist w t) (hs : Side k N fin out last pq X w t) : ¬ Misfiled k w := by
  rintro (⟨h, a, b, -, hb, hno | ⟨nm, r, hr, hne⟩⟩ | ⟨h, a, r, ⟨-, -, b, hb, hsv⟩, hall⟩ |
    ⟨e, he, rb, rep, hsh, hrep, hno⟩)
  · obtain ⟨e, -, -, -, -, r0, hr0, -⟩ := (ht.disks h).toStored a b hb
    exact hno _ _ hr0
  · obtain ⟨e, -, -, -, hhome, r0, hr0, hh0, -⟩ := (ht.disks h).toStored a b hb
    obtain rfl := disks_savedIn hr hr0
    exact hne (hhome.symm.trans hh0.symm)
  · obtain ⟨e, he, hh, hks, hhome, r0, hr0, -, -, -, -⟩ := (ht.disks h).toStored a b hb
    obtain rfl := disks_savedIn hsv hr0
    have hc : r.called = e.called := (savedIn_eq_some.1 hr0).2.2.1
    have hcl : e.called.length = 64 := hc ▸ (savedIn_eq_some.1 hr0).1.called
    have hyl : e.committee.length = 64 := by rw [hhome]; simp
    have hdig : digOf e.committee = a := by rw [hhome]; exact disks_digOf a
    have hfind : t.st.stored.find? (fun e' => e'.committee = e.committee ∧ e'.called = e.called ∧ e'.host = h) = some e := by
      have hsome : (t.st.stored.find? fun e' => decide (e'.committee = e.committee ∧ e'.called = e.called ∧ e'.host = h)).isSome :=
        List.find?_isSome.2 ⟨e, he, by simp [hh]⟩
      obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 hsome
      have hp0 := List.find?_some he'
      have hp : e'.committee = e.committee ∧ e'.called = e.called ∧ e'.host = h := by simpa using hp0
      have hm := List.mem_of_find?_eq_some he'
      rw [he', ht.stored.once e' hm e he (hp.2.2.trans hh.symm) hp.1]
    have hrec := (ht.disks h).keyShares e.committee e.called hyl hcl
    rw [hfind] at hrec
    cases hdr : diskKeyShare X (t.st.pk h) (w.disk h) e.committee e.called with
    | none => simp [hdr] at hrec
    | some v =>
      obtain ⟨hvb, hvs⟩ := diskKeyShare_some hdr
      rw [hdig, hb] at hvb
      cases hvb
      obtain rfl : v.1 = r := disks_savedIn hvs (hc ▸ hsv)
      have hseat : v.1.party = G.point e.party := by
        rw [hdr] at hrec; simp only [Option.map_some] at hrec; exact (congrArg Prod.fst (Option.some.inj hrec))
      obtain ⟨ρ, hρ⟩ := (ht.disks h).committees e.committee e.called v.1 v.2 hyl hdr
      have hmem := disks_committeeBy hρ
      have hw : (ρ, v.1.committee) ∈ w.committees := by
        rw [← ht.committees.world]; exact List.mem_map.2 ⟨_, hmem, rfl⟩
      obtain ⟨y, hy, hy1, hy2⟩ := hs.relay.homes e he
      have hyρ := ht.committees.inj y hy _ hmem hy2
      subst hyρ
      exact hall _ hw rfl ⟨e.party, by simp [Setup.members]; exact hy1.symm, hks, hseat⟩
  · obtain ⟨j, key, keys, hj, -, -, hd, -⟩ := ht.reports e he rb rep hsh hrep
    obtain ⟨a, r, hrec, hrep'⟩ := ht.ledger.dutyRec j rep hd
    exact hno ⟨a, r, hj ▸ hrec, hrep'⟩

theorem keepsF_Q (k : Kit G) (N : ℕ) (pq : QParts B W) (r : Rest) (M : ℕ) (hG : G.Ok) (hk : k.Ok)
    (hkt : ∀ y : Bytes, y.length = 1568 → k.K.ct y) (hw64 : System.Platform.numBits = 64) (hpq : pq.Sound) (hR : Reach k M) :
    Keeps k N (partyQ pq) r M (besideFedCombined k (relayPlain k N (finEnd (G := G))) outEnd) (fun g o w => LostDisks k g o w) :=
  keeps_partyQCombined k N pq r M hG hk hkt hw64 hpq hR fun d n hist w t a ht hs hl =>
    hl.elim (fun hl => win_combined k N (Tables.of k r d) pq n hist w t ht hs a hl) fun hm => absurd hm (misfiled_not ht hs)
end Refine.MoulinMajorityFull

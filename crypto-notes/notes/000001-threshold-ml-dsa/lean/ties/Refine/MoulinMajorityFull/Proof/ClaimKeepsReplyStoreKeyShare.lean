import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyChain
import Refine.MoulinMajorityFull.Proof.JoinReport
open Refine.MoulinMajorityFull.Send MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
attribute [local irreducible] pack unpack

theorem one_inj_len {a b r r' : Bytes} (hl : a.length = b.length) (h : Code.one a ++ r = Code.one b ++ r') :
    a = b ∧ r = r' := by
  simp only [Code.one, hl, List.append_assoc, List.append_cancel_left_eq] at h
  exact List.append_inj h hl

theorem storedAt_parts {X : Tables} {d : Duty G} {key key' : KeyInfo} {share share' : Vals} {H H' : Here G}
    (hl : H.l.digest.length = H'.l.digest.length)
    (e : (storedAt X d key share H).keyShare = (storedAt X d key' share' H').keyShare) :
    H.l.digest = H'.l.digest ∧ key.rho = key'.rho ∧ key.t = key'.t := by
  simp only [storedAt, List.cons_append, Code.encode_cons] at e
  have e1 := (one_inj_len rfl e).2
  obtain ⟨a, e2⟩ := one_inj_len hl e1
  have e3 := (one_inj_len rfl e2).2
  have e4 := (one_inj_len rfl e3).2
  obtain ⟨b, e5⟩ := one_inj_len (by rw [List.length_ofFn, List.length_ofFn]) e4
  obtain ⟨c, -⟩ := one_inj_len ((packT_length key.t).trans (packT_length key'.t).symm) e5
  exact ⟨a, List.ofFn_injective b, packT_inj c⟩

theorem keyed_dg_same (r : RunOf G) (c p : Bytes) : (r.keyed c p).transcript = r.transcript := by
  unfold RunOf.keyed; split_ifs <;> rfl
theorem heard_dg_length (r : RunOf G) (X : Tables) (c p : Bytes) (k5 : r.kind ≠ 5) : (r.heard X c p).transcript.length = 64 := by
  unfold RunOf.heard
  rw [if_neg k5]
  simp only []
  rw [keyed_dg_same]
  exact List.length_ofFn
structure KeyShareBack (X : Tables) (s : St G) (disk : Dig → Option Bytes) (h : Party G) (e : KeptShare G) (r0 : Saved)
    (h₁ : Host) (j : Party G) (nm : Bytes) (keyR : KeyInfo) (share : Vals) : Prop where
  called : r0.called = e.called
  recRead : diskKeyShare X (h₁.ek X) h₁.files e.committee e.called = some (r0.clear, r0.bytes X)
  val : r0.clear.party = G.point e.party ∧ r0.clear.rho = e.rho ∧ r0.clear.t = e.t
  ros : ∃ ρ, s.committeeBy e.committee = some (ρ, r0.clear.committee)
  committee : hashOf X r0.clear.committee = e.committee ∧ ∃ x ∈ s.committees, x.2.2 = e.committee
  saved : savedIn X e.called (r0.bytes X) = some r0.clear
  read : diskKeyShare X (s.pk h) (update disk (digOf e.committee) (some (r0.bytes X))) e.committee e.called =
    some (r0.clear, r0.bytes X)
  wireRec : j = e.party ∧ nm = e.called ∧ keyR.rho = e.rho ∧ keyR.t = e.t ∧
    ∃ x ∈ s.committees, x.2.2 = e.committee ∧ keyR.committee = x.1
  coreRec : share = r0.clear.share

variable {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {pq : QParts B W} {r : Rest} {M : ℕ}

theorem store_keyShare {d : Drawn} {h : Party G} {y : Handle} {cm pr : Bytes} {n : ℕ}
    {f : Fault} {c m0 : ℕ} {w : World (partyQ (G := G) pq) (Tables.of k r d)} {t : Beside k N fin out last}
    {hist : List Point} {u : Fin 3 → Sixty} {q : SignerQ B W} {p : Proc G} {rn : RunOf G}
    (ha : ReplyAt k N fin out last pq r M d h y cm pr n f c m0 w t hist q p rn)
    {shown : Shown} {s' : St G} {d' : Hosts G} {b' : Lower k last} {pts : List Point} {ch : Chain (DutyQ B W)}
    {γ : Type} {P : Prg (γ × Here G)} {pp : Paused G γ}
    {R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → γ × Here G → Prop}
    {view : γ → Ending} {dL : Duty G} {tL : MoulinMajority.Task G} {ch0 : Chooser} {key : Bytes} {h1 : Host}
    (hfr : FrameAt k N fin out last pq (Tables.of k r d) h y cm pr n t u p rn ch h1 c
      shown s' d' b' pts P pp R view dL tL ch0 key)
    (hSt : (rn.heard (Tables.of k r d) cm pr).Stores)
    (hx : ∃ x ∈ t.st.committees, x.1 = G.committee rn.party ∧ x.2.1 = dL.committee ∧ x.2.2 = rn.storedUnder)
    (hnew : newHome tL = some (G.committee rn.party))
    {key0 : KeyInfo} {share0 : Vals} {H0 : Here G}
    (hk0r : key0.rho = (rn.heard (Tables.of k r d) cm pr).rho) (hk0T : key0.t = (rn.heard (Tables.of k r d) cm pr).t)
    (hH0dg : H0.l.digest = (rn.heard (Tables.of k r d) cm pr).transcript)
    {keyR : KeyInfo} {share : Vals} {H : Here G}
    (hrecC : (joined (wireAt k (Tables.of k r d) (fun i _ p => ch0 i p) (.reply rn.c cm pr) (t.below.hedged p.hedge (upTo 3 c)).1.1
      ((t.below.hedged p.hedge (upTo 3 c)).1.2.2, (t.below.hedged p.hedge (upTo 3 c)).2) ⟨List.ofFn u, 0⟩).2.1).1.2.2.2.stored =
        (pp.H.l.party, keyR, share) :: (t.below.hedged p.hedge (upTo 3 c)).1.2.2.2.stored)
    (hnh : newHome pp.H.l.task = some keyR.committee) (hHs : H.l.party = pp.H.l.party)
    (hHdg : H.l.digest = List.ofFn ((Tables.of k r d).hashOf "view" [pp.H.l.digest, cm]))
    (hrec1 : (storedAt (Tables.of k r d) dL keyR share H).keyShare = (storedAt (Tables.of k r d) dL key0 share0 H0).keyShare)
    {r0 : Saved} (hr0fit : r0.Fits) (hr0called : r0.called = H.l.digest) (hr0roster : r0.committee = dL.committee)
    (hr0seat : r0.party = G.point H.l.party) (hr0rho : r0.rho = keyR.rho) (hr0T : r0.t = keyR.t) (hr0share : r0.share = share)
    {h₁ : Host} (hseed : h₁.seed = q.party.host.seed)
    (hq1 : h₁.files = update (w.disk h) (digOf rn.storedUnder) (some (r0.bytes (Tables.of k r d)))) :
    KeyShareBack (Tables.of k r d) t.st (w.disk h) h
      ⟨(rn.heard (Tables.of k r d) cm pr).party, (rn.heard (Tables.of k r d) cm pr).storedUnder,
        (rn.heard (Tables.of k r d) cm pr).transcript, h, (rn.heard (Tables.of k r d) cm pr).rho,
        (rn.heard (Tables.of k r d) cm pr).t, key⟩ r0 h₁ pp.H.l.party H.l.digest keyR share := by
  have hmem : (y.2, rn) ∈ p.runs := mem_of_lookup ha.hlk
  obtain ⟨hpt, -⟩ := (ha.ht.procs h).2 q p ha.hwq ha.hp
  obtain ⟨hkind, -, hseat⟩ := heard_kind (X := Tables.of k r d) (r := rn) cm pr
  have hhome : (rn.heard (Tables.of k r d) cm pr).storedUnder = rn.storedUnder := heard_static.1
  have hk5 : rn.kind ≠ 5 := by have := hSt.1; rw [hkind] at this; omega
  have hpps : pp.H.l.party = rn.party := hfr.place.2.1
  obtain ⟨hdg, hrho, hT⟩ := storedAt_parts (by
    rw [hHdg, hH0dg, heard_dg_length rn _ cm pr hk5]; exact List.length_ofFn) hrec1
  have hcut := Joined.share_cut k (Tables.of k r d) (fun i _ p => ch0 i p) hfr.joined cm pr ⟨List.ofFn u, 0⟩
    ha.ht.coreBare hrecC
  generalize rn.heard (Tables.of k r d) cm pr = rh at *
  have hcalled : r0.called = rh.transcript := hr0called.trans (hdg.trans hH0dg)
  have hsaved : savedIn (Tables.of k r d) rh.transcript (r0.bytes (Tables.of k r d)) = some r0.clear := by
    rw [← hcalled]; exact savedIn_bytes _ hr0fit
  have hpoint : r0.party = G.point rn.party := by rw [hr0seat, hHs, hpps]
  obtain ⟨x, hxm, hx1, hx2, hx3⟩ := hx
  have hon : rn.party ∈ G.members x.1 := by rw [hx1]; simp [Setup.members]
  have hkey : hostAt r0.committee (r0.party - 1) = t.st.pk h := by
    have h0 := (ha.ht.committeeKeys x hxm rn.party hon).2 ((ha.ht.honestParties h p ha.hp).1 (y.2, rn) hmem)
    rw [(ha.ht.hosted h p ha.hp).1 (y.2, rn) hmem] at h0
    rw [hr0roster, ← hx2, hpoint]; exact h0
  have hso : partyOf r0.clear.committee (t.st.pk h) = some r0.clear.party :=
    (partyOf_eq_some hr0fit.committee).2 ⟨hr0fit.party.1, hr0fit.party.2, hkey⟩
  have hread : diskKeyShare (Tables.of k r d) (t.st.pk h)
      (update (w.disk h) (digOf rh.storedUnder) (some (r0.bytes (Tables.of k r d)))) rh.storedUnder rh.transcript =
      some (r0.clear, r0.bytes (Tables.of k r d)) := by
    simp only [diskKeyShare, update_self, hsaved, hso, if_true]
  have hek : h₁.ek (Tables.of k r d) = t.st.pk h := by
    rw [← hpt.mem.own]; simp only [Host.ek, hseed]
  refine {
    called := hcalled
    recRead := ?_
    val := ⟨by show r0.party = G.point rh.party; rw [hseat]; exact hpoint, hr0rho.trans (hrho.trans hk0r),
      hr0T.trans (hT.trans hk0T)⟩
    ros := ?_
    committee := ⟨?_, x, hxm, hx3.trans hhome.symm⟩
    saved := hsaved
    read := hread
    wireRec := ⟨hpps.trans hseat.symm, hdg.trans hH0dg, hrho.trans hk0r, hT.trans hk0T, x, hxm, hx3.trans hhome.symm, ?_⟩
    coreRec := ?_ }
  · show diskKeyShare _ _ _ rh.storedUnder rh.transcript = _
    rw [hek, hq1, ← hhome]; exact hread
  · show ∃ ρ, t.st.committeeBy rh.storedUnder = some (ρ, r0.committee)
    rw [hhome, St.committeeBy]
    rcases hf : t.st.committees.find? (·.2.2 = rn.storedUnder) with _ | x'
    · exact absurd (List.find?_eq_none.1 hf x hxm) (by simp [hx3])
    · have hx' : x'.2.2 = rn.storedUnder := by simpa using List.find?_some hf
      obtain rfl : x' = x := ha.ht.committees.inj x' (List.mem_of_find?_eq_some hf) x hxm (hx'.trans hx3.symm)
      exact ⟨x'.1, by rw [hf, hr0roster, ← hx2]; rfl⟩
  · show hashOf _ r0.committee = rh.storedUnder
    rw [hr0roster, ← hx2, hhome, ← hx3]; exact (ha.ht.committees.hashes x hxm).symm
  · rw [hfr.place.1, hnew] at hnh
    rw [hx1]; exact (Option.some_inj.mp hnh).symm
  · show share = cut (2944, 1280) r0.share
    rw [hr0share, hcut]
end Refine.MoulinMajorityFull

import Refine.MoulinMajorityFull.Proof.ClaimTie
import Refine.MoulinMajorityFull.Proof.CodeAs
import Refine.MoulinMajorityFull.Proof.StreamHash
import Refine.MoulinMajorityFull.Proof.ValuesDuty
open Refine.MoulinMajorityFull.Words _root_.Rust MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {B W : Type} {X : Tables}

theorem takes_iff_keysOk (k : Kit G) (r : Rest) (d : Drawn) (b : Bytes) : committeeTakes (Tables.of k r d) b ↔ KeysOk k b :=
  and_congr_right fun _ => forall₂_congr fun _ _ => decide_eq_true_iff
def fileVal (k : Kit G) (X : Tables) (d : Bytes) : Option (Bytes × Bytes × File) := match fileParts d with
  | some (r, _, _) => (fileAt k d (X.hashed "cohort" [r])).map fun x => (x.1, X.hashed "cohort" [r], x.2)
  | none => none
theorem fileVal_eq_some {k : Kit G} {d old y : Bytes} {x : Report} {σ : Sig} :
    fileVal k X d = some (old, y, x, σ) ↔ ∃ c, fileParts d = some (old, x.write, c) ∧ readSig c = some σ ∧ KeysOk k old ∧
      y = X.hashed "cohort" [old] ∧ x.committee = y ∧ x.Reads := by
  unfold fileVal fileAt
  rcases fileParts d with _ | ⟨r, rep, c⟩
  · simp
  · simp only [Option.bind_some]
    constructor
    · intro e
      rcases hr : reportIn rep with _ | x'
      · simp [hr] at e
      rcases hs : readSig c with _ | σ'
      · simp [hr, hs] at e
      simp only [hr, hs] at e
      split_ifs at e with t
      · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e
        exact ⟨c, by rw [t.2.2.2], hs, t.1, rfl, t.2.1, t.2.2.1⟩
      · simp at e
    · rintro ⟨c', e, hs, ok, rfl, ro, reads⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      simp only [reportIn_eq_some.2 ⟨reads, rfl⟩, hs]
      rw [if_pos ⟨ok, ro, reads, trivial⟩]; rfl
theorem fileReport_of_fileVal {k : Kit G} {d old y : Bytes} {x : Report} {σ : Sig}
    (h : fileVal k X d = some (old, y, x, σ)) : fileReport d = some x := by
  obtain ⟨c, e, -, -, -, -, reads⟩ := fileVal_eq_some.1 h
  rw [fileReport, e]; exact reportIn_eq_some.2 ⟨reads, rfl⟩
theorem file_agree {k : Kit G} (hK : ∀ b, committeeTakes X b ↔ KeysOk k b) {d old rep : Bytes} {x : Report} :
    Words.fromStored X d = some (old, x, rep) ↔
      rep = x.write ∧ ∃ σ, fileVal k X d = some (old, X.hashed "cohort" [old], x, σ) ∧ Certifies X x σ := by
  simp only [fileVal_eq_some]
  unfold Words.fromStored
  rcases fileParts d with _ | ⟨r, rp, c⟩
  · simp
  dsimp only
  constructor
  · intro e
    split_ifs at e with t
    rcases ho : reportOn X r rp with _ | x'
    · simp [ho] at e
    simp only [ho] at e
    split_ifs at e with v
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    obtain ⟨σ, hσ, cert⟩ := (certifies_of_on ho).1 v
    obtain ⟨reads, wr, ro⟩ := reportOn_eq_some.1 ho
    exact ⟨wr.symm, σ, ⟨c, by rw [wr], hσ, (hK _).1 t, trivial, ro, reads⟩, cert⟩
  · rintro ⟨rfl, σ, ⟨c', e, hσ, ok, -, ro, reads⟩, cert⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    have ho : reportOn X r x.write = some x := reportOn_eq_some.2 ⟨reads, rfl, ro⟩
    rw [if_pos ((hK _).2 ok)]
    simp only [ho]
    rw [if_pos ((certifies_of_on ho).2 ⟨σ, hσ, cert⟩)]

theorem own_report {q : SignerQ B W} {x : Report} (hx : x.Reads) {rec : Saved}
    (h : ownKeyShare X q x.write = some (rec, x.write)) :
    rec.report X = x ∧ ∃ b, q.party.host.files (fix 64 x.committee) = some b ∧ savedIn X x.name b = some rec := by
  unfold ownKeyShare at h
  simp only [reportIn_eq_some.2 ⟨hx, rfl⟩] at h
  rcases hb : q.party.host.files (fix 64 x.committee) with _ | b
  · simp [hb] at h
  rcases hs : savedIn X x.name b with _ | r'
  · simp [hb, hs] at h
  simp only [hb, hs] at h
  split_ifs at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, e⟩ := h
  exact ⟨report_inj (Saved.report_reads (savedIn_eq_some.1 hs).1) hx e, b, rfl, hs⟩
theorem own_agree {k : Kit G} {P : Program G} {w : World P X} {s : St G} {d : Hosts G} {h : Party G} {q : SignerQ B W}
    (hD : DiskTied k X s d h (w.disk h))
    (hrec : ∀ j rep, (j, rep) ∈ d.disk → ∃ a r, w.HoldsShare k (k.host j) a r ∧ r.report X = rep)
    (hf : q.party.host.files = w.disk h) (hek : q.party.host.ek X = s.pk h) {x : Report} (hx : x.Reads) :
    Words.holds X q x.write ↔ ∃ e, Hosts.read k d h x.committee = some e ∧ e.2 = x := by
  have read : ∀ e, Hosts.read k d h x.committee = some e → ∃ b r, w.disk h (fix 64 x.committee) = some b ∧
      savedIn X r.called b = some r ∧ r.report X = e.2 := by
    intro e he
    have hp := List.find?_some he
    simp only [decide_eq_true_eq] at hp
    obtain ⟨a, r, ⟨-, ea, b, eb, hs⟩, er⟩ := hrec e.1 e.2 (List.mem_of_find?_eq_some he)
    rw [hp.1] at eb
    have : a = fix 64 x.committee := by rw [← hp.2, ← er, show (r.report X).committee = hashOf X r.committee from rfl, ← ea, fix_ofFn]
    exact ⟨b, r, this ▸ eb, hs, er⟩
  constructor
  · rintro ⟨⟨rec, wr⟩, ho, rfl⟩
    obtain ⟨er, b, hb, hs⟩ := own_report hx ho
    rw [hf] at hb
    obtain ⟨e', -, -, hk, e4, r', -, hr, -, -, hd⟩ := hD.toStored _ b hb
    rcases he : Hosts.read k d h x.committee with _ | e
    · rw [Hosts.read, List.find?_eq_none] at he
      refine absurd ?_ (he _ hd)
      simp only [decide_eq_true_eq]
      exact ⟨hk, by show hashOf X r'.committee = x.committee; rw [hr, e4, ofFn_fix 64 _ hx.1]⟩
    obtain ⟨b', r, hb', hs', er'⟩ := read e he
    obtain rfl : b' = b := Option.some.inj (hb'.symm.trans hb)
    obtain ⟨f1, c1, -, y1⟩ := savedIn_eq_some.1 hs
    obtain ⟨f2, c2, -, y2⟩ := savedIn_eq_some.1 hs'
    exact ⟨e, rfl, by rw [← er', Saved.bytes_inj f2 f1 c2 c1 (y2.trans y1.symm), er]⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨b, r, hb, hs, er⟩ := read e he
    have hn : r.called = e.2.name := by rw [← er]; rfl
    rw [hn] at hs
    obtain ⟨e', he', eh, -, e4, r', hs', -⟩ := hD.toStored _ b hb
    have hc : e'.called = e.2.name := by
      obtain ⟨f1, c1, n1, y1⟩ := savedIn_eq_some.1 hs
      obtain ⟨f2, c2, n2, y2⟩ := savedIn_eq_some.1 hs'
      rw [← n2, Saved.bytes_inj f2 f1 c2 c1 (y2.trans y1.symm), n1]
    have hrs := hD.keyShares e.2.committee e.2.name hx.1 hx.2.1
    have hsome : (s.stored.find? fun z => z.committee = e.2.committee ∧ z.called = e.2.name ∧ z.host = h).isSome := by
      rw [List.find?_isSome]
      exact ⟨e', he', by simp only [decide_eq_true_eq]; exact ⟨by rw [e4, ofFn_fix 64 _ hx.1], hc, eh⟩⟩
    have hdr : (diskKeyShare X (s.pk h) (w.disk h) e.2.committee e.2.name).isSome := by
      have := congrArg Option.isSome hrs
      simp only [Option.isSome_map] at this
      rw [this]; exact hsome
    have owns : Words.owns X q r := by
      unfold diskKeyShare at hdr
      rw [show digOf e.2.committee = fix 64 e.2.committee from rfl, hb] at hdr
      simp only [hs] at hdr
      unfold Words.owns
      rw [hek]
      rcases hse : partyOf r.committee (s.pk h) with _ | n
      · trivial
      · simp only [hse] at hdr
        by_contra ne
        simp [show ¬ n = r.party from ne] at hdr
    refine ⟨(r, (r.report X).write), ?_, by rw [er]⟩
    unfold ownKeyShare
    simp only [reportIn_eq_some.2 ⟨hx, rfl⟩, hf, hb, hs, if_pos owns, Option.mem_def]
end Refine.MoulinMajorityFull

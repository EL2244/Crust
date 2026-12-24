import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordH1Own
open Refine.MoulinMajorityFull.Words _root_.Rust MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {B W : Type} {X : Tables}

theorem moves_iff {k : Kit G} (hK : ∀ b, committeeTakes X b ↔ KeysOk k b) {old new : Bytes} {n : ℕ} :
    Moves k old new n ↔ committeeTakes X new ∧ mayReshare old new ∧ n ≠ 0 := by
  rw [hK, Moves, mayReshare, Nat.pos_iff_ne_zero]
  simp only [Words.labelOf, Words.titleOf, and_assoc]

def reshareQ (X : Tables) (q : SignerQ B W) (x : Report) (new : Bytes) (n : ℕ) : SignerQ B W :=
  { q with party := { q.party with approvals := { q.party.approvals with
    old := added q.party.approvals.old (fix 64 x.name, fix 64 (X.hashed "cohort" [new])) new n } } }
theorem resharing_yes {k : Kit G} (hK : ∀ b, committeeTakes X b ↔ KeysOk k b) {q : SignerQ B W} {d old new y : Bytes} {n : ℕ}
    {x : Report} {σ : Sig} (hv : fileVal k X d = some (old, y, x, σ)) (cert : Certifies X x σ) (hm : Moves k old new n)
    (le : n ≤ Words.top) (held : Words.holds X q x.write) :
    Words.resharing X q d new n = .ok (.word true, reshareQ X q x new n) ∧
      q.party.approvals.reshare X (fix 64 x.name) new n = some (reshareQ X q x new n).party.approvals := by
  obtain ⟨takes, may, pos⟩ := (moves_iff hK).1 hm
  obtain ⟨-, -, -, -, rfl, -⟩ := fileVal_eq_some.1 hv
  have e : q.party.approvals.reshare X (fix 64 x.name) new n = some (reshareQ X q x new n).party.approvals :=
    if_pos ⟨takes.1, pos⟩
  exact ⟨by rw [resharing_reshare ((file_agree hK).2 ⟨rfl, σ, hv, cert⟩) takes le held may, e]; rfl, e⟩
theorem resharing_no {k : Kit G} (hK : ∀ b, committeeTakes X b ↔ KeysOk k b) {q : SignerQ B W} {d new : Bytes} {n : ℕ}
    (no : ∀ old y x σ, fileVal k X d = some (old, y, x, σ) → Certifies X x σ → Moves k old new n → ¬ Words.holds X q x.write) :
    Words.resharing X q d new n = .ok (.word false, q) := by
  unfold Words.resharing
  rcases hs : Words.fromStored X d with _ | ⟨old, x, rep⟩
  · rfl
  obtain ⟨rfl, σ, hv, cert⟩ := (file_agree hK).1 hs
  dsimp only
  split_ifs with a b c e
  · rfl
  · exact (no _ _ _ _ hv cert ((moves_iff hK).2 ⟨a.1, c, e⟩) b).elim
  all_goals rfl

def joinQ (X : Tables) (q : SignerQ B W) (x : Report) (old new : Bytes) (n : ℕ) : SignerQ B W :=
  { q with party := { q.party with approvals := { q.party.approvals with
    new := added q.party.approvals.new (fix 64 x.name, fix 64 (X.hashed "cohort" [new])) ⟨old, new, Words.keyBytes x⟩ n } } }
def JoinFree (X : Tables) (q : SignerQ B W) (x : Report) (old new : Bytes) : Prop :=
  ∀ e ∈ q.party.approvals.new (fix 64 x.name, fix 64 (X.hashed "cohort" [new])), e.2 = 0 ∨ e.1.Same X old x
theorem joining_yes {k : Kit G} (hK : ∀ b, committeeTakes X b ↔ KeysOk k b) {q : SignerQ B W} {d old new y : Bytes} {n : ℕ}
    {x : Report} {σ : Sig} (hv : fileVal k X d = some (old, y, x, σ)) (cert : Certifies X x σ) (hm : Moves k old new n)
    (le : n ≤ Words.top) (lacks : q.party.host.lacks (fix 64 (X.hashed "cohort" [new]))) (free : JoinFree X q x old new) :
    Words.joining X q d new n = .ok (.word true, joinQ X q x old new n) ∧ reportOn X old x.write = some x ∧
      q.party.approvals.join X x.write old new n = some (joinQ X q x old new n).party.approvals := by
  obtain ⟨takes, may, pos⟩ := (moves_iff hK).1 hm
  obtain ⟨-, -, -, ok, rfl, ro, reads⟩ := fileVal_eq_some.1 hv
  have hon : reportOn X old x.write = some x := reportOn_eq_some.2 ⟨reads, rfl, ro⟩
  have e : q.party.approvals.join X x.write old new n = some (joinQ X q x old new n).party.approvals := by
    rw [ApprovalsQ.join, if_pos ⟨ok.1, takes.1, pos, may.2.2.1⟩, hon, Option.bind_some]
    exact if_pos free
  exact ⟨by rw [Words.joining_join ((file_agree hK).2 ⟨rfl, σ, hv, cert⟩) takes le may lacks, e]; rfl, hon, e⟩
theorem joining_no {k : Kit G} (hK : ∀ b, committeeTakes X b ↔ KeysOk k b) {q : SignerQ B W} {d new : Bytes} {n : ℕ}
    (no : ∀ old y x σ, fileVal k X d = some (old, y, x, σ) → Certifies X x σ → Moves k old new n →
      q.party.host.lacks (fix 64 (X.hashed "cohort" [new])) → ¬ JoinFree X q x old new) :
    Words.joining X q d new n = .ok (.word false, q) := by
  rcases hs : Words.fromStored X d with _ | ⟨old, x, rep⟩
  · rw [Words.joining, hs]
  obtain ⟨rfl, σ, hv, cert⟩ := (file_agree hK).1 hs
  by_cases t : (committeeTakes X new ∧ n ≤ Words.top) ∧ mayReshare old new ∧ n ≠ 0 ∧
      q.party.host.lacks (fix 64 (committeeHash X new))
  · obtain ⟨-, -, -, -, -, ro, reads⟩ := fileVal_eq_some.1 hv
    have hon : reportOn X old x.write = some x := reportOn_eq_some.2 ⟨reads, rfl, ro⟩
    have stop := no _ _ _ _ hv cert ((moves_iff hK).2 ⟨t.1.1, t.2.1, t.2.2.1⟩) t.2.2.2
    have e : q.party.approvals.join X x.write old new n = none := by
      rw [ApprovalsQ.join, hon, Option.bind_some]
      split_ifs
      · exact if_neg stop
      · rfl
    rw [Words.joining_join hs t.1.1 t.1.2 t.2.1 t.2.2.2, e]; rfl
  · rw [Words.joining, hs]
    dsimp only
    split_ifs with a b c e
    · rfl
    · exact (t ⟨a, b, c, e⟩).elim
    all_goals rfl
theorem joinFree_iff {h : Party G} {gs : List (Grant G)} {s : ℕ} {q : SignerQ B W}
    (H : GrantsAre X h gs s q.party.approvals) (hs : s < Words.top) {x : Report} {old new : Bytes} (hx : x.Reads)
    (ro : x.committee = X.hashed "cohort" [old]) :
    JoinFree X q x old new ↔ ∀ g ∈ gs.find? fun g => g.host = h ∧ g.joins ∧ g.r.name = x.name ∧ g.new = X.hashed "cohort" [new],
      g.r.committee = x.committee ∧ X.keyHash g.r.rho g.r.t = X.keyHash x.rho x.t := by
  rw [JoinFree, H.join_test hs _ ro]
  simp only [Marks, ofFn_fix 64 _ hx.2.1, ofFn_fix 64 _ (hashed_length X _ _)]

theorem lookup_assoc' {κ ν : Type} [BEq κ] [LawfulBEq κ] (l : List (κ × ν)) (a b : κ) (v : ν) :
    (assoc l a v).lookup b = if b = a then some v else l.lookup b := by
  unfold assoc
  by_cases e : b = a
  · simp [e]
  rw [if_neg e, List.lookup_cons, show (b == a) = false by simpa using e]
  induction l with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨c, u⟩ := z
    by_cases ec : c = a
    · subst ec
      rw [List.filter_cons_of_neg (by simp), List.lookup_cons, show (b == c) = false by simpa using e]; exact ih
    · rw [List.filter_cons_of_pos (by simpa using ec), List.lookup_cons, List.lookup_cons]
      cases b == c
      · exact ih
      · rfl
theorem digPair_iff {a b c d : Bytes} (ha : a.length = 64) (hb : b.length = 64) (hc : c.length = 64) (hd : d.length = 64) :
    (digOf a, digOf b) = (fix 64 c, fix 64 d) ↔ (a, b) = (c, d) := by
  simp only [Prod.mk.injEq]
  refine ⟨fun ⟨e, e'⟩ => ⟨?_, ?_⟩, fun ⟨e, e'⟩ => by subst e e'; exact ⟨rfl, rfl⟩⟩
  · rw [← ofFn_fix 64 a ha, ← ofFn_fix 64 c hc]; exact congrArg List.ofFn e
  · rw [← ofFn_fix 64 b hb, ← ofFn_fix 64 d hd]; exact congrArg List.ofFn e'
end Refine.MoulinMajorityFull

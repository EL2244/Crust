import Refine.SeedEngineFirm.Proof.Honest.Whole.Moves
/-! # One round among all preparers -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Whole
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit members
open seed_engine.program.firm (Test Last)
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of batch_of IsRing now_eq Good At key levelAt)
open Refine.SeedEngineFirm.Desk (shownAt)
variable {aes : Cipher} {k : ℕ → keys.Keys} {P Q : Plan} {T : Table} {x y z w : ℕ → Member} {d p : ℕ} {m : ℕ → Bytes}

/-- Party j sends the message of round d + 1, from the state x, over z, to y. -/
structure Mid (aes : Cipher) (k : keys.Keys) (T : Table) (Q : Plan) (d j : ℕ) (x z y : Member) : Prop where
  pre : Prepared x z
  post : Posted aes k (x.words aes k (d + 1)) z y
  near : Near Q z.mem (pointsOf T j)
  start : x.plan = Q ∧ x.me = j ∧ x.done = d
  ready : z.plan = Q ∧ z.me = j ∧ z.done = d ∧ z.views = x.views
  sent : y.plan = Q ∧ y.done = d ∧ d < rounds Q
theorem mid (s : Steady aes k T Q x d) (S : Sends aes k T Q d x z y m) {j} (hj : j ∈ members (preparers Q)) : Mid aes (k j) T Q d j (x j) (z j) (y j) := by
  obtain ⟨-, a, b⟩ := s.common.each j hj
  have n := (S.all.state j hj).2.2.1
  obtain ⟨hd, u, e, q⟩ := sent_is (s.common.good hj) n (S.each j hj).1
  cases e.symm.trans (S.all.sent j hj).1
  have pre := prepared (s.common.good hj) n e
  obtain ⟨c1, c2, c3⟩ := pre.keeps
  have c := s.done j hj
  rw [c] at q c2
  rw [c, a] at hd
  exact ⟨pre, q, c1.1.trans a ▸ q.near (S.each j hj).2.1, ⟨a, b, c⟩, ⟨c1.1.trans a, c1.2.1.trans b, c2, c3⟩,
    q.same.1.1.trans (c1.1.trans a), q.same.2.2.1.trans c2, hd⟩
theorem vector_lengths (W : Words64) {X : Ext} (A : Aes X aes) (L : Aligns X) {k j} {x z y : Member} (E : Either k) (R : Member.Reached aes x) (fit : x.On k)
    (e : x.prepare = .ok (.ok (), z)) (h : Mid aes k T Q d j x z y) {i} (hi : i < (loads Q (d + 1)).length) (s : (loads Q (d + 1))[i]!.senders.testBit j) :
    (z.vector (x.words aes k (d + 1)) (loads Q (d + 1)) i).length = (loads Q (d + 1))[i]!.bytes := by
  obtain ⟨F, ⟨r, R⟩, -⟩ := safeFirm_holds W X aes A L x R
  obtain ⟨⟨o, r1⟩, -, E1⟩ := WP.spec_imp_exists (prepare_spec others below W F R e)
  have R1 : Acts r1 z := by cases o; exacts [E1.2, E1.elim]
  obtain ⟨rfl, -, rfl⟩ := h.start
  obtain ⟨a1, a2, a3, -⟩ := h.ready
  have hd := h.sent.2.2
  have small := F.kind.2.2.2.2.2
  have en := Build.word_val (n := x.done + 1) (by omega)
  obtain ⟨u, -, H⟩ := WP.spec_imp_exists (words_spec below W A F R E fit (Build.word (x.done + 1)) (by omega) (by omega) (worded_pos W F (by omega)))
  rw [en] at H
  replace H : HoldWords x.plan (x.done + 1) u.val (x.words aes k (x.done + 1)) := fun i hi =>
    have li : i < u.val.length := by rw [H.1, asks, List.length_append]; omega
    ⟨li, by simpa [getElem!_pos u.val i li] using H.2.2.1 i hi⟩
  obtain ⟨b, v, e2⟩ := h.post.vectors
  generalize x.words aes k (x.done + 1) = ws at *
  rw [← a1, ← a3] at H hd hi s ⊢
  rw [← a1] at F
  rw [← a2] at s
  exact ((Pair.vectors_are W below F R1 hd H e2 []).2.2 i hi s).2.1
section
variable (W : Words64) {X : Ext} (A : Aes X aes) (L : Aligns X) (K : Keys k Q) (s : Steady aes k T Q x d) (S : Sends aes k T Q d x z y m)
include W A L K s S
theorem lengths : ∀ j ∈ members (preparers Q), ∀ i < (loads Q (d + 1)).length, (loads Q (d + 1))[i]!.senders.testBit j →
    ((z j).vector ((x j).words aes (k j) (d + 1)) (loads Q (d + 1)) i).length = (loads Q (d + 1))[i]!.bytes := fun j hj _ hi =>
  vector_lengths W A L (K.2 j hj) (s.common.each j hj).1 (Round.send_body (S.all.state j hj).2.2.1 (S.all.sent j hj).1 (S.each j hj).1).1
    (S.all.sent j hj).1 (mid s S hj) hi
end
/-- The reply to a place stands in the memory of each party, and the wire is the mask plus the reply. -/
theorem replied (s : Steady aes k T Q x d) (S : Sends aes k T Q d x z y m) (K : Takes T Q d y w m) (hp : p ∈ places Q (d + 1)) :
    ∃ e, decode (step Q p).ring (step Q p).count.val (shownAt Q ((listed (preparers Q)).map m) (d + 1) p) = some e ∧ ∀ j ∈ members (preparers Q),
      (∀ u ∈ (step Q p).public, (w j).mem.publics u.val = e) ∧
      (OneOut Q → ∀ a ∈ (step Q p).mask, ∀ o ∈ (step Q p).out, (w j).mem.points o.val = ((y j).mem.points a.val).add e) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  obtain ⟨j0, h0⟩ := someone s.common.firm
  obtain ⟨-, -, _, _, _, -, -, -, q⟩ := K.each j0 h0
  obtain ⟨e, he, -⟩ := q i hi
  refine ⟨e, he, fun j hj => ?_⟩
  obtain ⟨-, -, reply, v, l, t, ew, -, q⟩ := K.each j hj
  obtain ⟨a, b, c⟩ := (mid s S hj).sent
  obtain ⟨e', he', o⟩ := q i hi
  cases he.symm.trans he'
  rw [ew, show ({ v with works := l } : Member).mem = _ from t.same.2.2.2.1]
  subst a b
  exact after_place s.common.firm c (fun i hi => by obtain ⟨_, -, o⟩ := q i hi; rw [o]; rfl) hi o
theorem decode_there (F : FirmOk Q) (hp : p < Q.steps.val.length) {b e} (h : decode (step Q p).ring (step Q p).count.val b = some e) : e.There :=
  ((Wide.Told.of_decode (m := deg Q) (F.toFramed.sized hp).ring h).has F.toFramed.degree).there
/-- The claims of each ring that is open stand in work after the message, and the reply carries them on. -/
theorem carried (s : Steady aes k T Q x d) (S : Sends aes k T Q d x z y m) (K : Takes T Q d y w m) {j} (hj : j ∈ members (preparers Q)) :
    ∃ v : Member, v.plan = Q ∧ v.mem = (w j).mem ∧ v.views = (w j).views ∧ (∀ u' ∈ (w j).works, ∃ u ∈ (z j).works, Folds v (d + 1) u u') ∧
      ∀ c, IsRing Q c → Safe.Open Q (d + 1) (d + 1) c → ∃ u ∈ (z j).works, key u = c ∧ ∃ u', Folds v (d + 1) u u' := by
  obtain ⟨n, -, reply, v, l, t, ew, f, -⟩ := K.each j hj
  have M := mid s S hj
  obtain ⟨a, b, c⟩ := M.sent
  have G := Safe.reached_good (S.each j hj).2.2
  have f := (if_pos rfl).mp (fold_is f)
  rw [t.same.2.1] at f
  refine ⟨v, t.same.1.1.trans a, by rw [ew], by rw [ew], fun u' hu => ?_, fun c r o => ?_⟩
  · rw [ew] at hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    exact ⟨_, M.post.works (List.getElem_mem (f.length_eq ▸ hi)), (List.forall₂_iff_get.1 f).2 i _ hi⟩
  · have st := t.sent
    have D := (((G.2 (now_eq n nofun).1).2.2 (now_eq n nofun).2).2.2 st).2.works
    rw [a, b] at D
    obtain ⟨u, hu, e⟩ := List.mem_map.1 ((D.keys c).2 ⟨r, o⟩)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    exact ⟨_, M.post.works hu, e, _, (List.forall₂_iff_get.1 f).2 i hi (f.length_eq ▸ hi)⟩

end Refine.SeedEngineFirm.Honest.Whole

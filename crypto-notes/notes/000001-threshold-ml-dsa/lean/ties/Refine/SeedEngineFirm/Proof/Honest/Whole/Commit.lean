import Refine.SeedEngineFirm.Proof.Honest.Whole.Track
/-! # The entries of a commit cancel -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Whole
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit members
open seed_engine.program.firm (Test Last)
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of batch_of IsRing now_eq Good At key levelAt)
open Slots (Claims head)
variable {R T' : Type} [CommRing R] {C : Field R T'} {pt slot : ℕ → R} {mk : Claims R → Spread} {t : Test}
  {aes : Cipher} {k : ℕ → keys.Keys} {P Q : Plan} {T : Table} {x y z w : ℕ → Member} {c d : ℕ} {m : ℕ → Bytes}

/-! ## The gap -/
theorem gap_congr {l l' : Linked} {a b : Mem} (e : l.weights = l'.weights)
    (h1 : ∀ d ∈ dealers P, ∀ u ∈ d.sums.val, a.points u.nu.val = b.points u.nu.val ∧ replyAt P a u.gaps.val = replyAt P b u.gaps.val)
    (h2 : ∀ i < P.ties.val.length, ∀ w ∈ sides P i, a.points w = b.points w) (n s) : linkGap P l a n s = linkGap P l' b n s := by
  have (R : Type) [CommRing R] (n s t) : gapAt R P l a n s t = gapAt R P l' b n s t := by
    unfold gapAt
    rw [e]
    refine congrArg₂ _ (if_congr .rfl (congrArg _ (List.map_congr_left fun d hd => congrArg _ (List.map_congr_left fun u hu => ?_))) rfl)
      (Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun n hn => ?_)
    · have := h1 d hd u (List.mem_filter.1 hu).1
      rw [noteAt, noteAt, this.1, this.2]
    · rw [h2 i (Finset.mem_range.1 (Finset.mem_filter.1 hi).1) _ (bang_mem (Finset.mem_range.1 (Finset.mem_filter.1 hn).1))]
  unfold linkGap gapOf gapOfP
  simp only [this]
/-- The gap on the points of holder j in the table, under the weights of o. -/
def gapOn (P : Plan) (T : Table) (c i j : ℕ) (o : Option Linked) : Vec := let t := testAt P c i
  if t.gap.val = [] then .none else o.elim .none fun y => linkGap P y (pointsOf T j) (if t.ring = .P26 then 1 else 0) P.terms.slots.val
theorem gapOn_weights {i j o o'} (e : weightsOf o = weightsOf o') : gapOn P T c i j o = gapOn P T c i j o' := by
  rcases o with _ | a <;> rcases o' with _ | b
  · rfl
  · cases e
  · cases e
  simp only [gapOn, Option.elim_some, gap_congr (P := P) (a := pointsOf T j) (Option.some.inj e) (fun _ _ _ _ => ⟨rfl, rfl⟩) fun _ _ _ _ => rfl]
theorem gap_eq (L : Later Q P) (F : FirmOk Q) {i j} (r : IsRing Q (c, i)) {u : Member} (p : u.plan = Q) (cv : Within u.mem (pointsOf T j))
    (n : (testAt Q c i).gap.val ≠ [] → ∀ l ∈ u.link, GapNeeds Q l u.mem) : u.gap c i = gapOn P T c i j u.link := by
  subst p
  rw [Member.gap, gapOn, L.test r.1]
  split
  · rfl
  rename_i ne
  cases b : u.plan.run
  swap
  · exact absurd ((r.test F).blinds.2.1.1.2 fun s ⟨i, ⟨t, _⟩, _⟩ => by simp [(online_of F b).unlinked.2.1] at t) ne
  rw [L.same b]
  refine Rows.elim_congr fun l hl => gap_congr rfl (fun d hd s hs => ?_) (fun i hi w hw => (cv.1 w ((n ne l hl).2.2 i hi w hw)).symm) ..
  obtain ⟨a, b⟩ := (n ne l hl).2.1 d hd s hs
  refine ⟨(cv.1 _ a).symm, ?_⟩
  unfold replyAt at b ⊢
  exact Rows.elim_congr fun v hv => (cv.2 _ (by rwa [show _ = some v from hv] at b)).symm
theorem gapOn_congr {g g'} (h : GapOn C pt slot P t g) (e : ∀ j ∈ members (preparers P), g j = g' j) : GapOn C pt slot P t g' :=
  h.imp fun _ h => ⟨h.1, fun s hs => (h.2 s hs).congr (fun j hj => by rw [e j hj]) rfl⟩

/-! ## Blinds and degrees -/
theorem blinds_on (B : Ringed P t C pt slot mk) (S : Sited P) (L : Later Q P) (F : FirmOk Q) (K : Keys k Q) {i} (r : IsRing Q (c, i)) (et : testAt Q c i = t)
    {b : ℕ → Member} (p : ∀ j ∈ members (preparers Q), (b j).plan = Q ∧ ∀ l ∈ members (preparers Q), (b j).names = (b l).names ∧ (b j).rid = (b l).rid) :
    BlindsOn C pt slot P t fun j => blinded aes (k j) (b j) c := by
  obtain ⟨⟨setup, seed, O⟩, -⟩ := K
  obtain ⟨j0, h0⟩ := someone F
  have I : TestIn Q (tallies Q)[c]! t := et ▸ r.test F
  obtain ⟨w1, w2⟩ := Rows.test_wires F r
  rw [show testAt Q (c, i).1 (c, i).2 = t from et] at w1 w2
  let rid := if Q.run then (b j0).names[(tallies Q)[c]!.«name».val]! else (b j0).rid
  let β (G : Region) (n : ℕ) := (C.values (allPieces aes Q.terms setup seed rid G t.ring 1 n)).getD 0 0
  have one {a s} (lt : a.val < Q.nodes.val.length) (wire : IsWire P a.val C.whole 1) (h : IsBlind Q (tallies Q)[c]! a s) : ∃ G n, (node P a.val).op = .Drawn G n ∧
      On pt slot P s P.terms.f.val (fun j => head C (blinded aes (k j) (b j) c) a) (β (region P G.val) n.val) := by
    obtain ⟨e1, G, n, e2, D⟩ := h
    rw [IsWire, (L.node _ lt).2, ← B.ok.ring] at wire
    have := drawn_shared (aes := aes) (rid := rid) (y := fun j => (blinded aes (k j) (b j) c).points a.val) F O lt e2 fun j hj => by
      simp only [blinded, (p j hj).1, ((p j hj).2 j0 h0).1, ((p j hj).2 j0 h0).2, rid]
      split <;> rename_i q <;> simp only [q, if_true, Bool.false_eq_true, if_false] at D
      exacts [drawn_eq e2 D, drawn_eq e2 D.2.2.1]
    rw [wire.2.1, wire.2.2, e1, ← shared_terms L.fixed.1, ← L.prep] at this
    refine ⟨G, n, (L.node _ lt).2 ▸ e2, ?_⟩
    rw [L.region _ (D.2.1.trans_le (Safe.tally_ok F r.1).ranges.2.1), L.fixed.1]
    exact (B.reads.lists one_pos this).2.2.2 0
  refine ⟨fun a ha => (one (w1 a ha) (B.ok.lasts.2.2.2 a ha).2.2.1 (I.lasts a ha).2.2.2.2.2.2).elim fun _ ⟨_, q⟩ => ⟨_, q.2⟩, fun l hl => ?_⟩
  have each s a (e : l[s]? = some (some a)) := one (s := s) (w2 a (by
      rcases List.mem_pair.1 hl with rfl | rfl
      exacts [List.mem_append_left _ (List.mem_of_getElem? e), List.mem_append_right _ (List.mem_of_getElem? e)]))
    ((B.ok.blinds l hl).2 a (List.mem_of_getElem? e)) (by
      obtain ⟨hs, e⟩ := List.getElem?_eq_some_iff.1 e
      rcases List.mem_pair.1 hl with rfl | rfl
      exacts [(I.blinds.1.2 s hs).2 a e, (I.blinds.2.1.2 s hs).2 a e])
  by_cases ex : ∃ (s : ℕ) (a : Wire), l[s]? = some (some a)
  swap
  · exact ⟨0, fun s a e => absurd ⟨s, a, e⟩ ex⟩
  obtain ⟨s0, a0, e0⟩ := ex
  obtain ⟨H, n, eH, -⟩ := each s0 a0 e0
  refine ⟨β (region P H.val) n.val, fun s a e => ?_⟩
  obtain ⟨G, n', eG, q⟩ := each s a e
  obtain ⟨rfl, same⟩ := (S.tests _ (bang_mem (L.ring r).1) t (et ▸ L.test r.1 i ▸ bang_mem (by simpa [ringsOf] using (L.ring r).2))).2 l hl a a0 G H n' n
    (List.mem_of_getElem? e) (List.mem_of_getElem? e0) eG eH
  rw [same] at q
  exact q
theorem degree_under (F : FirmOk P) {c} (I : TestIn P c t) : P.terms.f.val + degreeZ P t < (members (preparers P)).card := by
  have := two_f F
  unfold degreeZ
  split
  swap
  · omega
  rename_i q
  obtain ⟨b, i, hi, u⟩ := q
  have : ¬ (members (preparers P)).card ≤ 3 * P.terms.f.val := fun c => I.flat b (F.senders.2.2.2.2.2.2 c) i hi u
  omega

/-! ## The commit -/
/-- The table is sound for the rows of check c, and for its gap under the weights o. -/
def RowsIn (T : Table) (P : Plan) (c : ℕ) : Prop := ∀ i < (ringsOf P c).length, let t := testAt P c i
  InRing P t fun C pt slot => RowsOn C pt slot P t (pointsOf T) T.mem ∧ RowsHold C P t T.mem
def GapsIn (T : Table) (P : Plan) (c : ℕ) (o : ℕ → Option Linked) : Prop := ∀ i < (ringsOf P c).length, let t := testAt P c i
  InRing P t fun C pt slot => GapOn C pt slot P t fun j => gapOn P T c i j (o j)
/-- The entries that the parties hold open to elements that cancel. -/
def Entries (P : Plan) (c : ℕ) (x : ℕ → Member) : Prop := ∃ s : ℕ → List Vec,
  (∀ j ∈ members (preparers P), ∃ p ∈ (x j).tally, entryOf (ringsOf P c) p.entry = some (s j)) ∧ Cancel (ringsOf P c) ((listed (preparers P)).map s)
section
variable (W : Words64) {X : Ext} (A : Aes X aes) (Al : Aligns X) (FP : FirmOk P) (SP : Sited P) (K : Keys k P) (H : RowsIn T P c)
include W A Al FP SP K H
theorem commits (L : Later Q P) (s : Steady aes k T Q x d) (S : Sends aes k T Q d x z y m) (ec : commitIn Q (d + 1) = some c)
    (gaps : GapsIn T P c fun j => (y j).link) : Entries P c y := by
  have F := s.common.firm
  have K' : Keys k Q := by rwa [Keys, L.prep, L.fixed.1] at K
  obtain ⟨hc, ev⟩ := Safe.commit_some ec
  obtain ⟨j0, h0⟩ := someone F
  have M j hj := mid (j := j) s S hj
  have : Nonempty Member := ⟨x 0⟩
  choose! b e u kb wb lb sums mem tally using fun j hj => (M j hj).post.commit c (by rw [(M j hj).ready.1, (M j hj).ready.2.2.1]; exact ec)
  have pb j (hj : j ∈ members (preparers Q)) : (b j).plan = Q := (kb j hj).1.trans (M j hj).ready.1
  have kx j hj := (M j hj).pre.keeps.1.trans (kb j hj)
  have rid j (hj : j ∈ members (preparers Q)) : (z j).rid = (x j0).rid := (M j hj).pre.keeps.1.2.2.2.2.trans (s.common.same j hj j0 h0).2
  have sums' j (hj : j ∈ members (preparers Q)) : (b j).sums aes (k j) c (((x j).words aes (k j) (d + 1)).drop (worded Q (d + 1)).length) = .ok (e j, u j) := by
    have := sums j hj; rwa [(M j hj).ready.1, (M j hj).ready.2.2.1] at this
  have is j hj := sums_is (sums' j hj)
  suffices h : ∀ i < (ringsOf Q c).length, AddUp Q c b u (fun j => ((x j).words aes (k j) (d + 1)).drop (worded Q (d + 1)).length) i by
    obtain ⟨a1, a2⟩ := entriesCancel aes Q k c b u _ e (Pair.labelAt Q (x j0).rid c) c F hc
      (fun j hj => ⟨pb j hj, (kb j hj).2.1.trans (M j hj).ready.2.1, sums' j hj⟩) h
    rw [Entries, L.prep, L.rings hc]
    exact ⟨e, fun j hj => by rw [tally j hj, (M j hj).ready.1, rid j hj]; exact a1 j hj, a2⟩
  intro i hi
  have r : IsRing Q (c, i) := ⟨hc, hi⟩
  have r' := L.ring r
  obtain ⟨R, T', _, C, pt, slot, mk, B⟩ := ring_at FP r'
  obtain ⟨h1, h2⟩ := (B.inRing _).1 (H i r'.2)
  have gap := (B.inRing _).1 (gaps i r'.2)
  have tw := valued_twins (C := C) (A := T) FP (r'.test FP)
  have G : Holds C pt slot mk P _ T (c, i) := ⟨B, FP, SP, rfl, rowsOn_congr h1 (fun _ _ => ⟨fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩) tw,
    rowsHold_congr h2 tw⟩
  have et := test_at G L r
  have I := test_in G L r F
  generalize testAt P (c, i).1 (c, i).2 = t at *
  have wd := I.weighed.1
  dsimp only at et I wd
  obtain ⟨σ, τ, t1, t2, t3⟩ := weighed G L r s S (by omega) (by dsimp only; omega) fun q => tracked G W A Al K s L r q (by dsimp only; omega)
  rw [min_eq_right (by omega)] at t2
  have need j (hj : j ∈ members (preparers Q)) := (is j hj).2 i (pb j hj ▸ hi)
  have cv j (hj : j ∈ members (preparers Q)) : Within (u j).mem (pointsOf T j) := mem j hj ▸ (S.each j hj).2.1
  refine B.addUp Q c b u _ i L.deg_eq.symm et ⟨σ, fun j hj => ?_, ?_⟩
  · obtain ⟨v, hv, q⟩ := in_work G L r s S (by omega) (by dsimp only; omega) hj
    refine ⟨v.level, wb j hj ▸ ?_⟩
    rw [← t1 j (L.prep ▸ hj) v hv q, ← show v.check = c from congrArg (·.1) q, ← show v.ring = i from congrArg (·.2) q]
    exact hv
  rw [et, ← L.prep]
  refine (Finset.sum_congr rfl fun j _ => total_later L I ..).trans ((B.last (fun j => (u j).mem) _ σ τ t2).2 _ _ (fun a ha j hj => ?_) G.hold ?_
    (gapOn_congr gap fun j hj => ?_) ?_ (degree_under FP (G.test ▸ r'.test FP)))
  · rw [← t3 a ha (by have := (I.lasts a ha).2.2.1; rw [(L.step _ (I.lasts a ha).1.1.1).2]; omega), ← opened_later L I ha, ← opened_later L I ha]
    have := ((need j (L.prep ▸ hj)).2.1.1 a (by rwa [pb j (L.prep ▸ hj), et])).1
    rw [pb j (L.prep ▸ hj)] at this
    unfold Slots.opened Check.shownAt at *
    rw [Rows.elim_congr fun v hv => ((cv j (L.prep ▸ hj)).2 _ (by rwa [show _ = some v from hv] at this)).symm]
    rfl
  · have := blinds_on (aes := aes) B SP L F K' r et (b := b) fun j hj => ⟨pb j hj, fun l hl => by
      rw [(kx j hj).2.2.1, (kx l hl).2.2.1, (kx j hj).2.2.2.2, (kx l hl).2.2.2.2]; exact s.common.same j hj l hl⟩
    have e j (hj : j ∈ members (preparers P)) a : head C (blinded aes (k j) (b j) c) a = head C (u j).mem a := by rw [(is j (L.prep ▸ hj)).1]
    exact ⟨fun a ha => (this.1 a ha).imp fun _ q => q.congr (e · · _) rfl, fun l hl => (this.2 l hl).imp fun _ q s a h => (q s a h).congr (e · · _) rfl⟩
  · have hj : j ∈ members (preparers Q) := L.prep ▸ hj
    have lu : (u j).link = (b j).link := by rw [(is j hj).1]
    rw [gap_eq L F r (by rw [(is j hj).1]; exact pb j hj) (cv j hj) (by have := (need j hj).2.2; rwa [pb j hj, ← lu] at this), lu, lb j hj]
    exact congrArg _ (M j hj).post.same.2.1
  · obtain ⟨setup, seed, O⟩ := K'.1
    have := B.words Q F L.deg_eq.symm _ (bang_mem hc) (et ▸ bang_mem (by simpa [ringsOf] using hi)) aes setup seed k x (d + 1) c i O ec hi et
      fun j hj l hl => ⟨(M j hj).start.1, (M j hj).start.2.1, ((S.all.state j hj).2.2.2 l hl).2⟩
    rw [L.prep, L.fixed.1]
    simpa only [List.getElem!_eq_getElem?_getD, List.getElem?_drop] using this
/-- **After the reply to the commit** the entries cancel. -/
theorem committed (s : Steady aes k T Q x d) : Later Q P → c < (tallies Q).length → (tallies Q)[c]!.commit.val = d →
    (GapsIn T P c fun j => (x j).link) → Entries P c x := by
  induction s with
  | first Q _ C => exact fun _ hc e => absurd (Safe.tally_ok C.firm hc).rounds.1 (by omega)
  | round Q x d z y m w s S Tk _ _ =>
    intro L hc e gaps
    have F := s.common.firm
    obtain ⟨c', ec⟩ := Option.isSome_iff_exists.1 (Desk.commitIn_isSome.2 ⟨c, hc, e⟩)
    obtain rfl := Safe.commit_once F hc (Safe.commit_some ec).1 (e.trans (Safe.commit_some ec).2.symm)
    have keep j (hj : j ∈ members (preparers Q)) : (w j).link = (y j).link ∧ ∀ p ∈ (y j).tally, ∃ q ∈ (w j).tally, q.entry = p.entry := by
      obtain ⟨-, -, _, v, l, t, ew, -⟩ := Tk.each j hj
      obtain ⟨a, b, -⟩ := (mid s S hj).sent
      rw [ew]
      refine ⟨t.link ?_, t.tally ?_⟩ <;> rw [a, b]
      · rintro ⟨l, hl, q⟩
        obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ (Safe.tally_ok F hc).rings.1
        have I := ((Safe.tally_ok F hc).tests u hu).weighed
        have := ((batch_of F (Safe.in_batch F hl)).flow.link l hl).1
        have := congrArg (·.val) (I.2 (Safe.in_batch F hl))
        have := I.1
        omega
      · exact Option.eq_none_iff_forall_ne_some.2 fun _ q => nomatch ec.symm.trans (Desk.revealIn_some F q).2.2
    obtain ⟨e, h1, h2⟩ := commits W A Al FP SP K H L s S ec fun i hi => by
      obtain ⟨R, T', _, C, pt, slot, mk, B⟩ := ring_at FP (z := (c, i)) ⟨(L.tally c hc).1, hi⟩
      exact (B.inRing _).2 (gapOn_congr ((B.inRing _).1 (gaps i hi)) fun j hj => congrArg _ (keep j (L.prep ▸ hj)).1)
    refine ⟨e, fun j hj => ?_, h2⟩
    obtain ⟨p, hp, q⟩ := h1 j hj
    obtain ⟨p', hp', q'⟩ := (keep j (L.prep ▸ hj)).2 p hp
    exact ⟨p', hp', q' ▸ q⟩
  | calm Q x d Q' y s o C _ cm ih =>
    intro L hc e gaps
    have T := Safe.tally_ok C.firm hc
    have r : IsRing Q' (c, 0) := ⟨hc, by simpa [ringsOf, List.length_pos_iff] using T.rings.1⟩
    have old := (o.rings _ r (by have := (r.test C.firm).weighed.1; dsimp only at *; omega)).1
    have L' := o.later _ L
    obtain ⟨e, h1, h2⟩ := ih L' old (((o.later _ .refl).tally c old).2.2 ▸ e) fun i hi => by
      obtain ⟨R, T', _, C, pt, slot, mk, B⟩ := ring_at FP (z := (c, i)) ⟨(L.tally c hc).1, hi⟩
      exact (B.inRing _).2 (gapOn_congr ((B.inRing _).1 (gaps i hi)) fun j hj => congrArg _ (cm j (L'.prep ▸ hj)).2.2.1)
    exact ⟨e, fun j hj => (cm j (L'.prep ▸ hj)).2.2.2.1 ▸ h1 j hj, h2⟩
end

end Refine.SeedEngineFirm.Honest.Whole

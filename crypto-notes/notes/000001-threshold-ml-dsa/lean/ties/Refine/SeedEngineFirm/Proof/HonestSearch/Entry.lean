import Refine.SeedEngineFirm.Proof.HonestSearch.Handed
import Refine.SeedEngineFirm.Proof.Honest.Track.Join
/-! # The revealed entry is the word plus the terms of the replay -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
open SeedEngineFirm.Proof.Bridge SeedEngineFirm.Proof.Safe SeedEngineFirm.Proof
open Honest (Beside)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {aes : Cipher} {d : Dying} {E : Desk} {x : Member}

variable {i : ℕ} {carried : ℕ → Option R} {X : Ext}

theorem each_at : ∀ {rings : List Ring} {b : Bytes} {v : List Vec}, SeedEngineFirm.eachOf rings b = some v → ∀ i < rings.length,
    decode rings[i]! 1 ((b.drop (eachBytes (rings.take i))).take (ringBytes rings[i]! 1)) = some v[i]!
  | r :: l, b, v, e, i, hi => by
    obtain ⟨y, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨z, e2, rfl⟩ := Option.map_eq_some_iff.1 e
    cases i with
    | zero => simpa [eachBytes] using e1
    | succ i => simpa [eachBytes, List.drop_drop] using each_at e2 i (by simpa using hi)
theorem same_gap {P : Plan} {y y' : Linked} {a b : Mem} (e : y.weights = y'.weights)
    (h1 : ∀ c ∈ dealers P, ∀ u ∈ c.sums.val, a.points u.nu.val = b.points u.nu.val ∧ replyAt P a u.gaps.val = replyAt P b u.gaps.val)
    (h2 : ∀ i < P.ties.val.length, ∀ w ∈ sides P i, a.points w = b.points w) (m n) : linkGap P y a m n = linkGap P y' b m n := by
  have key (S : Type) [CommRing S] (m s t) : Batch.gapAt S P y a m s t = Batch.gapAt S P y' b m s t := by
    unfold Batch.gapAt
    rw [e]
    congr 1
    · split; swap; rfl
      refine congrArg _ (List.map_congr_left fun c hc => congrArg _ (List.map_congr_left fun u hu => ?_))
      rw [(h1 c hc u (List.mem_of_mem_filter hu)).1, noteAt, (h1 c hc u (List.mem_of_mem_filter hu)).2, noteAt]
    · exact sum_congr rfl fun j hj => sum_congr rfl fun k hk => by
        rw [h2 j (mem_range.1 (mem_filter.1 hj).1) _ (bang_mem (mem_range.1 (mem_filter.1 hk).1))]
  have f : gapOf P y a = gapOf P y' b := funext fun s => by simp only [gapOf, key]
  have g : gapOfP P y a = gapOfP P y' b := funext fun s => by simp only [gapOfP, key]
  rw [linkGap, linkGap, f, g]
theorem gap_end {P : Plan} (fo : FirmOk P) (b : P.run = false) {s n m m'} (fr : Frozen P s n m m') (ws : P.weighed.val < s) {o o' : Option Linked}
    (wl : o.map (·.weights) = o'.map (·.weights)) (k c) : (o.elim Vec.none fun y => linkGap P y m k c) = o'.elim .none fun y => linkGap P y m' k c := by
  have B := batch_of fo b
  rcases o with _ | y <;> rcases o' with _ | y'
  · simp only [Option.elim_none]
  · exact absurd wl (by simp)
  · exact absurd wl (by simp)
  replace wl : y.weights = y'.weights := by simpa using wl
  simp only [Option.elim_some]
  have lk {l} (hl : l ∈ P.link) := B.flow.link l hl
  have late {w} : Late P w → ∀ l ∈ P.link, l.after.val + 4 < s := fun _ l hl => by have := (lk hl).1; omega
  refine same_gap wl (fun c hc a ha => ?_) (fun j hj a ha => ?_) ..
  · obtain ⟨l, hl⟩ : ∃ l, l ∈ P.link := by cases e : P.link; simp [dealers, e] at hc; exact ⟨_, rfl⟩
    obtain ⟨l1, -, -, -, D⟩ := lk hl
    obtain ⟨d1, -, -, -, d5, -⟩ := D c hc
    have sb := (d1 _ (List.mem_map_of_mem ha)).1
    refine ⟨(fr.points _ (free_stands b sb) (by have := sb.2.1; omega) late).symm, ?_⟩
    unfold replyAt
    cases e : (step P a.gaps.val).public; rfl
    exact (fr.publics _ (((link_ok fo hl).dealers c hc).sums a ha).2.1.1 (by rw [d5 a ha]; omega) _ e).symm
  · obtain ⟨l, hl⟩ : ∃ l, l ∈ P.link := by
      cases e : P.link; swap; exact ⟨_, rfl⟩
      have := B.link; simp [e] at this; simp [this.1] at hj
    have sb := (lk hl).2.2.2.1 j hj a ha
    exact (fr.points _ (free_stands b sb) (by have := sb.2.1; have := (lk hl).1; omega) late).symm

theorem faithful_entry (h : AtEnd X C I aes d E x i) : let v := viewIn C d.b i; let o := ownIn C aes d carried i
    revealed C v (fun r j => (E.log.getD r []).getD j []) (place v o) = some (o.word + o.replay.terms.sum) := by
  intro v o
  obtain ⟨W, A, al, K⟩ := h.base
  obtain ⟨r, er⟩ := h.ring
  obtain ⟨h1, h2, h3, h4, -, -, h7, h8, -⟩ := h.ended.same
  have fo := (reached_good h.ended.reached).1.1
  obtain ⟨dn, b, -⟩ := h.ended.done
  have B := batch_of fo b
  have T : TestIn x.plan (tallies x.plan)[0]! (testAt x.plan 0 i) := r.test fo
  obtain ⟨a1, a2, a3, a4⟩ := batch_tally fo b
  obtain ⟨s, es⟩ : ∃ s, rounds x.plan = s + 1 := ⟨rounds x.plan - 1, by omega⟩
  obtain ⟨-, z, y, q⟩ := h.ended.log s (by omega) (by omega)
  obtain ⟨lg, z', y', q'⟩ := h.ended.log (s + 1) (by omega) (by omega)
  obtain ⟨-, u, v', t, body, rest, e1, e2, e3, -, ym, yl, yt, F, u1, -⟩ := past_parts q b
  obtain ⟨fit, n, eq⟩ := q.fits
  obtain ⟨q1, q2, -, -, -, q6⟩ := q.same
  obtain ⟨f1, f2, f3⟩ := F.same
  obtain ⟨fz, ⟨c, R0⟩, -⟩ := safeFirm_holds W X aes A al z q.reached
  obtain ⟨⟨a, r1⟩, -, E1⟩ := spec_imp_exists (prepare_spec Batch.Proof.others below W fz R0 e1)
  have R1 : Acts r1 u := by cases a; exacts [E1.2, E1.elim]
  have wd : z.words aes d.k s = d.x.words aes d.k s := by
    have lv := R0.logs.1
    simp only [Member.words, q1, q2, h.owed.seen.1.symm.trans h1, h4, h8, pre q6 (show 0 < _ by omega), pre q6 (show s - 1 < _ by omega)]
  rw [wd] at e2 e3
  generalize ews : d.x.words aes d.k s = ws at e2 e3
  obtain ⟨hh, ss, ls, rfl⟩ := Bridge.vectors_keeps e2
  have g := tail_writes (x := { u with mem.handed := hh, mem.stars := ss, lists := ls }) (f1 ▸ b) e3
  have c1 : commitIn u.plan s = some 0 := by
    rw [f1, commitIn, a1, List.range_one, List.filter_singleton, decide_eq_true (by omega)]; rfl
  have c2 : revealIn u.plan s = none := by
    rw [f1, revealIn, if_neg (by have := T.weighed.1; have := B.flow.weighed.1; have := congrArg (·.val) (T.weighed.2 b); omega), commitIn, a1,
      List.range_one, List.filter_singleton, decide_eq_false (by omega)]; rfl
  simp only [Member.tail, c1, c2, Option.elim_some, Option.isSome_none, Bool.false_eq_true, if_false, bind_assoc, pure_bind,
    worded_nil (f1 ▸ b : u.plan.run = false), List.length_nil, List.drop_zero] at e3
  obtain ⟨⟨sv, y0⟩, e4, e3⟩ := halts_bind.1 e3
  obtain ⟨-, rfl⟩ := Prod.mk.inj (halts_pure.1 e3)
  obtain ⟨⟨S0, -, S1⟩, -⟩ := R1.firm
  have each := Honest.Pair.sums_each (x := { u with mem.handed := hh, mem.stars := ss, lists := ls }) (f1 ▸ fo) (fun w hw => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    exact ⟨_, (List.forall₂_iff_get.1 S1.works).2 j (S1.works.length_eq ▸ hj) hj⟩) (f1 ▸ r.1) e4
  obtain ⟨f, w⟩ := wraps_of (h1 ▸ h.laws.known) er
  have wt := T.weighed.1
  have fr : Frozen x.plan s x.done y0.mem d.b.x := by
    have := q.frozen
    rw [ym] at this
    exact ⟨h2 ▸ this.points, h3 ▸ this.publics, h2 ▸ this.blinds, h2 ▸ h3 ▸ this.masks⟩
  have st := still_of fo fr (by omega)
  rw [← eq, ← u1, Nat.add_sub_cancel] at st
  obtain ⟨c, hc, c0, ci, lv, -, σ, e5, e6, li⟩ := claims_end h.ended F ⟨rfl, rfl⟩
    ⟨fun a fa k => (st.1 a fa k).trans (g.1 a fun t => free_blind b fa (f1 ▸ t.2)), fun p hp k a ha => (st.2 p hp k a ha).trans (congrFun g.2 _)⟩
    r w (by omega) (by omega)
  have tw := (same_of fo b r st (by dsimp only; omega) (by dsimp only; omega)).1
  rw [min_eq_right (by omega), ← (test_facts T).2.1] at lv
  obtain ⟨-, at'⟩ := Honest.Track.sums_at e4
  have ev := at' i (f1 ▸ r.2) c.level c.claims (by rw [← c0, ← ci]; exact hc)
  have y1 : y0.plan = x.plan ∧ y0.link = y.link := by
    refine ⟨?_, yl.symm⟩
    obtain ⟨-, e⟩ := need_bind.1 e4
    rw [← (Prod.mk.inj (halts_pure.1 e)).2]; exact f1
  have gp : y0.gap 0 i = d.x.gap 0 i := by
    have wl := q.weights (by omega)
    simp only [Member.gap, y1.1, y1.2, h.owed.seen.1.symm.trans h1, h7, ← h.owed.seen.2.1]
    split; rfl
    exact gap_end fo b fr (by have := congrArg (·.val) (T.weighed.2 b); omega) wl ..
  have bl {a : Wire} {n} (k : IsBlind x.plan (tallies x.plan)[0]! a n) : y0.mem.points a.val = d.b.x.points a.val := by
    obtain ⟨-, G, j, e, k⟩ := k
    exact (fr.blinds (by omega) _ ⟨G, j, .inl e, by simpa [b] using k.2.2.1⟩).symm
  have tm := Slots.same_terms (C := C.toField) li tw (fun a ha => ⟨by
      unfold Check.shownAt
      cases e : (step x.plan a.place.val).public; rfl
      exact (fr.publics _ (T.lasts a ha).1.1.1 (by have := (T.lasts a ha).2.2.1; omega) _ e).symm, bl (T.lasts a ha).2.2.2.2.2.2⟩)
    (fun a ha => by
      rcases List.mem_append.1 ha with m | m <;> obtain ⟨j, hj, e⟩ := List.getElem_of_mem m
      exacts [bl ((T.blinds.1.2 j hj).2 a e), bl ((T.blinds.2.1.2 j hj).2 a e)]) u.me (C.values (d.x.gap 0 i))
  obtain ⟨p, hp, pre', ep⟩ := (q.tally es).2 (es ▸ h.ended.sent)
  rw [yt] at hp
  obtain rfl := Option.some.inj hp
  obtain ⟨l1, l2⟩ := Honest.Pair.each_opens each (y0.secret 0)
  have ri : (ringsOf x.plan 0)[i]! = C.whole := (Honest.Track.ring_of r.2).trans er
  have rd := each_at l2 i (f1 ▸ r.2)
  dsimp only at ep rd ev l1
  rw [f1] at rd ev l1 ep
  rw [ri, ev, e6, w.total, gp] at rd
  have tl : (tails x.plan (s + 1)).1 = eachBytes (ringsOf x.plan 0) + 32 := by
    rw [tails, revealIn, if_neg (by omega), Nat.add_sub_cancel, show commitIn x.plan s = some 0 from f1 ▸ c1]
  simp only [revealed, place, v, viewIn, h1, es, show o.me = x.me from h4, lg, ← ep, tl, List.length_append, l1, Honest.Pair.secret_length,
    Nat.add_sub_cancel, Dead.take, Dead.size, if_true, ← List.drop_drop, List.drop_left, rd, Option.map_some, w.back, List.getD_cons_zero]
  simp only [o, ownIn, wordIn, Spread.totalIn, Slots.replay, h1, es, Nat.add_sub_cancel, ews, ← lv, e5, Option.getD_some, h4, ← f2, tm]

end Refine.SeedEngineFirm.Dispute

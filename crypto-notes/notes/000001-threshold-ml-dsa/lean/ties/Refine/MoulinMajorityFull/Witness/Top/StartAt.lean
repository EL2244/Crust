import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartTop
import Refine.MoulinMajorityFull.Witness.Top.Moves
open MoulinMajority.Approvals MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.TopWitness
open Classical Finset Function Shared.Games Moulin.Proof Common MeasureTheory
open scoped ENNReal

def keyAsked (y : Dig) : Asked := ⟨1, 0, List.ofFn y, [1, 2, 3], none, none, none, none⟩

theorem keyAsked_fits (y : Dig) : (keyAsked y).Fits where
  committee := by simp [keyAsked]
  parties := by show Rising [1, 2, 3]; exact ⟨by decide, by decide, by decide⟩
  long := by simp [keyAsked]
  kind := .inl ⟨rfl, rfl, rfl, rfl⟩
  pack := by simp [keyAsked]

theorem taskIn_keyTask (y : Dig) : taskIn (keyTask y) = some (keyAsked y) := taskIn_eq_some.2 ⟨keyAsked_fits y, rfl⟩

theorem readTask_keyTask (y : Dig) : readTask (keyTask y) = some ⟨1, List.ofFn y, [], []⟩ := by
  rw [readTask_of_taskIn (taskIn_keyTask y)]; rfl

theorem laid_big {r : Bytes} (h : Laid big 0 r) : committeeThreshold r = 3 ∧ committeeSize r = 3 := by
  obtain ⟨h3, -, -⟩ := h
  have hc : (big.members 0).card = 3 := by rw [big_on, if_pos rfl, card_univ, Fintype.card_fin]; rfl
  rw [hc] at h3
  have e0 : r.getD 0 0 = (r.take 3).getD 0 0 := by simp
  have e1 : r.getD 1 0 = (r.take 3).getD 1 0 := by simp
  refine ⟨?_, ?_⟩
  · show (r.getD 0 0).val = 3; rw [e0, h3]; rfl
  · show (r.getD 1 0).val = 3; rw [e1, h3]; rfl

theorem committeesTied_put {X : Tables} {hist : List Point} {ws : List (ℕ × Bytes)} {s : St big} {d1 : Hosts big}
    (hR : CommitteesTied X hist ws s d1) (h : MoulinMajority.Party big) (p : Proc big) : CommitteesTied X hist ws (s.put h p) d1 :=
  ⟨hR.world, hR.hashes, hR.duty, hR.laid, hR.bytes, hR.inj, hR.seen⟩

theorem t1_ready (rd : AdmitReads) (X : Tables) (s : St big) (hist : List Point) (ws : List (ℕ × Bytes))
    (d1 : Hosts big) (hR : CommitteesTied X hist ws s d1) (p1 : Proc big) (y : Dig)
    (hj : (readTask (keyTask y)).bind (s.partyFor jB1 p1 false) = some jB1) :
    T1Rest rd X s jB1 p1 false (keyTask y) jB1 := by
  rw [readTask_keyTask, Option.bind_some] at hj
  simp only [St.partyFor] at hj
  obtain ⟨⟨ρ, r⟩, hby, hr⟩ := Option.bind_eq_some_iff.1 hj
  simp only at hr
  split_ifs at hr with hd
  rw [hby, Option.bind_some] at hr
  obtain ⟨n, hn, hjn⟩ := Option.bind_eq_some_iff.1 hr
  have hρ := (partyAt_point hjn).1
  have hρ0 : ρ = 0 := hρ.symm
  subst hρ0
  obtain ⟨e, he, hey⟩ : ∃ e ∈ s.committees, e.2.2 = List.ofFn y ∧ (e.1, e.2.1) = (0, r) := by
    simp only [St.committeeBy, Option.map_eq_some_iff] at hby
    obtain ⟨e, he, hee⟩ := hby
    exact ⟨e, List.mem_of_find?_eq_some he, by simpa using List.find?_some he, hee⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj hey.2
  have hhash := hR.hashes e he
  have hlaid := hR.bytes e he
  rw [e1, e2] at hlaid
  obtain ⟨hT, hN⟩ := laid_big hlaid
  refine ⟨keyAsked y, ⟨1, List.ofFn y, [], []⟩, 0, r, taskIn_keyTask y, readTask_keyTask y, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by simp [keyAsked], by simp [keyAsked], by simp [keyAsked]⟩
  · simpa using hby
  · simp [committeeHolds, keyAsked, hN]
  · simp [keyAsked, hT]
  · simp [keyAsked, hT]
  · show List.ofFn y = X.hashed "cohort" [r]
    rw [← hey.1, hhash, e2]; rfl
  · intro _; simp [keyAsked, jB1, big]
  · intro _; simp [keyAsked, hN]

theorem start_shows_at (hG : big.Ok) (hk : kitB.Ok) (hkt : ∀ y : Bytes, y.length = 1568 → kitB.K.ct y)
    (hw64 : System.Platform.numBits = 64) (hpq : (qParts extOf).Sound) (hR : Reach kitB 4)
    (N : ℕ) (r : Rest) (d : Drawn) (n : ℕ) (hist : List Point)
    (w : World (partyQ (G := big) (qParts extOf)) (Tables.of kitB r d)) (t : Beside kitB N (finEnd (G := big)) outEnd (lost 0))
    (ht : Tied kitB N finEnd outEnd (lost 0) (Tables.of kitB r d) (qParts extOf) n hist w t) (hn : n < 4) (y : Dig)
    (hr : Ready N y t) (u : Fin 3 → Sixty) (res)
    (hres : res ∈ ((sideB N).step (Tables.of kitB r d) (mv5 y) u t).support)
    (hst : ¬ Stop (Tables.of kitB r d) (mv5 y) u hist res.2.2) : Shows (mark res.1) := by
  obtain ⟨p, hp, hdead, hPass, hlc, x, hx, hk1, hj, happ, hnone0⟩ := hr
  obtain ⟨q, hq⟩ : ∃ q, w.proc jB1 = some q := by
    cases hwq : w.proc jB1 with
    | none => exact absurd ((ht.procs jB1).1.1 hwq) (by simp [hp])
    | some q => exact ⟨q, rfl⟩
  obtain ⟨hpt, -, -, -, hfiles⟩ := (ht.procs jB1).2 q p hq hp
  have hok : t.st.Passes kitB N jB1 p (startCall false (keyTask y)) ∧ (startCall false (keyTask y)).lastCount 0 < 2 ^ 64 ∧
      (calmB.fails = true → ∀ e, startCall false (keyTask y) ≠ .start e ∧ startCall false (keyTask y) ≠ .join e) :=
    ⟨hPass, hlc, fun h => absurd h (by decide)⟩
  have hw : w.Passes kitB N jB1 (startCall false (keyTask y)) :=
    (passes_start kitB N finEnd outEnd (lost 0) (qParts extOf) r ht hq hp false (keyTask y)).2 hok.1
  have hkeep : (mv5 y).keep hist res.2.2 = hist ++ res.2.2 := by simp [mv5, Move.keep, Move.isOra]
  have hgood : ∀ z ∈ hist ++ res.2.2, ¬ Bad (Tables.of kitB r d) z := by
    rw [← hkeep]; exact good_keep ht.good _ u _ hst
  obtain ⟨s0, d', b', hpath, -⟩ := live_path kitB N finEnd outEnd (lost 0) (Tables.of kitB r d) jB1 false (keyTask y)
    calmB 0 t u p hp hok res hres
  have hbelow : t.below.1.2.2.1.runs.length ≤ t.st.links ∧
      (∀ c, (t.below.1.2.2.1.runs.countP fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = c) ≤
        if c = 0 then t.st.keysLed else if c = 2 then t.st.resharingsLed else t.st.links) ∧
      (∀ y ∈ t.wires.stored, ∃ z ∈ t.state.stored, z.1 = y.1 ∧ z.2.1 = y.2.2.1) ∧
      (t.below.2.2.2.length ≤ 256 * t.st.keygen ∧ 256 * t.st.keygen ≤ kitB.m) ∧ t.below.2.1.pk = w.pk :=
    ⟨ht.below.runs, ht.below.leads, ht.below.recs, ht.below.ring, ht.below.pk⟩
  have hfree : (t.st.put jB1 { p with calls := p.calls + 1 }).Free jB1 calmB false x := by
    rw [St.Free, if_pos hk1]
    exact ⟨by decide, fun ⟨e, he, _, eh⟩ => hnone0 e he eh⟩
  rcases start_cases kitB (lost 0) (Tables.of kitB r d) (t.1.put jB1 { p with calls := p.calls + 1 }) jB1
      { p with calls := p.calls + 1 } hdead 0 false (keyTask y) hpath with
    ⟨-, -, -, hnof⟩ | ⟨x', j, hx', hj', happ', hcar, z1, yh, yy, hh1, hh2, hnone, hsome⟩
  · exact absurd ⟨x, jB1, hx, hj, ⟨happ, hfree⟩, fun h2 => absurd (hk1 ▸ h2 : (1 : ℕ) = 2) (by decide),
      fun h4 => absurd (hk1 ▸ h4 : (1 : ℕ) = 4) (by decide), fun h4 => absurd (hk1 ▸ h4 : (1 : ℕ) = 4) (by decide)⟩ hnof
  · have hj2 : (readTask (keyTask y)).bind ((St.put t.1 jB1 { p with calls := p.calls + 1 }).partyFor jB1
        { p with calls := p.calls + 1 } false) = some jB1 := hj
    have ej : j = jB1 := by rw [hj2] at hj'; exact (Option.some_inj.1 hj').symm
    subst ej
    have hmt : PartyTie (Tables.of kitB r d) (t.st.put jB1 { p with calls := p.calls + 1 }) jB1 { p with calls := p.calls + 1 }
        { q.party with host := q.party.host.enter ⟨u, calmB, w.disk jB1, 0⟩ } :=
      partyTie_moved_t1 hpt.mem _ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl hfiles.symm hpt.mem.keygens ⟨rfl, rfl, rfl⟩
    have hT1 := t1_ready ((qParts extOf).rd (Tables.of kitB r d)) (Tables.of kitB r d)
      (t.st.put jB1 { p with calls := p.calls + 1 }) hist w.committees t.held (committeesTied_put ht.committees _ _) { p with calls := p.calls + 1 } y hj
    obtain ⟨tk, place, need, htk, hadm⟩ := forwards_admit _ _ hmt (keyTask y) false hx hj happ hT1
      (free_more hG ht jB1 q _ ⟨u, calmB, w.disk jB1, 0⟩ rfl hx hj hfree)
    obtain rfl : x = x' := Option.some_inj.1 (hx.symm.trans hx')
    obtain ⟨d1, b1, l1⟩ := z1
    obtain ⟨rfl, rfl, rfl⟩ := gateRun_hedged hh1
    obtain ⟨m, hm⟩ := admit_gives_some kitB N finEnd outEnd (lost 0) (qParts extOf) r 4 hpq hG hk hkt hw64 hR d jB1 false
      (keyTask y) calmB 0 n hist w t u ht hn q p hq hp hok hdead hw htk hadm hx hj (fun h => absurd h (by decide)) hbelow
      (fun i hi => hst ⟨rfl, Or.inl ⟨i, hi⟩⟩) hh2 hgood
    subst hm
    obtain ⟨ea, -⟩ := hsome m rfl
    rw [ea]
    simp [Shows, mark]
end Refine.MoulinMajorityFull.TopWitness

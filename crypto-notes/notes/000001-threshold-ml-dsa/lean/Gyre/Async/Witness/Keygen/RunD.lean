import Gyre.Async.Proof.Runs.RunChain
import Gyre.Async.Proof.Runs.RunMul
import Gyre.Async.Proof.Runs.RunPre
import Gyre.Async.Proof.Runs.RunValues
import Gyre.Async.Witness.Keygen.RunA
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async
namespace JoinRun.Kg
section
open Gyre.Async.Opening
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ} {σ : State ℕ A} {s : Sid ℕ A} {D : Stmts ℕ A} {p : ℕ → ℕ} {x : ℕ → Proc ℕ A}
set_option maxHeartbeats 1600000 in
theorem mul_step_full {pub : Pub ℕ A} {st : Step} (h : Four4 c σ s D p x) (hN : 4 ≤ c.I.N) (ht : s.t ≤ 4)
    (hf : ∀ j ∈ positions4, Fresh (x j) s st) (hfb : ∀ j ∈ positions4, (x j).has (.fellBack s) = false)
    (hg : ∀ j ∈ positions4, c.gate Faults.none (x j) s st 1 = some pub)
    (hp : pub.deals = [D]) (hm : c.modeOn Faults.none s pub st = .mul) (hne : trueVals c s pub st 0 ≠ [])
    (hds : Ctx.dealersOn Faults.none s pub = ds4) (hproved : (c.shapeOn Faults.none s pub).proved = false)
    (kf : ℕ → ℕ → ℕ → A)
    (hkeys : ∀ j ∈ positions4, ∀ k ∈ kings ds4 (trueVals c s pub st j).length, j ∈ groupIn Faults.none s.f ds4 k →
      ∀ pr ∈ padPairs Faults.none s.f ds4 k j, Ctx.keyHere Faults.none (x j) s pub j pr = some (kf j pr.1 pr.2))
    (hkc : ∀ a ∈ positions4, ∀ b ∈ positions4, kf a (min a b) (max a b) = kf b (min a b) (max a b))
    (hluck : ¬ c.LuckySums (trueDigest c s D pub st)) :
    ∃ σ', Upto c Faults.none 1000 σ σ' ∧ (c.NoLuck σ → c.NoLuck σ') ∧ ∃ Y : ℕ → List (Fact ℕ A),
      (∀ j ∈ positions4, σ'.running (p j) = some (addMem (Y j) (x j))) ∧
      (∀ j ∈ positions4, Fact.opened s st (padded s.f (trueVals c s pub st 0)) ∈ Y j) ∧
      (∀ j ∈ positions4, ∀ xs, Fact.opened s st xs ∈ Y j → xs = padded s.f (trueVals c s pub st 0)) ∧
      (∀ j ∈ positions4, ∀ z ∈ Y j, stepOfFact z = some (s, st)) ∧
      (∀ pid, (∀ j ∈ positions4, pid ≠ p j) → σ'.running pid = σ.running pid) ∧ σ'.sigs = σ.sigs ∧
      σ'.procs.length = σ.procs.length ∧ (∀ j ∈ positions4, Fact.used s st 1 pub ∈ Y j) ∧
      (∃ xs, Fact.got s 2 (.part st xs) ∈ Y 1) ∧ ∃ pf, Fact.got s 2 (.check st pf) ∈ Y 1 := by
  obtain ⟨h4, hinj, hrun, hcalm⟩ := h
  have hmem4 : s.members = positions4 := h4.2.2
  have hf1 : s.f = 1 := h4.2.1
  set V := fun j => trueVals c s pub st j with hV
  set L := (trueVals c s pub st 0).length with hLdef
  have hVlen : ∀ j, (V j).length = L := fun j => trueVals_length c s pub st j
  have hlive0 : ∀ j ∈ positions4, ∃ sh, c.live (x j) s = some (j, sh) := fun j hj => (hcalm j hj).live
  have hfresh_got : ∀ j ∈ positions4, ∀ h pay', Fact.got s h pay' ∈ (x j).mem → pay'.name.2.1 = some st → False := by
    intro j hj h pay' hm' hn'
    exact hf j hj _ hm' (by simp [stepOfFact, hn'])
  have hkeys' : ∀ j ∈ positions4, ∀ k ∈ kings ds4 L, j ∈ groupIn Faults.none s.f ds4 k →
      ∀ pr ∈ padPairs Faults.none s.f ds4 k j, Ctx.keyHere Faults.none (x j) s pub j pr = some (kf j pr.1 pr.2) := by
    intro j hj k hk; rw [← hVlen j] at hk; exact hkeys j hj k hk
  obtain ⟨σ1, s1, hrun1, hoth1, hsig1, hlen1, -, hL1⟩ := members_act (c := c) hinj hrun
    (fun _ => .arith (.part s st)) (fun j => partRes c s pub st j (kf j))
    (fun j hj => act_part (hcalm j hj) (hf j hj) (hg j hj) hp hm hne hds (hfb j hj) (hkeys j hj) _)
    (fun _ _ => rfl)
  have hpR : ∀ j z, z ∈ (partRes c s pub st j (kf j)).facts → z = .used s st 1 pub ∨
      z = .got s j (.part st (c.partVals Faults.none s st ds4 j j (V j) (kf j))) ∨
      (∃ k, z = .made s k (.part st (c.partVals Faults.none s st ds4 k j (V j) (kf j)))) := by
    intro j z hz
    simp only [partRes, List.mem_cons, List.mem_map] at hz
    rcases hz with rfl | ⟨k, -, rfl⟩
    · exact .inl rfl
    · split
      · rename_i e; subst e; exact .inr (.inl rfl)
      · exact .inr (.inr ⟨_, rfl⟩)
  have hpRs : ∀ j, ∀ z ∈ (partRes c s pub st j (kf j)).facts, stepOfFact z = some (s, st) := by
    intro j z hz
    rcases hpR j z hz with rfl | rfl | ⟨k, rfl⟩ <;> rfl
  set y1 := fun j => addMem (partRes c s pub st j (kf j)).facts (x j) with hy1
  have hnj : ∀ {ys : List (Fact ℕ A)}, (∀ z ∈ ys, stepOfFact z = some (s, st)) → ∀ z ∈ ys, ∀ s' j' sh,
      z ≠ .joined s' j' sh := fun hy z hz => (calm_of_step (hy z hz)).1
  have hcalmS : ∀ {ys : List (Fact ℕ A)}, (∀ z ∈ ys, stepOfFact z = some (s, st)) → ∀ z ∈ ys,
      (∀ s j sh, z ≠ .joined s j sh) ∧ (∀ e, z ≠ .held e) ∧ ∀ s i H xs, z ≠ .pts s i H xs :=
    fun hy z hz => calm_of_step (hy z hz)
  obtain ⟨σ2, s2, G2, hrun2, hmem2, hchar2, hoth2, hsig2, hlen2, -, hL2⟩ := deliver_on (c := c) (σ := σ1) (y := y1)
    s (fun j k => .part st (c.partVals Faults.none s st ds4 k j (V j) (kf j))) (partPairs s.f L)
    (pairs4_nodup.filter _) (fun q hq => (List.mem_filter.1 hq).1) hinj hrun1
    (fun j hj => by rw [hy1, live_addMem (hnj (hpRs j))]; exact hlive0 j hj)
    (fun j hj => (hcalm j hj).party) (fun j hj => ⟨_, (hcalm j hj).life⟩)
    (fun q hq => by
      obtain ⟨hq4, hq'⟩ := List.mem_filter.1 hq
      obtain ⟨hj, hk, hjk⟩ := mem_pairs4.1 hq4
      simp only [decide_eq_true_eq] at hq'
      rw [hy1, has_addMem, Bool.or_eq_true, decide_eq_true_eq]
      refine .inl (List.mem_cons_of_mem _ (List.mem_map.2 ⟨q.2, List.mem_filter.2 ⟨?_, by simpa using hq'.2⟩, ?_⟩))
      · rw [hVlen]; exact hq'.1
      · rw [if_neg (Ne.symm hjk)])
    (fun q hq => by
      obtain ⟨hq4, -⟩ := List.mem_filter.1 hq
      obtain ⟨hj, -, -⟩ := mem_pairs4.1 hq4
      rw [hy1, has_addMem, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨fun hm' => ?_, ?_⟩
      · rcases hpR q.1 _ hm' with e | e | ⟨k, e⟩ <;> cases e
      · simp only [Proc.has, decide_eq_false_iff_not]
        exact (hf q.1 hj).not_mem rfl)
    (fun q hq => by
      obtain ⟨hq4, -⟩ := List.mem_filter.1 hq
      obtain ⟨hj, hk, hjk⟩ := mem_pairs4.1 hq4
      rw [hy1, frames_addMem]
      intro e
      exact (hcalm q.1 hj).greeted q.2 (hmem4 ▸ hk) (Ne.symm hjk) (List.append_eq_nil_iff.1 e).2)
    (fun q hq => by
      obtain ⟨hq4, -⟩ := List.mem_filter.1 hq
      obtain ⟨hj, hk, hjk⟩ := mem_pairs4.1 hq4
      refine frame_addMem_none ((hf q.2 hk).frame_none rfl) fun pay' hp' => ?_
      rcases hpR q.2 _ hp' with e | e | ⟨k, e⟩
      · cases e
      · exact absurd (Fact.got.inj e).2.1 hjk
      · cases e)
    (fun _ _ _ => by intro e; cases e) (fun _ _ => rfl)
  have hG2s : ∀ k ∈ positions4, ∀ z ∈ G2 k, stepOfFact z = some (s, st) := by
    intro k hk z hz
    rcases hchar2 k hk z hz with ⟨j, -, rfl⟩ | ⟨l, -, rfl⟩ <;> rfl
  set y2 := fun k => addMem (G2 k) (y1 k) with hy2
  have hcalm2 : ∀ k ∈ positions4, CalmAt c s D k (y2 k) := fun k hk =>
    ((hcalm k hk).addMem (hcalmS (hpRs k))).addMem (hcalmS (hG2s k hk))
  have hused2 : ∀ k ∈ positions4, (y2 k).startedOn s st 1 = some pub := by
    intro k hk
    refine startedOn_of (by simp [hy2, hy1, addMem, partRes]) fun pub' hm' => ?_
    rcases mem_layers hm' with hz | hz
    · rcases hchar2 k hk _ hz with ⟨j, -, e⟩ | ⟨l, -, e⟩ <;> cases e
    rcases mem_layers hz with hz | hz
    · rcases hpR k _ hz with e | e | ⟨l, e⟩
      · exact (Fact.used.inj e).2.2.2
      · cases e
      · cases e
    · exact ((hf k hk).not_mem rfl hz).elim
  have hking2 : ∀ k ∈ positions4, (y2 k).has (.king s st 1) = false := by
    intro k hk
    simp only [Proc.has, decide_eq_false_iff_not]
    intro hz
    rcases mem_layers hz with hz | hz
    · rcases hchar2 k hk _ hz with ⟨j, -, e⟩ | ⟨l, -, e⟩ <;> cases e
    rcases mem_layers hz with hz | hz
    · rcases hpR k _ hz with e | e | ⟨l, e⟩ <;> cases e
    · exact (hf k hk).not_mem rfl hz
  have hvec2 : ∀ k ∈ kings ds4 L, ∀ h ∈ groupIn Faults.none s.f ds4 k, (y2 k).vecOf s h (19, some st, 1, 0) =
      some (c.partVals Faults.none s st ds4 k h (V h) (kf h)) := by
    intro k hk h hh
    have hk4 := kings_sub hk
    obtain ⟨-, hg4, -, hkk⟩ := group4 hk4 s.f hf1
    have hh4 : h ∈ positions4 := by have := hg4 h hh; simp only [positions4, List.mem_cons, List.mem_nil_iff]; omega
    have hfr : (y2 k).frame s h (Pay.part (P := ℕ) st (c.partVals Faults.none s st ds4 k h (V h) (kf h))).name =
        some (.part st (c.partVals Faults.none s st ds4 k h (V h) (kf h))) := by
      refine frame_of_unique ?_ fun pay' hp' hn' => ?_
      · by_cases e : h = k
        · subst e
          simp only [hy2, hy1, addMem, List.mem_append]
          refine .inr (.inl (List.mem_cons_of_mem _ (List.mem_map.2 ⟨h, List.mem_filter.2 ⟨?_, by simpa using hkk⟩, ?_⟩)))
          · rw [hVlen]; exact hk
          · rw [if_pos rfl]
        · simp only [hy2, addMem, List.mem_append]
          exact .inl (hmem2 (h, k) (List.mem_filter.2 ⟨mem_pairs4.2 ⟨hh4, hk4, e⟩, by simp [hk, hh]⟩))
      · rcases mem_layers hp' with hz | hz
        · rcases hchar2 k hk4 _ hz with ⟨j, -, e⟩ | ⟨l, -, e⟩
          · obtain ⟨-, rfl, rfl⟩ := Fact.got.inj e; rfl
          · cases e
        rcases mem_layers hz with hz | hz
        · rcases hpR k _ hz with e | e | ⟨l, e⟩
          · cases e
          · obtain ⟨-, rfl, rfl⟩ := Fact.got.inj e; rfl
          · cases e
        · exact (hfresh_got k hk4 h pay' hz (by rw [hn']; rfl)).elim
    exact vecOf_of_frame' hfr (.inl ⟨st, rfl⟩)
  obtain ⟨σ3, s3, hrun3, hoth3, hsig3, hlen3, -, hL3⟩ := act_on (c := c) (x := y2) (kings ds4 L) (kings_nodup L)
    (fun j hj k hk e => hinj j (kings_sub hj) k (kings_sub hk) e) (fun k hk => by rw [hrun2 k (kings_sub hk)])
    (fun _ => .arith (.kingSum s st)) (kingSumRes c s pub st)
    (fun k hk => act_kingSum h4 hN (hcalm2 k (kings_sub hk)).live ((hcalm2 k (kings_sub hk)).agree hp)
      (hused2 k (kings_sub hk)) hm hne hds hk (hking2 k (kings_sub hk)) (hvec2 k hk)
      (fun a ha b hb => by
        obtain ⟨-, hg4, -, -⟩ := group4 (kings_sub hk) s.f hf1
        have ha4 : a ∈ positions4 := by have := hg4 a ha; simp only [positions4, List.mem_cons, List.mem_nil_iff]; omega
        have hb4 : b ∈ positions4 := by have := hg4 b hb; simp only [positions4, List.mem_cons, List.mem_nil_iff]; omega
        exact hkc a ha4 b hb4) _)
    (fun _ _ => rfl)
  set Sk := fun k => (kingVals ds4 L k).map fun v => (V 0).getD v 0 with hSk
  set R3 := fun j => if j ∈ kings ds4 L then (kingSumRes c s pub st j).facts else [] with hR3
  set y3 := fun j => addMem (R3 j) (y2 j) with hy3
  have hR3c : ∀ j z, z ∈ R3 j → j ∈ kings ds4 L ∧ (z = .king s st 1 ∨ z = .got s j (.sums st (Sk j)) ∨
      ∃ l, z = .made s l (.sums st (Sk j))) := by
    intro j z hz
    simp only [hR3] at hz
    split at hz
    · rename_i hj
      refine ⟨hj, ?_⟩
      simp only [kingSumRes, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact .inl rfl
      · rcases mem_toAll hz with rfl | ⟨l, -, -, rfl⟩
        · exact .inr (.inl rfl)
        · exact .inr (.inr ⟨l, rfl⟩)
    · simp at hz
  have hR3s : ∀ j, ∀ z ∈ R3 j, stepOfFact z = some (s, st) := by
    intro j z hz
    rcases (hR3c j z hz).2 with rfl | rfl | ⟨l, rfl⟩ <;> rfl
  have hrun3' : ∀ j ∈ positions4, σ3.running (p j) = some (y3 j) := by
    intro j hj
    by_cases hk : j ∈ kings ds4 L
    · rw [hrun3 j hk]; simp only [hy3, hR3, if_pos hk]
    · rw [hoth3 (p j) fun k hk' e => hk (hinj j hj k (kings_sub hk') e ▸ hk'), hrun2 j hj]
      simp [hy3, hR3, hk, addMem_nil, hy2]
  obtain ⟨σ4, s4, G4, hrun4, hmem4', hchar4, hoth4, hsig4, hlen4, -, hL4⟩ := deliver_on (c := c) (σ := σ3) (y := y3)
    s (fun k _ => .sums st (Sk k)) (sumPairs L) (pairs4_nodup.filter _) (fun q hq => (List.mem_filter.1 hq).1) hinj
    hrun3' (fun j hj => by rw [hy3, live_addMem (hnj (hR3s j))]; exact (hcalm2 j hj).live)
    (fun j hj => (hcalm j hj).party) (fun j hj => ⟨_, (hcalm j hj).life⟩)
    (fun q hq => by
      obtain ⟨hq4, hq'⟩ := List.mem_filter.1 hq
      obtain ⟨hj, hk, hjk⟩ := mem_pairs4.1 hq4
      simp only [decide_eq_true_eq] at hq'
      rw [hy3, has_addMem, Bool.or_eq_true, decide_eq_true_eq]
      refine .inl ?_
      simp only [hR3, if_pos hq', kingSumRes]
      exact List.mem_cons_of_mem _ (made_mem_toAll (fun _ => Pay.sums st (Sk q.1)) (hmem4 ▸ hk) (Ne.symm hjk)))
    (fun q hq => by
      obtain ⟨hq4, -⟩ := List.mem_filter.1 hq
      obtain ⟨hj, -, -⟩ := mem_pairs4.1 hq4
      simp only [Proc.has, decide_eq_false_iff_not]
      intro hz
      rcases mem_layers hz with hz | hz
      · rcases (hR3c _ _ hz).2 with e | e | ⟨l, e⟩ <;> cases e
      rcases mem_layers hz with hz | hz
      · rcases hchar2 q.1 hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩ <;> cases e
      rcases mem_layers hz with hz | hz
      · rcases hpR q.1 _ hz with e | e | ⟨l, e⟩ <;> cases e
      · exact (hf q.1 hj).not_mem rfl hz)
    (fun q hq => by
      obtain ⟨hq4, -⟩ := List.mem_filter.1 hq
      obtain ⟨hj, hk, hjk⟩ := mem_pairs4.1 hq4
      rw [hy3, frames_addMem]
      intro e
      exact (hcalm2 q.1 hj).greeted q.2 (hmem4 ▸ hk) (Ne.symm hjk) (List.append_eq_nil_iff.1 e).2)
    (fun q hq => by
      obtain ⟨hq4, -⟩ := List.mem_filter.1 hq
      obtain ⟨hj, hk, hjk⟩ := mem_pairs4.1 hq4
      refine frame_addMem_none (frame_addMem_none (frame_addMem_none ((hf q.2 hk).frame_none rfl) ?_) ?_) ?_
      · intro pay' hp'
        rcases hpR q.2 _ hp' with e | e | ⟨l, e⟩
        · cases e
        · exact absurd (Fact.got.inj e).2.1 hjk
        · cases e
      · intro pay' hp'
        rcases hchar2 q.2 hk _ hp' with ⟨i, -, e⟩ | ⟨l, -, e⟩
        · obtain ⟨-, -, rfl⟩ := Fact.got.inj e; intro hn; cases hn
        · cases e
      · intro pay' hp'
        rcases (hR3c _ _ hp').2 with e | e | ⟨l, e⟩
        · cases e
        · exact absurd (Fact.got.inj e).2.1 hjk
        · cases e)
    (fun _ _ _ => by intro e; cases e) (fun _ _ => rfl)
  have hG4s : ∀ k ∈ positions4, ∀ z ∈ G4 k, stepOfFact z = some (s, st) := by
    intro k hk z hz
    rcases hchar4 k hk z hz with ⟨j, -, rfl⟩ | ⟨l, -, rfl⟩ <;> rfl
  set y4 := fun j => addMem (G4 j) (y3 j) with hy4
  have hcalm4 : ∀ j ∈ positions4, CalmAt c s D j (y4 j) := fun j hj =>
    ((hcalm2 j hj).addMem (hcalmS (hR3s j))).addMem (hcalmS (hG4s j hj))
  have hlow : ∀ j ∈ positions4, ∀ z ∈ (y4 j).mem, (z ∈ G4 j ∨ z ∈ R3 j ∨ z ∈ G2 j ∨ z ∈ (partRes c s pub st j (kf j)).facts) ∨
      z ∈ (x j).mem := by
    intro j hj z hz
    rcases mem_layers hz with hz | hz
    · exact .inl (.inl hz)
    rcases mem_layers hz with hz | hz
    · exact .inl (.inr (.inl hz))
    rcases mem_layers hz with hz | hz
    · exact .inl (.inr (.inr (.inl hz)))
    rcases mem_layers hz with hz | hz
    · exact .inl (.inr (.inr (.inr hz)))
    · exact .inr hz
  have hused4 : ∀ j ∈ positions4, (y4 j).startedOn s st 1 = some pub := by
    intro j hj
    refine startedOn_of (by simp [hy4, hy3, hy2, hy1, addMem, partRes]) fun pub' hm' => ?_
    rcases hlow j hj _ hm' with (hz | hz | hz | hz) | hz
    · rcases hchar4 j hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩ <;> cases e
    · rcases (hR3c _ _ hz).2 with e | e | ⟨l, e⟩ <;> cases e
    · rcases hchar2 j hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩ <;> cases e
    · rcases hpR j _ hz with e | e | ⟨l, e⟩
      · exact (Fact.used.inj e).2.2.2
      · cases e
      · cases e
    · exact ((hf j hj).not_mem rfl hz).elim
  have hecho4 : ∀ j ∈ positions4, (y4 j).echoedDigest s st = none := by
    intro j hj
    simp only [Proc.echoedDigest, List.findSome?_eq_none_iff]
    intro z hz
    cases z with
    | digestEchoed dg' =>
      simp only
      split_ifs with e
      · exfalso
        rcases hlow j hj _ hz with (hz | hz | hz | hz) | hz
        · rcases hchar4 j hj _ hz with ⟨i, -, e'⟩ | ⟨l, -, e'⟩ <;> cases e'
        · rcases (hR3c _ _ hz).2 with e' | e' | ⟨l, e'⟩ <;> cases e'
        · rcases hchar2 j hj _ hz with ⟨i, -, e'⟩ | ⟨l, -, e'⟩ <;> cases e'
        · rcases hpR j _ hz with e' | e' | ⟨l, e'⟩ <;> cases e'
        · exact (hf j hj).not_mem (by simp [stepOfFact, e.1, e.2]) hz
      · rfl
    | _ => rfl
  have hvec4 : ∀ j ∈ positions4, ∀ k ∈ kings ds4 L, (y4 j).vecOf s k (20, some st, 1, 0) = some (Sk k) := by
    intro j hj k hk
    have hk4 := kings_sub hk
    have hfr : (y4 j).frame s k (Pay.sums (P := ℕ) st (Sk k)).name = some (.sums st (Sk k)) := by
      refine frame_of_unique ?_ fun pay' hp' hn' => ?_
      · by_cases e : k = j
        · subst e
          simp only [hy4, hy3, addMem, List.mem_append]
          refine .inr (.inl ?_)
          simp only [hR3, if_pos hk, kingSumRes]
          exact List.mem_cons_of_mem _ (got_mem_toAll (fun _ => Pay.sums st (Sk k)) (hmem4 ▸ hk4))
        · simp only [hy4, addMem, List.mem_append]
          exact .inl (hmem4' (k, j) (List.mem_filter.2 ⟨mem_pairs4.2 ⟨hk4, hj, e⟩, by simp [hk]⟩))
      · rcases hlow j hj _ hp' with (hz | hz | hz | hz) | hz
        · rcases hchar4 j hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩
          · obtain ⟨-, rfl, rfl⟩ := Fact.got.inj e; rfl
          · cases e
        · rcases (hR3c _ _ hz).2 with e | e | ⟨l, e⟩
          · cases e
          · obtain ⟨-, rfl, rfl⟩ := Fact.got.inj e; rfl
          · cases e
        · rcases hchar2 j hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩
          · obtain ⟨-, -, rfl⟩ := Fact.got.inj e; cases hn'
          · cases e
        · rcases hpR j _ hz with e | e | ⟨l, e⟩
          · cases e
          · obtain ⟨-, -, rfl⟩ := Fact.got.inj e; cases hn'
          · cases e
        · exact (hfresh_got j hj k pay' hz (by rw [hn']; rfl)).elim
    exact vecOf_of_frame' hfr (.inr ⟨st, rfl⟩)
  obtain ⟨σ5, s5, hrun5, hoth5, hsig5, hlen5, -, hL5⟩ := members_act (c := c) (x := y4) hinj
    (fun k hk => by rw [hrun4 k hk]) (fun _ => .arith (.digestEcho s st)) (digestRes c s D pub st)
    (fun j hj => act_digestEcho (hcalm4 j hj).live ((hcalm4 j hj).agree hp) (hused4 j hj) hp hm hne hds (hecho4 j hj)
      (hvec4 j hj) _) (fun _ _ => rfl)
  set dg := trueDigest c s D pub st with hdg
  have hdR : ∀ j z, z ∈ (digestRes c s D pub st j).facts → z = .digestEchoed dg ∨ z = .got s j (.digest dg) ∨
      ∃ l, z = .made s l (.digest dg) := by
    intro j z hz
    simp only [digestRes, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact .inl rfl
    · rcases mem_toAll hz with rfl | ⟨l, -, -, rfl⟩
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨l, rfl⟩)
  have hdRs : ∀ j, ∀ z ∈ (digestRes c s D pub st j).facts, stepOfFact z = some (s, st) := by
    intro j z hz
    rcases hdR j z hz with rfl | rfl | ⟨l, rfl⟩ <;> rfl
  set y5 := fun j => addMem (digestRes c s D pub st j).facts (y4 j) with hy5
  obtain ⟨σ6, s6, G6, hrun6, hmem6, hchar6, hoth6, hsig6, hlen6, -, hL6⟩ := members_deliver (c := c) (σ := σ5) (y := y5)
    s (fun _ _ => .digest dg) hinj hrun5
    (fun j hj => by rw [hy5, live_addMem (hnj (hdRs j))]; exact (hcalm4 j hj).live)
    (fun j hj => (hcalm j hj).party) (fun j hj => ⟨_, (hcalm j hj).life⟩)
    (fun q hq => by
      obtain ⟨hj, hk, hjk⟩ := mem_pairs4.1 hq
      rw [hy5, has_addMem, Bool.or_eq_true, decide_eq_true_eq]
      exact .inl (List.mem_cons_of_mem _ (made_mem_toAll (fun _ => Pay.digest dg) (hmem4 ▸ hk) (Ne.symm hjk))))
    (fun q hq => by
      obtain ⟨hj, -, -⟩ := mem_pairs4.1 hq
      simp only [Proc.has, decide_eq_false_iff_not]
      intro hz
      rcases mem_layers hz with hz | hz
      · rcases hdR q.1 _ hz with e | e | ⟨l, e⟩ <;> cases e
      rcases hlow q.1 hj _ hz with (hz | hz | hz | hz) | hz
      · rcases hchar4 q.1 hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩ <;> cases e
      · rcases (hR3c _ _ hz).2 with e | e | ⟨l, e⟩ <;> cases e
      · rcases hchar2 q.1 hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩ <;> cases e
      · rcases hpR q.1 _ hz with e | e | ⟨l, e⟩ <;> cases e
      · exact (hf q.1 hj).not_mem rfl hz)
    (fun q hq => by
      obtain ⟨hj, hk, hjk⟩ := mem_pairs4.1 hq
      rw [hy5, frames_addMem]
      intro e
      exact (hcalm4 q.1 hj).greeted q.2 (hmem4 ▸ hk) (Ne.symm hjk) (List.append_eq_nil_iff.1 e).2)
    (fun q hq => by
      obtain ⟨hj, hk, hjk⟩ := mem_pairs4.1 hq
      rw [hy5]
      unfold Proc.frame
      rw [List.find?_eq_none]
      intro pay' hp' hn'
      obtain ⟨z, hz, hzp⟩ := List.mem_filterMap.1 hp'
      cases z <;> simp only [reduceCtorEq] at hzp
      rename_i s' h' pay''
      split_ifs at hzp with e
      obtain ⟨rfl, rfl⟩ := e
      cases hzp
      simp only [decide_eq_true_eq] at hn'
      rcases mem_layers hz with hz | hz
      · rcases hdR q.2 _ hz with e | e | ⟨l, e⟩
        · cases e
        · exact hjk (Fact.got.inj e).2.1
        · cases e
      rcases hlow q.2 hk _ hz with (hz | hz | hz | hz) | hz
      · rcases hchar4 q.2 hk _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩
        · obtain ⟨-, -, rfl⟩ := Fact.got.inj e; cases hn'
        · cases e
      · rcases (hR3c _ _ hz).2 with e | e | ⟨l, e⟩
        · cases e
        · obtain ⟨-, -, rfl⟩ := Fact.got.inj e; cases hn'
        · cases e
      · rcases hchar2 q.2 hk _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩
        · obtain ⟨-, -, rfl⟩ := Fact.got.inj e; cases hn'
        · cases e
      · rcases hpR q.2 _ hz with e | e | ⟨l, e⟩
        · cases e
        · obtain ⟨-, -, rfl⟩ := Fact.got.inj e; cases hn'
        · cases e
      · exact hfresh_got q.2 hk _ _ hz (by rw [hn']; rfl))
    (fun _ _ _ => by intro e; cases e) (fun _ _ => rfl)
  have hG6s : ∀ k ∈ positions4, ∀ z ∈ G6 k, stepOfFact z = some (s, st) := by
    intro k hk z hz
    rcases hchar6 k hk z hz with ⟨j, -, rfl⟩ | ⟨l, -, rfl⟩ <;> rfl
  set y6 := fun j => addMem (G6 j) (y5 j) with hy6
  have hlow6 : ∀ j ∈ positions4, ∀ z ∈ (y6 j).mem, (z ∈ G6 j ∨ z ∈ (digestRes c s D pub st j).facts) ∨ z ∈ (y4 j).mem := by
    intro j hj z hz
    rcases mem_layers hz with hz | hz
    · exact .inl (.inl hz)
    rcases mem_layers hz with hz | hz
    · exact .inl (.inr hz)
    · exact .inr hz
  have hcalm6 : ∀ j ∈ positions4, CalmAt c s D j (y6 j) := fun j hj =>
    ((hcalm4 j hj).addMem (hcalmS (hdRs j))).addMem (hcalmS (hG6s j hj))
  have hno4 : ∀ j ∈ positions4, ∀ z ∈ (y4 j).mem, (∀ dg', dg'.sid = s → dg'.st = st → z ≠ .digestEchoed dg') ∧
      (∀ dg', dg'.sid = s → dg'.st = st → z ≠ .digestHeld dg') ∧
      (∀ j' pf, z ≠ .proved s st 1 j' pf) ∧ (∀ xs, z ≠ .opened s st xs) ∧ (∀ h pf, z ≠ .got s h (.check st pf)) ∧
      (∀ l pf, z ≠ .sent s l (.check st pf)) ∧ (∀ h, z ≠ .got s h (.digest dg)) := by
    intro j hj z hz
    rcases hlow j hj z hz with (hz | hz | hz | hz) | hz
    · rcases hchar4 j hj _ hz with ⟨i, -, rfl⟩ | ⟨l, -, rfl⟩ <;> simp
    · rcases (hR3c _ _ hz).2 with rfl | rfl | ⟨l, rfl⟩ <;> simp
    · rcases hchar2 j hj _ hz with ⟨i, -, rfl⟩ | ⟨l, -, rfl⟩ <;> simp
    · rcases hpR j _ hz with rfl | rfl | ⟨l, rfl⟩ <;> simp
    · have hfj : ∀ z, stepOfFact z = some (s, st) → z ∉ (x j).mem := fun z h => (hf j hj).not_mem h
      refine ⟨fun dg' e1 e2 h => hfj z (by rw [h]; simp [stepOfFact, e1, e2]) hz,
        fun dg' e1 e2 h => hfj z (by rw [h]; simp [stepOfFact, e1, e2]) hz,
        fun j' pf h => hfj z (by rw [h]; rfl) hz, fun xs h => hfj z (by rw [h]; rfl) hz,
        fun h pf e => hfj z (by rw [e]; rfl) hz, fun l pf e => hfj z (by rw [e]; rfl) hz,
        fun h e => hfj z (by rw [e]; rfl) hz⟩
  have hecho6 : ∀ j ∈ positions4, (y6 j).echoedDigest s st = some dg := by
    intro j hj
    refine echoedDigest_of rfl rfl (List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self))
      fun dg' hz e1 e2 => ?_
    rcases hlow6 j hj _ hz with (hz | hz) | hz
    · rcases hchar6 j hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩ <;> cases e
    · rcases hdR j _ hz with e | e | ⟨l, e⟩
      · exact Fact.digestEchoed.inj e
      · cases e
      · cases e
    · exact ((hno4 j hj _ hz).1 dg' e1 e2 rfl).elim
  have hheld6 : ∀ j ∈ positions4, (y6 j).heldDigest s st = none := by
    intro j hj
    simp only [Proc.heldDigest, List.findSome?_eq_none_iff]
    intro z hz
    cases z with
    | digestHeld dg' =>
      simp only
      split_ifs with e
      · exfalso
        rcases hlow6 j hj _ hz with (hz | hz) | hz
        · rcases hchar6 j hj _ hz with ⟨i, -, e'⟩ | ⟨l, -, e'⟩ <;> cases e'
        · rcases hdR j _ hz with e' | e' | ⟨l, e'⟩ <;> cases e'
        · exact (hno4 j hj _ hz).2.1 dg' e.1 e.2 rfl
      · rfl
    | _ => rfl
  have hgot6 : ∀ j ∈ positions4, ∀ h ∈ positions4, Fact.got s h (.digest dg) ∈ (y6 j).mem := by
    intro j hj h hh
    by_cases e : h = j
    · subst e
      simp only [hy6, hy5, addMem, List.mem_append]
      exact .inr (.inl (List.mem_cons_of_mem _ (got_mem_toAll (fun _ => Pay.digest dg) (hmem4 ▸ hj))))
    · simp only [hy6, addMem, List.mem_append]
      exact .inl (hmem6 (h, j) (mem_pairs4.2 ⟨hh, hj, e⟩))
  obtain ⟨σ7, s7, hrun7, hoth7, hsig7, hlen7, -, hL7⟩ := members_act (c := c) (x := y6) hinj
    (fun k hk => by rw [hrun6 k hk]) (fun _ => .arith (.digestHold s st)) (fun _ => { facts := [.digestHeld dg] })
    (fun j hj => act_digestHold h4 ht (hcalm6 j hj).live (hecho6 j hj) (hheld6 j hj) (hgot6 j hj) _)
    (fun _ _ => rfl)
  set y7 := fun j => addMem [Fact.digestHeld dg] (y6 j) with hy7
  have hcalm7 : ∀ j ∈ positions4, CalmAt c s D j (y7 j) := fun j hj =>
    (hcalm6 j hj).addMem (hcalmS (fun z hz => by simp at hz; subst hz; rfl))
  have husedU4 : ∀ j ∈ positions4, ∀ pub', Fact.used s st 1 pub' ∈ (y4 j).mem → pub' = pub := by
    intro j hj pub' hm'
    rcases hlow j hj _ hm' with (hz | hz | hz | hz) | hz
    · rcases hchar4 j hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩ <;> cases e
    · rcases (hR3c _ _ hz).2 with e | e | ⟨l, e⟩ <;> cases e
    · rcases hchar2 j hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩ <;> cases e
    · rcases hpR j _ hz with e | e | ⟨l, e⟩
      · exact (Fact.used.inj e).2.2.2
      · cases e
      · cases e
    · exact ((hf j hj).not_mem rfl hz).elim
  have husedM4 : ∀ j ∈ positions4, Fact.used s st 1 pub ∈ (y4 j).mem := fun j hj => by
    simp [hy4, hy3, hy2, hy1, addMem, partRes]
  have hlow7 : ∀ j ∈ positions4, ∀ z ∈ (y7 j).mem, (z = .digestHeld dg ∨ z ∈ G6 j ∨
      z ∈ (digestRes c s D pub st j).facts) ∨ z ∈ (y4 j).mem := by
    intro j hj z hz
    rcases mem_layers hz with hz | hz
    · exact .inl (.inl (by simpa using hz))
    rcases hlow6 j hj z hz with (hz | hz) | hz
    · exact .inl (.inr (.inl hz))
    · exact .inl (.inr (.inr hz))
    · exact .inr hz
  have hused7 : ∀ j ∈ positions4, (y7 j).startedOn s st 1 = some pub := by
    intro j hj
    refine startedOn_of (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (husedM4 j hj))))
      fun pub' hm' => ?_
    rcases hlow7 j hj _ hm' with (e | hz | hz) | hz
    · cases e
    · rcases hchar6 j hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩ <;> cases e
    · rcases hdR j _ hz with e | e | ⟨l, e⟩ <;> cases e
    · exact husedU4 j hj pub' hz
  have hheld7 : ∀ j ∈ positions4, (y7 j).heldDigest s st = some dg := by
    intro j hj
    refine heldDigest_of rfl rfl List.mem_cons_self fun dg' hz e1 e2 => ?_
    rcases hlow7 j hj _ hz with (e | hz | hz) | hz
    · exact Fact.digestHeld.inj e
    · rcases hchar6 j hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩ <;> cases e
    · rcases hdR j _ hz with e | e | ⟨l, e⟩ <;> cases e
    · exact ((hno4 j hj _ hz).2.1 dg' e1 e2 rfl).elim
  have hproved7 : ∀ j ∈ positions4, (y7 j).provedIn s st 1 = false := by
    intro j hj
    simp only [Proc.provedIn, List.any_eq_false]
    intro z hz
    cases z with
    | proved s' st' run' j' pf =>
      simp only [decide_eq_true_eq]
      rintro ⟨rfl, rfl, rfl⟩
      rcases hlow7 j hj _ hz with (e | hz | hz) | hz
      · cases e
      · rcases hchar6 j hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩ <;> cases e
      · rcases hdR j _ hz with e | e | ⟨l, e⟩ <;> cases e
      · exact (hno4 j hj _ hz).2.2.1 j' pf rfl
    | _ => simp
  obtain ⟨σ8, s8, hrun8, hoth8, hsig8, hlen8, -, hL8⟩ := members_act (c := c) (x := y7) hinj
    (fun k hk => by rw [hrun7 k hk]) (fun _ => .arith (.check s st)) (checkRes c s D pub st)
    (fun j hj => act_check (hcalm7 j hj).live ((hcalm7 j hj).agree hp) (hused7 j hj) hm hne (hheld7 j hj)
      (hproved7 j hj) _) (fun _ _ => rfl)
  set ck := fun j => c.checkOn Faults.none s pub st j dg (c.truePt s j) with hck
  have hcR : ∀ j z, z ∈ (checkRes c s D pub st j).facts → z = .proved s st 1 j (ck j) ∨
      z = .got s j (.check st (ck j)) ∨ ∃ l, z = .made s l (.check st (ck j)) := by
    intro j z hz
    simp only [checkRes, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact .inl rfl
    · rcases mem_toAll hz with rfl | ⟨l, -, -, rfl⟩
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨l, rfl⟩)
  have hcRs : ∀ j, ∀ z ∈ (checkRes c s D pub st j).facts, stepOfFact z = some (s, st) := by
    intro j z hz
    rcases hcR j z hz with rfl | rfl | ⟨l, rfl⟩ <;> rfl
  set y8 := fun j => addMem (checkRes c s D pub st j).facts (y7 j) with hy8
  have hcalm8 : ∀ j ∈ positions4, CalmAt c s D j (y8 j) := fun j hj => (hcalm7 j hj).addMem (hcalmS (hcRs j))
  have hnock7 : ∀ j ∈ positions4, ∀ h pay', Fact.got s h pay' ∈ (y7 j).mem → pay'.name ≠ (22, some st, 1, 0) := by
    intro j hj h pay' hz hn'
    rcases hlow7 j hj _ hz with (e | hz | hz) | hz
    · cases e
    · rcases hchar6 j hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩
      · obtain ⟨-, -, rfl⟩ := Fact.got.inj e; cases hn'
      · cases e
    · rcases hdR j _ hz with e | e | ⟨l, e⟩
      · cases e
      · obtain ⟨-, -, rfl⟩ := Fact.got.inj e; cases hn'
      · cases e
    rcases hlow j hj _ hz with (hz | hz | hz | hz) | hz
    · rcases hchar4 j hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩
      · obtain ⟨-, -, rfl⟩ := Fact.got.inj e; cases hn'
      · cases e
    · rcases (hR3c _ _ hz).2 with e | e | ⟨l, e⟩
      · cases e
      · obtain ⟨-, -, rfl⟩ := Fact.got.inj e; cases hn'
      · cases e
    · rcases hchar2 j hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩
      · obtain ⟨-, -, rfl⟩ := Fact.got.inj e; cases hn'
      · cases e
    · rcases hpR j _ hz with e | e | ⟨l, e⟩
      · cases e
      · obtain ⟨-, -, rfl⟩ := Fact.got.inj e; cases hn'
      · cases e
    · exact hfresh_got j hj _ _ hz (by rw [hn'])
  obtain ⟨σ9, s9, G9, hrun9, hmem9, hchar9, hoth9, hsig9, hlen9, -, hL9⟩ := members_deliver (c := c) (σ := σ8) (y := y8)
    s (fun j _ => .check st (ck j)) hinj hrun8 (fun j hj => (hcalm8 j hj).live)
    (fun j hj => (hcalm j hj).party) (fun j hj => ⟨_, (hcalm j hj).life⟩)
    (fun q hq => by
      obtain ⟨hj, hk, hjk⟩ := mem_pairs4.1 hq
      rw [hy8, has_addMem, Bool.or_eq_true, decide_eq_true_eq]
      exact .inl (List.mem_cons_of_mem _ (made_mem_toAll (fun _ => Pay.check st (ck q.1)) (hmem4 ▸ hk) (Ne.symm hjk))))
    (fun q hq => by
      obtain ⟨hj, -, -⟩ := mem_pairs4.1 hq
      simp only [Proc.has, decide_eq_false_iff_not]
      intro hz
      rcases mem_layers hz with hz | hz
      · rcases hcR q.1 _ hz with e | e | ⟨l, e⟩ <;> cases e
      rcases hlow7 q.1 hj _ hz with (e | hz | hz) | hz
      · cases e
      · rcases hchar6 q.1 hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩ <;> cases e
      · rcases hdR q.1 _ hz with e | e | ⟨l, e⟩ <;> cases e
      · exact (hno4 q.1 hj _ hz).2.2.2.2.2.1 _ _ rfl)
    (fun q hq => by
      obtain ⟨hj, hk, hjk⟩ := mem_pairs4.1 hq
      exact (hcalm8 q.1 hj).greeted q.2 (hmem4 ▸ hk) (Ne.symm hjk))
    (fun q hq => by
      obtain ⟨hj, hk, hjk⟩ := mem_pairs4.1 hq
      unfold Proc.frame
      rw [List.find?_eq_none]
      intro pay' hp' hn'
      obtain ⟨z, hz, hzp⟩ := List.mem_filterMap.1 hp'
      cases z <;> simp only [reduceCtorEq] at hzp
      rename_i s' h' pay''
      split_ifs at hzp with e
      obtain ⟨rfl, rfl⟩ := e
      cases hzp
      simp only [decide_eq_true_eq] at hn'
      rcases mem_layers hz with hz | hz
      · rcases hcR q.2 _ hz with e | e | ⟨l, e⟩
        · cases e
        · exact hjk (Fact.got.inj e).2.1
        · cases e
      · exact hnock7 q.2 hk _ _ hz hn')
    (fun _ _ _ => by intro e; cases e) (fun _ _ => rfl)
  have hG9s : ∀ k ∈ positions4, ∀ z ∈ G9 k, stepOfFact z = some (s, st) := by
    intro k hk z hz
    rcases hchar9 k hk z hz with ⟨j, -, rfl⟩ | ⟨l, -, rfl⟩ <;> rfl
  set y9 := fun j => addMem (G9 j) (y8 j) with hy9
  have hcalm9 : ∀ j ∈ positions4, CalmAt c s D j (y9 j) := fun j hj => (hcalm8 j hj).addMem (hcalmS (hG9s j hj))
  have hlow9 : ∀ j ∈ positions4, ∀ z ∈ (y9 j).mem, (z ∈ G9 j ∨ z ∈ (checkRes c s D pub st j).facts) ∨ z ∈ (y7 j).mem := by
    intro j hj z hz
    rcases mem_layers hz with hz | hz
    · exact .inl (.inl hz)
    rcases mem_layers hz with hz | hz
    · exact .inl (.inr hz)
    · exact .inr hz
  have hused9 : ∀ j ∈ positions4, (y9 j).startedOn s st 1 = some pub := by
    intro j hj
    refine startedOn_of (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (husedM4 j hj)))))) fun pub' hm' => ?_
    rcases hlow9 j hj _ hm' with (hz | hz) | hz
    · rcases hchar9 j hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩ <;> cases e
    · rcases hcR j _ hz with e | e | ⟨l, e⟩ <;> cases e
    rcases hlow7 j hj _ hz with (e | hz | hz) | hz
    · cases e
    · rcases hchar6 j hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩ <;> cases e
    · rcases hdR j _ hz with e | e | ⟨l, e⟩ <;> cases e
    · exact husedU4 j hj pub' hz
  have hheld9 : ∀ j ∈ positions4, (y9 j).heldDigest s st = some dg := by
    intro j hj
    refine heldDigest_of rfl rfl (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
      fun dg' hz e1 e2 => ?_
    rcases hlow9 j hj _ hz with (hz | hz) | hz
    · rcases hchar9 j hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩ <;> cases e
    · rcases hcR j _ hz with e | e | ⟨l, e⟩ <;> cases e
    rcases hlow7 j hj _ hz with (e | hz | hz) | hz
    · exact Fact.digestHeld.inj e
    · rcases hchar6 j hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩ <;> cases e
    · rcases hdR j _ hz with e | e | ⟨l, e⟩ <;> cases e
    · exact ((hno4 j hj _ hz).2.1 dg' e1 e2 rfl).elim
  have hnoOpen9 : ∀ j ∈ positions4, ∀ xs, Fact.opened s st xs ∉ (y9 j).mem := by
    intro j hj xs hz
    rcases hlow9 j hj _ hz with (hz | hz) | hz
    · rcases hchar9 j hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩ <;> cases e
    · rcases hcR j _ hz with e | e | ⟨l, e⟩ <;> cases e
    rcases hlow7 j hj _ hz with (e | hz | hz) | hz
    · cases e
    · rcases hchar6 j hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩ <;> cases e
    · rcases hdR j _ hz with e | e | ⟨l, e⟩ <;> cases e
    · exact (hno4 j hj _ hz).2.2.2.1 xs rfl
  have hopen9 : ∀ j ∈ positions4, (y9 j).openedAt s st = none := by
    intro j hj
    simp only [Proc.openedAt, List.findSome?_eq_none_iff]
    intro z hz
    cases z with
    | opened s' st' xs =>
      simp only
      split_ifs with e
      · obtain ⟨rfl, rfl⟩ := e
        exact (hnoOpen9 j hj xs hz).elim
      · rfl
    | _ => rfl
  have hchk9 : ∀ j ∈ positions4, ∀ k ∈ positions4, (y9 j).firstProof s st 1 k = some (ck k) := by
    intro j hj k hk
    refine firstProof_of_frame (frame_of_unique ?_ fun pay' hp' hn' => ?_)
    · by_cases e : k = j
      · subst e
        exact List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_of_mem _
          (got_mem_toAll (fun _ => Pay.check st (ck k)) (hmem4 ▸ hk))))
      · exact List.mem_append_left _ (hmem9 (k, j) (mem_pairs4.2 ⟨hk, hj, e⟩))
    · rcases hlow9 j hj _ hp' with (hz | hz) | hz
      · rcases hchar9 j hj _ hz with ⟨i, -, e⟩ | ⟨l, -, e⟩
        · obtain ⟨-, rfl, rfl⟩ := Fact.got.inj e; rfl
        · cases e
      · rcases hcR j _ hz with e | e | ⟨l, e⟩
        · cases e
        · obtain ⟨-, rfl, rfl⟩ := Fact.got.inj e; rfl
        · cases e
      · exact (hnock7 j hj _ _ hz hn').elim
  obtain ⟨σ10, s10, hrun10, hoth10, hsig10, hlen10, -, hL10⟩ := act_on (c := c) (x := y9) positions4 (by decide) hinj
    (fun k hk => by rw [hrun9 k hk]) (fun _ => .arith (.take s st positions4)) (fun _ => takeRes c s D pub st)
    (fun j hj => act_take h4 hN (hcalm9 j hj).live ((hcalm9 j hj).agree hp) (hused9 j hj) hm hne hproved
      (hheld9 j hj) (hopen9 j hj) (hchk9 j hj) _) (fun _ _ => rfl)
  have htR : ∀ z ∈ (takeRes c s D pub st).facts, z = .tookSums dg ∨ z = .opened s st (padded s.f (V 0)) ∨
      ∃ k, z = .tookCheck s st k (ck k) := by
    intro z hz
    simp only [takeRes, List.mem_cons, List.mem_map] at hz
    rcases hz with rfl | rfl | ⟨k, -, rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨k, rfl⟩)
  have hshape : (c.shape Faults.none s 1 D).proved = false := by
    rw [shapeOn_eq (by rw [hp]; simp)] at hproved
    simpa [Pub.deal, hp] using hproved
  have htQ : ∀ z ∈ (takeRes c s D pub st).facts, Quiet c z := by
    intro z hz
    rcases htR z hz with rfl | rfl | ⟨k, rfl⟩
    · exact .inr (.inl ⟨dg, rfl, hluck⟩)
    · exact .inl rfl
    · refine .inr (.inr (.inl ⟨s, st, k, ck k, rfl, ?_⟩))
      rintro ⟨dg', vals, h1, -, -, -, h5, -⟩
      have e : dg' = dg := by
        simp only [hck, Ctx.checkOn, Ctx.mkCheck, Option.some.injEq] at h1
        exact h1.symm
      subst e
      rw [show dg.deal = D from rfl, hshape] at h5
      cases h5
  have hloud : ∀ {ys : List (Fact ℕ A)}, (∀ z ∈ ys, (∃ a b c', z = Fact.used s a b c') ∨ (∃ h pay, z = .got s h pay) ∨
      (∃ h pay, z = .made s h pay) ∨ (∃ a b, z = .king s a b) ∨ (∃ d, z = .digestEchoed d) ∨
      (∃ d, z = .digestHeld d) ∨ ∃ a b j' pf, z = .proved s a b j' pf) → ∀ z ∈ ys, loud z = false := by
    intro ys h z hz
    rcases h z hz with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, _, _, _, rfl⟩ <;> rfl
  have len : (kings ds4 L).length ≤ 4 := (List.subperm_of_subset (kings_nodup L) fun _ => kings_sub).length_le
  refine ⟨σ10, (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans s10))))))))).mono
      (by rw [show positions4.length = 4 from rfl]; omega),
    fun hL => ?_, fun j => (takeRes c s D pub st).facts ++ (G9 j ++ ((checkRes c s D pub st j).facts ++
      ([Fact.digestHeld dg] ++ (G6 j ++ ((digestRes c s D pub st j).facts ++ (G4 j ++ (R3 j ++ (G2 j ++
        (partRes c s pub st j (kf j)).facts)))))))), fun j hj => ?_,
    fun j hj => List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), fun j hj xs hxs => ?_,
    fun j hj z hz => ?_, fun pid hpid => ?_, ?_, ?_, fun j _ => ?_, ?_, ?_⟩
  rotate_right 3
  · simp only [List.mem_append]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr List.mem_cons_self))))))))
  · simp only [List.mem_append]
    exact ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (hmem2 (2, 1)
      (by rw [hf1]; exact pair_part (List.length_pos_iff.2 hne)))))))))))⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_append_left _ (hmem9 (2, 1) (by decide)))⟩
  · refine hL10 (hL9 (hL8 (hL7 (hL6 (hL5 (hL4 (hL3 (hL2 (hL1 hL ?_)) ?_)) ?_)) ?_) ?_)) fun _ _ => htQ
    · intro j _ z hz
      rcases hpR j z hz with rfl | rfl | ⟨k, rfl⟩ <;> rfl
    · intro j hj z hz
      have : z ∈ R3 j := by simp only [hR3, if_pos hj]; exact hz
      rcases (hR3c j z this).2 with rfl | rfl | ⟨l, rfl⟩ <;> exact .inl rfl
    · intro j _ z hz
      rcases hdR j z hz with rfl | rfl | ⟨l, rfl⟩ <;> rfl
    · intro j _ z hz
      simp only [List.mem_singleton] at hz
      subst hz; rfl
    · intro j _ z hz
      rcases hcR j z hz with rfl | rfl | ⟨l, rfl⟩ <;> rfl
  · rw [hrun10 j hj]
    simp only [hy9, hy8, hy7, hy6, hy5, hy4, hy3, hy2, hy1, addMem_addMem, List.append_assoc]
  · rcases List.mem_append.1 hxs with hz | hz
    · rcases htR _ hz with e | e | ⟨k, e⟩
      · cases e
      · exact (Fact.opened.inj e).2.2
      · cases e
    · refine (hnoOpen9 j hj xs ?_).elim
      simp only [hy9, hy8, hy7, hy6, hy5, hy4, hy3, hy2, hy1, addMem_addMem, List.append_assoc]
      exact List.mem_append_left _ (by simpa only [List.append_assoc] using hz)
  · simp only [List.mem_append] at hz
    rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
    · rcases htR z hz with rfl | rfl | ⟨k, rfl⟩ <;> rfl
    · exact hG9s j hj z hz
    · exact hcRs j z hz
    · simp only [List.mem_singleton] at hz; subst hz; rfl
    · exact hG6s j hj z hz
    · exact hdRs j z hz
    · exact hG4s j hj z hz
    · exact hR3s j z hz
    · exact hG2s j hj z hz
    · exact hpRs j z hz
  · rw [hoth10 pid hpid, hoth9 pid hpid, hoth8 pid hpid, hoth7 pid hpid, hoth6 pid hpid, hoth5 pid hpid,
      hoth4 pid hpid, hoth3 pid fun k hk => hpid k (kings_sub hk), hoth2 pid hpid, hoth1 pid hpid]
  · rw [hsig10, hsig9, hsig8, hsig7, hsig6, hsig5, hsig4, hsig3, hsig2, hsig1]
  · rw [hlen10, hlen9, hlen8, hlen7, hlen6, hlen5, hlen4, hlen3, hlen2, hlen1]
end
section
open Gyre.Async.Opening
section Generic
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ} {σ : State ℕ A} {s : Sid ℕ A} {D : Stmts ℕ A} {p : ℕ → ℕ} {x : ℕ → Proc ℕ A}
theorem pre_step_full {ks : ℕ → List (List A)} {k : ℕ} {vals : List (Step × List A)} (h : Between c σ s D p x ks)
    (hN : 4 ≤ c.I.N) (ht : s.t ≤ 4) (hcnt : (Ctx.counted Faults.none s 1 D).map (·.1) = [1, 2, 3, 4])
    (hD : D.length = 4) (hf : ∀ j ∈ positions4, Fresh (x j) s (.pre k))
    (hv : ∀ j ∈ positions4, (x j).openedAll s (c.circ.reads s (c.shape Faults.none s 1 D) (.pre k)) = some vals)
    (hk : k < c.circ.npre s (c.shape Faults.none s 1 D))
    (hruns : c.circ.runs s (c.shape Faults.none s 1 D) vals (.pre k) = true)
    (hm : c.circ.mode s (c.shape Faults.none s 1 D) k = .mul)
    (hne : trueVals c s ⟨[D], [], none, vals⟩ (.pre k) 0 ≠ [])
    (htrue : ∀ vals', c.MulTrue s D (.pre k) vals' → vals' = vals) :
    ∃ σ', Upto c Faults.none 1000 σ σ' ∧ (c.NoLuck σ → c.NoLuck σ') ∧ ∃ Y : ℕ → List (Fact ℕ A),
      Between c σ' s D p (fun j => addMem (Y j) (x j)) ks ∧
      (∀ j ∈ positions4, (addMem (Y j) (x j)).openedAt s (.pre k) =
        some (padded s.f (trueVals c s ⟨[D], [], none, vals⟩ (.pre k) 0))) ∧
      (∀ j ∈ positions4, ∀ z ∈ Y j, stepOfFact z = some (s, .pre k)) ∧
      (∀ pid, (∀ j ∈ positions4, pid ≠ p j) → σ'.running pid = σ.running pid) ∧ σ'.sigs = σ.sigs ∧
      σ'.procs.length = σ.procs.length ∧ (∀ j ∈ positions4, Fact.used s (.pre k) 1 ⟨[D], [], none, vals⟩ ∈ Y j) ∧
      (∃ xs, Fact.got s 2 (.part (.pre k) xs) ∈ Y 1) ∧ ∃ pf, Fact.got s 2 (.check (.pre k) pf) ∈ Y 1 := by
  have hf1 : s.f = 1 := h.four.four.2.1
  have hsh : c.shapeOn Faults.none s ⟨[D], [], none, vals⟩ = c.shape Faults.none s 1 D := rfl
  obtain ⟨σ', h1, h2, Y, h3, h4, h5, h6, h7, h8, h9⟩ := mul_step_full (pub := ⟨[D], [], none, vals⟩) (st := .pre k)
    h.four
    hN ht hf h.fell
    (fun j hj => gate_plain (h.four.calm j hj) rfl rfl (hv j hj)
      (by rw [Ctx.hasStep_none, hsh]; simp [Ctx.steps, hk]) hruns)
    rfl hm hne hcnt (by rw [hsh]; simp [Ctx.shape, hD, hf1])
    (fun _ a b => (Ctx.keyOf (ks a) b).headD 0)
    (fun j hj k' hk' _ pr hpr => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hpr
      obtain ⟨hl1, hl2⟩ := List.mem_filter.1 hl
      have hl4 : l ∈ positions4 := by
        have := (group4 (kings_sub hk') s.f hf1).2.1 l hl1
        simp only [positions4, List.mem_cons, List.mem_nil_iff]; omega
      exact h.keyed j hj l hl4 (by simpa using hl2) vals)
    (fun _ _ _ _ => rfl) (not_luckySums htrue)
  exact ⟨σ', h1, h2, Y, ⟨h.four.after h3 h6, fun j hj => fellBack_after (h.fell j hj) (h6 j hj),
    fun j hj l hl hlj vals' => (keyHere_after (h6 j hj) _ _ _).trans (h.keyed j hj l hl hlj vals')⟩,
    fun j hj => openedAt_after (hf j hj) (h4 j hj) (h5 j hj), h6, h7, h8, h9⟩
theorem pre_step {ks : ℕ → List (List A)} {k : ℕ} {vals : List (Step × List A)} (h : Between c σ s D p x ks)
    (hN : 4 ≤ c.I.N) (ht : s.t ≤ 4) (hcnt : (Ctx.counted Faults.none s 1 D).map (·.1) = [1, 2, 3, 4])
    (hD : D.length = 4) (hf : ∀ j ∈ positions4, Fresh (x j) s (.pre k))
    (hv : ∀ j ∈ positions4, (x j).openedAll s (c.circ.reads s (c.shape Faults.none s 1 D) (.pre k)) = some vals)
    (hk : k < c.circ.npre s (c.shape Faults.none s 1 D))
    (hruns : c.circ.runs s (c.shape Faults.none s 1 D) vals (.pre k) = true)
    (hm : c.circ.mode s (c.shape Faults.none s 1 D) k = .mul)
    (hne : trueVals c s ⟨[D], [], none, vals⟩ (.pre k) 0 ≠ [])
    (htrue : ∀ vals', c.MulTrue s D (.pre k) vals' → vals' = vals) :
    ∃ σ', Upto c Faults.none 1000 σ σ' ∧ (c.NoLuck σ → c.NoLuck σ') ∧ ∃ Y : ℕ → List (Fact ℕ A),
      Between c σ' s D p (fun j => addMem (Y j) (x j)) ks ∧
      (∀ j ∈ positions4, (addMem (Y j) (x j)).openedAt s (.pre k) =
        some (padded s.f (trueVals c s ⟨[D], [], none, vals⟩ (.pre k) 0))) ∧
      (∀ j ∈ positions4, ∀ z ∈ Y j, stepOfFact z = some (s, .pre k)) ∧
      (∀ pid, (∀ j ∈ positions4, pid ≠ p j) → σ'.running pid = σ.running pid) ∧ σ'.sigs = σ.sigs ∧
      σ'.procs.length = σ.procs.length := by
  obtain ⟨σ', h1, h2, Y, h3, h4, h5, h6, h7, h8, -⟩ := pre_step_full h hN ht hcnt hD hf hv hk hruns hm hne htrue
  exact ⟨σ', h1, h2, Y, h3, h4, h5, h6, h7, h8⟩
end Generic
end
end JoinRun.Kg
end Gyre.Async

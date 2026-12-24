import Refine.MoulinMajorityFull.Proof.BatchRules
import Refine.MoulinMajorityFull.Proof.CheckExchange
import Refine.MoulinMajorityFull.Proof.OnlineChallenges
import Refine.MoulinMajorityFull.Proof.OnlinePoints
import Refine.MoulinMajorityFull.Proof.OnlineRunLaws
import Refine.MoulinMajorityFull.Proof.OnlineRunParts
open Common _root_.Rust MoulinMajority
open moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull.Online
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof Finset MoulinMajority
open Moulin.Engine (nth)
open Shared.Gauss (Chal)
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type}

set_option maxHeartbeats 4000000 in
theorem run_meets (I : open.Opener Self) (line : Self → Line) (p : Role G S) (Rel : Self → S → Prop)
    (ridOf : S → Bytes) (taskOf : S → MoulinMajority.Task G) (member : Bool)
    (Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec U8) → S → Message G → Finset (Party G) → Bool → Bool →
      Step → Prop)
    (Out : alloc.vec.Vec wire.Field → link.received.Received → S → Landing G → Prop) (Shown : program.Program → S → Bytes → Prop)
    (hI : RunningCore X.toTables I.prepRunningInst line p Rel ridOf taskOf member Flight Out)
    {t : MoulinMajority.Task G} {i : Party G} {keep : OutputShares} {serve : (y : Ask) → StateT S Prg y.Ans}
    {At : ℕ → OnlineU → Self → S → Prop} {ts : List ℕ} (hW : OnlineLaws I line p Rel At t i keep serve member ts) {x : Self}
    {s : S} (hx : At 0 u0 x s) (ht : taskOf s = t) {w : Signing} {pool : ReadyBatch} {z : ℕ → ℕ → Fq} {m : Bytes} (hts : ts.length ≤ 255)
    (hts32 : ∀ τ ∈ ts, τ < 32) (hrise : ts.Pairwise (· < ·)) (hnear : (G.params t.committee).row.near = 122)
    (hw : OnlineIs w pool (G.params t.committee) (if member then some keep else none) z ts
      (Fips.muOf X.H ⟨pool.key.rho, pool.A, high pool.key.t⟩ m)) :
    Meets X.toTables line endKind (run I x w) ((lateP p keep serve (signingTo5 t i pool ts m)).run s) (line x)
      fun r x' v => match v.1 with
        | .done none => (∃ u, At 3 u x' v.2 ∨ At 5 u x' v.2) ∧ ∃ acc, r = .Ok acc ∧ acc.val = []
        | .done (some (taken, pick, wt)) => (∃ y, At 5 (pick, wt, y) x' v.2 ∧ taken ≠ [] ∧
            taken = (ts.filter fun τ => (pick τ).map (·.c) ≠ none).filter fun τ =>
              (y ((ts.filter fun τ => (pick τ).map (·.c) ≠ none).idxOf τ)).1 = 1) ∧ ∃ acc, r = .Ok acc ∧
            acc.val.length = taken.length ∧
            ∀ n (hn : n < taken.length), ∃ pk tr img y P, acc.val[n]? = some (pk, tr) ∧ pool.image taken[n] = some img ∧
              AttemptIs tr taken[n] img (z taken[n]) (if member then some keep else none) ∧
              pick taken[n] = some y ∧ wt taken[n] = some P ∧ Steer.PickIs pool.A P pk y ∧
              y.c = sampleInBall (X.H y.ct) ∧ Fips.Full (X.H y.ct)
        | .last _ => False := by
  have hnd : ts.Nodup := hrise.imp ne_of_lt
  obtain ⟨o, ho, hom⟩ := hI.link x s (hW.rel 0 u0 x s hx)
  obtain ⟨fs, hfs, c0, hc0, hFI⟩ := spec_imp_exists (rounds_empty_spec (G := G) wire.Name.Signing)
  have hone : one (alloc.vec.Vec.new U8) ⦃ v => v.val = [alloc.vec.Vec.new U8] ⦄ := by
    unfold one; step* <;> (simp_all [alloc.vec.Vec.with_capacity]; try scalar_tac)
  obtain ⟨v1, hv1, hv1e⟩ := spec_imp_exists hone
  unfold run signingTo5
  simp only [ho, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, hfs, hv1]
  rw [lateP_ask_bind, StateT.run_bind]
  refine meets_exec_bind (a := (Fips.muOf X.H (pool.key.pk pool.A) m, s)) (hW.spend s _ _ _ _) ?_
  dsimp only
  rw [lateP_round_bind]
  refine meets_round_late (hW.w1 x s fs v1 hx hfs hv1e) ?_ ?_
  · rintro d L' r l σ' hA
    simp only [Check.branch_ok, bind_tc_ok]
    have htl : w.attempts.val.length = ts.length := hw.attempts.1
    have hwl : w.attempts.len.val = ts.length := by simp [alloc.vec.Vec.len, htl]
    refine Check.meets_step Fips.len_k_spec fun i1 hi1 => ?_
    have hb : i1.val * w.attempts.len.val ≤ Usize.max := by rw [hi1, hwl]; scalar_tac
    refine Check.meets_step (Usize.mul_spec hb) fun i2 hi2 => ?_
    simp only [secret.Secret.new, bind_tc_ok]
    have hwp : w_points w.entered.val w.attempts.deref (core.option.Option.is_some o)
        (alloc.vec.Vec.with_capacity field.Fq i2) ⦃ p2 => if member then Audit.Tab IsQ p2.val (1536 * ts.length) (wValues pool.A ts keep)
          else p2.val = [] ⦄ := by
      have hs : core.option.Option.is_some o = member := by cases o <;> simp_all [core.option.Option.is_some]
      rw [hs]
      cases hmem : member
      · rw [w_points_coordinator]; simp [alloc.vec.Vec.with_capacity]
      ·
        simp only [hmem, if_true] at hw ⊢
        refine w_points_spec hw.entered (by rw [Audit.deref_val]; exact htl) (fun n hn => ?_) (by scalar_tac)
          (by simp [alloc.vec.Vec.with_capacity])
        obtain ⟨tr, img, h1, h2, h3⟩ := hw.attempts.2 n hn
        exact ⟨tr, by rw [Audit.deref_val]; exact h1, h3.points keep rfl⟩
    refine Check.meets_step hwp fun p2 hp2 => ?_
    refine Check.meets_step Fips.len_k_spec fun i4 hi4 => ?_
    refine Check.meets_step (Usize.mul_spec (by rw [hi4, hwl]; scalar_tac)) fun i5 hi5 => ?_
    have hi5v : i5.val = 1536 * ts.length := by rw [hi5, hi4, hwl]
    rw [lateP_bind, StateT.run_bind]
    have hpts : (if member then Audit.Tab IsQ p2.val i5.val (fun k => (cut (0, 1536 * ts.length)
        ((fun o => ofQ (byAttempt ts 1536 fun τ => nth (imageOf pool.A fun k => (o (Output.nonce τ) k).2))) keep) k).2)
        else p2.val = []) := by
      rw [hi5v]
      cases hmem : member
      · simp only [hmem] at hp2 ⊢; exact hp2
      · simp only [hmem, if_true] at hp2 ⊢
        refine hp2.congr fun k hk => ?_
        simp only [cut, ofQ, if_pos hk]
        rfl
    have h1 := hW.spreadList L' σ' (0, 1536 * ts.length)
      (fun o => ofQ (byAttempt ts 1536 fun τ => nth (imageOf pool.A fun k => (o (Output.nonce τ) k).2)))
      (Step.w pool.A fun τ => if τ ∈ ts then (pool.image τ).getD 0 else 0) i5 p2 hA hi5v hi5v.symm rfl ⟨_, _, rfl⟩ hpts
    refine meets_bind_fun h1 ?_ ?_
    · rintro r1 L2 ⟨lst, σ2⟩ ⟨hA3, vals, y, rfl, hy, hgood, hvals⟩
      simp only at hy
      subst hy
      dsimp only
      rw [lateP_ask_bind, StateT.run_bind]
      set MU := Fips.muOf X.H (pool.key.pk pool.A) m with hMU
      set WT : ℕ → Option Digits := fun τ => Option.map (fun n => enc' 14 fun k => (y.1 (1536 * n + ↑k)).2 +
        (if τ ∈ ts then (pool.image τ).getD 0 else 0) k) (List.idxOf? τ ts) with hWT
      obtain ⟨s3, hA3', hex⟩ := hW.picks L2 σ2 t.row pool.A MU WT hA3
      set PICK : ℕ → Option Pick := fun τ => if τ < 32 then (WT τ).elim none fun P => Steer.steerOf t.row X.H pool.A MU P
        else none with hPICK
      refine meets_exec_bind_asked (a := (PICK, s3)) (hex (line L2)).1 fun hg => ?_
      dsimp only
      change Meets _ _ _ (core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok vals) >>= _) _ _ _
      simp only [Check.branch_ok, bind_tc_ok]
      have hwv : Audit.Tab IsQ vals.val (1536 * ts.length) (fun k => (y.1 k).2) := by
        rw [← hi5v]; exact tab_of_goods hgood (by rw [hvals]; rfl)
      have hT : ∀ n (hn : n < ts.length), ∃ tr, w.attempts.val[n]? = some (some tr) ∧
          AttemptIs tr ts[n] ((pool.image ts[n]).getD 0) (z ts[n]) (if member then some keep else none) := by
        intro n hn; obtain ⟨tr, img, h1, h2, h3⟩ := hw.attempts.2 n hn; exact ⟨tr, h1, by rw [h2]; exact h3⟩
      have hmu : bytes w.mu.val = Fips.muOf X.H (pool.key.pk pool.A) m := hw.mu
      have hfull : ∀ n < ts.length, ∀ j, Fips.Full (X.H (take 48 (X.H (points (G.params t.committee).row pool.A (bytes w.mu.val)
          (digitsAt (fun k => (y.1 k).2) ((pool.image (ts.getD n 0)).getD 0) n) j)))) := by
        intro n hn j
        refine full_of_not_bad (Fips.take_length 48 (by norm_num) _) fun hr => hg _ ?_ hr
        rw [hmu]
        have hmem : ts[n] ∈ ts := List.getElem_mem hn
        have hwt : Option.map (fun m' => enc' 14 fun k => (y.1 (1536 * m' + ↑k)).2 +
            (if ts[n] ∈ ts then (pool.image ts[n]).getD 0 else 0) k) (List.idxOf? ts[n] ts) =
            some (digitsAt (fun k => (y.1 k).2) ((pool.image ts[n]).getD 0) n) := by
          rw [idxOf?_getElem_nodup ts hnd n hn, Option.map_some, if_pos hmem]; rfl
        have := (hex (line L2)).2 ts[n] (digitsAt (fun k => (y.1 k).2) ((pool.image ts[n]).getD 0) n) j (hts32 _ hmem) hwt
        rw [List.getD_eq_getElem _ _ hn]
        exact this
      have hwl' : w.attempts.val.length = ts.length := htl
      refine Check.meets_step (run_loop0_spec hw.entered hnear hwl' hT hwv (by scalar_tac) hfull) fun r0 hr0 => ?_
      obtain ⟨e1, live⟩ := r0
      obtain ⟨rfl, hlive⟩ := hr0
      change Meets _ _ _ (alloc.vec.Vec.is_empty Global live >>= _) _ _ _
      simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
      rw [hmu] at hlive
      by_cases hE : liveIdx (G.params t.committee).row pool.A (Fips.muOf X.H (pool.key.pk pool.A) m)
          (fun n => digitsAt (fun k => (y.1 k).2) ((pool.image (ts.getD n 0)).getD 0) n) ts.length = []
      · have hlv : live.val = [] := by rw [hE] at hlive; exact List.forall₂_nil_right_iff.1 hlive
        rw [if_pos (by simp [hlv])]
        rw [if_pos (by rw [live_eq hnd hts32 (fun k => (y.1 k).2) pool t.row pool.A (Fips.muOf X.H (pool.key.pk pool.A) m)]; exact List.map_eq_nil_iff.2 hE)]
        exact meets_pure rfl rfl ⟨⟨_, .inl hA3'⟩, _, rfl, rfl⟩
      · have hpick : ∀ n (hn : n < ts.length), PICK (ts.getD n 0) =
            Steer.steerOf t.row X.H pool.A MU (digitsAt (fun k => (y.1 k).2) ((pool.image (ts.getD n 0)).getD 0) n) := by
          intro n hn
          have hmem : ts[n] ∈ ts := List.getElem_mem hn
          simp only [hPICK, hWT, List.getD_eq_getElem _ _ hn, if_pos (hts32 _ hmem), idxOf?_getElem_nodup ts hnd n hn,
            Option.map_some, Option.elim_some, if_pos hmem, digitsAt]
        set LI := liveIdx (G.params t.committee).row pool.A MU
          (fun n => digitsAt (fun k => (y.1 k).2) ((pool.image (ts.getD n 0)).getD 0) n) ts.length with hLI
        have hLVeq : List.filter (fun x => decide (Option.map (fun x => x.c) (PICK x) ≠ none)) ts = LI.map (ts.getD · 0) :=
          live_eq hnd hts32 (fun k => (y.1 k).2) pool t.row pool.A MU
        have hlv : live.val ≠ [] := fun h => hE (by rw [h] at hlive; exact List.forall₂_nil_left_iff.1 hlive)
        rw [if_neg (by simpa using hlv)]
        rw [if_neg (by rw [hLVeq]; exact fun h => hE (List.map_eq_nil_iff.1 h))]
        have hLIlt : ∀ j (hj : j < LI.length), LI[j] < ts.length := fun j hj => by
          have := List.getElem_mem hj
          simp only [hLI, liveIdx, List.mem_filter, List.mem_range] at this
          exact this.1
        have hLIle : LI.length ≤ ts.length := by simp only [hLI, liveIdx]; exact (List.length_filter_le _ _).trans (by simp)
        have hLl : (ts.filter fun τ => (PICK τ).map (·.c) ≠ none).length = LI.length := by rw [hLVeq, List.length_map]
        have hlvl : live.val.length = LI.length := hlive.length_eq
        have hj5 : ∀ j < (ts.filter fun τ => (PICK τ).map (·.c) ≠ none).length, ∃ x, live.val[j]? = some (some x) ∧
            LiveAt pool z (if member then some keep else none) PICK WT
              ((ts.filter fun τ => (PICK τ).map (·.c) ≠ none).getD j 0) x := by
          intro j hj
          rw [hLl] at hj
          have hjl : j < live.val.length := by rw [hlvl]; exact hj
          obtain ⟨pk, tr, yy, he1, he2, he3, he4⟩ := (List.forall₂_iff_get.1 hlive).2 j hjl hj
          obtain ⟨tr', img, h1, h2, h3⟩ := hw.attempts.2 LI[j] (hLIlt j hj)
          have htr : tr' = tr := by simp only [List.get_eq_getElem] at he2; rw [he2] at h1; simpa using h1.symm
          subst htr
          have hb : LI[j] < ts.length := hLIlt j hj
          have hmem : ts[LI[j]] ∈ ts := List.getElem_mem hb
          have hgd : (ts.filter fun τ => (PICK τ).map (·.c) ≠ none).getD j 0 = ts[LI[j]] := by
            rw [hLVeq, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getD_eq_getElem _ _ hb]
          obtain ⟨j', -, hct, hc⟩ := Steer.of_steerOf _ _ _ _ _ (Option.mem_def.2 he3)
          refine ⟨(pk, tr'), by rw [List.getElem?_eq_getElem hjl]; simpa using he1, img, yy, _, by rw [hgd]; exact h2,
            by rw [hgd]; exact h3, by rw [hgd, ← List.getD_eq_getElem _ _ hb, hpick _ hb]; exact he3, ?_, by simpa using he4,
            hc, by rw [hct]; simpa [hmu] using hfull LI[j] hb j'⟩
          rw [hgd, hWT]
          simp only [idxOf?_getElem_nodup ts hnd _ hb, Option.map_some, if_pos hmem, digitsAt, List.getElem?_eq_getElem hb,
            Option.getD_some]
        have hoff : ∀ τ, τ ∉ ts → PICK τ = none := fun τ hτ => by
          have : ts.idxOf? τ = none := by simpa using hτ
          simp [hPICK, hWT, this]
        have hcount : live.len.val = (ts.filter fun τ => (PICK τ).map (·.c) ≠ none).length := by
          rw [hLl, ← hlvl]; rfl
        have hnd' : (ts.filter fun τ => (PICK τ).map (·.c) ≠ none).Nodup := hnd.filter _
        have hch : challenges live.deref ⦃ r => bytes r.val = Here.picksOf fun τ => (PICK τ).map (·.c) ⦄ := by
          rw [picksOf_eq (hrise.filter fun τ => (PICK τ).map (·.c) ≠ none) fun τ => by
            rw [List.mem_filter, decide_eq_true_eq]
            exact ⟨fun h => ⟨hts32 τ h.1, h.2⟩, fun h => ⟨by_contra fun n => h.2 (by rw [hoff τ n]; rfl), h.2⟩⟩]
          refine challenges_places (by rw [Audit.deref_val, hlvl, hLl]) (by rw [hLl]; omega) fun j hj => ?_
          obtain ⟨x, hx1, img, yy, P, -, -, h3, -, h5, -⟩ := hj5 j hj
          exact ⟨x, by rw [Audit.deref_val]; exact hx1, by rw [h3]; exact h5.2.2.2.1⟩
        obtain ⟨more, emore, hmore⟩ := spec_imp_exists hch
        simp only [emore, bind_tc_ok]
        refine meets_late_step p keep serve (gv_points_at hom hw.entered rfl (by rw [hlvl, hLl]) hj5 (by rw [hLl]; scalar_tac))
          (fun formed hformed => hW.gv L2 s3 _ PICK WT live.len formed more hA3' hmore hoff hnd hts32 hcount
            (by rw [hcount]; exact cut_ofP_byAttempt _ _) ?_) ?_ ?_
        · cases hmem : member
          · simpa [hmem] using hformed
          · simp only [hmem, if_true] at hformed ⊢; rw [hcount]; exact tab_byAttempt_one hformed
        · rintro r2 L3 ⟨lst, s4⟩ ⟨hA4, vals4, y4, rfl, hy4, hgood4, hvals4⟩
          simp only at hy4
          subst hy4
          change Meets _ _ _ (core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok vals4) >>= _)
            ((lateP p keep serve _).run s4) _ _
          simp only [Check.branch_ok, bind_tc_ok]
          have hg4 : Audit.Tab IsP vals4.val (ts.filter fun τ => (PICK τ).map (·.c) ≠ none).length (fun j => (y4 j).1) := by
            rw [← hcount]; exact tab_of_goods hgood4 (by rw [hvals4]; rfl)
          refine meets_late_step p keep serve (acc_points_at hom hw.entered (by rw [hlvl, hLl]) hj5 hg4 (by rw [hLl]; scalar_tac))
            (fun f hf => hW.acc L3 s4 _ _ PICK WT live.len f hA4 hcount
              (by rw [hcount]; exact cut_ofP_byAttempt _ _) ?_) ?_ ?_
          · cases hmem : member
            · simpa [hmem] using hf
            · simp only [hmem, if_true] at hf ⊢; rw [hcount]; exact tab_acc hnd' hf
          · rintro r3 L4 ⟨lst, s5⟩ ⟨vals5, y5, rfl, hy5, hA5, hgood5, hvals5⟩
            simp only at hy5
            subst hy5
            change Meets _ _ _ (core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok vals5) >>= _)
              ((lateP p keep serve _).run s5) _ _
            simp only [Check.branch_ok, bind_tc_ok]
            have hg5 : Audit.Tab IsP vals5.val (ts.filter fun τ => (PICK τ).map (·.c) ≠ none).length (fun j => (y5 j).1) := by
              rw [← hcount]; exact tab_of_goods hgood5 (by rw [hvals5]; rfl)
            have hcnt : (if live.len < vals5.len then ok live.len else ok vals5.len : Result Usize) ⦃ c =>
                c.val = (ts.filter fun τ => (PICK τ).map (·.c) ≠ none).length ⦄ := by
              have e5 : vals5.len.val = (ts.filter fun τ => (PICK τ).map (·.c) ≠ none).length := by simp [hg5.1]
              split <;> simp only [spec_ok] <;> omega
            refine Check.meets_step hcnt fun cnt hcnt' => ?_
            refine Check.meets_step (run_loop1_spec (by rw [hlvl, hLl]) hj5 hg5 hcnt' (by rw [hLl]; scalar_tac))
              fun acc hacc => ?_
            refine Check.meets_step (show core.hint.black_box vals5 ⦃ r => r = vals5 ⦄ by simp [core.hint.black_box])
              fun op hop => ?_
            subst hop
            refine Check.meets_step (run_loop2_spec hg5 (by rw [hLl]; scalar_tac)) fun ones hones => ?_
            have hle : acc.len = ones := UScalar.eq_of_val_eq (by
              show acc.val.length = ones.val; rw [hacc.length_eq, hones])
            simp only [guard.hold, hle, decide_true, if_true, bind_tc_ok]
            have hTK := taken_eq hnd' y5
            by_cases hT0 : onesIdx (fun j => (y5 j).1) (ts.filter fun τ => (PICK τ).map (·.c) ≠ none).length = []
            · have hacc0 : acc.val = [] := by rw [hT0] at hacc; exact List.forall₂_nil_right_iff.1 hacc
              rw [if_pos (by rw [hTK, hT0]; rfl)]
              exact meets_pure rfl rfl ⟨⟨_, .inr hA5⟩, _, rfl, hacc0⟩
            · rw [if_neg (by rw [hTK]; exact fun h => hT0 (List.map_eq_nil_iff.1 h))]
              refine meets_pure rfl rfl ⟨⟨y5, hA5, by rw [hTK]; exact fun h => hT0 (List.map_eq_nil_iff.1 h), rfl⟩, acc, rfl,
                by rw [hTK, List.length_map, hacc.length_eq], fun n hn => ?_⟩
              have hn' : n < (onesIdx (fun j => (y5 j).1) (ts.filter fun τ => (PICK τ).map (·.c) ≠ none).length).length := by
                rw [hTK, List.length_map] at hn; exact hn
              have hna : n < acc.val.length := by rw [hacc.length_eq]; exact hn'
              obtain ⟨img, yy, P, h1, h2, h3, h4, h5, h6, h7⟩ := (List.forall₂_iff_get.1 hacc).2 n hna hn'
              have hgt : (List.filter (fun τ => decide ((y5 (List.idxOf τ (ts.filter fun τ => (PICK τ).map (·.c) ≠ none))).1 = 1))
                  (ts.filter fun τ => (PICK τ).map (·.c) ≠ none))[n] = (ts.filter fun τ => (PICK τ).map (·.c) ≠ none).getD
                  ((onesIdx (fun j => (y5 j).1) (ts.filter fun τ => (PICK τ).map (·.c) ≠ none).length).get ⟨n, hn'⟩) 0 := by
                simp only [hTK, List.getElem_map, List.get_eq_getElem]
              refine ⟨(acc.val.get ⟨n, hna⟩).1, (acc.val.get ⟨n, hna⟩).2, img, yy, P,
                by rw [List.getElem?_eq_getElem hna]; rfl, by rw [hgt]; exact h1, by rw [hgt]; exact h2, by rw [hgt]; exact h3,
                by rw [hgt]; exact h4, h5, h6, h7⟩
          · intro r3 L4 h he; obtain ⟨e, rfl⟩ := endKind_err he
            exact ⟨.Err e, by simp [Check.branch_err, Check.residual_err], endKind_cast he⟩
        · intro r2 L3 h he; obtain ⟨e, rfl⟩ := endKind_err he
          exact ⟨.Err e, by simp [Check.branch_err, Check.residual_err], endKind_cast he⟩
    · intro r1 L2 h he; obtain ⟨e, rfl⟩ := endKind_err he
      exact ⟨.Err e, by simp [Check.branch_err, Check.residual_err], endKind_cast he⟩
  · intro e L'
    simp only [Check.branch_err, bind_tc_ok, Check.residual_err]
end Refine.MoulinMajorityFull.Online

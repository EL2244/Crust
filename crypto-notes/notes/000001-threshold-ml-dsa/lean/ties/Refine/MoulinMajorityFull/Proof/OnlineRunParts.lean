import Refine.MoulinMajorityFull.Proof.LocalCode
import Refine.MoulinMajorityFull.Proof.OnlineAccept
import Refine.MoulinMajorityFull.Proof.OnlineGate
import Refine.MoulinMajorityFull.Proof.OnlineSteer
import Refine.MoulinMajorityFull.Proof.OpenFit
import Refine.MoulinMajorityFull.Proof.WireRounds
open Common Shared.Gauss Moulin.Proof MoulinMajority
open _root_.Rust moulin_majority_full.pick moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull.Online
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof Finset MoulinMajority
open Moulin.Engine (nth)
open Shared.Gauss (Chal)
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem list_eq_map_range (ts : List ℕ) : ts = (List.range ts.length).map (ts.getD · 0) := by
  refine List.ext_getElem (by simp) fun n h1 h2 => ?_
  simp [List.getElem?_eq_getElem h1]

omit X in
theorem filter_eq_map_idx (l : List ℕ) (P : ℕ → Bool) :
    l.filter P = ((List.range l.length).filter fun j => P (l.getD j 0)).map (l.getD · 0) := by
  conv_lhs => rw [list_eq_map_range l]
  rw [List.filter_map]
  rfl

omit X in
theorem idxOf?_getElem_nodup : ∀ (ts : List ℕ), ts.Nodup → ∀ j (hj : j < ts.length), ts.idxOf? ts[j] = some j
  | [], _, j, hj => absurd hj (by simp)
  | a :: l, hnd, 0, _ => by simp [List.idxOf?, List.findIdx?_cons]
  | a :: l, hnd, j + 1, hj => by
    have hj' : j < l.length := by simpa using hj
    have hne : a ≠ l[j] := fun e => (List.nodup_cons.1 hnd).1 (e ▸ List.getElem_mem hj')
    have ih := idxOf?_getElem_nodup l (List.nodup_cons.1 hnd).2 j hj'
    simp [List.idxOf?, List.findIdx?_cons, hne] at ih ⊢
    simpa using ih

theorem live_eq {ts : List ℕ} (hnd : ts.Nodup) (h32 : ∀ τ ∈ ts, τ < 32) (wv : ℕ → Fq) (pool : ReadyBatch) (r : Row) (A : Mat)
    (mu : Bytes) :
    ts.filter (fun τ => ((fun τ => if τ < 32 then ((ts.idxOf? τ).map fun n => enc' 14 fun k =>
        wv (1536 * n + k) + (if τ ∈ ts then (pool.image τ).getD 0 else 0) k).elim none
        fun P => Steer.steerOf r X.H A mu P else none) τ).map (·.c) ≠ none) =
      (liveIdx r A mu (fun n => digitsAt wv ((pool.image (ts.getD n 0)).getD 0) n) ts.length).map (ts.getD · 0) := by
  rw [filter_eq_map_idx, liveIdx]
  congr 1
  refine List.filter_congr fun j hj => ?_
  have hj' : j < ts.length := List.mem_range.1 hj
  have hg : ts.getD j 0 = ts[j] := List.getD_eq_getElem _ _ hj'
  have hmem : ts[j] ∈ ts := List.getElem_mem hj'
  rw [hg]
  dsimp only
  simp only [if_pos (h32 _ hmem), idxOf?_getElem_nodup ts hnd j hj', Option.map_some, Option.elim_some, if_pos hmem,
    digitsAt]
  cases Steer.steerOf r X.H A mu _ <;> simp

omit X in
theorem tab_of_goods {F : Type} {I : field.Scalar F} {m : ℕ} {L : Laws I m} {l : List F} {n : ℕ} {f : ℕ → ZMod m}
    (hg : Goods L l) (hv : l.map L.val = (List.range n).map f) : Audit.Tab (Audit.Is L) l n f := by
  have hl : l.length = n := by simpa using congrArg List.length hv
  refine ⟨hl, fun i hi => ⟨hg _ (List.getElem_mem hi), ?_⟩⟩
  have := congrArg (·[i]?) hv
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_range (hl ▸ hi), Option.map_some,
    Option.some.injEq] at this
  exact this

theorem full_of_not_bad {y : Bytes} (hy : y.length = 48)
    (hnb : Risky (.inl (.h y)) → ¬ Bad X.toTables (.inl (.h y))) : Fips.Full (X.H y) := by
  have h := hnb hy
  simp only [Bad, hy, true_and, Short, not_not] at h
  unfold Fips.Full
  exact h

omit X in
theorem gv_points_live {G : Setup} {e : Entered} {pool : ReadyBatch} {k : Moulin.Proof.Class} {keep : OutputShares}
    (he : EnteredIs e pool k (some keep)) {t : MoulinMajority.Task G} (hr : k.row = t.row)
    {live : alloc.vec.Vec (Option (pick.Pick × Attempt))} {τs : List ℕ} {PICK : ℕ → Option Moulin.Proof.Pick}
    (hl : live.val.length = τs.length)
    (hent : ∀ j (hj : j < τs.length), ∃ pk tr yy, live.val[j]? = some (some (pk, tr)) ∧ PointsIs tr (τs.getD j 0) keep ∧
      PICK (τs.getD j 0) = some yy ∧ IntsAre pk.c.val yy.c ∧ IntsAre pk.cc.val (times yy.c (conj yy.c)) ∧
      ∀ m, |yy.c m| ≤ 1)
    (hsmall : τs.length < Usize.max) :
    gv_points e live.deref true ⦃ f => Audit.Tab IsP f.val τs.length
      (fun j => testShare t pool.maskedKey (((PICK (τs.getD j 0)).map (·.c)).getD 0) (τs.getD j 0) keep) ⦄ := by
  have h := gv_points_spec (t := t) (live := live.deref) (τs := τs) (chs := fun τ => ((PICK τ).map (·.c)).getD 0) he hr
    (List.forall₂_iff_get.2 ⟨by rw [Audit.deref_val, hl], fun j h1 h2 => ?_⟩) hsmall
  · exact h
  · obtain ⟨pk, tr, yy, e1, e2, e3, e4, e5, e6⟩ := hent j h2
    have hg : τs.get ⟨j, h2⟩ = τs.getD j 0 := by rw [List.get_eq_getElem, List.getD_eq_getElem _ _ h2]
    have h1' : j < live.val.length := by rw [hl]; exact h2
    have hget : (alloc.vec.Vec.deref live).val.get ⟨j, h1⟩ = some (pk, tr) := by
      rw [List.get_eq_getElem]
      simp only [Audit.deref_val]
      exact Option.some.inj ((List.getElem?_eq_getElem h1').symm.trans e1)
    refine ⟨pk, tr, hget, ?_, ?_, ?_, ?_⟩
    · rw [hg]; exact e2
    · rw [hg, e3]; exact e4
    · rw [hg, e3]; exact e5
    · intro m; rw [hg, e3]; exact e6 m

omit X in
theorem tab_byAttempt_one {f : List field.Fp} {l : List ℕ} {g : ℕ → Moulin.Fp}
    (h : Audit.Tab IsP f l.length (fun j => g (l.getD j 0))) : Audit.Tab IsP f l.length (fun k => (ofP (byAttempt l 1 fun τ _ => g τ) k).1) :=
  h.congr fun k hk => by simp only [ofP, byAttempt, Nat.div_one, List.getElem?_eq_getElem hk, Option.elim_some,
    List.getD_eq_getElem _ _ hk]

omit X in
theorem acc_points_live {e : Entered} {pool : ReadyBatch} {k : Moulin.Proof.Class} {keep : OutputShares}
    (he : EnteredIs e pool k (some keep)) {live : alloc.vec.Vec (Option (pick.Pick × Attempt))} {τs : List ℕ}
    (hl : live.val.length = τs.length)
    (hent : ∀ j (hj : j < τs.length), ∃ pk tr, live.val[j]? = some (some (pk, tr)) ∧ PointsIs tr (τs.getD j 0) keep)
    {gv : alloc.vec.Vec field.Fp} {gvs : ℕ → Moulin.Fp} (hg : Audit.Tab IsP gv.val τs.length gvs) (hsmall : τs.length < Usize.max) :
    acc_points e live.deref gv.deref true ⦃ f => Audit.Tab IsP f.val τs.length
      (fun j => accC k.row (gvs j) (τs.getD j 0) keep) ⦄ := by
  refine acc_points_spec (live := live.deref) (τs := τs) (gv := gv.deref) he
    (List.forall₂_iff_get.2 ⟨by rw [Audit.deref_val, hl], fun j h1 h2 => ?_⟩) (by rw [Audit.deref_val]; exact hg) hsmall
  obtain ⟨pk, tr, e1, e2⟩ := hent j h2
  have hg' : τs.get ⟨j, h2⟩ = τs.getD j 0 := by rw [List.get_eq_getElem, List.getD_eq_getElem _ _ h2]
  have h1' : j < live.val.length := by rw [hl]; exact h2
  refine ⟨pk, tr, ?_, by rw [hg']; exact e2⟩
  rw [List.get_eq_getElem]
  simp only [Audit.deref_val]
  exact Option.some.inj ((List.getElem?_eq_getElem h1').symm.trans e1)

omit X in
theorem tab_acc {f : List field.Fp} {l : List ℕ} (hnd : l.Nodup) {y4 : Vals} {r : Row} {keep : OutputShares}
    (h : Audit.Tab IsP f l.length (fun j => accC r (y4 j).1 (l.getD j 0) keep)) :
    Audit.Tab IsP f l.length (fun k => (ofP (byAttempt l 1 fun τ _ => ∑ j ∈ Finset.range 120 with
      Admitted r ((Option.map (fun n => (y4 n).1) (l.idxOf? τ)).getD 0) j, (keep (.noise τ) (1 + j)).1) k).1) :=
  h.congr fun k hk => by
    simp only [ofP, byAttempt, Nat.div_one, List.getElem?_eq_getElem hk, Option.elim_some, List.getD_eq_getElem _ _ hk,
      idxOf?_getElem_nodup l hnd k hk, Option.map_some, Option.getD_some, accC_eq]

omit X in
theorem taken_eq {l : List ℕ} (hnd : l.Nodup) (y5 : Vals) :
    l.filter (fun τ => (y5 (l.idxOf τ)).1 = 1) = (onesIdx (fun j => (y5 j).1) l.length).map (l.getD · 0) := by
  rw [filter_eq_map_idx, onesIdx]
  congr 1
  refine List.filter_congr fun j hj => ?_
  have hj' : j < l.length := List.mem_range.1 hj
  rw [List.getD_eq_getElem _ _ hj', List.Nodup.idxOf_getElem hnd j hj']

omit X in
theorem endKind_cast {α β : Type} {e : End} {h : Halt}
    (he : endKind (core.result.Result.Err e : core.result.Result α End) h) :
    endKind (core.result.Result.Err e : core.result.Result β End) h := by
  cases e with
  | Failed x => cases x <;> exact he
  | _ => exact he

def LiveAt (pool : ReadyBatch) (z : ℕ → ℕ → Fq) (o : Option OutputShares) (PICK : ℕ → Option Moulin.Proof.Pick) (WT : ℕ → Option Digits)
    (τ : ℕ) (x : pick.Pick × Attempt) : Prop :=
  ∃ img yy P, pool.image τ = some img ∧ AttemptIs x.2 τ img (z τ) o ∧ PICK τ = some yy ∧ WT τ = some P ∧
    Steer.PickIs pool.A P x.1 yy ∧ yy.c = sampleInBall (X.H yy.ct) ∧ Fips.Full (X.H yy.ct)

theorem gv_points_at {o : Option link.Link} {member : Bool} (hom : o.isSome = member) {e : Entered} {pool : ReadyBatch}
    {k : Moulin.Proof.Class} {keep : OutputShares} (he : EnteredIs e pool k (if member then some keep else none)) {t : MoulinMajority.Task G}
    (hr : k.row = t.row) {live : alloc.vec.Vec (Option (pick.Pick × Attempt))} {τs : List ℕ} {z : ℕ → ℕ → Fq}
    {PICK : ℕ → Option Moulin.Proof.Pick} {WT : ℕ → Option Digits} (hl : live.val.length = τs.length)
    (h5 : ∀ j < τs.length, ∃ x, live.val[j]? = some (some x) ∧
      LiveAt pool z (if member then some keep else none) PICK WT (τs.getD j 0) x) (hsmall : τs.length < Usize.max) :
    gv_points e live.deref (core.option.Option.is_some o) ⦃ f => if member then Audit.Tab IsP f.val τs.length
      (fun j => testShare t pool.maskedKey (((PICK (τs.getD j 0)).map (·.c)).getD 0) (τs.getD j 0) keep) else f.val = [] ⦄ := by
  have hs : core.option.Option.is_some o = member := by cases o <;> simp_all [core.option.Option.is_some]
  rw [hs]
  cases hmem : member
  · simp only [Bool.false_eq_true, if_false]; exact gv_points_coordinator _ _
  · simp only [hmem, if_true] at he h5 ⊢
    refine gv_points_live he hr hl (fun j hj => ?_) hsmall
    obtain ⟨⟨pk, tr⟩, e1, img, yy, P, -, hTr, e3, -, e4, e5, -⟩ := h5 j hj
    refine ⟨pk, tr, yy, e1, hTr.points keep rfl, e3, e4.2.2.2.1, e4.2.2.2.2, fun m => ?_⟩
    rw [e5]; rcases Fips.ball_entry (X.H yy.ct) m with h | h | h <;> rw [h] <;> norm_num

theorem acc_points_at {o : Option link.Link} {member : Bool} (hom : o.isSome = member) {e : Entered} {pool : ReadyBatch}
    {k : Moulin.Proof.Class} {keep : OutputShares} (he : EnteredIs e pool k (if member then some keep else none))
    {live : alloc.vec.Vec (Option (pick.Pick × Attempt))} {τs : List ℕ} {z : ℕ → ℕ → Fq}
    {PICK : ℕ → Option Moulin.Proof.Pick} {WT : ℕ → Option Digits} (hl : live.val.length = τs.length)
    (h5 : ∀ j < τs.length, ∃ x, live.val[j]? = some (some x) ∧
      LiveAt pool z (if member then some keep else none) PICK WT (τs.getD j 0) x)
    {gv : alloc.vec.Vec field.Fp} {gvs : ℕ → Moulin.Fp} (hg : Audit.Tab IsP gv.val τs.length gvs) (hsmall : τs.length < Usize.max) :
    acc_points e live.deref gv.deref (core.option.Option.is_some o) ⦃ f => if member then Audit.Tab IsP f.val τs.length
      (fun j => accC k.row (gvs j) (τs.getD j 0) keep) else f.val = [] ⦄ := by
  have hs : core.option.Option.is_some o = member := by cases o <;> simp_all [core.option.Option.is_some]
  rw [hs]
  cases hmem : member
  · simp only [Bool.false_eq_true, if_false]; exact acc_points_coordinator _ _ _
  · simp only [hmem, if_true] at he h5 ⊢
    refine acc_points_live he hl (fun j hj => ?_) hg hsmall
    obtain ⟨⟨pk, tr⟩, e1, img, yy, P, -, hTr, -⟩ := h5 j hj
    exact ⟨pk, tr, e1, hTr.points keep rfl⟩
end Refine.MoulinMajorityFull.Online

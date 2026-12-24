import Gyre.Async.Proof.Runs.RunOutHold
import Gyre.Async.Proof.Runs.RunAttemptChain
import Gyre.Async.Proof.Runs.RunAttemptGate
import Gyre.Async.Proof.Signing.SignsAttemptChain
import Gyre.Async.Proof.Signing.SignsAttemptLate
import Gyre.Async.Witness.Keygen.RunB
import Gyre.Async.Witness.Keygen.RunD
import Gyre.Async.Witness.Keygen.RunF
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.JoinRun.Kg.Long
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
section
variable {c : Ctx K A ℕ} {s : Sid ℕ A} {D : Stmts ℕ A} {x : Proc ℕ A}
def pres11 : List Step := (List.range 11).map Step.pre
theorem valsOn_presA (hV : ∀ k < 11, x.openedAt s (.pre k) = some (preVal c s D k)) :
    valsOn (Ctx.valuation (x.openedAt s)) pres11 = chainPre c s D 11 := by
  rw [chainPre_eq, valsOn, pres11, List.map_map]
  refine List.map_congr_left fun k hk => ?_
  simp [Ctx.valuation, hV k (List.mem_range.1 hk)]
theorem liveAttempts_oneA {η : Shape} (hn : 0 < c.circ.nattempts s η) (hp : c.circ.npre s η = 11)
    (hV : ∀ k < 11, x.openedAt s (.pre k) = some (preVal c s D k))
    (hlive : c.circ.live s η (chainPre c s D 11) 0 = true) :
    c.preSteps s η = pres11 ∧ ∃ L, c.liveAttempts s η (Ctx.valuation (x.openedAt s)) = 0 :: L := by
  have e : c.preSteps s η = pres11 := by rw [Ctx.preSteps, hp, pres11]
  refine ⟨e, ?_⟩
  obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Ctx.liveAttempts, e, valsOn_presA hV, hn', List.range_succ_eq_map, List.filter_cons_of_pos (by simpa using hlive)]
  exact ⟨_, rfl⟩
theorem all_presA (hV : ∀ k < 11, x.openedAt s (.pre k) = some (preVal c s D k)) :
    ∀ u ∈ pres11, (x.openedAt s u).isSome = true := fun u hu => by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hu
  rw [hV k (List.mem_range.1 hk)]
  rfl
theorem needs_wA {η : Shape} (msgOf : ℕ → Option ℕ) (hn : 0 < c.circ.nattempts s η) (hp : c.circ.npre s η = 11)
    (hV : ∀ k < 11, x.openedAt s (.pre k) = some (preVal c s D k))
    (hlive : c.circ.live s η (chainPre c s D 11) 0 = true) (hr : c.circ.reads s η (.w 0) = pres11) :
    c.needs Faults.none s η msgOf (x.openedAt s) (.w 0) = some (1, pres11 ++ pres11) := by
  obtain ⟨e1, L, e2⟩ := liveAttempts_oneA hn hp hV hlive
  have hl : c.needList Faults.none s η (Ctx.valuation (x.openedAt s)) (.w 0) = pres11 ++ pres11 := by
    simp [Ctx.needList, Step.attemptNo, e1, e2, hr, Ctx.pickReads, Ctx.earlierReads, Ctx.attemptSetOf, Faults.none]
  have hs : c.servedBy Faults.none s η msgOf (Ctx.valuation (x.openedAt s)) (.w 0) = some 1 := by
    simp [Ctx.servedBy, Step.attemptNo, e2, Ctx.runsAttempt, Ctx.attemptSetOf, Ctx.serves, Faults.none]
  simp only [Ctx.needs, hl, hs]
  rw [if_pos (by simpa using all_presA hV)]
  rfl
theorem needs_psiA {η : Shape} (msgOf : ℕ → Option ℕ) (hn : 0 < c.circ.nattempts s η) (hp : c.circ.npre s η = 11)
    (hV : ∀ k < 11, x.openedAt s (.pre k) = some (preVal c s D k))
    (hlive : c.circ.live s η (chainPre c s D 11) 0 = true) (hr : c.circ.reads s η (.psi 0) = pres11 ++ [.w 0])
    {wv : List A} (hw : x.openedAt s (.w 0) = some wv)
    (hvoid : c.circ.voids s η (chainPre c s D 11 ++ [(.w 0, wv)]) 0 = false) :
    c.needs Faults.none s η msgOf (x.openedAt s) (.psi 0) = some (1, pres11 ++ (pres11 ++ [.w 0])) := by
  obtain ⟨e1, L, e2⟩ := liveAttempts_oneA hn hp hV hlive
  have hl : c.needList Faults.none s η (Ctx.valuation (x.openedAt s)) (.psi 0) = pres11 ++ (pres11 ++ [.w 0]) := by
    simp [Ctx.needList, Step.attemptNo, e1, e2, hr, Ctx.pickReads, Ctx.earlierReads, Ctx.attemptSetOf, Faults.none]
  have hvd : c.voided s η (Ctx.valuation (x.openedAt s)) 0 = false := by
    rw [Ctx.voided, hr, ← hvoid, ← valsOn_presA hV]
    simp [valsOn, Ctx.valuation, hw]
  have hs : c.servedBy Faults.none s η msgOf (Ctx.valuation (x.openedAt s)) (.psi 0) = some 1 := by
    simp [Ctx.servedBy, Step.attemptNo, e2, Ctx.runsAttempt, Ctx.attemptSetOf, Ctx.serves, Faults.none, hvd]
  simp only [Ctx.needs, hl, hs]
  rw [if_pos (by simpa [hw] using all_presA hV)]
  rfl
end
structure PreSteps (c : Ctx K A ℕ) (s : Sid ℕ A) (D : Stmts ℕ A) (T : ℕ → List A) : Prop where
  npre : c.circ.npre s (c.shape .none s 1 D) = 11
  reads : ∀ k < 11, c.circ.reads s (c.shape .none s 1 D) (.pre k) = (List.range (readsTo k)).map .pre
  mode : ∀ k, c.circ.mode s (c.shape .none s 1 D) k = if k = 3 then .opn else .mul
  runs : ∀ k < 11, ∀ vals, c.circ.runs s (c.shape .none s 1 D) vals (.pre k) = true
  vals : ∀ k < 11, ∀ vals, Holds s.f T (readsTo k) vals → trueVals c s ⟨[D], [], none, vals⟩ (.pre k) 0 = T k
  ne : ∀ k < 11, T k ≠ []
structure LateSteps (c : Ctx K A ℕ) (s : Sid ℕ A) (D : Stmts ℕ A) (T : ℕ → List A) (m : ℕ) (e ψ l : List A) : Prop where
  attempts : 0 < c.circ.nattempts s (c.shape .none s 1 D)
  attemptSets : 1 ≤ c.maxAttemptSets s
  readsW : c.circ.reads s (c.shape .none s 1 D) (.w 0) = pres11
  readsPsi : c.circ.reads s (c.shape .none s 1 D) (.psi 0) = pres11 ++ [.w 0]
  readsLam : c.circ.reads s (c.shape .none s 1 D) (.lam 0) = pres11 ++ [.w 0, .psi 0]
  live : ∀ vals, Holds s.f T 11 vals → c.circ.live s (c.shape .none s 1 D) vals 0 = true ∧
    ∀ st ∈ [Step.w 0, .psi 0, .lam 0], c.circ.runs s (c.shape .none s 1 D) vals st = true
  ne : e ≠ [] ∧ ψ ≠ [] ∧ l ≠ []
  w : ∀ vals, Holds s.f T 11 vals → trueVals c s ⟨[D], [m], none, vals⟩ (.w 0) 0 = e
  voids : ∀ vals, valsAt vals (.w 0) = padded s.f e → c.circ.voids s (c.shape .none s 1 D) vals 0 = false
  psi : ∀ vals, Holds s.f T 11 vals → valsAt vals (.w 0) = padded s.f e →
    trueVals c s ⟨[D], [m], none, vals⟩ (.psi 0) 0 = ψ
  accepts : ∀ vals, Holds s.f T 11 vals → valsAt vals (.w 0) = padded s.f e → valsAt vals (.psi 0) = padded s.f ψ →
    c.circ.accepts s (c.shape .none s 1 D) vals 0 = true ∧ trueVals c s ⟨[D], [m], none, vals⟩ (.lam 0) 0 = l
  result : ∀ vals, Holds s.f T 11 vals → valsAt vals (.w 0) = padded s.f e → valsAt vals (.psi 0) = padded s.f ψ →
    valsAt vals (.lam 0) = padded s.f l → (c.circ.result s (c.shape .none s 1 D) m vals 0).isSome = true
variable {c : Ctx K A ℕ} {s : Sid ℕ A} {D : Stmts ℕ A} {T : ℕ → List A}
theorem PreSteps.preVal_eq (h : PreSteps c s D T) : ∀ k < 11, preVal c s D k = padded s.f (T k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rw [preVal, h.vals k hk _ fun j hj => ?_]
    have := readsTo_le k
    rw [valsAt_chain k j (by omega), ih j (by omega) (by omega)]
theorem PreSteps.holds (h : PreSteps c s D T) {n : ℕ} (hn : n ≤ 11) : Holds s.f T n (chainPre c s D n) :=
  fun j hj => by rw [valsAt_chain n j hj, h.preVal_eq j (by omega)]
theorem PreSteps.trueOpen (h : PreSteps c s D T) :
    ∀ k < 11, ∀ xs, c.TrueOpen Faults.none s D [] none (.pre k) xs → xs = preVal c s D k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk xs ht
    cases ht with
    | @mk _ vals j _ h1 _ h3 h4 =>
      obtain ⟨rfl, e⟩ := Output.needsOn_spec (by simp [Step.needs]) h1
      rw [h.reads k hk] at e
      have hle := readsTo_le k
      obtain rfl := eq_chain (c := c) (s := s) (D := D) e fun i hi xs hx => ih i (by omega) (by omega) _ (h3 _ hx)
      rw [h4, h.preVal_eq k hk, ← h.vals k hk _ (h.holds (by omega))]
      rfl
theorem PreSteps.mulTrue (h : PreSteps c s D T) {k : ℕ} (hk : k < 11) {vals : List (Step × List A)}
    (hm : c.MulTrue s D (.pre k) vals) : vals = chainPre c s D (readsTo k) := by
  obtain ⟨-, e⟩ := Output.needsOn_spec (by simp [Step.needs]) hm.1
  rw [h.reads k hk] at e
  have hle := readsTo_le k
  exact eq_chain e fun i hi xs hx => h.trueOpen i (by omega) _ (hm.2.1 _ hx)
theorem needs_lamA {x : Proc ℕ A} {η : Shape} (msgOf : ℕ → Option ℕ) (hn : 0 < c.circ.nattempts s η) (hp : c.circ.npre s η = 11)
    (hV : ∀ k < 11, x.openedAt s (.pre k) = some (preVal c s D k))
    (hlive : c.circ.live s η (chainPre c s D 11) 0 = true)
    (hrp : c.circ.reads s η (.psi 0) = pres11 ++ [.w 0]) (hr : c.circ.reads s η (.lam 0) = pres11 ++ [.w 0, .psi 0])
    {wv pv : List A} (hw : x.openedAt s (.w 0) = some wv) (hpsi : x.openedAt s (.psi 0) = some pv)
    (hvoid : c.circ.voids s η (chainPre c s D 11 ++ [(.w 0, wv)]) 0 = false)
    (hacc : c.circ.accepts s η (chainPre c s D 11 ++ [(.w 0, wv), (.psi 0, pv)]) 0 = true) :
    c.needs Faults.none s η msgOf (x.openedAt s) (.lam 0) =
      some (1, pres11 ++ (pres11 ++ [.w 0, .psi 0]) ++ ((pres11 ++ [.w 0]) ++ (pres11 ++ [.w 0, .psi 0]))) := by
  obtain ⟨e1, L, e2⟩ := liveAttempts_oneA hn hp hV hlive
  have hL : 0 ∉ L := by
    have : (c.liveAttempts s η (Ctx.valuation (x.openedAt s))).Nodup := List.nodup_range.filter _
    rw [e2] at this
    exact (List.nodup_cons.1 this).1
  have vp : valsOn (Ctx.valuation (x.openedAt s)) (pres11 ++ [.w 0]) = chainPre c s D 11 ++ [(.w 0, wv)] := by
    rw [valsOn, List.map_append, ← valsOn, valsOn_presA hV]; simp [Ctx.valuation, hw]
  have vl : valsOn (Ctx.valuation (x.openedAt s)) (pres11 ++ [.w 0, .psi 0]) =
      chainPre c s D 11 ++ [(.w 0, wv), (.psi 0, pv)] := by
    rw [valsOn, List.map_append, ← valsOn, valsOn_presA hV]; simp [Ctx.valuation, hw, hpsi]
  have hvd : c.voided s η (Ctx.valuation (x.openedAt s)) 0 = false := by rw [Ctx.voided, hrp, vp, hvoid]
  have hac : c.accepted Faults.none s η (Ctx.valuation (x.openedAt s)) 0 = true := by
    simp [Ctx.accepted, hvd, hr, vl, hacc, Faults.none]
  have hpk : c.picked Faults.none s η (0 :: L) (Ctx.valuation (x.openedAt s)) 0 = true := by
    simp [Ctx.picked, hac, Faults.none]
  have hl : c.needList Faults.none s η (Ctx.valuation (x.openedAt s)) (.lam 0) =
      pres11 ++ (pres11 ++ [.w 0, .psi 0]) ++ ((pres11 ++ [.w 0]) ++ (pres11 ++ [.w 0, .psi 0])) := by
    have ht : c.testReads s η (Ctx.valuation (x.openedAt s)) 0 = (pres11 ++ [.w 0]) ++ (pres11 ++ [.w 0, .psi 0]) := by
      simp [Ctx.testReads, hvd, hrp, hr]
    have hwt : ((c.attemptSetAttempts (0 :: L) (c.attemptSetOf (0 :: L) 0)).filter fun r' => decide (r' ≤ 0)) = [0] := by
      rw [Ctx.attemptSetAttempts, List.filter_filter, List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.2]
      intro r hr' e
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.le_zero] at e
      exact hL (e.1 ▸ hr')
    clear vp vl hacc hvoid hac hpk hlive hV hw hpsi hn hp msgOf hvd
    simp only [Ctx.needList, Step.attemptNo, e1, e2, hr, Ctx.pickReads, hwt, Ctx.earlierReads]
    simp [ht, Ctx.attemptSetOf, Faults.none]
  have hs : c.servedBy Faults.none s η msgOf (Ctx.valuation (x.openedAt s)) (.lam 0) = some 1 := by
    simp [Ctx.servedBy, Step.attemptNo, e2, Ctx.runsAttempt, hpk, Ctx.attemptSetOf, Ctx.serves, Faults.none]
  simp only [Ctx.needs, hl, hs]
  rw [if_pos (by simpa [hw, hpsi] using all_presA hV)]
  rfl
theorem valsAt_skip11 {u : Step} (hu : ∀ j, u ≠ .pre j) (v : List (Step × List A)) :
    valsAt (chainPre c s D 11 ++ v) u = valsAt v u := by
  rw [valsAt, List.lookup_append, lookup_chain, if_neg (by rintro ⟨j, -, e⟩; exact hu j e)]
  rfl
theorem PreSteps.holds_append (h : PreSteps c s D T) (v : List (Step × List A)) : Holds s.f T 11 (chainPre c s D 11 ++ v) :=
  fun j hj => by
    rw [valsAt, List.lookup_append, lookup_chain, if_pos ⟨j, hj, rfl⟩, Option.some_or, Option.getD_some, h.holds le_rfl j hj]
theorem pre_chain (hP : PreSteps c s D T) {σ : State ℕ A} {pp : ℕ → ℕ} {x : ℕ → Proc ℕ A} {ks : ℕ → List (List A)}
    (h : Between c σ s D pp x ks) (hN : 4 ≤ c.I.N) (ht : s.t ≤ 4)
    (hcnt : (Ctx.counted Faults.none s 1 D).map (·.1) = [1, 2, 3, 4]) (hD : D.length = 4)
    (hf : ∀ j ∈ positions4, ∀ k < 11, Fresh (x j) s (.pre k)) :
    ∀ n ≤ 11, ∃ σ', Upto c Faults.none (1000 * n) σ σ' ∧ (c.NoLuck σ → c.NoLuck σ') ∧ σ'.procs.length = σ.procs.length ∧ ∃ Y : ℕ → List (Fact ℕ A),
      Between c σ' s D pp (fun j => addMem (Y j) (x j)) ks ∧
      (∀ j ∈ positions4, ∀ k < n, (addMem (Y j) (x j)).openedAt s (.pre k) = some (preVal c s D k)) ∧
      ∀ j ∈ positions4, ∀ z ∈ Y j, ∃ k < n, stepOfFact z = some (s, .pre k) := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨σ, .refl .., id, rfl, fun _ => [], by simpa only [addMem_nil] using h,
      fun _ _ _ hk => absurd hk (by omega), fun _ _ _ hz => absurd hz (by simp)⟩
  | succ n ih =>
    intro hn
    obtain ⟨σn, sn, Ln, ln, Yn, bn, on, yn⟩ := ih (by omega)
    have hle := readsTo_le n
    have fn : ∀ j ∈ positions4, Fresh (addMem (Yn j) (x j)) s (.pre n) := fun j hj =>
      (hf j hj n (by omega)).addMem fun z hz e => by
        obtain ⟨k, hk, e'⟩ := yn j hj z hz
        rw [e'] at e
        simp at e
        omega
    have hv : ∀ j ∈ positions4, (addMem (Yn j) (x j)).openedAll s (c.circ.reads s (c.shape Faults.none s 1 D) (.pre n)) =
        some (chainPre c s D (readsTo n)) := fun j hj => by
      rw [hP.reads n (by omega)]; exact openedAll_chain _ fun k hk => on j hj k (by omega)
    have hval := hP.vals n (by omega) _ (hP.holds (n := readsTo n) (by omega))
    have hne : trueVals c s ⟨[D], [], none, chainPre c s D (readsTo n)⟩ (.pre n) 0 ≠ [] := hval ▸ hP.ne n (by omega)
    have hk : n < c.circ.npre s (c.shape Faults.none s 1 D) := by rw [hP.npre]; omega
    have key : ∃ σ' , Upto c Faults.none 1000 σn σ' ∧ (c.NoLuck σn → c.NoLuck σ') ∧ σ'.procs.length = σn.procs.length ∧ ∃ Y : ℕ → List (Fact ℕ A),
        Between c σ' s D pp (fun j => addMem (Y j) (addMem (Yn j) (x j))) ks ∧
        (∀ j ∈ positions4, (addMem (Y j) (addMem (Yn j) (x j))).openedAt s (.pre n) =
          some (padded s.f (trueVals c s ⟨[D], [], none, chainPre c s D (readsTo n)⟩ (.pre n) 0))) ∧
        ∀ j ∈ positions4, ∀ z ∈ Y j, stepOfFact z = some (s, .pre n) := by
      by_cases h3 : n = 3
      · have hsh : c.shapeOn Faults.none s ⟨[D], [], none, chainPre c s D (readsTo n)⟩ = c.shape Faults.none s 1 D := rfl
        obtain ⟨σ', h1, L, Y, r, h4, h5, h6, -, -, hl, -⟩ := open_step_full
          (pub := ⟨[D], [], none, chainPre c s D (readsTo n)⟩) (st := .pre n) bn.four hN fn
          (fun j hj => gate_plain (bn.four.calm j hj) rfl rfl (hv j hj)
            (by rw [Ctx.hasStep_none, hsh]; simp [Ctx.steps, hk]) (hP.runs n (by omega) _))
          rfl ((hP.mode n).trans (if_pos h3)) (by simp) hne
        have hY := fun j hj z hz => (h6 j hj z hz).1
        exact ⟨σ', h1, L, hl, Y, ⟨bn.four.after r hY, fun j hj => fellBack_after (bn.fell j hj) (hY j hj),
          fun j hj l hl hlj vals' => (keyHere_after (hY j hj) _ _ _).trans (bn.keyed j hj l hl hlj vals')⟩,
          fun j hj => openedAt_after (fn j hj) (h4 j hj) (h5 j hj), hY⟩
      · obtain ⟨σ', s', L, Y, b', o', hY, -, -, hl, -⟩ := pre_step_full bn hN ht hcnt hD fn hv hk (hP.runs n (by omega) _)
          ((hP.mode n).trans (if_neg h3)) hne fun _ hm => hP.mulTrue (by omega) hm
        exact ⟨σ', s', L, hl, Y, b', o', hY⟩
    obtain ⟨σ', s', L', l', Y, b', o', hY⟩ := key
    refine ⟨σ', (sn.trans s').mono, L' ∘ Ln, l'.trans ln, fun j => Y j ++ Yn j, by simpa only [addMem_addMem] using b',
      fun j hj k hk => ?_, fun j hj z hz => ?_⟩
    · rw [← addMem_addMem]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · rw [openedAt_keep (hY j hj) (by simp; omega)]
        exact on j hj k hk
      · rw [o' j hj, hval, hP.preVal_eq k (by omega)]
    · rcases List.mem_append.1 hz with hz | hz
      · exact ⟨n, by omega, hY j hj z hz⟩
      · obtain ⟨k, hk, e⟩ := yn j hj z hz
        exact ⟨k, by omega, e⟩
set_option maxHeartbeats 800000 in
theorem late_used {m : ℕ} {e ψ l : List A} (hL : LateSteps c s D T m e ψ l) (hP : PreSteps c s D T) {σ : State ℕ A}
    {pp : ℕ → ℕ} {x : ℕ → Proc ℕ A} {ks : ℕ → List (List A)} (b0 : Between c σ s D pp x ks) (hN : 4 ≤ c.I.N)
    (hr : s.committee = r4) (hs : s.hd.kind = .sign) {key : A × A} (hkey : s.key = some key)
    (hcnt : (Ctx.counted Faults.none s 1 D).map (·.1) = [1, 2, 3, 4]) (hD : D.length = 4)
    (hd : ∀ j ∈ positions4, DealtAt c s D j (x j)) (hlog : ∀ j ∈ positions4, (x j).lg s = [.opn s, .deal s 1 D])
    (Q : Fact ℕ A → Prop) (q0 : ∀ j ∈ positions4, ∀ z ∈ (x j).mem, Q z)
    (q1 : ∀ z st, stepOfFact z = some (s, st) → (∃ k, st = .pre k) ∨ st ∈ [Step.w 0, .psi 0, .lam 0] → Q z)
    (q2 : Q (.ok (.msg key m))) (q3 : ∀ z, EchoFact s (.msg s 1 m) z → Q z) (q4 : ∀ j z, Q (.result s j z)) :
    ∃ (τ : State ℕ A) (y : ℕ → Proc ℕ A), Upto c Faults.none 20000 σ τ ∧ (c.NoLuck σ → c.NoLuck τ) ∧ τ.procs.length = σ.procs.length ∧
      (∀ j ∈ positions4, τ.running (pp j) = some (y j)) ∧ (∀ j ∈ positions4, ∀ z ∈ (y j).mem, Q z) ∧
      (y 1).party = (x 1).party ∧ Has0 τ (.held (.msg s 1 m)) ∧
      Has0 τ (.used s (.w 0) 1 ⟨[D], [m], none, chainPre c s D 11 ++ chainPre c s D 11⟩) ∧ ∃ z, .result s 1 z ∈ (y 1).mem := by
  have ht3 : s.t = 3 := by simp [Sid.t, hr, r4]
  obtain ⟨σ1, s1, L1, l1, Y, b1, o1, y1⟩ := pre_chain hP b0 hN (by omega) hcnt hD (fun j hj k _ => (hd j hj).fresh s _) 11 le_rfl
  obtain ⟨σ2, s2, L2, l2, F2⟩ := approve_len b1.four key m
  obtain ⟨σ3, Z, s3, L3, l3, F3, z3⟩ := msg_phase_len (m := m) F2 hr hs hkey hL.attemptSets
    (fun j hj => by
      show ((x j).lg s).decision s (.msg 1) = none
      rw [hlog j hj]
      simp [Log.decision, Entry.dec])
    (fun j hj z hz => by
      rcases mem_layers hz with hz | hz
      · rw [List.mem_singleton.1 hz]; trivial
      rcases mem_layers hz with hz | hz
      · obtain ⟨k, -, e⟩ := y1 j hj z hz
        exact dealOnly_of_step e
      · exact dealOnly_of_dealFact ((hd j hj).facts z hz))
    (fun j _ => by simp [has_addMem])
  set x1 := fun j => addMem (Y j) (x j) with hx1
  set x3 := fun j => addMem (Z j) (readProc (addMem [.ok (.msg key m)] (x1 j)) s.hd.sequencer (.msg s 1 m)) with hx3
  have hZ : ∀ j ∈ positions4, ∀ z ∈ Z j, stepOfFact z = none := fun j hj z hz => by
    rcases (z3 j hj).1 z hz with rfl | rfl | ⟨l, rfl | rfl | rfl⟩ <;> rfl
  have o3 : ∀ j ∈ positions4, ∀ k < 11, (x3 j).openedAt s (.pre k) = some (preVal c s D k) := fun j hj k hk => by
    rw [hx3, openedAt_quiet (hZ j hj)]
    exact (openedAt_quiet (y := x1 j) (ys := [.ok (.msg key m)]) (by simp [stepOfFact]) _).trans (o1 j hj k hk)
  have f3 : ∀ j ∈ positions4, ∀ st : Step, st.attemptNo ≠ none → Fresh (x3 j) s st := fun j hj st hst z hz e => by
    rcases mem_layers hz with hz | hz
    · rw [hZ j hj z hz] at e; cases e
    rcases mem_layers (y := x1 j) hz with hz | hz
    · rw [List.mem_singleton.1 hz] at e; cases e
    rcases mem_layers hz with hz | hz
    · obtain ⟨k, -, e'⟩ := y1 j hj z hz
      rw [e'] at e
      obtain rfl := (Prod.mk.inj (Option.some.inj e)).2
      exact hst rfl
    · exact (hd j hj).fresh s st z hz e
  have Q3 : ∀ j ∈ positions4, ∀ z ∈ (x3 j).mem, Q z := fun j hj z hz => by
    rcases mem_layers hz with hz | hz
    · exact q3 z ((z3 j hj).1 z hz)
    rcases mem_layers (y := x1 j) hz with hz | hz
    · rw [List.mem_singleton.1 hz]; exact q2
    rcases mem_layers hz with hz | hz
    · obtain ⟨k, -, e'⟩ := y1 j hj z hz
      exact q1 z _ e' (.inl ⟨k, rfl⟩)
    · exact q0 j hj z hz
  have hall : ∀ {y : Proc ℕ A}, (∀ k < 11, y.openedAt s (.pre k) = some (preVal c s D k)) →
      y.openedAll s pres11 = some (chainPre c s D 11) := fun hy => openedAll_chain 11 hy
  have hlive := (hL.live _ (hP.holds le_rfl)).1
  have hstep : ∀ st ∈ [Step.w 0, .psi 0, .lam 0], ∀ vals, c.hasStep Faults.none s ⟨[D], [m], none, vals⟩ st = true :=
    fun st hst vals => by
      rw [Ctx.hasStep_none, show c.shapeOn Faults.none s ⟨[D], [m], none, vals⟩ = c.shape Faults.none s 1 D from rfl]
      refine decide_eq_true (.inl (List.mem_append_right _ ?_))
      rw [hs]
      exact List.mem_flatMap.2 ⟨0, List.mem_range.2 hL.attempts, hst⟩
  set vw := chainPre c s D 11 ++ chainPre c s D 11 with hvw
  have aw : Holds s.f T 11 vw := hP.holds_append _
  obtain ⟨σ4, s4, L4, W, r4', w1, w2, w3, w4, -, l4, -⟩ := show_step_len (pub := ⟨[D], [m], none, vw⟩) (st := .w 0) F3 hN
    (fun j hj => f3 j hj _ (by simp [Step.attemptNo]))
    (fun j hj => gate_msg (F3.calm j hj) rfl (needs_wA _ hL.attempts hP.npre (o3 j hj) hlive hL.readsW)
      (openedAll_append (hall (o3 j hj)) (hall (o3 j hj))) (z3 j hj).2 (hstep _ (by simp) _)
      ((hL.live _ aw).2 _ (by simp)))
    rfl rfl (by rw [hL.w _ aw]; exact hL.ne.1)
  have hW : ∀ j ∈ positions4, ∀ z ∈ W j, stepOfFact z = some (s, .w 0) := fun j hj z hz => (w3 j hj z hz).1
  have F4 := F3.after r4' hW
  set x4 := fun j => addMem (W j) (x3 j) with hx4
  have o4 : ∀ j ∈ positions4, ∀ k < 11, (x4 j).openedAt s (.pre k) = some (preVal c s D k) := fun j hj k hk =>
    (openedAt_keep (hW j hj) (by simp)).trans (o3 j hj k hk)
  have ow : ∀ j ∈ positions4, (x4 j).openedAt s (.w 0) = some (padded s.f e) := fun j hj => by
    rw [← hL.w _ aw]; exact openedAt_after (f3 j hj _ (by simp [Step.attemptNo])) (w1 j hj) (w2 j hj)
  have hvoid : c.circ.voids s (c.shape .none s 1 D) (chainPre c s D 11 ++ [(.w 0, padded s.f e)]) 0 = false :=
    hL.voids _ (by rw [valsAt_skip11 (by simp)]; simp [valsAt])
  set vp := chainPre c s D 11 ++ (chainPre c s D 11 ++ [(.w 0, padded s.f e)]) with hvp
  have ap : Holds s.f T 11 vp := hP.holds_append _
  have wp : valsAt vp (.w 0) = padded s.f e := by rw [hvp, valsAt_skip11 (by simp), valsAt_skip11 (by simp)]; simp [valsAt]
  have f4 : ∀ j ∈ positions4, Fresh (x4 j) s (.psi 0) := fun j hj =>
    fresh_after (f3 j hj _ (by simp [Step.attemptNo])) (hW j hj) (by simp)
  obtain ⟨σ5, s5, L5, V, r5, v1, v2, v3, -, -, l5, -⟩ := open_step_full (pub := ⟨[D], [m], none, vp⟩)
    (st := .psi 0) F4 hN f4
    (fun j hj => gate_msg (F4.calm j hj) rfl
      (needs_psiA _ hL.attempts hP.npre (o4 j hj) hlive hL.readsPsi (ow j hj) hvoid)
      (openedAll_append (hall (o4 j hj)) (openedAll_append (hall (o4 j hj)) (by simp [Proc.openedAll, ow j hj])))
      ((heldDec_after (hW j hj) _).trans (z3 j hj).2) (hstep _ (by simp) _) ((hL.live _ ap).2 _ (by simp)))
    rfl rfl (by simp) (by rw [hL.psi _ ap wp]; exact hL.ne.2.1)
  have hV : ∀ j ∈ positions4, ∀ z ∈ V j, stepOfFact z = some (s, .psi 0) := fun j hj z hz => (v3 j hj z hz).1
  have F5 := F4.after r5 hV
  set x5 := fun j => addMem (V j) (x4 j) with hx5
  have o5 : ∀ j ∈ positions4, ∀ k < 11, (x5 j).openedAt s (.pre k) = some (preVal c s D k) := fun j hj k hk =>
    (openedAt_keep (hV j hj) (by simp)).trans (o4 j hj k hk)
  have ow5 : ∀ j ∈ positions4, (x5 j).openedAt s (.w 0) = some (padded s.f e) := fun j hj =>
    (openedAt_keep (hV j hj) (by simp)).trans (ow j hj)
  have op5 : ∀ j ∈ positions4, (x5 j).openedAt s (.psi 0) = some (padded s.f ψ) := fun j hj => by
    rw [← hL.psi _ ap wp]; exact openedAt_after (f4 j hj) (v1 j hj) (v2 j hj)
  set two : List (Step × List A) := [(.w 0, padded s.f e), (.psi 0, padded s.f ψ)] with htwo
  set vl := chainPre c s D 11 ++ (chainPre c s D 11 ++ two) ++ ((chainPre c s D 11 ++ [(.w 0, padded s.f e)]) ++
    (chainPre c s D 11 ++ two)) with hvl
  have al : Holds s.f T 11 vl := by rw [hvl, List.append_assoc]; exact hP.holds_append _
  have wl : valsAt vl (.w 0) = padded s.f e ∧ valsAt vl (.psi 0) = padded s.f ψ := by
    rw [hvl, List.append_assoc, List.append_assoc, valsAt_skip11 (by simp), valsAt_skip11 (by simp),
      valsAt_skip11 (u := .psi 0) (by simp), valsAt_skip11 (u := .psi 0) (by simp)]
    exact ⟨rfl, rfl⟩
  have hacc := (hL.accepts (chainPre c s D 11 ++ two) (hP.holds_append _) (by rw [valsAt_skip11 (by simp)]; rfl)
    (by rw [valsAt_skip11 (by simp)]; rfl)).1
  have hlam := (hL.accepts vl al wl.1 wl.2).2
  have f5 : ∀ j ∈ positions4, Fresh (x5 j) s (.lam 0) := fun j hj => fresh_after (fresh_after
    (f3 j hj _ (by simp [Step.attemptNo])) (hW j hj) (by simp)) (hV j hj) (by simp)
  have t5 : ∀ j ∈ positions4, (x5 j).openedAll s [.w 0, .psi 0] = some two := fun j hj => by
    simp [Proc.openedAll, ow5 j hj, op5 j hj, htwo]
  obtain ⟨σ6, s6, L6, U, r6, u1, u2, u3, -, -, l6, u4⟩ := show_step_len (pub := ⟨[D], [m], none, vl⟩) (st := .lam 0) F5 hN f5
    (fun j hj => gate_msg (F5.calm j hj) rfl
      (needs_lamA _ hL.attempts hP.npre (o5 j hj) hlive hL.readsPsi hL.readsLam (ow5 j hj) (op5 j hj) hvoid hacc)
      (openedAll_append (openedAll_append (hall (o5 j hj)) (openedAll_append (hall (o5 j hj)) (t5 j hj)))
        (openedAll_append (openedAll_append (hall (o5 j hj)) (by simp [Proc.openedAll, ow5 j hj]))
          (openedAll_append (hall (o5 j hj)) (t5 j hj))))
      ((heldDec_after (hV j hj) _).trans ((heldDec_after (hW j hj) _).trans (z3 j hj).2)) (hstep _ (by simp) _)
      ((hL.live _ al).2 _ (by simp)))
    rfl rfl (by rw [hlam]; exact hL.ne.2.2)
  have hU : ∀ j ∈ positions4, ∀ z ∈ U j, stepOfFact z = some (s, .lam 0) := fun j hj z hz => (u3 j hj z hz).1
  have F6 := F5.after r6 hU
  set x6 := fun j => addMem (U j) (x5 j) with hx6
  have Q6 : ∀ j ∈ positions4, ∀ z ∈ (x6 j).mem, Q z := fun j hj z hz => by
    rcases mem_layers hz with hz | hz
    · exact q1 z _ (hU j hj z hz) (.inr (by simp))
    rcases mem_layers hz with hz | hz
    · exact q1 z _ (hV j hj z hz) (.inr (by simp))
    rcases mem_layers hz with hz | hz
    · exact q1 z _ (hW j hj z hz) (.inr (by simp))
    · exact Q3 j hj z hz
  have one : (1 : ℕ) ∈ positions4 := by decide
  have ol : (x6 1).openedAt s (.lam 0) = some (padded s.f l) := by
    rw [← hlam]; exact openedAt_after (f5 1 one) (u1 1 one) (u2 1 one)
  obtain ⟨sg, hsg⟩ : ∃ sg, c.attemptResult s (c.shape .none s 1 D) m (valsAt ((.lam 0, padded s.f l) :: vl)) 0 = some sg := by
    have skip : ∀ u, u ≠ Step.lam 0 → valsAt ((Step.lam 0, padded s.f l) :: vl) u = valsAt vl u := fun u hu => by
      have : (u == Step.lam 0) = false := by simpa using hu
      simp only [valsAt, List.lookup_cons, this]
    rw [Ctx.attemptResult, hL.readsLam]
    refine Option.isSome_iff_exists.1 (hL.result _ (fun j hj => ?_) ?_ ?_ ?_)
    · rw [valsAt_valsOn _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (show Step.pre j ∈ pres11 from List.mem_map_of_mem (List.mem_range.2 hj)))),
        skip _ (by simp), al j hj]
    · rw [valsAt_valsOn _ (by simp), skip _ (by simp), wl.1]
    · rw [valsAt_valsOn _ (by simp), skip _ (by simp), wl.2]
    · rw [valsAt_valsOn _ List.mem_cons_self]; simp [valsAt]
  obtain ⟨sh, hl⟩ := (F6.calm 1 one).live
  have hact : c.act .none (c.auth σ6) (x6 1) (.attempts (.result s 0)) = some { facts := [.result s 1 sg] } := by
    have h1 : (x6 1).startedOn s (.lam 0) 1 = some ⟨[D], [m], none, vl⟩ := u4 1 one
    have h2 : c.shapeOn Faults.none s ⟨[D], [m], none, vl⟩ = c.shape Faults.none s 1 D := rfl
    simp only [Ctx.act, Ctx.actAttempt, Ctx.actResult, Ctx.outcome, hl, h1, ol, Option.bind_some, Pub.msg,
      List.getLast?_singleton, Option.map_some, h2, hsg, List.length_singleton]
  refine ⟨σ6.add (pp 1) (x6 1) { facts := [.result s 1 sg] },
    fun j => if j = 1 then addMem [.result s 1 sg] (x6 1) else x6 j,
    (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (Upto.act (step_loc (r6 1 one) hact)))))))).mono,
    fun hL => noLuck_add (r6 1 one) (L6 (L5 (L4 (L3 (L2 (L1 hL)))))) (by simp [loud]),
    by simp only [State.add, List.length_set]; omega, fun j hj => ?_, fun j hj z hz => ?_, rfl,
    Has0.after (s4.trans (s5.trans (s6.trans (Upto.act (step_loc (r6 1 one) hact))))).steps ⟨_,
      List.mem_of_getElem? (Basic.running_some.1 (F3.run 1 one)).1, by
        have := (F3.calm 1 one).party
        rw [Sid.party, hr] at this
        exact (Option.some.inj this).symm, (Basic.heldDec_some (z3 1 one).2).1⟩,
    Has0.after (s5.trans (s6.trans (Upto.act (step_loc (r6 1 one) hact)))).steps ⟨_,
      List.mem_of_getElem? (Basic.running_some.1 (F4.run 1 one)).1, by
        have := (F4.calm 1 one).party
        rw [Sid.party, hr] at this
        exact (Option.some.inj this).symm, List.mem_append_left _ (w4 1 one)⟩, sg, by simp [addMem]⟩
  · by_cases e : j = 1
    · subst e; exact running_add_self (r6 1 one)
    · simp only [if_neg e]
      rw [running_add_other fun h => e (F6.inj j hj 1 one h)]
      exact r6 j hj
  · by_cases e : j = 1
    · subst e
      rcases mem_layers hz with hz | hz
      · rw [List.mem_singleton.1 hz]; exact q4 _ _
      · exact Q6 1 one z hz
    · simp only [if_neg e] at hz
      exact Q6 j hj z hz
end Gyre.Async.JoinRun.Kg.Long

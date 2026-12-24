-- Counterpart under static corruption: `MoulinHelped.Proof.Programs.BatchTop`.
import MoulinHelped.Adaptive.Static.Proof.AlgSeats
import MoulinHelped.Adaptive.Static.Proof.Fast.EngProgSpare
import MoulinHelped.Adaptive.Static.Proof.Programs.Batch
import MoulinHelped.Adaptive.Static.Proof.Programs.LawBTop
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
namespace Prog
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup}

theorem pmf_bind_eq {α β : Type} (p : PMF α) (f : α → PMF β) : p >>= f = p.bind f := rfl
theorem pmf_pure_eq {α : Type} (a : α) : (pure a : PMF α) = PMF.pure a := rfl
def lawFirst (r : Row) (told : ℕ → Prop) : PMF (Output → ℕ → Moulin.Fp) := do
  let m ← nth <$> unif (Fin 2816 → Moulin.Fp); let z ← each 8 fun _ => unif (Block × (Fin 4 → Coin × Moulin.Fp))
  pure (batchFirst r told m z)
def lawGuarded (r : Row) (told : ℕ → Prop) (n : ℕ) : PMF (Output → ℕ → Moulin.Fp) :=
  (lawFirst r told).bind fun φ => (unif (Fin n → Moulin.Fp)).map fun g => withSpare n (nth g) φ
def redrawTail (w : World G) (a : PrepRun G) (κ : PrepResult G) (h : Party G) (told : ℕ → Option (ℕ → Moulin.Fp)) (φ : Output → ℕ → Moulin.Fp) :
    PMF OutputShares := do
  let u ← unif Spare; let δ ← each 32 fun _ => a.transcript.task.summed
  pure fun x k => (φ x k, match x with
    | .nonce τ => if (told τ).isSome then w.mq Task.plan a κ h τ (φ (.nonce τ)) (nth δ τ) k else 0
    | x => a.transcript.task.spare u x k)
def idealAt (w : World G) (a : PrepRun G) (κ : PrepResult G) (h : Party G) (φ : Output → ℕ → Moulin.Fp) (δ : Fin 32 → Pair) (y : Vals) : OutputShares
  | .macKeys => y
  | .nonce τ => fun k => (φ (.nonce τ) k, if (κ.revealed τ).isSome then w.mq Task.plan a κ h τ (φ (.nonce τ)) (nth δ τ) k else 0)
  | .tagTest => 0
  | x => ofP (φ x)

theorem redraw_batch {w : World G} {a : PrepRun G} {κ : PrepResult G} {S : Finset (Party G)} {key : KeyInfo} {K : ℕ} {T} {h : Party G}
    {out : Outputs Affine} {seen : List OpenedRelation} {γ : List (Broadcast G)} (hT : a.transcript.task = .batch S key ⟨K, 0, 0, T⟩)
    (htr : (Task.plan a.transcript.task).trace a.transcript = some (out, seen, γ)) (hmin : (a.transcript.task.holders \ G.corrupt).min = some h) :
    w.redraw Task.plan a κ = ((given (unif Fresh) fun x => Met (w.merge Task.plan a.transcript x) seen).map
      fun x n k => read (w.merge Task.plan a.transcript x) (out.shared n k)).bind (redrawTail w a κ h out.revealed) := by
  have hnew : a.transcript.task.receivers = ∅ := by rw [hT]; rfl
  have hk : a.transcript.task.slots = 0 := by rw [hT]; rfl
  unfold World.redraw
  simp only [hk, hnew, ne_eq, not_true_eq_false, if_false, htr, hmin]
  rw [PMF.bind_map]
  refine congrArg _ (funext fun x => ?_)
  unfold redrawTail
  refine congrArg _ (funext fun u => congrArg _ (funext fun δ => congrArg _ (funext fun n => funext fun k => ?_)))
  cases n <;> rfl
theorem ideal_parts {w : World G} {a : PrepRun G} {κ : PrepResult G} {S : Finset (Party G)} {key : KeyInfo} {K : Size} {h : Party G}
    (hT : a.transcript.task = .batch S key K) (hmin : (a.transcript.task.holders \ G.corrupt).min = some h) :
    w.ideal a κ = (lawFirst a.transcript.task.row fun τ => (κ.revealed τ).isSome).bind fun φ => (each 32 fun _ => a.transcript.task.summed).bind fun δ =>
      (unif Guards).bind fun y => PMF.pure (idealAt w a κ h φ δ (cut a.transcript.task.macCount (nth y))) := by
  unfold World.ideal World.idealOn
  simp only [hmin]
  rw [hT]
  simp only [lawFirst, pmf_bind_eq, pmf_pure_eq, PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun m => congrArg _ (funext fun z => congrArg _ (funext fun δ => congrArg _ (funext fun y =>
    congrArg _ (funext fun n => funext fun k => ?_)))))
  cases n with
  | nonce τ =>
    by_cases ht : (κ.revealed τ).isSome = true
    · simp only [idealAt, batchFirst, ht, if_true]
    · simp only [idealAt, batchFirst, ht]
      rfl
  | cross τ =>
    by_cases ht : (κ.revealed τ).isSome = true
    · simp only [idealAt, batchFirst, ht, if_true, ofP]
    · simp only [idealAt, batchFirst, ht]
      rfl
  | noise τ =>
    by_cases ht : (κ.revealed τ).isSome = true
    · simp only [idealAt, batchFirst, ht, if_true, ofP]
      cases k <;> rfl
    · simp only [idealAt, batchFirst, ht]
      rfl
  | _ => rfl
theorem ideal_batch {w : World G} {a : PrepRun G} {κ : PrepResult G} {S : Finset (Party G)} {key : KeyInfo} {K : Size} {h : Party G}
    (hT : a.transcript.task = .batch S key K) (hmin : (a.transcript.task.holders \ G.corrupt).min = some h) (h0 : a.transcript.task.attempts ≠ 0) (h32 : a.transcript.task.attempts ≤ 32) :
    w.ideal a κ = (lawGuarded a.transcript.task.row (fun τ => (κ.revealed τ).isSome) a.transcript.task.macCount.1).bind (redrawTail w a κ h κ.revealed) := by
  rw [ideal_parts hT hmin]
  refine Up.ext_mean fun g => ?_
  simp only [lawGuarded, redrawTail, Up.mean_bind, Up.mean_bind', Up.mean_map, Up.mean_pure, Up.mean_pure']
  refine congrArg _ (funext fun φ => ?_)
  have one (δ) := guards_split (n := a.transcript.task.macCount) (by unfold Task.macCount; omega) fun y => g (idealAt w a κ h φ δ y)
  rw [Up.mean_congr _ fun δ _ => one δ, Up.mean_comm]
  refine congrArg _ (funext fun x => ?_)
  rw [Up.mean_comm]
  refine congrArg _ (funext fun u => congrArg _ (funext fun δ => congrArg g (funext fun n => funext fun k => ?_)))
  cases n with
  | macKeys =>
    refine Prod.ext ?_ (if_neg h0).symm
    show nth x k = below _ (nth x) k
    unfold below
    split_ifs with c
    exacts [rfl, dif_neg c]
  | tagTest => exact Prod.ext (Eq.symm (dif_neg (by omega))) (if_neg fun c => h0 c.1).symm
  | tieMask => exact Prod.ext rfl (if_neg fun c => h0 c.1).symm
  | _ => rfl
theorem lead_some (hG : G.Ok) (t : Task G) (ht : t.Ok) : ∃ h, (t.holders \ G.corrupt).min = some h :=
  Finset.min_of_nonempty (honest_holder hG ht)

theorem dataSub_le_below (n : Bool → ℕ) : dataSub n ≤ belowSub n := by
  refine Submodule.span_le.2 fun x hx => ?_
  rcases hx with hx | ⟨b, k, hk, rfl⟩
  · rw [Set.mem_singleton_iff.1 hx]; intro v v' _; rfl
  · intro v v' h; exact h b k hk
theorem support_given {α : Type} {p : PMF α} {E : α → Prop} (hne : ∃ x ∈ p.support, E x) {x : α}
    (hx : x ∈ (given p E).support) : E x := by
  unfold given at hx
  rw [dif_pos (by obtain ⟨x, h1, h2⟩ := hne; exact ⟨x, h2, h1⟩)] at hx
  exact ((PMF.mem_support_filter_iff _).1 hx).1
theorem map_congr_support {α β : Type} {p : PMF α} {f f' : α → β} (h : ∀ a ∈ p.support, f a = f' a) :
    p.map f = p.map f' := by
  ext b
  simp only [PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).2 ha]; simp
theorem read_cell' (v : Dealt) (b : Bool) (n : ℕ) : read v (cell b n) = v b n := rfl

theorem batch_walk (a : PrepRun G) {S : Finset (Party G)} {key : KeyInfo} {K : ℕ} {T} (hT : a.transcript.task = .batch S key ⟨K, 0, 0, T⟩) {out : Outputs Affine}
    {seen : List OpenedRelation} {γ : List (Broadcast G)} (htr : (Task.plan a.transcript.task).trace a.transcript = some (out, seen, γ)) :
    walk (batchProgram a.transcript.task.row (cell true) (signsOf (a.transcript.reply 3).sum) K (candidateOf a.transcript.task (a.transcript.reply 3)))
      (fun b => if b then 5632 * K + 2816 else 62716 * K)
      ((List.range (62716 * K)).map fun n => (([(cell false n, cell false n)], 0), ((a.transcript.reply 3).sum n).1))
      (a.transcript.past.reverse.drop 3) = some (out, seen, γ) := by
  have e : Task.plan a.transcript.task = ⟨62716 * K, 3981 * K, 6130 * K + 2816 + a.transcript.task.macCount.1, 5632 * K + a.transcript.task.macCount.2, 72329 * K,
      5632 * K + 2816, fun e live => batchProgram a.transcript.task.row (cell true) e K live⟩ := by rw [hT]; rfl
  rw [e] at htr
  unfold Plan.trace at htr
  split_ifs at htr with h3
  exact htr
theorem met_squares_n (N : ℕ) (y : Vals) (v : Dealt) :
    Met v ((List.range N).map fun n => (([(cell false n, cell false n)], (0 : Affine)), (y n).1)) ↔
      ∀ n < N, v false n * v false n = (y n).1 := by
  simp only [Met, List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, onPoints,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, read_cell']
  exact forall₂_congr fun n _ => by rw [show read v 0 = 0 from rfl, add_zero]
theorem batch_sign_pm {y : Vals} {v : Dealt} {n : ℕ} (hy : (y n).1 ≠ 0) (ha : v false n * v false n = (y n).1) :
    progSignAt y v n = 1 ∨ progSignAt y v n = -1 := by
  have hs := (Up.root_spec (v false n)).2
  rw [ha] at hs
  have hr : sqrtLow (y n).1 ≠ 0 := fun h => hy (by rw [← hs, h, zero_mul])
  have key : (sqrtLow (y n).1 - v false n) * (sqrtLow (y n).1 + v false n) = 0 := by linear_combination hs - ha
  show (sqrtLow (y n).1)⁻¹ * v false n = 1 ∨ (sqrtLow (y n).1)⁻¹ * v false n = -1
  rcases mul_eq_zero.1 key with h | h
  · left; rw [← sub_eq_zero.1 h, inv_mul_cancel₀ hr]
  · right; rw [show v false n = -sqrtLow (y n).1 by linear_combination h, mul_neg, inv_mul_cancel₀ hr]
theorem blockOf_local {E E' : ℕ → Moulin.Fp} {b : ℕ} (h : ∀ n < 247808 * (b + 1), E n = E' n) : blockOf E b = blockOf E' b := by
  unfold blockOf
  refine Prod.ext (funext fun g => ?_) (funext fun g => Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · simp only; rw [h _ (by omega)]
  · simp only; rw [h _ (by omega)]
  · simp only; rw [h _ (by omega)]
theorem numAt_local {K : ℕ} {E E' : ℕ → Moulin.Fp} {i j n : ℕ} (h : ∀ l < n, E (61952 * K + 764 * i + (j + l)) = E' (61952 * K + 764 * i + (j + l))) :
    numAt K E i j n = numAt K E' i j n := by
  unfold numAt bitAt
  exact Finset.sum_congr rfl fun l hl => by rw [h l (Finset.mem_range.1 hl)]

theorem progSignAt_eq (y : Vals) (v : Dealt) (n : ℕ) : progSignAt y v n = (sqrtLow (y n).1)⁻¹ * v false n := rfl
theorem batch_local (K : ℕ) (live : ℕ → ℕ) (ys : List (List Moulin.Fp)) (y : Vals) {v v' : Dealt} (h4 : 4 ∣ K)
    (hl : ∀ i, live i < 2 * K) (hf : ∀ n < 62716 * K, v false n = v' false n)
    (hk : ∀ n < 5632 * K + 2816, v true n = v' true n) :
    (SqB K y v ↔ SqB K y v') ∧ (CondB K live ys (progSignAt y v) v ↔ CondB K live ys (progSignAt y v') v') ∧
      mOf K v = mOf K v' ∧ ∀ n < 62716 * K, progSignAt y v n = progSignAt y v' n := by
  have hs : ∀ n < 62716 * K, progSignAt y v n = progSignAt y v' n := fun n hn => by
    rw [progSignAt_eq, progSignAt_eq, hf n hn]
  obtain ⟨q, rfl⟩ := h4
  refine ⟨forall₂_congr fun n hn => by rw [hf n hn], ?_, ?_, hs⟩
  · unfold CondB
    refine and_congr (forall₂_congr fun b hb => forall₂_congr fun g hg => ?_) (forall₂_congr fun k hk' => ?_)
    · have hb' : b < q := by omega
      rw [blockOf_local (E := progSignAt y v) (E' := progSignAt y v') (b := b) fun n hn => hs n (by omega),
        hk _ (by have := hl (4 * b + g / 2816); omega)]
    · unfold gateVal
      rw [numAt_local fun l hl' => hs _ (by omega)]
  · funext k
    unfold mOf
    split_ifs with h
    · rw [hk _ (by omega)]
    · rfl
theorem selOf_mem {ys : List (List Moulin.Fp)} {i k : ℕ} (h : selOf ys i = some k) : k / 2 = i := by
  have := List.mem_of_find?_eq_some h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  omega
theorem elim_congr {γ : Type} (o : Option ℕ) {f f' : ℕ → γ} {z : γ} (h : ∀ k, o = some k → f k = f' k) :
    o.elim z f = o.elim z f' := by
  cases o with
  | none => rfl
  | some k => exact h k rfl
theorem gate_local {K : ℕ} (ys : List (List Moulin.Fp)) {E E' : ℕ → Moulin.Fp} (τ : ℕ)
    (hE : ∀ k, k / 2 = τ → ∀ l < 44, E (61952 * K + 764 * (k / 2) + (676 + 44 * (k % 2) + l)) =
      E' (61952 * K + 764 * (k / 2) + (676 + 44 * (k % 2) + l))) :
    (selOf ys τ).elim 0 (gateVal K E) = (selOf ys τ).elim 0 (gateVal K E') := by
  refine elim_congr (selOf ys τ) fun k hk => ?_
  unfold gateVal
  exact numAt_local fun l hl => hE k (selOf_mem hk) l hl
theorem zOf_local {K : ℕ} (ys : List (List Moulin.Fp)) {E E' : ℕ → Moulin.Fp} (h4 : 4 ∣ K) (hE : ∀ n < 62716 * K, E n = E' n)
    (j : Fin 8) (hj : j.val < K / 4) : zOf K ys E j = zOf K ys E' j := by
  obtain ⟨q, rfl⟩ := h4
  have hj' : j.val < q := by omega
  unfold zOf
  refine Prod.ext (blockOf_local fun n hn => hE n (by omega)) (funext fun i => Prod.ext ?_ ?_)
  · unfold coinOf
    refine Prod.ext (funext fun u => ?_) (funext fun l => ?_)
    · apply Fin.ext
      exact congrArg (· % 2 ^ 46) (numAt_local fun l hl => hE _ (by have := u.2; have := i.2; omega))
    · show isOne (E _) = isOne (E' _)
      rw [hE _ (by have := i.2; have := l.2; omega)]
  · exact congrArg (fun n : ℕ => (n : Moulin.Fp)) (gate_local ys (4 * j + i) (K := 4 * q) fun k hk l hl =>
      hE _ (by have := i.2; omega))

theorem batchFirst_local (r : Row) {K : ℕ} (ys : List (List Moulin.Fp)) (hK : K ≤ 32) (h4 : 4 ∣ K) {E E' : ℕ → Moulin.Fp}
    (hE : ∀ n < 62716 * K, E n = E' n) (m : ℕ → Moulin.Fp) :
    batchFirst r (toldOf K ys) m (zOf K ys E) = batchFirst r (toldOf K ys) m (zOf K ys E') := by
  have hz : ∀ τ, toldOf K ys τ → zOf K ys E (.ofNat 8 (τ / 4)) = zOf K ys E' (.ofNat 8 (τ / 4)) := fun τ ht =>
    zOf_local ys h4 hE _ (by have := ht.1; obtain ⟨q, rfl⟩ := h4; simp only [Fin.val_ofNat]; omega)
  funext x k
  cases x with
  | nonce τ =>
    by_cases ht : toldOf K ys τ
    · simp only [batchFirst, ht, if_true]; rw [hz τ ht]
    · simp only [batchFirst]; rw [if_neg ht, if_neg ht]
  | cross τ =>
    by_cases ht : toldOf K ys τ
    · simp only [batchFirst, ht, if_true]; rw [hz τ ht]
    · simp only [batchFirst]; rw [if_neg ht, if_neg ht]
  | noise τ =>
    by_cases ht : toldOf K ys τ
    · simp only [batchFirst, ht, if_true]; rw [hz τ ht]
    · simp only [batchFirst]; rw [if_neg ht, if_neg ht]
  | _ => rfl
theorem live_facts {G : Setup} (t : Task G) (r : Broadcast G) {K : ℕ} (hK0 : 0 < K) (hK : t.attempts = K)
    (hcard : #r.audited = K) (hsub : r.audited ⊆ range (2 * K)) (hk : t.slots = 0 := by rfl) :
    (∀ i, candidateOf t r i < 2 * K) ∧ (∀ i < K, candidateOf t r i ∉ r.audited) ∧ ∀ i < K, ∀ j < K, candidateOf t r i = candidateOf t r j → i = j := by
  set L := (List.range (2 * K)).filter (· ∉ r.audited) with hL
  have hlive : ∀ i, candidateOf t r i = L.getD i 0 := fun i => by unfold candidateOf; rw [Task.cands_plain hk, hK]
  have hnd : L.Nodup := (List.nodup_range).filter _
  have hlen : L.length = K := by
    rw [← List.toFinset_card_of_nodup hnd]
    have : L.toFinset = range (2 * K) \ r.audited := by
      ext x; simp [L, List.mem_toFinset, List.mem_range, Finset.mem_sdiff]
    rw [this, Finset.card_sdiff, Finset.inter_eq_left.2 hsub, Finset.card_range, hcard]; omega
  have hget : ∀ i (hi : i < K), candidateOf t r i = L[i]'(by rw [hlen]; exact hi) := fun i hi => by
    rw [hlive, List.getD_eq_getElem _ _ (by rw [hlen]; exact hi)]
  have hmem : ∀ i < K, candidateOf t r i ∈ L := fun i hi => by rw [hget i hi]; exact List.getElem_mem _
  refine ⟨fun i => ?_, fun i hi => ?_, fun i hi j hj e => ?_⟩
  · by_cases hi : i < K
    · exact List.mem_range.1 (List.mem_filter.1 (hmem i hi)).1
    · rw [hlive, List.getD_eq_default _ _ (by omega)]; omega
  · have := (List.mem_filter.1 (hmem i hi)).2
    simpa using this
  · rw [hget i hi, hget j hj] at e
    exact (hnd.getElem_inj_iff).1 e

theorem first_law_batch (hs : Solves) (hl : LawSolved) (hsem : SemBatch) (w : World G) (a : PrepRun G)
    {S : Finset (Party G)} {key : KeyInfo} {K : ℕ} {T} (hT : a.transcript.task = .batch S key ⟨K, 0, 0, T⟩) (hK4 : 4 ≤ K) (hK : K ≤ 32) (h4 : 4 ∣ K)
    {out : Outputs Affine} {seen : List OpenedRelation} {γ : List (Broadcast G)} (htr : (Task.plan a.transcript.task).trace a.transcript = some (out, seen, γ))
    (hsq : ∀ n < 62716 * K, ((a.transcript.reply 3).sum n).1 ≠ 0) (hcard : #(a.transcript.reply 3).audited = K)
    (hsub : (a.transcript.reply 3).audited ⊆ range (2 * K)) (hne : ∃ x, Met (w.merge Task.plan a.transcript x) seen) :
    (given (unif Fresh) fun x => Met (w.merge Task.plan a.transcript x) seen).map
      (fun x n k => read (w.merge Task.plan a.transcript x) (out.shared n k)) =
      lawGuarded a.transcript.task.row (fun τ => (out.revealed τ).isSome) (4 + 1284 * K) := by
  set r := a.transcript.task.row
  set y := (a.transcript.reply 3).sum
  set lv := candidateOf a.transcript.task (a.transcript.reply 3)
  set Fr := (Task.plan a.transcript.task).Free a.transcript
  set base : Dealt := fun b n => (w.dealt Task.plan a.transcript b n).1
  have htK : a.transcript.task.attempts = K := by rw [hT]; rfl
  obtain ⟨hl2, hnaud, hinj⟩ := live_facts a.transcript.task (a.transcript.reply 3) (by omega) htK hcard hsub (by rw [hT]; rfl)
  have hw := batch_walk a hT htr
  have hsh := shapeBatch r y K lv hK4 hK hl2
  obtain ⟨M, fill, hM, hdep, hoff, hmetM, ys, hsemS⟩ := hs _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
    (hsh.1.mono le_rfl le_rfl le_rfl le_rfl (fun _ => le_rfl) fun _ _ => trivial)
    (hsh.2.mono le_rfl le_rfl fun _ _ _ _ _ _ _ _ => trivial) (dataSub_le_below _)
  have hnot : ∀ b n, n < (if b then 5632 * K + 2816 else 62716 * K) → (b, n) ∉ M := fun b n hn hmem => by
    have := (hM _ hmem).1
    cases b <;> simp at hn this <;> omega
  have hFr : ∀ b n, Fr b n ↔ if b then n < 6130 * K + 2816 + (4 + 1284 * K) ∧ ¬ (n < 5632 * K ∧ n / 2816 ∈ (a.transcript.reply 3).audited)
      else n < 62716 * K + 3981 * K := fun b n => by
    simp only [Fr, Plan.Free, htK]; rw [hT]; rfl
  have hMF : ∀ z ∈ M, Fr z.1 z.2 ∧ z.2 < 2 ^ 22 := fun z hz => by
    have := hM z hz
    rcases z with ⟨b, k⟩
    rw [hFr]
    cases b <;> simp at this ⊢ <;> omega
  have hFsig : ∀ n < 62716 * K, Fr false n := fun n hn => by rw [hFr]; simp; omega
  have hFcx : ∀ i < K, ∀ g < 2816, Fr true (2816 * lv i + g) := fun i hi g hg => by
    rw [hFr]
    have h1 : lv i < 2 * K := hl2 i
    have h2 : (2816 * lv i + g) / 2816 = lv i := by omega
    simp only [if_true, h2]
    exact ⟨by omega, fun h => hnaud i hi h.2⟩
  have hFm : ∀ k < 2816, Fr true (5632 * K + k) := fun k hk => by rw [hFr]; simp; omega
  have key : ∀ x, (Met (fill (mergeWith Fr base x)) seen ↔ SqB K y (mergeWith Fr base x) ∧
      CondB K lv ys (progSignAt y (mergeWith Fr base x)) (mergeWith Fr base x)) ∧
      (Met (fill (mergeWith Fr base x)) seen → (fun n k => read (fill (mergeWith Fr base x)) (out.shared n k)) =
        withSpare (4 + 1284 * K) (spareOf (6130 * K + 2816) (4 + 1284 * K) (mergeWith Fr base x))
          (batchFirst r (toldOf K ys) (mOf K (mergeWith Fr base x)) (zOf K ys (progSignAt y (mergeWith Fr base x))))) ∧
      (Met (fill (mergeWith Fr base x)) seen → (∀ k < 2 * K, goodOf ys k = 0 ∨ goodOf ys k = 1) ∧
        ∀ τ, (out.revealed τ).isSome ↔ toldOf K ys τ) := by
    intro x
    obtain ⟨P, hL, hPiff⟩ := hsemS (mergeWith Fr base x) _ (hsem r y K lv (fill (mergeWith Fr base x)) hK4 hK h4 hl2)
    have hloc := batch_local K lv ys y (v := fill (mergeWith Fr base x)) (v' := mergeWith Fr base x) h4 hl2
      (fun n hn => hoff _ false n (hnot false n (by simpa using hn)))
      (fun n hn => hoff _ true n (hnot true n (by simpa using hn)))
    have hE : SqB K y (fill (mergeWith Fr base x)) → ∀ n < 62716 * K,
        progSignAt y (fill (mergeWith Fr base x)) n = 1 ∨ progSignAt y (fill (mergeWith Fr base x)) n = -1 :=
      fun h n hn => batch_sign_pm (hsq n hn) (h n hn)
    rw [hPiff, met_squares_n]
    refine ⟨⟨fun ⟨hS, hP⟩ => ⟨hloc.1.1 hS, hloc.2.1.1 (((hL (hE hS)).2.2.1).1 hP)⟩, fun ⟨hS, hC⟩ => ?_⟩,
      fun ⟨hS, hP⟩ => ?_, fun ⟨hS, _⟩ => ⟨(hL (hE hS)).1, (hL (hE hS)).2.1⟩⟩
    · have hS' := hloc.1.2 hS
      exact ⟨hS', ((hL (hE hS')).2.2.1).2 (hloc.2.1.2 hC)⟩
    · funext n k
      rw [(hL (hE hS)).2.2.2 hP n k, hloc.2.2.1, batchFirst_local r ys hK h4 hloc.2.2.2,
        spareOf_congr fun i _ => hoff _ true _ fun c => by have := (hM _ c).2; simp at this; omega]
  obtain ⟨x₀, hx₀⟩ := hne
  have hm₀ := ((hmetM _).1 hx₀).2
  have hne' : ∃ x, SqB K y (mergeWith Fr base x) ∧ CondB K lv ys (progSignAt y (mergeWith Fr base x)) (mergeWith Fr base x) :=
    ⟨x₀, (key x₀).1.1 hm₀⟩
  obtain ⟨hgood, htold⟩ := (key x₀).2.2 hm₀
  have hl' := hl Fr base M fill (fun v => Met v seen) (fun v n k => read v (out.shared n k)) hMF hdep hoff hmetM ⟨x₀, hx₀⟩
  change (given (unif Fresh) fun x => Met (mergeWith Fr base x) seen).map
    (fun x n k => read (mergeWith Fr base x) (out.shared n k)) = _
  rw [hl', show (fun x => Met (fill (mergeWith Fr base x)) seen) = fun x => SqB K y (mergeWith Fr base x) ∧
    CondB K lv ys (progSignAt y (mergeWith Fr base x)) (mergeWith Fr base x) from funext fun x => propext (key x).1]
  rw [map_congr_support (f' := fun x => withSpare (4 + 1284 * K) (spareOf (6130 * K + 2816) (4 + 1284 * K) (mergeWith Fr base x))
    (batchFirst r (toldOf K ys) (mOf K (mergeWith Fr base x)) (zOf K ys (progSignAt y (mergeWith Fr base x))))) fun x hx => (key x).2.1 ((key x).1.2
      (support_given (p := unif Fresh) (E := fun x => SqB K y (mergeWith Fr base x) ∧
        CondB K lv ys (progSignAt y (mergeWith Fr base x)) (mergeWith Fr base x))
        ⟨_, PMF.mem_support_uniformOfFintype _, hne'.choose_spec⟩ hx))]
  rw [law_spare (by omega) (fun i hi => by rw [hFr]; simp; omega) base (E := fun v => SqB K y v ∧ CondB K lv ys (progSignAt y v) v) hne'
    (fun v => batchFirst r (toldOf K ys) (mOf K v) (zOf K ys (progSignAt y v))) (fun v v' h => by
      have l := batch_local K lv ys y (v := v) (v' := v') h4 hl2 (fun n _ => h false n nofun) fun n hn => h true n (by omega)
      exact ⟨and_congr l.1 l.2.1, by rw [l.2.2.1, batchFirst_local r ys hK h4 l.2.2.2]⟩) (withSpare (4 + 1284 * K))]
  rw [lawBatch' r y K lv ys Fr base hK4 hK h4 (fun i _ => hl2 i) hinj hFsig hFcx hFm hgood hsq hne']
  have ht' : toldOf K ys = fun τ => (out.revealed τ).isSome = true := funext fun τ => propext (htold τ).symm
  rw [ht']
  rfl

theorem programsBatch_of (hs : Solves) (hl : LawSolved) (ht : Traced) (hsem : SemBatch) :
    ProgramsBatch := by
  intro G w hG hSeen c a κ hrun hfine hkept hsound hmatch hk
  obtain ⟨S, key, ⟨K, k, w', T⟩, hT⟩ : ∃ S key K, a.transcript.task = .batch S key K := by
    revert hmatch; cases a.transcript.task <;> simp
  have hOk := hfine.task.1
  rw [hT] at hOk
  obtain ⟨_, _, _, hK4, hK32, hK, hkw⟩ := hOk
  obtain rfl : k = 0 := by rw [hT] at hk; exact hk
  obtain rfl : w' = 0 := (hkw.resolve_right fun e => by omega).2
  have hnew : a.transcript.task.receivers = ∅ := by rw [hT]; rfl
  obtain ⟨⟨hsq, hcard, hsub⟩, out, seen, γ, htr, htold⟩ := ht G a.transcript.task a.party a.transcript κ rfl hk hnew ((hfine.kept κ).1 hkept)
  obtain ⟨h, hmin⟩ := lead_some hG a.transcript.task hfine.task.1
  have hmet : Met (fun b n => (w.dealt Task.plan a.transcript b n).1) seen := (hsound.1 hk hnew).2 (out, seen, γ) (Option.mem_def.2 htr)
  have hne : ∃ x, Met (w.merge Task.plan a.transcript x) seen := ⟨fun b i => (w.dealt Task.plan a.transcript b i).1, by
    have : w.merge Task.plan a.transcript (fun b i => (w.dealt Task.plan a.transcript b i).1) = fun b n => (w.dealt Task.plan a.transcript b n).1 := by
      funext b n
      unfold World.merge
      split_ifs with hf
      · have hn : n < 4194304 := by
          rw [hT] at hf
          cases b <;> simp [Plan.Free, Task.plan, Task.macCount, Task.attempts] at hf <;> omega
        simp only [nth]
        rw [dif_pos (by norm_num; omega)]
      · rfl
    rw [this]; exact hmet⟩
  have hlaw' : ((given (unif Fresh) fun x => Met (w.merge Task.plan a.transcript x) seen).map
      fun x n k => read (w.merge Task.plan a.transcript x) (out.shared n k)) =
      lawGuarded a.transcript.task.row (fun τ => (κ.revealed τ).isSome) (4 + 1284 * K) := by
    rw [← htold]
    refine first_law_batch hs hl hsem w a hT hK4 hK32 hK htr (fun n hn => (hsq n ?_).1) ?_ ?_ hne
    · rw [hT]; show n < 62716 * K; exact hn
    · rw [hcard, hT]; rfl
    · rw [hT] at hsub; exact hsub
  have htK : a.transcript.task.attempts = K := by rw [hT]; rfl
  rw [redraw_batch hT htr hmin, ideal_batch hT hmin (by omega) (by omega), hlaw', htold, Task.macCount, htK]
end Prog
end MoulinHelped.Adaptive

import Aggregate.Circuit.Proof.Fidelity.OpenGrp
import Aggregate.Circuit.Proof.Fidelity.WalkMach
import Aggregate.Inner.Proof.Opening.Alg
import Aggregate.Trees.Proof.CoreLin
open Aggregate.Iop.Fidelity.Opening Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fields

/-! # Rows, statement and ring switch in a circuit: the rows force the listing -/

open Finset hiding val
namespace Aggregate.Tree.Core
open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Inner Aggregate.Iop.Inner.Open
open Aggregate.Iop.Fidelity.Walk hiding rounds
open Aggregate.Iop.Fidelity.Top (Tied)
open Aggregate.Iop.Fields (K E4)
open Aggregate.More

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K} {lb : R → ℕ → R}

/-- The forms `s` hold the claim and the coins of the coordinates from `k` on. -/
def Above (φ : R →ₐ[K] E4) (σ : ℕ → K) (k : ℕ) (s : Lc R × List (Lc R)) (o : E4 × (ℕ → E4)) : Prop :=
  Walk.val φ σ s.1 = o.1 ∧ ∀ j < s.2.length, vals φ σ s.2 j = o.2 (k + j)

theorem Above.cons {k s o} (h : Above φ σ (k + 1) s o) {c r : Lc R} {v : E4} (hc : Walk.val φ σ c = v) :
    Above φ σ k (c, r :: s.2) (v, Function.update o.2 k (Walk.val φ σ r)) := ⟨hc, fun j hj => by
  cases j with
  | zero => simp
  | succ j =>
    rw [V.vals_cons_succ, h.2 j (by simpa using hj)]
    exact (congrArg _ (by omega)).trans (Function.update_of_ne (by omega) _ _).symm⟩

theorem plays_rows (tau : List (Lc R)) (τ : ℕ → E4) (P : Prop) : ∀ k (s : Lc R × List (Lc R)) st,
    Plays X σ (turnsT (fun a i => do Transcript.lift (flush X.O); rowRound X.O tau a i) (List.range k).reverse s)
      (More.rows τ k st) (rowSteps X φ k) (fun _ => P ∧ (∀ i < k, vals φ σ tau i = τ i) ∧ Above φ σ k s st)
      fun r o _ => P ∧ Above φ σ 0 r o ∧ r.2.length = k + s.2.length
  | 0, s, st => .ret fun _ _ h => ⟨h.1, h.2.2, by simp⟩
  | k + 1, s, st => by
    have two := V.two φ X
    have next (r : Lc R × List (Lc R)) o := (plays_rows tau τ P k r o).mono
      (pre' := fun _ => (P ∧ (∀ i < k, vals φ σ tau i = τ i) ∧ Above φ σ k r o) ∧ r.2.length = s.2.length + 1)
      (out' := fun r o _ => P ∧ Above φ σ 0 r o ∧ r.2.length = k + 1 + s.2.length) (fun _ _ h => h.1)
      fun _ _ _ _ _ h h' => ⟨h'.1, h'.2.1, by rw [h'.2.2, h.2]; omega⟩
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, turnsT, More.rows, rowSteps,
      rowRound]
    split_ifs
    · refine Plays.bind (t := send (E4 × E4) fun c => draw E4 fun r => ret
        (st.1 + r * (r + 1) * c.2 + (r + τ k) * c.1, Function.update st.2 k r)) (.lift spec_flush fun _ =>
        .read Transcript.steps fun c => .draw1 Transcript.steps fun r => Plays.last (bindM (V.mul φ _ _) fun _ => bindM spec_hintE fun _ =>
          bindM (V.assertGroup φ _ _ _) fun _ => pureM _) ?_) next
      rintro h1 _ - ⟨⟨⟨hP, ht, hs⟩, -⟩, -⟩ ⟨x, hx, n, -, -, ⟨-, hn⟩, rfl⟩
      refine ⟨⟨hP, fun i hi => ht i (by omega), hs.cons ?_⟩, rfl⟩
      simp [sum_range_succ, hx, V.val_compl φ h1, ht k (by omega), hs.1] at hn
      simp only [pair, ← V.vals_eq_pv]
      linear_combination -hn - st.1 * two
    · refine Plays.bind (t := send (E4 × E4 × E4) fun c => draw E4 fun r => ret
        (c.1 + r * (st.1 + c.2.1 + c.2.2) + r ^ 2 * c.2.1 + r ^ 3 * c.2.2, Function.update st.2 k r)) (.lift spec_flush
        fun _ => .read Transcript.steps fun c => .draw1 Transcript.steps fun r => Plays.last (bindM (V.mul φ _ _) fun _ =>
          bindM (V.mul φ _ _) fun _ => bindM (V.mul φ _ _) fun _ => pureM _) ?_) next
      rintro - _ - ⟨⟨⟨hP, ht, hs⟩, -⟩, -⟩ ⟨a, ha, b, hb, d, hd, rfl⟩
      refine ⟨⟨hP, fun i hi => ht i (by omega), hs.cons ?_⟩, rfl⟩
      simp [hd, hb, ha, hs.1, triple, ← V.vals_eq_pv]; ring

theorem spec_rowTest (tau x v : List (Lc R)) (a : Lc R) : Spec X σ (rowTest X.O tau x v a) fun _ =>
    wl (vals φ σ tau) (vals φ σ x) * (vals φ σ v 0 * vals φ σ v 1 + vals φ σ v 2) = Walk.val φ σ a :=
  (V.mul φ _ _).bind fun _ => (V.prodList φ _).bind fun _ => (V.mul φ _ _).bind fun _ => (V.mul φ _ _).bind fun _ =>
    (V.mul φ _ _).bind fun _ => (V.assertMul φ _ _ _).mono fun _ e h h5 h4 h3 h2 h1 => by
      simp [← h, h5, h4, h3, h2, h1, V.val_compl φ e, V.val_eq1 φ e, wl, eqPt, List.range_succ, prod_range_succ, mul_assoc]

theorem eqv_two (n : ℕ) (p : ℕ → E4) (j : ℕ) :
    eqv (n + 1) p (2 * j) = (1 + p 0) * eqv n (drop 1 p) j ∧ eqv (n + 1) p (2 * j + 1) = p 0 * eqv n (drop 1 p) j := by
  have a := Open.eqv_split 1 n p (l := 0) (by omega) j
  have b := Open.eqv_split 1 n p (l := 1) (by omega) j
  rw [add_comm 1 n, pow_one] at a b
  exact ⟨by simpa [eqv] using a, by simpa [eqv] using b⟩

theorem fold_ext (ts : List (Lc R)) (u : ℕ → E4) : ts.foldl (fun u t i =>
    u (2 * i) + Walk.val φ σ t * (u (2 * i) + u (2 * i + 1))) u 0 = Open.ext ts.length u (vals φ σ ts) := by
  induction ts generalizing u with
  | nil => simp [Open.ext, eqv]
  | cons t ts ih =>
    rw [List.foldl_cons, ih, Open.ext, Open.ext, List.length_cons, pow_succ', OpWord.sum_range_two_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [(eqv_two _ _ j).1, (eqv_two _ _ j).2, show drop 1 (vals φ σ (t :: ts)) = vals φ σ ts from
      funext fun i => by rw [drop, add_comm]; rfl, V.vals_cons_zero]; ring

theorem spec_block (H : Tied X φ lb) (wt ws : List (Lc R)) : Spec X σ (do
    let a ← seq (join X.O) (chunks 4 ws.length ws)
    dot X.O a (wt.take a.length)) fun c => ws.length ≤ 16 → Walk.val φ σ c =
      ∑ q ∈ range 4, (∑ p ∈ range 4, vals φ σ ws (4 * q + p) * Y ^ p) * vals φ σ wt q := by
  obtain ⟨hl, hc⟩ := chunks_spec (n := 4) (by omega) _ ws le_rfl
  refine (V.seqList φ [] _ _ (fun w => ∑ p ∈ range 4, vals φ σ w p * Y ^ p) fun w _ => (V.join φ w).mono
    fun _ _ h => h.2.2.trans (sum_congr rfl fun p hp => by rw [H.limb p (mem_range.1 hp)])).bind fun a =>
    (V.dot φ _ _).mono fun c _ h ha h16 => ?_
  rw [h.2, ha.1, ← sum_subset (range_subset_range.2 (show (chunks 4 ws.length ws).length ≤ 4 by omega)) fun q _ hq => by
    rw [sum_eq_zero fun p _ => by rw [V.vals_past φ (by have := mem_range.not.1 hq; omega), zero_mul], zero_mul]]
  refine sum_congr rfl fun q hq => ?_
  rw [ha.eq q (mem_range.1 hq), hc, V.vals_take, if_pos (mem_range.1 hq)]
  exact congrArg (· * _) (sum_congr rfl fun p hp => by rw [V.vals_take, if_pos (mem_range.1 hp), V.vals_drop])

theorem spec_stmtSum (H : Tied X φ lb) (S : More.System K E4) (hY : S.Y = Y) (hs : 4 ≤ S.ly.sl)
    (words tau : List (Lc R)) (t : E4) : Spec X σ (stmtSum X.O words tau) fun c =>
      (∀ i, vals φ σ words i = algebraMap K E4 (S.stmt.getD i 0)) → TabV φ σ tau (S.ly.sl - 1) (powers t) →
      Walk.val φ σ c = stClaim S t := by
  obtain ⟨hl, hc⟩ := chunks_spec (n := 16) (by omega) _ words le_rfl
  refine (V.mul φ _ _).bind fun h => (V.eachAt _ _ _ fun ws _ => spec_block H _ ws).bind fun v =>
    (spec_turns_val (vals φ σ) (fun u t i => u (2 * i) + Walk.val φ σ t * (u (2 * i) + u (2 * i + 1))) _ _ _ fun u t _ =>
      (V.eachTab φ _ _ _ fun _ _ => V.lerp φ _ _ _).mono fun w _ hw => funext fun i => ?_).bind fun u =>
    (spec_need _).bind fun _ => .pure fun h1 _ hu hv hh hw ht => ?_
  · rw [hw.at]
    split_ifs with hi
    · rfl
    · rw [V.vals_past φ (by omega), V.vals_past φ (by omega)]; simp
  obtain ⟨n, hn⟩ : ∃ n, S.ly.sl = n + 4 := ⟨_, (Nat.sub_add_cancel hs).symm⟩
  have ev (j) : vals φ σ v j = ∑ q ∈ range 4, (∑ p ∈ range 4, vals φ σ words (16 * j + (4 * q + p)) * Y ^ p) *
      vals φ σ [Fidelity.compl X.O (nth tau 2), add X.O (nth tau 0) h, nth tau 2, h] q := by
    by_cases hj : j < v.length
    · have e := hc j
      rw [List.getD_eq_getElem _ _ (hv.1 ▸ hj)] at e
      rw [V.vals_getElem φ hj, hv.2 j (hv.1 ▸ hj) hj (by rw [e]; simp), e]
      refine sum_congr rfl fun q hq => congrArg (· * _) (sum_congr rfl fun p hp => ?_)
      rw [V.vals_take, if_pos (by have := mem_range.1 hq; have := mem_range.1 hp; omega), V.vals_drop]
    · rw [V.vals_past φ (not_lt.1 hj), sum_eq_zero fun q _ => ?_]
      rw [sum_eq_zero fun p _ => by rw [V.vals_past φ (by have := hv.1; omega), zero_mul], zero_mul]
  rw [val_nth, hu, fold_ext, stClaim, List.length_drop, ht.1, hn, show n + 4 - 1 - 3 = n by omega,
    show n + 4 - 3 = n + 1 by omega, Open.ext, pow_succ', OpWord.sum_range_two_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [hn] at ht
  rw [(eqv_two _ _ j).1, (eqv_two _ _ j).2, ev, V.eqv_congr (q := drop 1 (drop 2 (powers t))) fun i hi => by
    rw [V.vals_drop, ht.eq (3 + i)]; exact congrArg _ (by omega)]
  simp only [val_nth, ht.eq 0, ht.eq 2] at hh
  simp only [← hw, show 8 * (2 * j) = 16 * j by omega, show 8 * (2 * j + 1) = 16 * j + 8 by omega, add_assoc]
  simp [sum_range_succ, More.low, hY, V.val_compl φ h1, ht.eq 0, ht.eq 2, hh, drop, powers]
  ring

theorem val_joined (H : Tied X φ lb) (l : List (Lc R)) (hl : l.length = 4) :
    Walk.val φ σ (joined X.O l) = ∑ p ∈ range 4, vals φ σ l p * Y ^ p := by
  rw [Walk.val, joined, ev_joinAt, ev_nil, zero_add, map_sum, List.length_map, hl]
  refine sum_congr rfl fun p hp => ?_
  rw [map_mul, zero_add, H.limb p (mem_range.1 hp), V.vals_getElem φ (hl ▸ mem_range.1 hp)]
  simp [at', hl, mem_range.1 hp, Walk.val]

theorem spec_stmtWeight (H : Tied X φ lb) {k : Kind} (S : More.System K E4) (L : Laid k S.ly) (hY : S.Y = Y)
    (hs : 4 ≤ k.sl) (tau p : List (Lc R)) (t : E4) : Spec X σ (stmtWeight X.O k tau p) fun c =>
      3 ≤ p.length → TabV φ σ tau (k.sl - 1) (powers t) → Walk.val φ σ c = stWeight S t (vals φ σ p) := by
  refine (V.eqTab φ _).bind fun e => (V.mul φ _ _).bind fun g => (V.prodList φ _).mono fun c h1 h hg he hp ht => ?_
  rw [List.length_take, min_eq_left hp] at he
  have ee i (hi : i < 8) : vals φ σ e i = eqv 3 (vals φ σ p) i :=
    (he.eq i hi).trans (V.eqv_congr (fun j hj => by rw [V.vals_take, if_pos hj]) i)
  have l8 : e.length = 8 := he.1
  rw [h, List.cons_append, List.map_cons, List.prod_cons, List.map_append, List.prod_append, stWeight, mul_assoc, L.eq]
  congr 1
  · rw [V.val_add, hg, val_joined H _ (by simp [l8]), val_joined H _ (by simp [l8]), val_nth, ht.eq 0]
    simp [sum_range_succ, More.low, hY, V.vals_take, ee, powers]; ring
  congr 1
  · rw [List.range'_eq_map_range, List.map_map, List.map_map, ← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
    exact prod_congr rfl fun i hi => by
      have : i < k.sl - 3 := mem_range.1 hi
      simp only [Function.comp, V.val_eq1 φ h1, val_nth, ht.eq (2 + i), drop, show 3 + i - 1 = 2 + i by omega]
  · rw [List.range'_eq_map_range, List.map_map, List.map_map, ← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
    exact prod_congr rfl fun i _ => by
      simp only [Function.comp, Nat.testBit_shiftRight, Layout.top, drop, apply_ite (Walk.val φ σ), V.val_compl φ h1, val_nth]

theorem spec_ringWeight (rho ch p : List (Lc R)) : Spec X σ (ringWeight X.O rho ch p) fun c =>
    ∀ n, 0 < n → rho.length = n → p.length = n →
      Walk.val φ σ c = Open.ringWeight n (vals φ σ ch 0, vals φ σ ch 1) (vals φ σ rho) (vals φ σ p) := by
  have two := V.two φ X
  have := V.charP φ X
  let n := (p.zip rho).length
  have split (f : List (Lc R)) : Spec X σ (do let q ← prod X.O f.dropLast; pure (Hx.prod q (f.getLastD []))) fun x =>
      ∀ i, 0 < n → TabV φ σ f n (vals φ σ f) → (∀ k < n, (vals φ σ f k + vals φ σ rho k) ^ 2 ^ i = 1 + vals φ σ p k) →
      φ (x.val σ) ^ 2 ^ i = eqPt n (fun b => vals φ σ rho b ^ 2 ^ i) (vals φ σ p) := by
    refine (V.prod φ _).bind fun q => .pure fun _ hq i h0 hl hf => ?_
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e : φ ((Hx.prod q (f.getLastD [])).val σ) = ∏ k ∈ range n, vals φ σ f k := by
      rw [Hx.val, map_mul, V.map_ev, V.map_ev, hq, vals_last, List.length_dropLast, hl.1, hm, prod_range_succ,
        List.dropLast_eq_take, hl.1, hm]
      exact congrArg (· * _) (prod_congr rfl fun k hk => by rw [V.vals_take, if_pos (by simpa using hk)])
    rw [e, ← prod_pow, eqPt]
    exact prod_congr rfl fun k hk => by
      have := hf k (mem_range.1 hk)
      rw [add_pow_char_pow] at this
      linear_combination this - vals φ σ rho k ^ 2 ^ i * two
  refine spec_scope ((V.eachAt _ (fun x (y : Lc R × Lc R) => Walk.val φ σ y.1 = 1 + Walk.val φ σ x.1 + Walk.val φ σ x.2 ∧
      Walk.val φ σ y.2 = (1 + Walk.val φ σ x.2) * Walk.val φ σ x.2) _ fun x _ => (V.fix φ _).bind fun _ => (spec_notMul φ _ _).bind
      fun _ => .pure fun e h h' => ⟨by simp [h', V.val_one φ e, add_assoc], h⟩).bind fun tab => (split _).bind fun x0 =>
    (spec_eachFold _ (fun d (s : List (Lc R) × List (Hx R)) => (tab.length = n ∧ ∀ k < n,
      vals φ σ (tab.map (·.2)) k = (1 + vals φ σ rho k) * vals φ σ rho k) → 0 < n → s.1.length = n ∧
      (∀ k < n, (vals φ σ s.1 k + vals φ σ rho k) ^ 2 ^ d.length = 1 + vals φ σ p k) ∧
      Terms φ σ (d.length + 1) n (vals φ σ rho) (vals φ σ p) s.2) _ _ fun d _ _ s _ =>
      (V.eachAt _ _ _ fun x _ => V.sqrtHint φ _).bind fun f => (split f).bind fun x => .pure fun _ hx hf h ht h0 => ?_).bind
    fun all => (V.horner φ _ _ _).mono fun c _ h ha h0 ht m hm hr hp => ?_)
  · obtain ⟨a, b, c⟩ := h ht h0
    have fl : f.length = n := by simp [hf.1, a, ht.1]
    have step : ∀ k < n, (vals φ σ f k + vals φ σ rho k) ^ 2 ^ (d.length + 1) = 1 + vals φ σ p k := fun k hk => by
      have e := (hf.2 k (by simp [a, ht.1, hk]) (fl ▸ hk)).1
      rw [V.val_add, List.getElem_zip, ← V.vals_getElem φ, ← V.vals_getElem φ, ← V.vals_getElem φ, ht.2 k hk] at e
      rw [pow_succ', pow_mul, ← b k hk, add_pow_char, e]; congr 1
      linear_combination (vals φ σ rho k ^ 2) * two
    rw [List.length_append]
    exact ⟨fl, step, c.snoc φ (hx _ h0 ⟨fl, fun _ _ => rfl⟩ step)⟩
  · obtain rfl : n = m := by simp [n, hr, hp]
    have at' k (hk : k < n) := ht.2 k hk (ht.1 ▸ hk)
    have a k (hk : k < n) : vals φ σ (tab.map (·.1)) k + vals φ σ rho k = 1 + vals φ σ p k := by
      rw [V.vals_map φ _ _ _ (ht.1 ▸ hk), (at' k hk).1, List.getElem_zip, ← V.vals_getElem φ, ← V.vals_getElem φ]
      linear_combination vals φ σ rho k * two
    have l : (tab.map (·.1)).length = n := by rw [List.length_map]; exact ht.1
    rw [h]
    refine Terms.weight φ X (ha (fun _ _ => ⟨l, by simpa using a, rfl, fun j hj => ?_⟩) ⟨ht.1, fun k hk => ?_⟩ hm).2.2 _
    · obtain rfl : j = 0 := by simpa using hj
      exact h0 0 hm ⟨l, fun _ _ => rfl⟩ (by simpa using a)
    · rw [V.vals_map φ _ _ _ (ht.1 ▸ hk), (at' k hk).2, List.getElem_zip, ← V.vals_getElem φ]

/-! ## Coins that a node holds before they are squeezed -/

theorem squeeze_count {m m' : Mach K} {n ws} (h : m.squeeze X n = some (ws, m')) :
    m'.j ≤ if m.pend = [] then m.j + 1 else 0 := by
  unfold Mach.squeeze at h
  dsimp only at h
  split_ifs at h with h1 h2 h3 <;> cases h <;> simp_all [Mach.call, List.length_pos_iff]

theorem squeeze_some {m : Mach K} (h : m.j < 31) : ∃ a, m.squeeze X 4 = some a := by
  unfold Mach.squeeze
  dsimp only
  split_ifs <;> first | exact ⟨_, rfl⟩ | omega

theorem Draws.count {m l m'} (h : Draws X σ m l m') : m'.j ≤ m.j + l.length := by
  induction h with
  | nil => simp
  | cons e _ hs _ _ ih => have := squeeze_count hs; rw [List.length_cons]; split_ifs at this <;> omega

theorem Draws.more {S : Type} {p : Prot S} {ss m l m₁ s m'} (h : Draws X σ m l m₁) (r : Runs X p ss m₁ s m') :
    Runs X p (List.replicate l.length (.more 4) ++ ss) m s m' := by
  induction h with
  | nil => exact r
  | cons e _ hs _ _ ih => exact .more hs (ih r)

theorem Draws.ahead {m l m₁} (h : Draws X σ m l m₁) (hj : m₁.j < 31) : ∀ i < l.length,
    elems X φ (Walk.ahead X (List.replicate l.length 4 ++ [4]) m) i = vals φ σ l i := by
  obtain ⟨ws, hl, h1, hv⟩ := h.words (φ := φ)
  obtain ⟨a, ha⟩ := squeeze_some (X := X) hj
  intro i hi
  rw [ahead_eq (squeezes_append h1 (squeezes_one ha)), V.vals_eq_pv, ← hv, elems, elems,
    List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem Reads.pend {m a l m'} (h : Reads X σ m (a :: l) m') : m'.pend ≠ [] := by
  induction l generalizing m a with
  | nil =>
    cases h with | cons h t =>
    cases t
    obtain ⟨e, he, -, rfl⟩ := h
    exact absorbAll_pend _ (by rintro rfl; simp at he)
  | cons b l ih => cases h with | cons _ t => exact ih t

theorem Plays.drawLater {α S C D : Type} [Nonempty D] {P : Prop} {μ n later} {parse : (ℕ → E4) → C} {dec : List K → D}
    {k : C × D → Prot S} {f : List (Lc R) → T R α} {ss out} (hf : ∀ l x, Plays X σ (f l) (k (parse (vals φ σ l), x)) ss
      (fun m => P ∧ x = dec (ahead X later m)) out) :
    Plays X σ (chals X.O n >>= f) (.chal (C × D) μ k) (drawL X φ n parse later dec :: ss) (fun _ => P) out :=
  Plays.step (t_chals Transcript.steps n) hf fun _ _ _ _ h x => ⟨_, ⟨h, rfl⟩, fun _ _ r => x.2.runsLater x.1 r⟩

theorem pt0_vec {l : List (Lc R)} {n : ℕ} (h : l.length = n) : pt0 (vec n (vals φ σ l)) = vals φ σ l := by
  funext k; unfold pt0; split_ifs with hk
  · rfl
  · exact (V.vals_past φ (by omega)).symm

/-- The forms before the opening hold the claim `c` and the points of its weight. -/
def Front.Is (φ : R →ₐ[K] E4) (σ : ℕ → K) (k : Kind) (S : More.System K E4) (f : Front R) (c : Linear E4) : Prop :=
  Walk.val φ σ f.claim = c.1 ∧ f.rho.length = k.lu + (6 + k.lf) ∧ f.rx.length = k.mi + 5 ∧ f.rs.length = 2 ∧
  ∃ t, TabV φ σ f.tau (k.sl - 1) (powers t) ∧ ∀ p, c.2 p =
    Open.ringWeight k.mu (vals φ σ f.ch 0, vals φ σ f.ch 1) (vals φ σ f.rho) p + vals φ σ f.m 0 *
      S.sys.tabLam 0 (S.sys.stackPt (logicalPt S.ly p) (vals φ σ f.rx) (vals φ σ f.rs)) +
      vals φ σ f.m 1 * stWeight S t (logicalPt S.ly p)

theorem plays_front (H : Tied X φ lb) {k : Kind} (S : More.System K E4) (L : Laid k S.ly) (hY : S.Y = Y)
    (hs : 4 ≤ k.sl) (hu : ∀ i < 64, (k.unfrob i).length = 64 ∧ ∀ z : Fin 64, X.wd ((k.unfrob i).getD z 0) ^ 2 ^ i = S.β z)
    (words : List (Lc R)) : Plays X σ (front X.O k words) (frontP S) (frontSteps X φ S.ly)
      (fun _ => ∀ i, vals φ σ words i = algebraMap K E4 (S.stmt.getD i 0)) fun f c _ => f.Is φ σ k S c := by
  have two := V.two φ X
  have em : S.ly.m = k.mi + 5 := by rw [L.eq]; rfl
  have es : S.ly.sl = k.sl := by rw [L.eq]
  refine plays_front_layers H L fun o v => Plays.drawLater fun ch τ =>
    .lift (spec_scope (spec_target φ S.β _ ch o.2 hu)) fun bits => ?_
  simp only [powerPoint, bind_assoc, More.rest, eachFoldT, em]
  refine .more Transcript.steps fun t => .lift (spec_squares φ t _) fun tau => .bind ((plays_rows tau (powers τ) (_ ∧ _ ∧
    TabV φ σ tau (k.mi + 5) (powers τ)) _ _ _).mono (by
      rintro - - ⟨⟨_, ⟨⟨h, e⟩, hb⟩, ht⟩, h'⟩
      have : TabV φ σ tau (k.mi + 5) (powers τ) := by rw [e, ← ht]; exact h'
      exact ⟨⟨h, hb, this⟩, this.2, V.val_nil φ, fun _ h => by simp at h⟩) fun _ _ _ _ _ _ h => h) fun x st =>
    .lift spec_flush fun _ => ?_
  simp only [pure_bind]
  refine monoT (bindT (t_readEs Transcript.steps 3) fun w => bindT (liftT (spec_rowTest (φ := φ) tau x.2 w x.1)) fun _ =>
    bindT (t_chals Transcript.steps 2) fun rs => bindT (liftT (bindM (V.lerp φ _ _ _) fun _ => bindM (V.lerp φ _ _ _) fun _ =>
    V.lerp φ _ _ _)) fun rw' => bindT (t_chal Transcript.steps) fun u => bindT (liftT (spec_squares φ u _)) fun ts =>
    bindT (t_chals Transcript.steps 2) fun ms => liftT (bindM (spec_stmtSum H S hY (es ▸ hs) words ts (Walk.val φ σ u)) fun _ =>
    bindM (V.mul φ _ _) fun _ => bindM (V.mul φ _ _) fun _ => pureM _)) ?_
  rintro - m _ m' ⟨w, m₁, ⟨wl', hr⟩, -, _, ⟨htest, rfl⟩, rs, m₂, ⟨rl, d1⟩, rw', _, ⟨⟨lo, hlo, hi, hhi, hrw⟩, rfl⟩, u, m₃, d2,
    ts, _, ⟨hts, rfl⟩, ms, m₄, ⟨ml, d3⟩, ⟨sv, hsv, a, ha, b, hb, rfl⟩, rfl⟩ ⟨⟨⟨⟨hw, e1, l1, l2, e2⟩, hbits, htau⟩, hx, xl⟩, -⟩
  rw [show k.sl - 1 - 1 + 1 = k.sl - 1 by omega] at hts
  have xl : x.2.length = k.mi + 5 := xl
  have ex j (hj : j < k.mi + 5) : vals φ σ x.2 j = st.2 j := by simpa using hx.2 j (xl ▸ hj)
  have d := d2.append d3
  have cnt : m'.j < 31 := by
    obtain ⟨w0, w1, w2, rfl⟩ := List.length_eq_three.1 wl'
    obtain ⟨r0, r1, rfl⟩ := List.length_eq_two.1 rl
    cases d1 with | cons _ _ s0 _ d1 =>
    have := squeeze_count s0
    rw [if_neg (Reads.pend hr)] at this
    have := Draws.count (d1.append d)
    simp [ml] at this; omega
  have ah := Draws.ahead (φ := φ) d cnt
  have mo := fun {S : Type} {s : S} => Draws.more (p := ret s) d (.ret s _)
  simp only [List.singleton_append, List.length_cons, ml] at ah mo
  have a0 : first (elems X φ (ahead X [4, 4, 4, 4] _)) = Walk.val φ σ u := ah 0 (by omega)
  have a1 : vec 3 (elems X φ ((ahead X [4, 4, 4, 4] _).drop 4)) 0 = vals φ σ ms 0 := ah 1 (by omega)
  have a2 : vec 3 (elems X φ ((ahead X [4, 4, 4, 4] _).drop 4)) 1 = vals φ σ ms 1 :=
    (congrArg (fun l => φ (elem X (List.take 4 l))) List.drop_drop).trans (ah 2 (by omega))
  refine ⟨_, hr.runs wl' (runs_check ?_ (d1.runsLater rl mo)), ?_, l1, xl, rl, _, hts, fun p => ?_⟩
  · rw [← hx.1, ← htest]
    simp only [wl, eqPt, prod_range_succ, range_zero, prod_empty, triple, ← V.vals_eq_pv, ← ex _ (show 0 < _ by omega),
      ← ex 1 (by omega), ← ex 2 (by omega), ← ex 3 (by omega), ← ex 4 (by omega), htau.eq 0, htau.eq 1, htau.eq 2,
      htau.eq 3, htau.eq 4]
  · simp only [V.val_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbits l2, ha, hb, hsv hw (es ▸ hts), hrw,
      hlo, hhi, val_nth, V.val_nil, ← V.vals_eq_pv, a0, a1, a2, pt0_vec rl, e2, show vec 64 (vals φ σ o.2) = fun z : Fin 64 => vals φ σ o.2 z from rfl,
      Sys.rowClaim, Sys.lam, System.sys, triple,
      LinearMap.id_apply, eqv, prod_range_succ, range_zero, prod_empty]
    simp [Nat.testBit, pair, vec]
    ring
  · have : S.sys.stackPt (logicalPt S.ly p) st.2 (vals φ σ rs) =
        S.sys.stackPt (logicalPt S.ly p) (vals φ σ x.2) (vals φ σ rs) := funext fun b => by
      unfold Sys.stackPt
      split_ifs with h1 h2 h3 <;> first | rfl | exact (ex _ (by have : S.sys.ly.m = k.mi + 5 := em; omega)).symm
    simp only [← V.vals_eq_pv, a0, a1, a2, pt0_vec rl, this, e1, pair, show S.ly.mu = k.mu by rw [L.eq]]
    simp

end Aggregate.Tree.Core

import MoulinUnaided.Proof.Joined.ManyUp
import Common.Tools.GaussVec
/-! # The joined game with many keys, played through the scheme with many keys -/
noncomputable section
namespace MoulinUnaided.Joined.Many
open Common Common.Threshold Common.Channels Moulin Classical Function
open Moulin.Engine (Tossed)
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same layout names handed
variable {G : ℕ} {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}

theorem each_at {α : Type} {m : ℕ} (p : Fin m → PMF α) (j s) {x} (h : x ∈ (each m (update p j (.pure s))).support) : x j = s := by
  rw [PMF.mem_support_iff, Gauss.each_eq, Finset.prod_ne_zero_iff] at h
  simpa using h j (Finset.mem_univ _)
theorem each_split {α : Type} {m : ℕ} (p : Fin m → PMF α) (j) : each m p = (p j).bind fun s => each m (update p j (.pure s)) := by
  ext x
  rw [PMF.bind_apply, tsum_eq_single (x j) fun s hs => mul_eq_zero_of_right _ (not_not.1 fun c => hs (each_at p j s c).symm), Gauss.each_eq, Gauss.each_eq,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), update_self, PMF.pure_apply, if_pos rfl, one_mul]
  exact congrArg _ (Finset.prod_congr rfl fun i hi => by rw [update_of_ne (Finset.ne_of_mem_erase hi)])
theorem ahead_apart {t : Task} (ht : ∀ c, t ≠ .keygen c) (sid N L) : ∃ ν : PMF (Pair → ℕ → Fetched), (∀ k, ahead C k sid t N = ν) ∧
    drawOf (· ∈ C) 0 t N = ν.map (· 0) ∧ ∀ F ∈ ν.support, ∀ s, kept C t L (F s) = kept C t L (F 0) := by
  refine ⟨ahead C ⟨[], 0⟩ sid t N, fun k => by cases t; exacts [absurd rfl (ht _), rfl, rfl], (ahead_at ⟨[], 0⟩ sid t N).symm, fun F hF s => ?_⟩
  cases t with
  | keygen c => exact absurd rfl (ht c)
  | batch => obtain ⟨f, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hF; rfl
  | reshare =>
    obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hF
    funext i
    simp only [kept, deliver]
    split_ifs <;> simp only [trim, Keying.total, Prod.fst_sub, Prod.snd_sub]
theorem redrawn_eq (v : Entry) (a : Engine.Account (Z.setup C R)) (u out) : redrawn v a u out =
    (match taskOf v.key a.t with | .keygen _ => Stock.key | _ => .pure 0 : PMF Pair).bind fun s =>
      (drawOf (· ∈ C) s (taskOf v.key a.t) (names v a u out)).map (kept C (taskOf v.key a.t) (Live a.t (Layout.unlisted out.told))) := by
  simp only [redrawn, drawOf, PMF.map_bind, PMF.map_comp]
  generalize taskOf v.key a.t = t
  cases t <;> rfl
theorem takes_count {b : Prep} {sid t} (h : Takes G Q C b sid t) :
    (name G Q C b sid t).count.1 = b.count.1 + gens t ∧ (name G Q C b sid t).count.1 ≤ G := by
  have := ((takes_iff ⟨0, 0, 0, 0, 0, 0, 0⟩).1 h).2
  unfold name
  unfold Prep.nameUpTo at this ⊢; dsimp only at this ⊢; split_ifs at this ⊢ with c
  · exact ⟨by cases t <;> rfl, c.2.2.1⟩
  · rw [h.1] at this; cases this
theorem name_congr {b b' : Prep} (h1 : b.named = b'.named) (h2 : b.count = b'.count) (sid t) :
    (name G Q C b sid t).named = (name G Q C b' sid t).named ∧ (name G Q C b sid t).count = (name G Q C b' sid t).count := by
  unfold name Prep.nameUpTo; simp only [h1, h2]; split_ifs <;> simp [h1, h2]
theorem takes_congr {b b' : Prep} {sid t} (h1 : b.named sid = none ↔ b'.named sid = none) (h2 : b.count = b'.count) :
    Takes G Q C b sid t ↔ Takes G Q C b' sid t := by
  unfold Takes name Prep.nameUpTo; dsimp only; rw [h2]
  by_cases h : b.named sid = none
  · simp only [h, h1.1 h, true_and]; split_ifs <;> simp [h, h1.1 h]
  · simp only [h, mt h1.2 h, false_and]
variable (G Q Z C R) in
def both (x : (rest Q Z C R).Call) (u : Tr Z C R × St Q) : Prog Oracle Oracle.Answer ((rest Q Z C R).Reply x × Tr Z C R × St Q) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (translator G Q Z C R x u.1).serve (eager G Q C) u.2
abbrev Joint (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) := (Cfg Q × Lives) × Tossed (Z.setup C R)
variable (G Q Z C R) in
def answer (x : (rest Q Z C R).Call) (w : Joint Q Z C R) : Prog Oracle Oracle.Answer ((rest Q Z C R).Reply x × Joint Q Z C R) :=
  (later G Q Z C R).answer x w
theorem answer_toss (j y) (w : Joint Q Z C R) : answer G Q Z C R (.inr (none, .toss j y)) w = if w.2.length < R then
    (fun g => (some g, w.1, (j, y, g) :: w.2)) <$> sample (unif Engine.Coin) else pure (none, w) := rfl
theorem answer_final (v a u out) (w : Joint Q Z C R) : answer G Q Z C R (.inr (some v, .final a u out)) w = if Engine.Consistent layout w.2 a u out then
    admit G Q Z C R v.sid (taskOf v.key a.t) (Live a.t (Layout.unlisted out.told)) (redrawn v a u out) w else pure (none, w) := rfl
/-- The state holds the keys `κ`, and nothing is drawn for a session without a name. -/
def Holds (κ : Fin G → Pair) (u : St Q) : Prop :=
  u.2.2.1.2.1.key = .ofFn κ ∧ ∀ sid, u.2.2.1.1.named sid = none → u.2.2.1.1.drawn sid = none
theorem simulate (hN : NoName) (p : Prog (rest Q Z C R).Call (rest Q Z C R).Reply (Forgery τ)) (live coins b) (g' : Cfg Q)
    (g : (Fin G → Pair) → St Q) (μ : Fin G → PMF Pair) (hr : ∀ κ, Tied C live (g κ) g' ∧ Holds κ (g κ))
    (hb : b.named = g'.prep.named ∧ b.count = g'.prep.count) (hμ : ∀ j : Fin G, g'.prep.count.1 ≤ j → μ j = Stock.key) :
    (p.serve (answer G Q Z C R) ((g', live), coins) >>= fun r => (decide ·) <$> verdict r.1 r.2.1.1.log).Same
      (sample (each G μ) >>= fun κ => p.serve (both G Q Z C R) ((live, coins, b), g κ) >>= fun r => (decide ·) <$> verdict r.1 r.2.2.1) := by
  induction p generalizing live coins b g' g μ with
  | ret a => exact (Prog.Same.sample_const _ _).symm.trans (Prog.Same.right _ fun κ => .of_eq (congrArg (fun l => (decide ·) <$> verdict a l) ((hr κ).1 0).log))
  | draw d f ih =>
    refine .trans (Prog.Same.right (sample d) fun x => ih x live coins b g' g μ hr hb hμ) ?_
    exact Prog.Same.sample_comm d _ fun x κ => (f x).serve (both G Q Z C R) ((live, coins, b), g κ) >>= fun r => (decide ·) <$> verdict r.1 r.2.2.1
  | ask x f ih =>
    have e {σ : Type} (h) (w : σ) (k : Forgery τ × σ → Prog Oracle Oracle.Answer Bool) : ((Prog.ask x f).serve h w >>= k) =
        h x w >>= fun r => (f r.1).serve h r.2 >>= k := LawfulMonad.bind_assoc (h x w) _ _
    simp only [e]
    rcases x with x | ⟨_ | v, ⟨j, y⟩ | ⟨a, u, out⟩⟩
    · have left : answer G Q Z C R (.inl x) ((g', live), coins) =
          (fun r => (r.1, (r.2, live), coins)) <$> gate Q live (model Q).answer x g' := Functor.map_map ..
      by_cases ho : Open Q live x
      · have right (κ) : both G Q Z C R (.inl x) ((live, coins, b), g κ) =
            (fun r => (patch Q live x r.1, (live, coins, b), r.2)) <$> host Q C x (g κ) := by
          simp only [both, translator, Joined.translator, gate_open ho, serve_map, serve_call, Functor.map_map, (lazily_of (open_names ho)).2]
        simp only [left, right, gate_open ho, bind_map_left]
        refine Lock.family _ (fun κ => ((hr κ).1.step x ho).leaves (host_stays hN x (g κ))) fun r A h => ?_
        refine (ih r.1 live coins b r.2 (fun κ => (A κ).2) μ (fun κ => ⟨(h κ).1.2.1, (h κ).2.1.2.2.1.trans (hr κ).2.1, fun sid c => ?_⟩)
          ⟨hb.1.trans (h 0).1.2.2.1.symm, hb.2.trans (h 0).1.2.2.2.symm⟩ fun j c => hμ j ((h 0).1.2.2.2 ▸ c)).trans
          (Prog.Same.right _ fun κ => .of_eq ?_)
        · have c' := (h κ).2.1.1 ▸ c
          exact ((h κ).2.1.2.2.2.1 sid c').trans ((hr κ).2.2 sid c')
        · rw [← (h κ).1.1]
      · obtain ⟨r, hq⟩ := gate_shut ho
        simp only [left, both, translator, Joined.translator, hq, map_pure, serve_pure, pure_bind]
        exact ih r live coins b g' g μ hr hb hμ
    · by_cases h : coins.length < R
      · erw [answer_toss, if_pos h, bind_map_left]
        simp only [both, translator, Joined.translator, if_pos h, bind_map_left, serve_map, serve_sample, Functor.map_map]
        exact .trans (Prog.Same.right _ fun c => ih (some c) live (_ :: coins) b g' g μ hr hb hμ) (Prog.Same.sample_comm ..)
      · erw [answer_toss, if_neg h]
        simp only [both, translator, Joined.translator, if_neg h]
        exact ih none live coins b g' g μ hr hb hμ
    · exact ih none live coins b g' g μ hr hb hμ
    · exact ih none live coins b g' g μ hr hb hμ
    by_cases hc : Engine.Consistent layout coins a u out
    swap
    · erw [answer_final, if_neg hc]
      simp only [both, translator, if_neg hc]
      exact ih none live coins b g' g μ hr hb hμ
    let t := taskOf v.key a.t; let L := Live a.t (Layout.unlisted out.told); let N := names v a u out
    have tb : Takes G Q C b v.sid t ↔ Takes G Q C g'.prep v.sid t := takes_congr (by rw [hb.1]) hb.2
    by_cases h : Takes G Q C g'.prep v.sid t
    swap
    · erw [answer_final, if_pos hc, admit, if_neg h]
      simp only [both, translator, if_pos hc]
      rw [if_neg (mt tb.1 h)]
      exact ih (some ()) live coins b g' g μ hr hb hμ
    have cnt (κ) : (g κ).2.2.1.1.count = g'.prep.count := ((hr κ).1 0).shared.count
    have free (κ) : (g κ).2.2.1.1.named v.sid = none :=
      Option.map_eq_none_iff.1 ((((hr κ).1 0).shared.named v.sid).trans (congrArg (Option.map _) h.1))
    have right (κ) : both G Q Z C R (.inr (some v, .final a u out)) ((live, coins, b), g κ) = (fun F => (some (),
        (update live v.sid L, coins, name G Q C b v.sid t), (g κ).on (setAhead (named G Q C v.sid t N (g κ).2.2.1) v.sid F))) <$>
          sample (ahead C (named G Q C v.sid t N (g κ).2.2.1).2.1 v.sid t N) := by
      simp only [both, translator, if_pos hc]
      rw [if_pos (tb.2 h), serve_seq, serve_call, eager, if_pos nofun, if_pos ((takes_congr (by simp only [free κ, h.1]) (cnt κ)).2 h)]
      rfl
    let after' (f) : Cfg Q := { g' with shared := (({ name G Q C g'.prep v.sid t with drawn := update g'.prep.drawn v.sid (some f) }, 0), g'.shared.2) }
    have next (f' F μ') (hF : ∀ s, kept C t L (F s) = f') (h2 : ∀ j : Fin G, (after' f').prep.count.1 ≤ j → μ' j = Stock.key) :=
      ih (some ()) (update live v.sid L) coins (name G Q C b v.sid t) (after' f')
        (fun κ => (g κ).on (setAhead (named G Q C v.sid t N (g κ).2.2.1) v.sid F)) μ' (fun κ => ⟨(hr κ).1.enter N L F h ((hr κ).2.2 _ (free κ)) hF,
          by simp only [St.on, setAhead, named, free κ, if_true]; exact (hr κ).2.1, fun j c => by
            have k := upTo_keeps (G := G) (Q := Q) (C := C) (g κ).2.2.1.1 v.sid t N
            exact (congrFun k.1 j).trans ((hr κ).2.2 j (by_contra fun d => d ((k.2.2 j (.inl d)).symm.trans c)))⟩) (name_congr hb.1 hb.2 ..) h2
    have count := takes_count h
    erw [answer_final, if_pos hc, admit, if_pos h, bind_map_left, redrawn_eq]
    simp only [right, bind_map_left]
    by_cases ht : ∀ c, t ≠ .keygen c
    · obtain ⟨ν, h1, h2, h3⟩ := ahead_apart (C := C) ht v.sid N L
      have : (match taskOf v.key a.t with | .keygen _ => Stock.key | _ => .pure 0 : PMF Pair) = .pure 0 := by
        split; exacts [absurd ‹_› (ht _), rfl]
      rw [this, PMF.pure_bind, h2, PMF.map_comp]
      simp only [h1]
      refine .trans (Prog.Same.sample_map ..) (.trans (Prog.Same.sample_right _ fun F hF => next _ F μ (h3 F hF) fun j c => hμ j ?_)
        (Prog.Same.sample_comm ..))
      exact le_trans (count.1 ▸ Nat.le_add_right ..) c
    · obtain ⟨c, ht⟩ : ∃ c, t = .keygen c := by simpa using ht
      have one : gens t = 1 := by rw [ht]; rfl
      let j : Fin G := ⟨g'.prep.count.1, by omega⟩
      have key (κ) : ahead C (named G Q C v.sid t N (g κ).2.2.1).2.1 v.sid t N = (drawOf (· ∈ C) (κ j) t N).map fun f _ => f := by
        simp only [ht, ahead, keyAt, named, free κ, if_true, Task.old, Option.getD_none, update_self, (hr κ).2.1, cnt κ]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.2), List.getElem_ofFn]
      simp only [key, show taskOf v.key a.t = _ from ht]
      rw [each_split μ j, hμ j le_rfl, ← ht]
      refine .trans (Prog.Same.sample_bind ..) (.trans (Prog.Same.right _ fun s => ?_) (Prog.Same.sample_bind ..).symm)
      refine .trans (Prog.Same.sample_map ..) (.trans (Prog.Same.right _ fun f => next _ (fun _ => f) (update μ j (.pure s)) (fun _ => rfl)
        fun i c => ?_) (.trans (Prog.Same.sample_comm ..) (Prog.Same.sample_right _ fun κ hκ => ?_)))
      · have : (after' (kept C t L f)).prep.count.1 = g'.prep.count.1 + 1 := one ▸ count.1
        rw [update_of_ne fun e => by rw [e] at c; exact absurd c (by rw [this]; exact Nat.not_succ_le_self _), hμ i (le_trans (Nat.le_succ _) (this.symm.le.trans c))]
      · rw [each_at μ j s hκ]; exact .symm (Prog.Same.sample_map ..)
end MoulinUnaided.Joined.Many

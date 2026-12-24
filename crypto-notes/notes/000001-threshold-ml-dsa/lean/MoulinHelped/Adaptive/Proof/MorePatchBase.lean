import MoulinHelped.Adaptive.Proof.MoreCase
/-! # The patch of one session, written out -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {Sx : ℕ → ℕ → Prop} {ω ω' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {k no : ℕ} {c e : Coins G} {t : Task G} {y : Moved G} {i : Party G} {o : OutputShares}

theorem redoRun_dg (a : PrepRun G) : (redoRun w ω a).transcript = a.transcript := by rw [redoRun_eq]
theorem redoRun_kept (a : PrepRun G) : (redoRun w ω a).result = a.result := by rw [redoRun_eq]
theorem put_redo : (redo w ω).put k (e.T, e.dith) = redo w (update ω k e) := by
  let _ := Bad.of (∅ : Finset (Party G))
  have e₁ : ((redo w ω).put k (e.T, e.dith)).runs = (redo w (update ω k e)).runs := by
    rw [put_runs, redo_runs, redo_runs, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    have drew : (redo w ω).Drew k (redoRun w ω a) ↔ (a.party ∈ a.transcript.task.rounders ∧ 2 ≤ a.transcript.past.length ∧
        a.transcript.task.attempts ≠ 0) ∧ w.index a.transcript = some k := by
      rw [World.Drew, redo_index, redoRun_eq]; tauto
    rw [Function.comp, World.putRun]
    by_cases h : a.party ∈ a.transcript.task.rounders ∧ 2 ≤ a.transcript.past.length ∧ a.transcript.task.attempts ≠ 0
    · by_cases hk : w.index a.transcript = some k
      · rw [if_pos (drew.2 ⟨h, hk⟩), redoRun, redoRun, if_pos h, if_pos h, hk]
        simp only [Option.elim, update_self]; rfl
      · rw [if_neg fun q => hk (drew.1 q).2, redoRun, redoRun, if_pos h, if_pos h]
        rcases hm : w.index a.transcript with _ | m
        · rfl
        · simp only [Option.elim, update_of_ne (show m ≠ k from fun q => hk (q ▸ hm))]
    · rw [if_neg fun q => h (drew.1 q).1, redoRun, redoRun, if_neg h, if_neg h]
  have e₂ : ((redo w ω).put k (e.T, e.dith)).tables = (redo w (update ω k e)).tables := by
    refine List.ext_getElem (by simp [World.put, redo]) fun m h h' => ?_
    have lt : m < w.tables.length := by simpa [redo] using h'
    simp only [World.put, redo, List.getElem_map, List.getElem_zipIdx, List.length_map, List.length_zipIdx, zero_add]
    split_ifs with q
    · rw [show w.tables.length - 1 - m = k by omega, update_self]
    · rw [update_of_ne (by omega)]
  show World.mk _ _ _ _ = World.mk _ _ _ _
  congr 1
theorem set_range (L : ℕ) : ((List.range L).map ω).set k e = (List.range L).map (update ω k e) := by
  refine List.ext_getElem (by simp) fun m h h' => ?_
  simp only [List.getElem_set, List.getElem_map, List.getElem_range]
  split_ifs with q
  · subst q; rw [update_self]
  · rw [update_of_ne (Ne.symm q)]
theorem find_redo (I : SessionId G) : (redo w ω).runs.find? (fun a : PrepRun G => a.transcript.sid = some I ∧ a.result.isSome) =
    (w.runs.find? fun a : PrepRun G => a.transcript.sid = some I ∧ a.result.isSome).map (redoRun w ω) := by
  rw [redo_runs, List.find?_map]
  congr 2; funext a; simp only [Function.comp, redoRun_dg, redoRun_kept]
theorem patchAt_eq {x : Stand G × Notes G} {I} {a : PrepRun G} {κ : PrepResult G} (hI : x.1.w.committed[no]? = some I) (hy : x.2.moved[no]? = some y)
    (hc : x.2.coins[y.k]? = some c) (ha : x.1.w.runs.find? (fun a : PrepRun G => a.transcript.sid = some I.1 ∧ a.result.isSome) = some a)
    (hκ : a.result = some κ) : Stand.patchAt D j x no = if Patched j a.transcript.task then
      let t := a.transcript.task; let S := (x.1.w.frozen x.1.fallen D).sessionView Task.plan a.transcript
      let M := pads D j t ((found x.1.s no).elim 0 fun p => Patch.deposit D j t.afterCommit p (fun i => update
        (κ.out i (Patch.holds D S a.transcript c.T c.dith i) + zeroOn D t.committee i • y.first) .key (cut (2944, 1280) ((x.1.s.share t.afterCommit i).getD 0)))
        (y.total - y.first + x.2.extra no))
      let c' := padded (Patch.coins D j S a.transcript κ { y with total := y.total + x.2.extra no } c) M
      ({ x.1 with
        w := x.1.w.put y.k (c'.T, fun i => if i ∈ D then c.dith i else c'.dith i)
        s := { x.1.s with runs := x.1.s.runs.map fun b : OnlineRun G =>
          if b.own.1 = no then { b with own := (no, Patch.handOver D j a.transcript.task y c b.party b.own.2 +
            (zeroOn D a.transcript.task.committee b.party - zeroOn (insert j D) a.transcript.task.committee b.party) • x.2.extra no +
            (Pi.single .pad (padAmong M t.holders b.party) : OutputShares)) } else b } },
        { x.2 with coins := x.2.coins.set y.k c' }) else x := by
  simp only [Stand.patchAt, World.rewrite_eq, Option.bind_eq_bind, hI, hy, hc, ha, hκ, Option.bind_some, guard]
  by_cases h : Patched j a.transcript.task
  · rw [if_pos h, if_pos (show _ ∧ _ from h)]; rfl
  · rw [if_neg h, if_neg (show ¬ (_ ∧ _) from h)]; rfl
theorem masked_neg (u : Vals) : masked (-u) = -masked u := by
  simp only [masked, smul_neg, ← cutL_apply, map_neg, Pi.single_neg, neg_add]
theorem handOver_eq (old : t.receivers = ∅) (hw : t.attempts = 0 → @Task.IsLeader (Bad.of P) G t j → ∀ h : Party G, (t.holders \ insert j P).min = h →
      (i = j → (o + role P j t y.own c i) .wideMask = wideOf (c.wide h)) ∧ (i = h → (o + role P j t y.own c i) .wideMask = y.own)) :
    Patch.handOver P j t y c i o = o + role P j t y.own c i := by
  by_cases lead : t.attempts = 0 ∧ @Task.IsLeader (Bad.of P) G t j
  swap
  · rw [role, if_neg fun q => lead q.2, add_zero, Patch.handOver]
    cases (t.holders \ insert j P).min with
    | top => rfl
    | coe h => exact if_pos lead
  have hw := hw lead.1 lead.2
  rw [role, if_pos ⟨old, lead⟩] at hw ⊢
  rw [Patch.handOver]
  cases e : (t.holders \ insert j P).min with
  | top => exact (add_zero _).symm
  | coe h =>
    have hw := hw h e
    rw [e] at hw
    refine (if_neg (not_not.2 lead)).trans ?_
    show _ = o + if i = j then _ else if i = h then _ else 0
    change (i = j → (o + if i = j then _ else if i = h then _ else 0) _ = _) ∧ (i = h → (o + if i = j then _ else if i = h then _ else 0) _ = _) at hw
    split_ifs at hw ⊢ with h₁ h₂
    · funext x
      by_cases q : x = .wideMask
      · subst q; rw [update_self, hw.1 h₁]
      · rw [update_of_ne q]; simp only [masked, Pi.add_apply, Pi.single_eq_of_ne q, add_zero]
    · funext x
      by_cases q : x = .wideMask
      · subst q; rw [update_self, hw.2 h₂]
      · rw [update_of_ne q, ← neg_sub (wideOf (c.wide h)), masked_neg]
        simp only [masked, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.single_eq_of_ne q, add_zero, sub_eq_add_neg]
    · exact (add_zero _).symm
end MoulinHelped.Adaptive.More

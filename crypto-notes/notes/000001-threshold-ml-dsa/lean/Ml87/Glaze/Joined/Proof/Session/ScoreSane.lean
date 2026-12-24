import Ml87.Glaze.Joined.Proof.Session.ScoreHosts
import Ml87.Glaze.Joined.Proof.Session.ScoreFrame
-- A copy of `Glaze.Joined.Proof.Session.ScoreSane` at the constants of ML-DSA-87.
/-! # Sessions: the step Score keeps the simulator's state sane -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {d : Deal Γ.ρ} {a : Rho × Mat}
  {K : Party Γ.ρ → Party Γ.ρ → B32} {t : Top Γ} {i : Party Γ.ρ} {id : Sid} {b : ℕ} {h : Held Γ} {v : View} {picks : Block Γ Dig} {R : NowSt U Z}

theorem restage_restage {st st'} : restage (restage t i id h b st) i id { h with stage := update h.stage b st } b st' =
    restage t i id h b st' := by simp [restage, Ledger.staged]
theorem restage_at {st} : ((restage t i id h b st).2 i).pools id = some { h with stage := update h.stage b st } := by
  simp [Ledger.staged]
/-- The part of a score that follows the read of the shares. -/
theorem sane_rest {kept o q s} {u : LowSt U Z} {sd ch} {m : ℕ} (hh : (t.2 i).pools id = some h) (hs : h.stage b = .scored v kept o)
    (hm : kept m = none) (hK : m < h.order.K) (H : Sane U Z j g N (keyOf d a).pub t s u.1.1) (hq : s.pools id = some q)
    (hE : q.shares (h.order.number b m) ≠ none) (ball : ch = ballOf g sd) (fit : Fit ch) :
    ∀ r ∈ (lawWith (lowHost U Z g N d a) (scoreRest U Z i id h.set h.order (h.order.number b m) ch s) u).support,
      Sane U Z j g N (keyOf d a).pub (restage t i id h b (.scored v (update kept m (some (sd, ch))) (update o m r.1.1))) r.1.2 r.2.1.1 := by
  intro r hr
  obtain ⟨-, p, ω, hd, zs, y, hp', a1, -, -, -, -, -, hz, O, hy, a2, a3, -⟩ := H.ready hh hs hm hK
  obtain rfl : p = q := Option.some.inj (hp'.symm.trans hq)
  have ord : hd.team.order = p.order := O.team.2.2
  rw [a1.2] at hr hE
  obtain ⟨x, z', e1, e2, e3, e4⟩ := mem_scoreRest U Z g N d a _ _ _ hz (a1.2 ▸ hK) (by rw [ord]; exact a1.2 ▸ hK) ⟨a2, a3, fit⟩ hy r hr
  rw [e2, e3]
  have bit : ∀ w, (zs m).drawn i = some w → x.2 = decide (¬ w.2.1.1.Proves p.order.line w.2.1.2.1 ch w.2.1.2.2.1 x.1) := fun w hw => by
    obtain rfl : w = y := Option.some.inj (hw.symm.trans hy); exact ord ▸ e1
  rcases e4 with ⟨e4, rfl⟩ | ⟨e4, w, f, rfl, e5⟩
  · exact H.score (pk := (sd, ch)) hh hs hm hK hq hz hE ball ⟨rfl, rfl, rfl⟩ rfl rfl bit (.inl ⟨e4, rfl⟩)
  · refine H.score (pk := (sd, ch)) hh hs hm hK hq hz hE ball ⟨rfl, rfl, rfl⟩ rfl rfl bit (.inr ⟨e4, w, rfl, ?_⟩)
    simpa only [hq, Option.elim_some, a1.1] using e5
theorem sane_score (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') {kept o sd ch} {m : ℕ} (hh : (t.2 i).pools id = some h)
    (hs : h.stage b = .scored v kept o) (hm : kept m = none) (hK : m < h.order.K) (H : Sane U Z j g N (keyOf d a).pub t R.1.1 R.2.1.1)
    (ball : ch = ballOf g sd) (fit : Fit ch) :
    ∀ r ∈ (nowOp U Z j g N d a K i (.score id h.set h.order (h.order.number b m) ch) R).support,
      Sane U Z j g N (keyOf d a).pub (restage t i id h b (.scored v (update kept m (some (sd, ch))) (update o m r.1))) r.2.1.1 r.2.2.1.1 := by
  intro r hr
  obtain ⟨-, p, -, -, -, -, hq, a0, a1, a2, a3, -⟩ := H.ready hh hs hm hK
  have lt : h.order.number b m < p.order.size := by rw [a0.2]; exact p.order.number_lt a2 (a0.2 ▸ hK)
  obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.1 a3
  rw [now_score U Z j g N d a K hq hτ ⟨a1, lt⟩] at hr
  obtain ⟨w, hw, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨e1, e2, H', -⟩ := H.shareCell hT hq a3 lt p τ w hw
  exact sane_rest hh hs hm hK (e2 ▸ H') put_mem (e1.trans_ne (Option.some_ne_none _)) ball fit x hx

/-! ## The loop over attempts -/
variable (id b picks) in
/-- One pass of the loop. -/
def scorePass (S : Finset (Party Γ.ρ)) (B : Order Γ) (n : Fin B.K) : Code Γ (Option (Dig × Chal) × Score) := do
  let c := sampleInBall (← op (.hash (List.ofFn (picks n))))
  if Fit c then (some (picks n, c), ·) <$> op (.score id S B (B.number b n) c) else pure (none, 0)
theorem law_pass {σ : Type} {f : (x : Op Γ) → σ → PMF (x.Ans × σ)} {u : σ} (e : ∀ x, f (.hash x) u = .pure (g x, u)) (S B n) :
    lawWith f (scorePass id b picks S B n) u = if Fit (ballOf g (picks n)) then
      (f (.score id S B (B.number b n) (ballOf g (picks n))) u).map fun r => ((some (picks n, ballOf g (picks n)), r.1), r.2)
    else .pure ((none, 0), u) := by
  rw [scorePass, op, lawWith_call_seq, e, PMF.pure_bind, ballOf]
  dsimp only
  split_ifs
  · rw [lawWith_map, op, lawWith_call]
  · rfl
variable (t i id h b v) in
/-- The ledgers with the passes `D` that are done. -/
abbrev partly (D : Fin h.order.K → Option (Option (Dig × Chal) × Score)) : Top Γ :=
  restage t i id h b (.scored v (padWith none fun n => (D n).bind (·.1)) (padWith 0 fun n => (D n).elim 0 (·.2)))
theorem partly_none : partly t i id b h v (fun _ => none) = restage t i id h b (.scored v (fun _ => none) fun _ => 0) := by
  rw [partly]; congr <;> funext n <;> simp [padWith]
theorem partly_void {D m} (hm : D m = none) : partly t i id b h v (update D m (some (none, 0))) = partly t i id b h v D := by
  have e1 : (fun n => (update D m (some (none, 0)) n).bind (·.1)) = fun n => (D n).bind (·.1) := by
    funext n; by_cases e : n = m <;> simp [e, hm]
  have e2 : (fun n => (update D m (some (none, 0)) n).elim 0 (·.2)) = fun n => (D n).elim 0 (·.2) := by
    funext n; by_cases e : n = m <;> simp [e, hm]
  rw [partly, e1, e2]
theorem partly_next {D} {m : Fin h.order.K} {pk : Dig × Chal} {x : Score} : restage (partly t i id b h v D) i id
    { h with stage := update h.stage b (.scored v (padWith none fun n => (D n).bind (·.1)) (padWith 0 fun n => (D n).elim 0 (·.2))) } b
    (.scored v (update (padWith none fun n => (D n).bind (·.1)) m (some pk)) (update (padWith 0 fun n => (D n).elim 0 (·.2)) m x)) =
    partly t i id b h v (update D m (some (some pk, x))) := by
  have pad {α : Type} (x₀ y : α) (f : Fin h.order.K → α) : update (padWith x₀ f) m y = padWith x₀ (update f m y) := by
    funext n
    by_cases e : n = m
    · rw [e, update_self, padWith_fin, update_self]
    · rw [update_of_ne e]; unfold padWith; split
      · rw [update_of_ne fun c => e (congrArg Fin.val c)]
      · rfl
  rw [restage_restage, pad, pad, partly]; congr <;> funext n <;> by_cases e : n = m <;> simp [e]
theorem sane_pass (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') {D m} (hm : D m = none) (H : Sane U Z j g N (keyOf d a).pub (partly t i id b h v D) R.1.1 R.2.1.1) :
    ∀ r ∈ (lawWith (nowOp U Z j g N d a K i) (scorePass id b picks h.set h.order m) R).support,
      Sane U Z j g N (keyOf d a).pub (partly t i id b h v (update D m (some r.1))) r.2.1.1 r.2.2.1.1 := by
  intro r hr
  rw [law_pass (now_hash U Z j g N d a K i · R)] at hr
  split_ifs at hr with fit
  · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rw [← partly_next]
    exact sane_score hT restage_at (update_self ..) ((padWith_fin ..).trans (by simp [hm])) m.2 H rfl fit x hx
  · rw [(PMF.mem_support_pure_iff ..).1 hr, partly_void hm]; exact H
theorem kind_five {x : Move (scheme Γ)} (hx : kind x = 5) : ∃ i run id b picks, x = .step i run (.inr (.score id b picks)) := by
  unfold kind at hx
  split at hx <;> first | exact ⟨_, _, _, _, _, rfl⟩ | cases hx

theorem saneAt5 : SaneAt 5 := by
  intro Γ hρ U Z j g N d a K x hx
  obtain ⟨i, run, id, b, picks, rfl⟩ := kind_five hx
  refine keepsSane_step fun t R H hi al r hr => .inr ?_
  simp only [control] at hr
  split at hr
  · rename_i h hh
    split at hr
    · rename_i v hs
      obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
      rw [mem_lawWith_pure.1 hr]
      exact (each_inv (scorePass id b picks h.set h.order) (fun D R => Sane U Z j g N (keyOf d a).pub (partly t i id b h v D) R.1.1 R.2.1.1)
        (fun m D R hm H => sane_pass (rows_T hρ) hm H) (partly_none ▸ H.scoring hh hs) x hx).logged
        (.step i run (.inr (.score id b picks)) _ []) rfl
    · rw [mem_lawWith_pure.1 hr]; exact H.refused (rows_T hρ) al
  · rw [mem_lawWith_pure.1 hr]; exact H.refused (rows_T hρ) al

end Glaze.Game.Joined.Sess

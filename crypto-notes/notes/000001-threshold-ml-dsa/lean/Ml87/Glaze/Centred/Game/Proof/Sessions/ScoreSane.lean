import Ml87.Glaze.Centred.Game.Proof.Sessions.ScoreHosts
import Ml87.Glaze.Centred.Game.Proof.Sessions.ScoreFrame
-- A copy of `Glaze.Centred.Game.Proof.Sessions.ScoreSane` at the constants of ML-DSA-87.
/-! # Sessions: the step Score keeps the simulator's state sane -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {d : Deal Γ.ρ} {a : Rho × Mat}
  {K : Party Γ.ρ → Party Γ.ρ → B32} {t : Top Γ} {i : Party Γ.ρ} {id : B32} {b : ℕ} {h : Held Γ} {v : View Γ} {ct : Dig}
  {seeds : Party Γ.ρ → B32} {R : NowSt U Z}

/-- An attempt was steered on the view of the lead, once all its commitments have seeds. -/
theorem Sane.picked {k s} {c : Core U Z} (H : Sane U Z j g N k t s c) {p z} {m : ℕ} {pads : Party Γ.ρ → Pad 11}
    (hp : s.pools id = some p) (hm : m < p.order.K) (hv : s.view (id, b, lead U p.set j) = some v)
    (h1 : ∀ l ∈ p.set, s.table (.padCommit id l b (seeds l)) = some (v.cms l))
    (h2 : ∀ l ∈ p.set, s.table (.cellPad id l b (seeds l) m) = some (pads l)) (hz : slotAt s c id (p.order.number b m) = some z) :
    ∃ f, z.closed = some (pickAt g p.order.rules k (muOf g k.pk v.msg) (v.sums m - ∑ l ∈ p.set, trim p.order.rules.ten (pads l)), f) := by
  have P := H.pools id p hp
  obtain ⟨v', sd, a1, a2, a3⟩ := P.closed b (P.closes b v hv fun l hl => ⟨_, h1 l hl⟩)
  obtain rfl : v' = v := Option.some.inj (a1.symm.trans hv)
  obtain ⟨pads', a4, z', hz', f, a5, -⟩ := a3 m hm
  obtain rfl : z' = z := Option.some.inj (hz'.symm.trans hz)
  refine ⟨f, a5.trans ?_⟩
  rw [sum_congr rfl fun l hl => ?_]
  have := a4 l hl
  rw [(H.commits id l b _ _ (h1 l hl)).1 _ (a2 l hl), h2 l hl] at this
  exact congrArg (trim _) (Option.some.inj this).symm
theorem restage_restage {st st'} : restage (restage t i id h b st) i id { h with stage := update h.stage b st } b st' =
    restage t i id h b st' := by simp [restage, Ledger.staged]
theorem restage_at {st} : ((restage t i id h b st).2 i).pools id = some { h with stage := update h.stage b st } := by
  simp [Ledger.staged]

/-! ## Calls of typed oracles -/
theorem now_oracle (z : Ora Γ) : nowMove U Z j g N d a K (.oracle (.inr z)) (t, R) =
    (nowOp U Z j g N d a K i (.ora z) R).map fun r => (r.1, t, r.2) := by
  simp only [nowMove, under, ruling, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem now_ideal {l} (hl : l ∈ U.1) (x : Ask Γ) : nowMove U Z j g N d a K (.ideal (some l) x) (t, R) =
    (nowHost U Z g N d a j K (.ask (some l) x) R).map fun r => (some r.1, t, r.2) := by
  simp only [nowMove, under, ruling, Option.mem_def, Option.some.injEq, forall_eq', hl, if_true, lawWith_map, lawWith_call, PMF.map_comp]
  rfl
theorem mem_now_ora {z : Ora Γ} {r} (hr : r ∈ (nowOp U Z j g N d a K i (.ora z) R).support) : r.2.1.1.table z = some r.1 ∧
    (∀ y x, R.1.1.table y = some x → r.2.1.1.table y = some x) ∧ r.2.1.1.view = R.1.1.view := by
  obtain ⟨w, hw, rfl⟩ := mem_nowHost.1 hr
  rcases (mem_ora hw).2 with ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp only [e']
  · exact ⟨e, fun _ _ h => h, trivial⟩
  · refine ⟨update_self .., fun y x hy => ?_, trivial⟩
    rwa [update_of_ne fun c => by subst c; rw [e] at hy; cases hy]
/-- The values that a party read for the members stand in the table. -/
theorem mem_members {α : Type} {S : Finset (Party Γ.ρ)} {x₀ : α} {f : Party Γ.ρ → Code Γ α} {Has : Party Γ.ρ → α → Table Γ → Prop}
    (mono : ∀ l x T T', (∀ y w, T y = some w → T' y = some w) → Has l x T → Has l x T')
    (step : ∀ l R, ∀ r ∈ (lawWith (nowOp U Z j g N d a K i) (f l) R).support,
      Has l r.1 r.2.1.1.table ∧ ∀ y w, R.1.1.table y = some w → r.2.1.1.table y = some w) :
    ∀ r ∈ (lawWith (nowOp U Z j g N d a K i) (forMembers S x₀ f) R).support, ∀ l ∈ S, Has l (r.1 l) r.2.1.1.table := by
  intro r hr l hl
  refine each_inv _ (fun D R => ∀ l x, D l = some x → l ∈ S → Has l x R.1.1.table) (fun m D R _ hD r hr l x e hl => ?_) nofun r hr l _ rfl hl
  by_cases c : m ∈ S
  · rw [if_pos c] at hr
    by_cases c : l = m
    · subst c; rw [update_self] at e; cases e; exact (step _ _ r hr).1
    · exact mono _ _ _ _ (step _ _ r hr).2 (hD l x (by rwa [update_of_ne c] at e) hl)
  · rw [if_neg c] at hr
    rw [mem_lawWith_pure.1 hr]
    exact hD l x (by rwa [update_of_ne fun e : l = m => c (e ▸ hl)] at e) hl
theorem mem_commits {S} : ∀ r ∈ (lawWith (nowOp U Z j g N d a K i) (forMembers S 0 fun l => op (.ora (.padCommit id l b (seeds l)))) R).support,
    ∀ l ∈ S, r.2.1.1.table (.padCommit id l b (seeds l)) = some (r.1 l) :=
  mem_members (Has := fun l x T => T (.padCommit id l b (seeds l)) = some x) (fun _ _ _ _ m h => m _ _ h) fun l R r hr => by
    rw [op, lawWith_call] at hr; exact ⟨(mem_now_ora hr).1, (mem_now_ora hr).2.1⟩
theorem mem_score_pads {S m} : ∀ r ∈ (lawWith (nowOp U Z j g N d a K i) (forMembers S 0 fun l => op (.ora (.cellPad id l b (seeds l) m))) R).support,
    ∀ l ∈ S, r.2.1.1.table (.cellPad id l b (seeds l) m) = some (r.1 l) :=
  mem_members (Has := fun l x T => T (.cellPad id l b (seeds l) m) = some x) (fun _ _ _ _ m h => m _ _ h) fun l R r hr => by
    rw [op, lawWith_call] at hr; exact ⟨(mem_now_ora hr).1, (mem_now_ora hr).2.1⟩
theorem runs_reads {α : Type} {S : Finset (Party Γ.ρ)} {x₀ : α} {f : Party Γ.ρ → Code Γ α}
    (hf : ∀ l, Runs (fun y => ∃ z, y = .ora z) (fun _ => True) (f l)) : Runs (fun y => ∃ z, y = .ora z) (fun _ => True) (forMembers S x₀ f) :=
  (Runs.each (f := fun l => if l ∈ S then f l else pure x₀) (P := fun _ _ => True) fun l =>
    Runs.ite (fun _ => hf l) fun _ => Runs.pure trivial).mono (fun _ h => h) fun _ _ => trivial
theorem runs_read (z : Ora Γ) : Runs (fun y => ∃ z, y = .ora z) (fun _ => True) (op (.ora z)) := Runs.call ⟨_, rfl⟩

/-! ## The loop over attempts -/
variable (j g N d a i id b v seeds) in
/-- The state is sane, and it shows the view of party `i` with the seeds of the members `S`. -/
def Steady (S : Finset (Party Γ.ρ)) (t : Top Γ) (R : NowSt U Z) : Prop := Sane U Z j g N (keyOf d a).pub t R.1.1 R.2.1.1 ∧
  R.1.1.view (id, b, i) = some v ∧ ∀ l ∈ S, R.1.1.table (.padCommit id l b (seeds l)) = some (v.cms l)
/-- A mark is set. -/
abbrev Marked (R : NowSt U Z) : Prop := R.1.2.clash ∨ R.1.2.late
theorem marked_run {α : Type} (p : Code Γ α) (e : Marked R) : ∀ r ∈ (lawWith (nowOp U Z j g N d a K i) p R).support, Marked r.2 :=
  lawWith_inv (h := nowOp U Z j g N d a K i) (Inv := Marked) (fun x _ => marks_stay (y := .act i x)) p e
theorem steady_ora (h0 : SaneAt 0) (hρ : Γ.Δ.OnRows) {S z} (H : Steady j g N d a i id b v seeds S t R) :
    ∀ r ∈ (nowOp U Z j g N d a K i (.ora z) R).support, Marked r.2 ∨ Steady j g N d a i id b v seeds S t r.2 := fun r hr => by
  have := h0 Γ hρ U Z j g N d a K (.oracle (.inr z)) rfl t R H.1 _ (by rw [now_oracle (i := i)]; exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
  have e := mem_now_ora hr
  exact (or_assoc.2 this).imp_right fun s => ⟨s, e.2.2 ▸ H.2.1, fun l hl => e.2.1 _ _ (H.2.2 l hl)⟩
theorem steady_reads (h0 : SaneAt 0) (hρ : Γ.Δ.OnRows) {α : Type} {p : Code Γ α} (hp : Runs (fun y => ∃ z, y = .ora z) (fun _ => True) p) {S}
    (H : Steady j g N d a i id b v seeds S t R) :
    ∀ r ∈ (lawWith (nowOp U Z j g N d a K i) p R).support, Marked r.2 ∨ Steady j g N d a i id b v seeds S t r.2 := fun r hr =>
  (hp.law (J := fun R => Marked R ∨ Steady j g N d a i id b v seeds S t R) (fun _ _ ⟨_, e⟩ H r hr => by
    subst e; exact H.elim (fun m => .inl (marks_stay (y := .act i (.ora _)) m r hr)) fun H => steady_ora h0 hρ H r hr) (.inr H) r hr).2
/-- The part of a score that follows the read of the share. -/
theorem steady_rest (hρ : Γ.Δ.OnRows) {picks o ch q} {m : ℕ} {pads : Party Γ.ρ → Pad 11} (hh : (t.2 i).pools id = some h)
    (hs : h.stage b = .scored ct picks o) (hm : picks m = none) (hK : m < h.order.K) (H : Steady j g N d a i id b v seeds h.set t R)
    (hq : R.1.1.pools id = some q) (hE : q.shares (h.order.number b m) ≠ none)
    (hp : ∀ l ∈ h.set, R.1.1.table (.cellPad id l b (seeds l) m) = some (pads l))
    (hc : pickAt g h.order.rules (keyOf d a).pub (muOf g (keyOf d a).pub.pk v.msg) (v.sums m - ∑ l ∈ h.set, trim h.order.rules.ten (pads l)) = some ch) :
    ∀ r ∈ (lawWith (lowHost U Z g N d a) (scoreRest U Z i id h.set h.order (h.order.number b m) ch R.1.1) R.2).support,
      Steady j g N d a i id b v seeds h.set (restage t i id h b (.scored ct (update picks m (some ch)) (update o m r.1.1))) ((r.1.2, R.1.2), r.2) := by
  intro r hr
  obtain ⟨-, p, ω, z, y, hp', a1, -, -, -, -, -, -, hz, O, hy, a2, a3, -⟩ := H.1.ready hh hs hm hK
  obtain rfl : p = q := Option.some.inj (hp'.symm.trans hq)
  rw [a1.2] at hr hE hc
  obtain ⟨E, hE⟩ := Option.ne_none_iff_exists'.1 hE
  obtain ⟨x, z', e1, e2, e3, e4⟩ := mem_scoreRest U Z g N d a _ _ _ hz ⟨a2, a3, pickAt_fit hc⟩ hy r hr
  refine ⟨?_, by simp only [e2]; exact H.2⟩
  simp only [e2, e3]
  have pick : lead U p.set j = i → ∃ f, z.closed = some (some ch, f) := fun e => by
    rw [← hc, a1.1]; exact H.1.picked hq (a1.2 ▸ hK) (e ▸ H.2.1) (a1.1 ▸ H.2.2) (a1.1 ▸ hp) hz
  have bit : ∀ w, z.drawn i = some w → x.2 = decide (¬ w.2.1.1.Proves (Γ.row p.order.row) w.2.1.2.1 ch w.2.1.2.2.1 x.1) := fun w hw => by
    obtain rfl : w = y := Option.some.inj (hw.symm.trans hy); exact O.team.2.2 ▸ e1
  rcases e4 with ⟨e4, rfl⟩ | ⟨e4, w, f, rfl, e5⟩
  · exact H.1.score (rows_T hρ) hh hs hm hK hq hz hE ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl bit (.inl ⟨e4, rfl⟩) pick
  · refine H.1.score (rows_T hρ) hh hs hm hK hq hz hE ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl bit (.inr ⟨e4, w, rfl, ?_⟩) pick
    simpa only [hq, Option.bind_some, hE, Option.getD_some, a1.1] using e5
/-- A corrupt member of the pool, which may read its share. -/
theorem Sane.reader {k s} {c : Core U Z} (H : Sane U Z j g N k t s c) (hρ : Γ.Δ.OnRows) {p} (hp : s.pools id = some p) (ht : p.tag ≠ none) :
    ∃ l ∈ U.1, l ∈ p.joined :=
  let P := H.pools id p hp; let ⟨l, hl⟩ := (meets_both U hρ P.size.1).1
  ⟨l, (mem_inter.1 hl).2, P.entries.1 l (P.entries.2 ht l (mem_inter.1 hl).1)⟩
theorem steady_score (h1 : SaneAt 1) (hρ : Γ.Δ.OnRows) {picks o ch} {m : ℕ} {pads : Party Γ.ρ → Pad 11}
    (hh : (t.2 i).pools id = some h) (hs : h.stage b = .scored ct picks o) (hm : picks m = none) (hK : m < h.order.K)
    (H : Steady j g N d a i id b v seeds h.set t R) (hp : ∀ l ∈ h.set, R.1.1.table (.cellPad id l b (seeds l) m) = some (pads l))
    (hc : pickAt g h.order.rules (keyOf d a).pub (muOf g (keyOf d a).pub.pk v.msg) (v.sums m - ∑ l ∈ h.set, trim h.order.rules.ten (pads l)) = some ch) :
    ∀ r ∈ (nowOp U Z j g N d a K i (.score id h.set h.order (h.order.number b m) ch) R).support, Marked r.2 ∨ Steady j g N d a i id b v seeds h.set
      (restage t i id h b (.scored ct (update picks m (some ch)) (update o m r.1))) r.2 := by
  intro r hr
  obtain ⟨-, p, -, -, -, hq, a0, a1, a2, a3, -⟩ := H.1.ready hh hs hm hK
  have lt : h.order.number b m < p.order.size := by rw [a0.2]; exact number_lt a2 (a0.2 ▸ hK)
  obtain ⟨l, hl, a4⟩ := H.1.reader hρ hq a3
  rw [nowOp, now_score U Z j g N d a K hq a1 a4 lt] at hr
  obtain ⟨w, hw, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have := h1 Γ hρ U Z j g N d a K (.ideal (some l) (.share id (h.order.number b m))) rfl t R H.1 _
    (by rw [now_ideal hl]; exact (PMF.mem_support_map_iff ..).2 ⟨w, hw, rfl⟩)
  obtain ⟨sh, e1, e2⟩ := mem_now_share U Z j g N d a K hq a4 lt w hw
  refine (or_assoc.2 this).imp_right fun s => ?_
  exact steady_rest hρ hh hs hm hK (R := w.2) (q := { p with shares := sh }) ⟨s, by rw [e2]; exact H.2⟩ (by rw [e2]; exact update_self ..) e1
    (by rw [e2]; exact hp) hc x hx
variable (id b v seeds) in
/-- One pass of the loop. -/
def scorePass (k : Public) (S : Finset (Party Γ.ρ)) (B : Order Γ) (mu : Bytes) (n : Fin B.K) : Code Γ (Option Chal × Score) := do
  let pads ← forMembers S 0 fun l => op (.ora (.cellPad id l b (seeds l) n))
  let c ← steer B.rules k mu (v.sums n - ∑ l ∈ S, trim B.rules.ten (pads l))
  (c, ·) <$> c.elim (pure 0) fun c => op (.score id S B (B.number b n) c)
variable (t i id h b ct) in
/-- The ledgers with the passes `D` that are done. -/
abbrev partly (D : Fin h.order.K → Option (Option Chal × Score)) : Top Γ :=
  restage t i id h b (.scored ct (padWith none fun n => (D n).bind (·.1)) (padWith 0 fun n => (D n).elim 0 (·.2)))
theorem partly_none : partly t i id b h ct (fun _ => none) = restage t i id h b (.scored ct (fun _ => none) fun _ => 0) := by
  rw [partly]; congr <;> funext n <;> simp [padWith]
theorem partly_void {D m} (hm : D m = none) : partly t i id b h ct (update D m (some (none, 0))) = partly t i id b h ct D := by
  have e1 : (fun n => (update D m (some (none, 0)) n).bind (·.1)) = fun n => (D n).bind (·.1) := by
    funext n; by_cases e : n = m <;> simp [e, hm]
  have e2 : (fun n => (update D m (some (none, 0)) n).elim 0 (·.2)) = fun n => (D n).elim 0 (·.2) := by
    funext n; by_cases e : n = m <;> simp [e, hm]
  rw [partly, e1, e2]
theorem partly_next {D} {m : Fin h.order.K} {ch : Chal} {x : Score} : restage (partly t i id b h ct D) i id
    { h with stage := update h.stage b (.scored ct (padWith none fun n => (D n).bind (·.1)) (padWith 0 fun n => (D n).elim 0 (·.2))) } b
    (.scored ct (update (padWith none fun n => (D n).bind (·.1)) m (some ch)) (update (padWith 0 fun n => (D n).elim 0 (·.2)) m x)) =
    partly t i id b h ct (update D m (some (some ch, x))) := by
  have pad {α : Type} (x₀ y : α) (f : Fin h.order.K → α) : update (padWith x₀ f) m y = padWith x₀ (update f m y) := by
    funext n
    by_cases e : n = m
    · rw [e, update_self, padWith_fin, update_self]
    · rw [update_of_ne e]; unfold padWith; split
      · rw [update_of_ne fun c => e (congrArg Fin.val c)]
      · rfl
  rw [restage_restage, pad, pad, partly]; congr <;> funext n <;> by_cases e : n = m <;> simp [e]
theorem steady_pass (h0 : SaneAt 0) (h1 : SaneAt 1) (hρ : Γ.Δ.OnRows) {D m} (hm : D m = none)
    (H : Steady j g N d a i id b v seeds h.set (partly t i id b h ct D) R) :
    ∀ r ∈ (lawWith (nowOp U Z j g N d a K i) (scorePass id b v seeds (keyOf d a).pub h.set h.order (muOf g (keyOf d a).pub.pk v.msg) m) R).support,
      Marked r.2 ∨ Steady j g N d a i id b v seeds h.set (partly t i id b h ct (update D m (some r.1))) r.2 := by
  intro r hr
  obtain ⟨w, hw, hr⟩ := mem_lawWith_seq.1 hr
  rcases steady_reads h0 hρ (runs_reads fun l => runs_read (.cellPad id l b (seeds l) m)) H w hw with e | H'
  · exact .inl (marked_run _ e r hr)
  rw [lawWith_seq, lawWith_steer (now_act_hash g U Z j N d a K i · w.2), PMF.pure_bind] at hr
  obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
  rcases hc : pickAt g h.order.rules (keyOf d a).pub (muOf g (keyOf d a).pub.pk v.msg) (v.sums m - ∑ l ∈ h.set, trim h.order.rules.ten (w.1 l)) with _ | ch <;>
    simp only [hc, Option.elim] at hx ⊢
  · rw [mem_lawWith_pure.1 hx, partly_void hm]; exact .inr H'
  · rw [op, lawWith_call] at hx
    rw [← partly_next]
    exact steady_score h1 hρ restage_at (update_self ..) ((padWith_fin ..).trans (by simp [hm])) m.2 H' (mem_score_pads w hw) hc x hx

theorem saneAt5_of (h0 : SaneAt 0) (h1 : SaneAt 1) : SaneAt 5 := by
  intro Γ hρ U Z j g N d a K x hx
  obtain ⟨i, run, id, b, seeds, rfl⟩ : ∃ i run id b seeds, x = .step i run (.inr (.score id b seeds)) := by
    unfold kind at hx
    split at hx <;> first | exact ⟨_, _, _, _, _, rfl⟩ | cases hx
  refine keepsSane_step fun t R H hi _ r hr => ?_
  have log {l R} {out : Said Γ} (H : Sane U Z j g N (keyOf d a).pub (t.1, l) R.1.1 R.2.1.1) :
      Fine U Z j g N d a (t.1.add (.step i run (.inr (.score id b seeds)) out []), l) R := .inr (.inr (H.logged _ rfl))
  have refuse {R : NowSt U Z} (H : Sane U Z j g N (keyOf d a).pub t R.1.1 R.2.1.1) :
      Fine U Z j g N d a (t.1.add (.step i run (.inr (.score id b seeds)) .refused []), update t.2 i (t.2 i)) R :=
    log (by rwa [update_eq_self])
  simp only [control] at hr
  split at hr
  · rename_i h hh
    split at hr
    · rename_i v ct hs
      obtain ⟨-, p, -, -, -, -, o⟩ := H.ledgers i id h hh
      have o := (o b).1
      rw [hs] at o
      obtain ⟨w, hw, hr⟩ := mem_lawWith_seq.1 hr
      rcases steady_reads (seeds := seeds) (S := ∅) h0 hρ (runs_reads fun l => runs_read (.padCommit id l b (seeds l)))
        ⟨H, o.1.1, nofun⟩ w hw with e | H'
      · exact or_assoc.1 (.inl (marked_run _ e r hr))
      split_ifs at hr with e
      · rw [lawWith_seq, lawWith_digest (now_act_hash g U Z j N d a K i · w.2), PMF.pure_bind] at hr
        obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
        rw [mem_lawWith_pure.1 hr]
        rcases each_inv (scorePass id b v seeds (keyOf d a).pub h.set h.order (muOf g (keyOf d a).pub.pk v.msg))
          (fun D R => Marked R ∨ Steady j g N d a i id b v seeds h.set (partly t i id b h ct D) R)
          (fun m D R hm H r hr => H.elim (fun e => .inl (marked_run _ e r hr)) fun H => steady_pass h0 h1 hρ hm H r hr)
          (.inr ⟨partly_none ▸ H'.1.begun hh hs, H'.2.1, fun l hl => e l hl ▸ mem_commits w hw l hl⟩) x hx with e | H''
        · exact or_assoc.1 (.inl e)
        · exact log H''.1
      · rw [mem_lawWith_pure.1 hr]; exact refuse H'.1
    · rw [mem_lawWith_pure.1 hr]; exact refuse H
  · rw [mem_lawWith_pure.1 hr]; exact refuse H

end Glaze.Game.Sess

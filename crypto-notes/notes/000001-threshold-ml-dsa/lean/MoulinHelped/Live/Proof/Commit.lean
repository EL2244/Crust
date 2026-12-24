import MoulinHelped.Live.Proof.Invariant
import MoulinMajority.Live.Proof.Means
import MoulinHelped.Live.Proof.MiddleGame
import MoulinMajority.Live.Proof.Potential
/-! # One move of the middle game adds at most one batch, whose values have the ideal law -/
open MoulinMajority
open Common
noncomputable section
namespace MoulinHelped.Live
open Classical Shared.Games Moulin.Proof Common MeasureTheory
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

theorem fixed_midHost (g : Oracles) (x : Move G) (z : World G × State G × Bool) :
    fixed g (middleHost x z) = step Task.plan (midMode g) x (z.1, z.2) := by
  simp only [step, middleHost, Hop.fixed_map, StateT.run]
  rw [(midHom_carries g).answer Task.plan x z.1]
  rfl

theorem step_parts (g : Oracles) (x : Move G) (w : World G) (s : State G × Bool) :
    step Task.plan (midMode g) x (w, s) = (w.ahead s.1.takes x).bind (MoveOutcome.rest w (midMode g) s) :=
  (parts G).1 (laterOn G g midHooks) (midMode g) x w s link_mid_plain

theorem avg_le_of {β : Type} (P : PMF β) (F : β → ℝ≥0∞) (K : ℝ≥0∞) (h : ∀ b ∈ P.support, F b ≤ K) : avg P F ≤ K := by
  unfold avg
  calc ∑' b, P b * F b ≤ ∑' b, P b * K := ENNReal.tsum_le_tsum fun b => by
        by_cases hb : b ∈ P.support
        · exact mul_le_mul_of_nonneg_left (h b hb) zero_le
        · rw [(PMF.apply_eq_zero_iff P b).2 hb, zero_mul, zero_mul]
    _ = K := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem avg_mono' {β : Type} (P : PMF β) {F F' : β → ℝ≥0∞} (h : ∀ b ∈ P.support, F b ≤ F' b) : avg P F ≤ avg P F' := by
  unfold avg
  exact ENNReal.tsum_le_tsum fun b => by
    by_cases hb : b ∈ P.support
    · exact mul_le_mul_of_nonneg_left (h b hb) zero_le
    · rw [(PMF.apply_eq_zero_iff P b).2 hb, zero_mul, zero_mul]

theorem first_facts {g : Oracles} {w₀ w : World G} {s : State G} {ds : List (Due G)} {a : PrepRun G} {κ : PrepResult G} {I : SessionId G}
    (firsts : Firsts) (hG : G.Ok) (W : Well w₀ g s ds) (ps : w₀.Passing s.takes w a κ I)
    (hn : w₀.committed.lookup I = none) : a.transcript.task.Ok ∧ (w.due a κ s).base.sid = some I ∧ (∃ n ∈ w.index a.transcript, n < G.maxRuns) ∧
      w.committed.countP (·.1.1.cap.1 = a.transcript.task.cap.1) < a.transcript.task.cap.2 := by
  have sane := ps.sane
  rw [hn, if_neg (by simp)] at sane
  have owes : w.Owes ds := by
    unfold World.Owes; rw [ps.grows.passed]
    exact W.owes.imp fun D y h => ⟨h.1, ps.grows.pays D h.2⟩
  obtain ⟨h1, -, h3, h4, -⟩ := firsts G w ds a κ I s hG sane owes ps.run.1 ps.run.2.1 ps.run.2.2
  obtain ⟨y, hy, hr, pay⟩ := (h1 0).get (List.getElem?_concat_length ..)
  rw [owes.length, World.with, List.getElem?_concat_length] at hy
  obtain rfl := Option.some.inj hy
  exact ⟨pay.ok, hr, h3, h4⟩
def batchOf {x : Move G} : MoveOutcome x → Option (World G × PrepRun G × PrepResult G)
  | .pass w' a κ _ => if (∃ I ∈ a.transcript.sid, w'.committed.lookup I = none) ∧ (a.transcript.task matches .batch ..) ∧ w'.Sound Task.plan a.transcript then
      some (w', a, κ) else none
  | _ => none

def wideOf (a : PrepRun G) (u : Fin 1301 → ℤ) : Party G → OutputShares :=
  fun j => Pi.single .wideMask (if a.transcript.task matches .keygen _ ∧ a.transcript.task.IsLeader j then wideVals u else 0)

variable {Values : Type} (V : World G × State G × Bool → List Values)
  (q : List Values → X Bool) (wt : ℕ → ℝ≥0∞)

def payOf (g : Oracles) (r : World G × State G × Bool) : ℝ≥0∞ :=
  if r.2.2 = true then 0 else wt (V r).length * fixed g (q (V r)) true

theorem rest_same (g : Oracles) (w : World G) (s : State G × Bool) {x : Move G} (y : MoveOutcome x)
    (keep : ∀ r ∈ (MoveOutcome.rest w (midMode g) s y).support, r.2.2.2 = false → V (r.2.1, r.2.2) = V (w, s)) :
    avg (MoveOutcome.rest w (midMode g) s y) (fun r => payOf V q wt g (r.2.1, r.2.2)) ≤ wt (V (w, s)).length * fixed g (q (V (w, s))) true := by
  refine avg_le_of _ _ _ fun r hr => ?_
  unfold payOf
  split_ifs with h
  · exact zero_le
  · rw [keep r hr (by simpa using h)]

theorem rest_new (g : Oracles) (w : World G) (s : State G × Bool) {x : Move G} (w' : World G) (a : PrepRun G) (κ : PrepResult G)
    (f : Response G → x.Reply) (I : SessionId G) (next : OutputShares → List Values) (hI : a.transcript.sid = some I) (hl : (w'.committed.lookup I).isSome = false)
    (sound : w'.Sound Task.plan a.transcript) (idx : ∃ n ∈ w'.index a.transcript, n < G.maxRuns)
    (hN : ∀ aim ∈ (w'.idealOn Task.blurred a κ).support, ∀ π u, ∀ r ∈ ((laterOn G g midHooks).enter ((w'.with I (w'.added a κ aim π + wideOf a u)).entryAt I a κ) s).support,
      r.2.2 = false → V (w'.with I (w'.added a κ aim π + wideOf a u), r.2) = next aim) :
    avg (MoveOutcome.rest w (midMode g) s (MoveOutcome.pass (x := x) w' a κ f)) (fun r => payOf V q wt g (r.2.1, r.2.2)) ≤
      avg (w'.idealOn Task.blurred a κ) fun aim => wt (next aim).length * fixed g (q (next aim)) true := by
  simp only [MoveOutcome.rest, hI, Option.elim, hl, Bool.false_eq_true, if_false]
  rw [avg_bind]
  have e1 : (midMode g).firstCommit w' a κ s = (((w'.idealOn Task.blurred a κ).bind fun aim => (unif (Table G)).bind fun π =>
      (each 1301 fun _ => gauss sW).map fun u => (w'.added a κ aim π + wideOf a u, s)) : PMF ((Party G → OutputShares) × (laterOn G g midHooks).σ)) := by
    simp only [midMode, midOn, mode', sound, not_true_eq_false, and_false, if_false, idx, if_true, Above.pick]
    unfold Above.pick
    show (PMF.map (fun v => (v, s)) ((w'.idealOn Task.blurred a κ).bind fun aim => (unif (Table G)).bind fun π => PMF.pure (w'.added a κ aim π))).bind
      (fun z : (Party G → OutputShares) × (State G × Bool) => (PMF.map (fun u => (u, z.2)) (each 1301 fun _ => gauss sW)).bind
        fun y : (Fin 1301 → ℤ) × (State G × Bool) => PMF.pure (z.1 + wideOf a y.1, y.2)) = _
    simp only [PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rfl
  change avg (PMF.map _ ((midMode g).firstCommit w' a κ s)) _ ≤ _
  rw [avg_map', e1, avg_bind]
  refine avg_mono' _ fun aim ha => avg_le_of _ _ _ fun z hz => ?_
  simp only [Function.comp]
  rw [PMF.mem_support_bind_iff] at hz
  obtain ⟨π, -, hz⟩ := hz
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
  refine avg_le_of _ _ _ fun r hr => ?_
  obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  unfold payOf
  split_ifs with h
  · exact zero_le
  · dsimp only
    rw [hN aim ha π u r' hr' (by simpa using h)]

def NoBatch (w w' : World G) : Prop := w'.committed = w.committed ∨ ∃ I v, w'.committed = w.committed ++ [(I, v)] ∧ ¬ (I.1 matches .batch ..)

theorem rest_noBatch (hG : G.Ok) {g : Oracles} {w : World G} {s : State G} {ds} (W : Well w g s ds) {x : Move G} {y : MoveOutcome x}
    (hy : y ∈ (w.ahead s.takes x).support) (hb : batchOf y = none) :
    ∀ r ∈ (MoveOutcome.rest w (midMode g) (s, false) y).support, r.2.2.2 = false → NoBatch w r.2.1 := by
  intro r hr un
  have F := (fronts_holds G w s.takes x hG W.sane).2 y hy
  cases y with
  | said b w' => cases (PMF.mem_support_pure_iff ..).1 hr; exact .inl F.2.1.passed
  | late y f => obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact .inl rfl
  | pass w' a κ f =>
    obtain ⟨I, P⟩ := F
    have pw := P.grows.passed
    simp only [MoveOutcome.rest, P.run.2.2, Option.elim] at hr
    obtain ⟨z₁, h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨v, h3, rfl⟩ := (PMF.mem_support_map_iff ..).1 h2
    obtain ⟨v', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h3
    split_ifs at h1 with lk
    · cases (PMF.mem_support_pure_iff ..).1 h1; exact .inl pw
    · obtain ⟨e, he, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
      have st := mid_first_state w' a κ (s, false) e he
      by_cases sd : w'.Sound Task.plan a.transcript
      · refine .inr ⟨I, e.1, by rw [← pw]; rfl, fun bt => ?_⟩
        rw [rid_fst P.run.2.2] at bt
        simp only [batchOf] at hb
        rw [if_pos ⟨⟨I, P.run.2.2, Option.not_isSome_iff_eq_none.1 lk⟩, bt, sd⟩] at hb
        cases hb
      · rw [if_neg sd] at st
        have : e.2.2 = false := un
        rw [st] at this; cases this

variable (vs : World G × State G × Bool → World G → PrepRun G → PrepResult G → OutputShares → List Values)
structure Reads : Prop where
  keep : ∀ (g : Oracles) (z : World G × State G × Bool) x, Reached (g := g) z → z.2.2 = false →
    ∀ r ∈ (step Task.plan (midMode g) x z).support, r.2.2.2 = false → NoBatch z.1 r.2.1 → V r.2 = V z
  adds : ∀ (g : Oracles) (z : World G × State G × Bool) w' a κ I, Reached (g := g) z → z.2.2 = false →
    z.1.Passing z.2.1.takes w' a κ I →
    (∃ (x : Move G) (f : Response G → x.Reply), MoveOutcome.pass (x := x) w' a κ f ∈ (z.1.ahead z.2.1.takes x).support) →
    z.1.committed.lookup I = none → (a.transcript.task matches .batch ..) → w'.Sound Task.plan a.transcript →
    ∀ aim ∈ (w'.idealOn Task.blurred a κ).support, ∀ π u,
      ∀ r ∈ ((Mid G g).enter ((w'.with I (w'.added a κ aim π + wideOf a u)).entryAt I a κ) z.2).support, r.2.2 = false →
      V (w'.with I (w'.added a κ aim π + wideOf a u), r.2) = vs z w' a κ aim

def nextVals (z : World G × State G × Bool) (x : Move G) : PMF (List Values) :=
  (z.1.ahead z.2.1.takes x).bind fun y => match batchOf y with
    | none => .pure (V z)
    | some ξ => (ξ.1.idealOn Task.blurred ξ.2.1 ξ.2.2).map (vs z ξ.1 ξ.2.1 ξ.2.2)

variable {V vs}
theorem step_fixed (hG : G.Ok) (R : Reads V vs) {g : Oracles} {z : World G × State G × Bool} (h : Reached (g := g) z)
    (un : z.2.2 = false) (x : Move G) : avg (step Task.plan (midMode g) x z) (fun r => payOf V q wt g r.2) ≤
      avg (nextVals V vs z x) fun l => wt l.length * fixed g (q l) true := by
  obtain ⟨w, s, b⟩ := z
  obtain rfl : b = false := un
  obtain ⟨ds, W, -⟩ := invM hG logged_carriedM h rfl
  have keep := R.keep g _ x h rfl
  have e := step_parts g x w (s, false)
  erw [e] at keep ⊢
  rw [nextVals]
  erw [avg_bind, avg_bind]
  refine avg_mono' _ fun y hy => ?_
  cases hb : batchOf y with
  | none =>
    rw [avg_pure]
    exact rest_same V q wt g w (s, false) y fun r hr un =>
      keep r ((PMF.mem_support_bind_iff ..).2 ⟨y, hy, hr⟩) un (rest_noBatch hG W hy hb r hr un)
  | some ξ =>
    have F := (fronts_holds G w s.takes x hG W.sane).2 y hy
    cases y with
    | said => cases hb
    | late => cases hb
    | pass w' a κ f =>
      obtain ⟨I, P⟩ := F
      simp only [batchOf] at hb
      split_ifs at hb with c
      obtain rfl := Option.some.inj hb
      obtain ⟨⟨I', hI', lk⟩, bt, sd⟩ := c
      obtain rfl : I = I' := Option.some.inj (P.run.2.2.symm.trans hI')
      have lk' : w.committed.lookup I = none := P.grows.passed ▸ lk
      rw [avg_map']
      exact rest_new V q wt g w (s, false) w' a κ f I (vs (w, s, false) w' a κ) P.run.2.2 (by rw [lk]; rfl) sd
        (first_facts firsts_holds hG W P lk').2.2.1 (R.adds g (w, s, false) w' a κ I h rfl P ⟨x, f, hy⟩ lk' bt sd)

def Reach (z : World G × State G × Bool) (T : Tab Ora.Ans) : Prop := ∀ g : Oracles, Common.Agrees T g → Reached (g := g) z
theorem reach_init : Reach (G := G) (World.empty, GameState.init.2, false) fun _ => none := fun _ _ => Relation.ReflTransGen.refl
theorem reach_step {z : World G × State G × Bool} {T} (h : Reach z T) (x : Move G) :
    ∀ r ∈ (lazyT Ora.law (middleHost x z) T).support, Reach r.1.2 r.2 := fun r hr g hg =>
  (h g ((grows _ _ r hr).agrees hg)).tail ⟨x, by cases x with | online y => cases y <;> simp [CoordRuns.Holds] | _ => simp [CoordRuns.Holds], r.1.1,
    fixed_midHost g x z ▸ lazyT_support_all Ora.law _ T r hr g hg⟩
theorem lost_step {z : World G × State G × Bool} (d : z.2.2 = true) (x : Move G) (T : Tab Ora.Ans) :
    ∀ r ∈ (lazyT Ora.law (middleHost x z) T).support, r.1.2.2.2 = true := fun r hr =>
  let ⟨g, _, m⟩ := lazyT_support Ora.law _ T r hr
  mid_lost_stays x z d r.1 (fixed_midHost g x z ▸ m)

theorem pass_step (hG : G.Ok) (R : Reads V vs) {z : World G × State G × Bool} {T : Tab Ora.Ans} (h : Reach z T) (un : z.2.2 = false)
    (x : Move G) : ∑' r, lazyT Ora.law (middleHost x z) T r *
        (if r.1.2.2.2 = true then 0 else wt (V r.1.2).length * lazy Ora.law (q (V r.1.2)) r.2 true) ≤
      avg (nextVals V vs z x) fun l => wt l.length * lazy Ora.law (q l) T true := by
  have : ∀ o : Ora, Countable o.Ans := fun o => by cases o <;> infer_instance
  let : ∀ o : Ora, MeasurableSpace o.Ans := fun _ => ⊤
  have : ∀ o : Ora, DiscreteMeasurableSpace o.Ans := fun _ => ⟨fun _ => trivial⟩
  have left := lazyT_weighted Ora.law (middleHost x z) (fun r => if r.2.2.2 = true then 0 else wt (V r.2).length) (fun r => q (V r.2)) T
  have right := lazyT_weighted Ora.law (sample (nextVals V vs z x)) (fun l => wt l.length) q T
  simp only [ite_mul, zero_mul] at left
  have e : ∑' r, lazyT Ora.law (sample (nextVals V vs z x)) T r * (wt r.1.length * lazy Ora.law (q r.1) r.2 true) =
      avg (nextVals V vs z x) fun l => wt l.length * lazy Ora.law (q l) T true :=
    avg_map' (nextVals V vs z x) (·, T) fun r => wt r.1.length * lazy Ora.law (q r.1) r.2 true
  rw [left, ← e, right]
  refine lintegral_mono fun g => ?_
  rw [fixed_midHost, Lifted.fixed_sample']
  exact step_fixed q wt hG R (h _ fun o v e => by simp [cover, e]) un x

def passes (z : World G × State G × Bool) (x : Move G) : PMF (Option (World G × PrepRun G × PrepResult G)) :=
  (z.1.ahead z.2.1.takes x).map batchOf
theorem passes_facts (hG : G.Ok) {g : Oracles} {z : World G × State G × Bool} (h : Reached (g := g) z) (un : z.2.2 = false) {x : Move G}
    {ξ} (hξ : some ξ ∈ (passes z x).support) : ∃ I, z.1.Passing z.2.1.takes ξ.1 ξ.2.1 ξ.2.2 I ∧ z.1.committed.lookup I = none ∧
      (ξ.2.1.transcript.task matches .batch ..) ∧ ξ.1.Sound Task.plan ξ.2.1.transcript := by
  obtain ⟨y, hy, hb⟩ := (PMF.mem_support_map_iff ..).1 hξ
  obtain ⟨ds, W, -⟩ := invM hG logged_carriedM h un
  have F := (fronts_holds G z.1 z.2.1.takes x hG W.sane).2 y hy
  cases y with
  | said => cases hb
  | late => cases hb
  | pass w' a κ f =>
    obtain ⟨I, P⟩ := F
    simp only [batchOf] at hb
    split_ifs at hb with c
    obtain rfl := Option.some.inj hb
    obtain ⟨⟨I', hI', lk⟩, bt, sd⟩ := c
    obtain rfl : I = I' := Option.some.inj (P.run.2.2.symm.trans hI')
    exact ⟨I, P, P.grows.passed ▸ lk, bt, sd⟩
theorem pass_step_cons {vals : World G × State G × Bool → World G → PrepRun G → PrepResult G → OutputShares → Values} (hG : G.Ok)
    (R : Reads V fun z w' a κ aim => vals z w' a κ aim :: V z) {z : World G × State G × Bool} {T : Tab Ora.Ans} (h : Reach z T)
    (un : z.2.2 = false) (x : Move G) : ∑' r, lazyT Ora.law (middleHost x z) T r *
        (if r.1.2.2.2 = true then 0 else wt (V r.1.2).length * lazy Ora.law (q (V r.1.2)) r.2 true) ≤
      ∑' ξ, passes z x ξ * match ξ with
        | none => wt (V z).length * lazy Ora.law (q (V z)) T true
        | some ξ => wt ((V z).length + 1) * ∑' b, (ξ.1.idealOn Task.blurred ξ.2.1 ξ.2.2).map (vals z ξ.1 ξ.2.1 ξ.2.2) b *
            lazy Ora.law (q (b :: V z)) T true := by
  refine (pass_step q wt hG R h un x).trans_eq ?_
  rw [nextVals, avg_bind]
  refine Eq.trans (tsum_congr fun y => congrArg _ ?_) (avg_map' (z.1.ahead z.2.1.takes x) batchOf _).symm
  dsimp only [Function.comp]
  cases batchOf y with
  | none => exact avg_pure ..
  | some ξ =>
    dsimp only
    refine (avg_map' ..).trans (Eq.trans ?_ (congrArg (wt ((V z).length + 1) * ·)
      (avg_map' _ (vals z ξ.1 ξ.2.1 ξ.2.2) fun b => lazy Ora.law (q (b :: V z)) T true).symm))
    unfold avg
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun aim => mul_left_comm ..
end MoulinHelped.Live

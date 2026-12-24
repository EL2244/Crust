import Ml87.Glaze.Centred.JointTest.Statement.Redraw
import Ml87.Glaze.Centred.JointTest.Proof.Close
import Ml87.Glaze.Common.Tools.StatDist
import Ml87.Glaze.Common.Ladder.Proof.Interleave
import Ml87.Glaze.Common.Tools.Renyi
-- A copy of `Glaze.Centred.JointTest.Proof.Redraw` at the constants of ML-DSA-87.
/-! # Other draws: the game is a program over independent units, one for each attempt and place in a crew -/
noncomputable section
namespace JointTest.Proof
open Common Common.KeyOnly Common.Ladder Function Classical Test Real
open Finset hiding image
open scoped ENNReal

namespace Redraw
variable (T : Test)
/-- The calls on one signer's draws. -/
inductive Use | draw (B : T.Team) (i : T.Member) (tw : T.Twist) | score (c : Chal)
variable {T} in
abbrev Use.Ans : Use T → Type | draw .. => Option Pair | score _ => Option ℤ
inductive St (L : Type) | fresh | drawn (B : T.Team) (i : T.Member) (l : L) | done
abbrev Draw (L : Type) := T.Known → Key → T.Team → T.Member → T.Twist → PMF (L × Pair)
abbrev Score (L : Type) := T.Known → Key → T.Team → T.Member → L → Chal → PMF (ℤ × Bool)
variable {T} (κ : T.Known) (k : Key)

/-- One signer: a nonce, and then one score. -/
def unit {L : Type} (draw : Draw T L) (score : Score T L) : (y : Use T) → St T L → PMF (y.Ans × St T L)
  | .draw B i tw, .fresh => if i ∈ T.crew B then (draw κ k B i tw).map fun d => (some d.2, .drawn B i d.1) else .pure (none, .fresh)
  | .draw .., s => .pure (none, s)
  | .score c, .drawn B i l => if Fit c then (score κ k B i l c).map fun n => (some n.1, .done) else .pure (none, .drawn B i l)
  | .score _, s => .pure (none, s)

section One
variable {α : Type} {p : Prog (Use T) Use.Ans α}
theorem run_done (h : NoDraw p) : ∃ v, ∀ L (draw : Draw T L) score,
    (lawWith (unit κ k draw score) p .done).map Prod.fst = .pure v := by
  induction p with
  | ret a => exact ⟨a, fun _ _ _ => PMF.pure_map _ _⟩
  | draw => exact h.elim
  | ask x f ih =>
    cases x <;> obtain ⟨v, hv⟩ := ih none (h none) <;>
      exact ⟨v, fun L draw score => by rw [lawWith, unit, PMF.pure_bind, hv] <;> simp⟩

theorem run_drawn (h : NoDraw p) : ∃ (c : Option Chal) (g : ℤ → α), (∀ c' ∈ c, Fit c') ∧ ∀ L (draw : Draw T L) score B i l,
    (lawWith (unit κ k draw score) p (.drawn B i l)).map Prod.fst =
      (c.elim (pure 0) fun c => (·.1) <$> score κ k B i l c : PMF ℤ).map g := by
  induction p with
  | ret a => exact ⟨none, fun _ => a, by simp, fun _ _ _ _ _ _ => (PMF.pure_map _ _).trans (PMF.pure_map (fun _ => a) (0 : ℤ)).symm⟩
  | draw => exact h.elim
  | ask x f ih =>
    cases x with
    | draw B' i' tw =>
      obtain ⟨c, g, hc, e⟩ := ih none (h none)
      exact ⟨c, g, hc, fun L draw score B i l => by rw [lawWith, unit, PMF.pure_bind, e]; simp⟩
    | score c =>
      by_cases fit : Fit c
      · choose g hg using fun n : ℤ => run_done κ k (h (some n))
        refine ⟨some c, g, by simpa using fit, fun L draw score B i l => ?_⟩
        rw [lawWith, unit, if_pos fit, PMF.bind_map, PMF.map_bind, Option.elim, PMF.monad_map_eq_map, PMF.map_comp]
        exact congrArg _ (funext fun n => hg n.1 L draw score)
      · obtain ⟨c', g, hc, e⟩ := ih none (h none)
        exact ⟨c', g, hc, fun L draw score B i l => by rw [lawWith, unit, if_neg fit, PMF.pure_bind, e]⟩

theorem run_fresh (h : NoDraw p) : (∃ v, ∀ L (draw : Draw T L) score,
    (lawWith (unit κ k draw score) p .fresh).map Prod.fst = .pure v) ∨ ∃ B, ∃ i ∈ T.crew B, ∃ tw, ∃ (c : Pair → Option Chal)
    (g : Pair × ℤ → α), (∀ y, ∀ c' ∈ c y, Fit c') ∧ ∀ L (draw : Draw T L) score,
      (lawWith (unit κ k draw score) p .fresh).map Prod.fst = ((T.redraw L draw score).shows κ k B i tw c).map g := by
  induction p with
  | ret a => exact .inl ⟨a, fun _ _ _ => PMF.pure_map _ _⟩
  | draw => exact h.elim
  | ask x f ih =>
    have pass : ∀ r, (∀ L (draw : Draw T L) score, unit κ k draw score x .fresh = .pure (r, .fresh)) → _ := fun r e => by
      have := ih r (h r)
      simp only [← fun L draw score => show (lawWith (unit κ k draw score) (.ask x f) .fresh) =
        lawWith (unit κ k draw score) (f r) .fresh by rw [lawWith, e L draw score, PMF.pure_bind]] at this
      exact this
    cases x with
    | score c => exact pass none fun _ _ _ => rfl
    | draw B i tw =>
      by_cases hi : i ∈ T.crew B
      · choose c g hc e using fun y : Pair => run_drawn κ k (h (some y))
        refine .inr ⟨B, i, hi, tw, c, fun z => g z.1 z.2, hc, fun L draw score => ?_⟩
        rw [lawWith, unit, if_pos hi, PMF.bind_map, PMF.map_bind]
        refine Eq.trans (congrArg _ (funext fun d => e d.2 L draw score B i d.1)) (ext_mean fun φ => ?_)
        simp only [shows, mean_bind, mean_bind', mean_map, mean_pure']
      · exact pass none fun _ _ _ => if_neg hi

theorem noDraw_logged {Q : Type} {R : Q → Type} {p : Prog Q R α} (h : NoDraw p) (l : List (Σ x, R x)) :
    NoDraw (p.serve (fun x l => (fun r => (r, ⟨x, r⟩ :: l)) <$> call x) l) := by
  induction p generalizing l with
  | ret a => trivial
  | draw => exact h.elim
  | ask x f ih => exact fun r => ih r (h r) _

theorem unit_near {L L' : Type} {draw : Draw T L} {score} {draw' : Draw T L'} {score'} {a : ℝ} (ha : 1 < a) {r : ℝ≥0∞} (r1 : 1 ≤ r)
    (H : ∀ B, ∀ i ∈ T.crew B, ∀ tw c, (∀ y, ∀ c' ∈ c y, Fit c') →
      renyi a ((T.redraw L draw score).shows κ k B i tw c) ((T.redraw L' draw' score').shows κ k B i tw c) ≤ r)
    (u : Prog (Use T) Use.Ans Unit) (hu : NoDraw u) :
    renyi a (transcript (unit κ k draw score) .fresh u) (transcript (unit κ k draw' score') .fresh u) ≤ r := by
  have e : ∀ L (draw : Draw T L) score, transcript (unit κ k draw score) .fresh u =
      ((lawWith (unit κ k draw score) (logged u) .fresh).map Prod.fst).map Prod.snd := fun _ _ _ => (PMF.map_comp ..).symm
  rw [e, e]
  refine (renyi_map ha _ _ _).trans ?_
  rcases run_fresh κ k (noDraw_logged hu []) with ⟨v, hv⟩ | ⟨B, i, hi, tw, c, g, hc, hv⟩
  · rw [logged, hv, hv, renyi_self ha]; exact r1
  · rw [logged, hv, hv]; exact (renyi_map ha _ _ _).trans (H B i hi tw c hc)
end One

/-! ## Places in a crew -/
variable {h : ℕ} (hh : ∀ B, #(T.crew B) ≤ h)
def place (B : T.Team) (i : T.Member) (hi : i ∈ T.crew B) : Fin h := ((T.crew B).equivFin ⟨i, hi⟩).castLE (hh B)
def who (B : T.Team) (j : Fin h) : Option T.Member :=
  if l : j.val < #(T.crew B) then some ((T.crew B).equivFin.symm ⟨j, l⟩) else none
theorem who_place (B i hi) : who B (place hh B i hi) = some i := by
  rw [who, dif_pos (show (place hh B i hi).val < _ from ((T.crew B).equivFin ⟨i, hi⟩).2)]
  exact congrArg (fun x : T.crew B => some x.1) ((T.crew B).equivFin.symm_apply_apply ⟨i, hi⟩)
theorem eq_place {B i j} (hi : i ∈ T.crew B) (e : who B j = some i) : j = place hh B i hi := by
  rw [who] at e
  split_ifs at e with l
  have : (T.crew B).equivFin.symm ⟨j, l⟩ = ⟨i, hi⟩ := Subtype.ext (Option.some.inj e)
  rw [place, ← this, Equiv.apply_symm_apply]; rfl

/-! ## The game, seen without its latents -/
variable (T) in
structure Vis extends T.Seen where
  nonces : T.Member → Option Pair := fun _ => none
  scores : T.Member → Option ℤ := fun _ => none
abbrev Tab := (x : Bytes) → Option Out
abbrev rom : (x : Bytes) → Tab → PMF (Out × Tab) := (Env.random fun _ : Bytes => Common.unif Out).answer
variable (N : Counts)
abbrev Over (α : Type) := Prog (Σ _ : Fin N.a × Fin h, Use T) (fun y => y.2.Ans) α
def use (a : ℕ) (B : T.Team) (i : T.Member) (y : Use T) (no : y.Ans) : Over (T := T) (h := h) N y.Ans :=
  if c : a < N.a ∧ i ∈ T.crew B then call (R := fun y : Σ _ : Fin N.a × Fin h, Use T => y.2.Ans) ⟨(⟨a, c.1⟩, place hh B i c.2), y⟩
  else pure no
def Vis.opened (A : Mat) (z : Vis T) (i : T.Member) (y : Pair) : Vis T :=
  { z with images := update z.images i (some (image A y)), nonces := update z.nonces i (some y) }
/-- The calls of the hash that follow the draw of the last nonce. -/
def steer (A : T.Team) (mu : Bytes) (x : Pad 11) : P (Fin 64 → Chal) := do
  let o ← ((List.ofFn ((T.rules A).high k.pub x)).take 64).mapM fun w => (w, ·) <$> call (mu ++ w1Encode w)
  challenges (fun ct => call (List.ofFn ct)) fun j => (o[j.val]?.map (·.2)).getD 0
def seenAct (a : ℕ) (l : List Bytes) (t : Tab) : (x : T.Act) → Vis T → Over (T := T) (h := h) N ((x.Reply × List Bytes × Tab) × Vis T)
  | .start _, z => pure (((), l, t), z)
  | .toss e, z => do let ω ← sample (T.toss z.team); pure ((some ω, l, t), { z with tossed := some (e, ω) })
  | .draw i tw, z => do
    let y ← use hh N a z.team i (.draw z.team i tw) none
    pure ((some (image k.1.2 (y.getD 0)), l, t), z.opened k.1.2 i (y.getD 0))
  | .last i tw msg shift, z => if l.length < N.a then do
      let mu ← sample (lawWith rom (digest call k.pub.pk msg) t)
      let y ← use hh N a z.team i (.draw z.team i tw) none
      let x := cellsAt (T.rules z.team).ten (image k.1.2 (y.getD 0)) + shift
      let c ← sample (lawWith rom (steer (T := T) k z.team mu.1 x) mu.2)
      pure ((some (image k.1.2 (y.getD 0)), msg :: l, c.2), { z.opened k.1.2 i (y.getD 0) with
        closed := some (((T.rules z.team).pick k.pub x c.1).map c.1, z.Others i (z.images · ≠ none)) })
    else pure ((none, l, t), z)
  | .score i c, z => do
    let n ← use hh N a z.team i (.score c) none
    let z' := { z with scored := update z.scored i (some c), scores := update z.scores i (some (n.getD 0)) }
    if z.Others i (z.scored · ≠ none) then do
      let E ← sample (T.coin z.team); let v := E.1 + ∑ j ∈ T.crew z.team, (z'.scores j).getD 0
      pure ((some v, l, t), { z' with shown := some v })
    else pure ((none, l, t), z')
  | .release _, z => pure ((some (∑ j ∈ T.crew z.team, (z.nonces j).getD 0 + shifted ((z.closed.bind (·.1)).getD 0) k.2), l, t),
      { z with released := True })
abbrev Outer := ((ℕ → Option (Vis T)) × ℕ) × List Bytes × Tab
def router : (x : Bytes ⊕ T.Call) → Outer (T := T) → Over (T := T) (h := h) N (Two (fun _ => Out) T.Reply x × Outer (T := T))
  | .inl b, s => (fun r => (r.1, s.1, s.2.1, r.2)) <$> sample (rom b s.2.2)
  | .inr (.inl _), s => pure (k.pub, s)
  | .inr (.inr (a, x)), s => (fun r => (r.1.1, r.2, r.1.2)) <$> T.route (F := (· × List Bytes × Tab)) N (·.toSeen)
      (fun B => { team := B }) (fun x => (x.refuse, s.2)) (seenAct k hh N a s.2.1 s.2.2) a x s.1
/-- The whole game at one key. -/
def whole (A : Prog (Bytes ⊕ T.Call) (Two (fun _ => Out) T.Reply) (Bytes × Sig)) : Over (T := T) (h := h) N Prop := do
  let r ← A.serve (router k hh N) ((fun _ => none, 0), [], fun _ => none)
  let v ← sample (lawWith rom (accepts call 75 k.pub.pk r.1.1 r.1.2) r.2.2.2)
  pure (v.1 ∧ r.1.1 ∉ r.2.2.1)

variable {L : Type} (draw : Draw T L) (score : Score T L)
def vis (z : (T.redraw L draw score).Slot) : Vis T :=
  ⟨⟨z.team, z.tossed, z.images, z.closed, z.scored, z.shown, z.released⟩, fun i => (z.drawn i).map (·.2.2), fun i => (z.scores i).map (·.1)⟩
def member (z : (T.redraw L draw score).Slot) (i : T.Member) : St T L :=
  (z.drawn i).elim .fresh fun d => (z.scored i).elim (.drawn z.team i d.2.1) fun _ => .done
def hidden (s : ℕ → Option (T.redraw L draw score).Slot) (j : Fin N.a × Fin h) : St T L :=
  (s j.1).elim .fresh fun z => (who (T := T) z.team j.2).elim .fresh (member draw score z)
def Sound (z : (T.redraw L draw score).Slot) : Prop :=
  ∀ i, (z.images i = none ↔ z.drawn i = none) ∧ (z.images i ≠ none → i ∈ T.crew z.team) ∧ (z.images i = none → z.scored i = none)

variable {N draw score hh}
theorem hidden_at {s : ℕ → Option (T.redraw L draw score).Slot} {a z i} (l : a < N.a) (e : s a = some z) (hi : i ∈ T.crew z.team) :
    hidden N draw score s (⟨a, l⟩, place hh z.team i hi) = member draw score z i := by
  simp only [hidden, e, Option.elim_some]; rw [who_place]; rfl
theorem hidden_same {s : ℕ → Option (T.redraw L draw score).Slot} {a z z'} (e : s a = some z) (t : z'.team = z.team)
    (m : ∀ i, member draw score z' i = member draw score z i) :
    hidden (h := h) N draw score (update s a (some z')) = hidden N draw score s := funext fun j => by
  by_cases c : j.1.val = a
  · simp only [hidden, c, update_self, e, Option.elim, t, funext m]
  · simp only [hidden, update_of_ne c]
theorem hidden_update {s : ℕ → Option (T.redraw L draw score).Slot} {a z z' i} (l : a < N.a) (e : s a = some z)
    (hi : i ∈ T.crew z.team) (t : z'.team = z.team) (m : ∀ j ≠ i, member draw score z' j = member draw score z j) :
    hidden N draw score (update s a (some z')) =
      @update _ _ (fun _ _ => propDecidable _) (hidden N draw score s) (⟨a, l⟩, place hh z.team i hi) (member draw score z' i) := funext fun j => by
  by_cases c : j = (⟨a, l⟩, place hh z.team i hi)
  · subst c; simp only [hidden, update_self, Option.elim_some, t]; rw [who_place]; rfl
  rw [@update_of_ne _ _ (fun _ _ => propDecidable _) _ _ c]
  by_cases c' : j.1.val = a
  · simp only [hidden, c', update_self, e, Option.elim, t]
    cases w : who (T := T) z.team j.2 with
    | none => rfl
    | some i' => exact m i' fun q => c (Prod.ext (Fin.ext c') (eq_place hh hi (q ▸ w)))
  · simp only [hidden, update_of_ne c']
theorem vis_update (s : ℕ → Option (T.redraw L draw score).Slot) (a z) :
    (fun b => (update s a (some z) b).map (vis draw score)) = update (fun b => (s b).map (vis draw score)) a (some (vis draw score z)) :=
  funext fun b => by by_cases c : b = a <;> simp [c]

theorem serve_each {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    ∀ (n : ℕ) (f : Fin n → Prog Q R α) (f' : Fin n → Prog Q' R' α), (∀ i, (f i).serve g s = (·, s) <$> f' i) →
      (each n f).serve g s = (·, s) <$> each n f'
  | 0, _, _, _ => rfl
  | n + 1, f, f', e => by
    simp only [each_succ, serve_seq, e, bind_map_left, serve_each g s n _ _ fun i => e i.succ, map_bind, map_pure]
    rfl

variable (hh) in
/-- One allowed call on a sound attempt. -/
theorem act_eq {s : ℕ → Option (T.redraw L draw score).Slot} {a z} (la : a < N.a) (e : s a = some z) (ok : Sound draw score z)
    (x : T.Act) (al : (vis draw score z).toSeen.Allows x) (l t)
    (φ : (x.Reply × List Bytes × Tab) × Vis T × (Fin N.a × Fin h → St T L) → ℝ≥0∞) :
    mean (lawWith rom (((T.redraw L draw score).act κ k x.across z).serve (answerAll ⟨N.a, 64, 0⟩ k.pub.pk) l) t)
      (fun r => φ ((x.back r.1.1.1, r.1.2, r.2), vis draw score r.1.1.2, hidden N draw score (update s a (some r.1.1.2)))) =
    mean (lawWith (Ladder.joint fun _ => unit κ k draw score) (seenAct k hh N a l t x (vis draw score z)) (hidden N draw score s))
      fun r => φ (r.1.1, r.1.2, r.2) := by
  have keep : ∀ z' : (T.redraw L draw score).Slot, z'.team = z.team → z'.drawn = z.drawn → z'.scored = z.scored →
      hidden (h := h) N draw score (update s a (some z')) = hidden N draw score s := fun z' e1 e2 e3 =>
    hidden_same e e1 fun i => by simp only [member, e1, e2, e3]
  have opened : ∀ i tw, i ∈ T.crew z.team → z.images i = none → ∀ (ψ : Option Pair × (Fin N.a × Fin h → St T L) → ℝ≥0∞),
      mean (lawWith (Ladder.joint fun _ => unit κ k draw score) (use hh N a z.team i (.draw z.team i tw) none) (hidden N draw score s)) ψ =
      mean (draw κ k z.team i tw) fun d => ψ (some d.2, hidden N draw score (update s a (some (z.opened k.1.2 i tw d)))) :=
    fun i tw hi im ψ => by
      have fr : member draw score z i = .fresh := by rw [member, (ok i).1.1 im]; rfl
      rw [use, dif_pos ⟨la, hi⟩, Common.lawWith_call, Ladder.joint, Common.mean_map', hidden_at la e hi, fr, unit, if_pos hi, mean_map]
      refine mean_congr _ fun d _ => ?_
      rw [hidden_update (hh := hh) (z' := z.opened k.1.2 i tw d) la e hi rfl fun j hj => by
        simp only [member, Slot.opened, update_of_ne hj]]
      simp only [member, Slot.opened, update_self, (ok i).2.2 im, Option.elim]
  have visO : ∀ i tw d, vis draw score (z.opened k.1.2 i tw d) = (vis draw score z).opened k.1.2 i d.2 := fun i tw d => by
    simp only [vis, Slot.opened, Vis.opened]
    congr 1; funext j; by_cases c : j = i <;> simp [c]
  cases x with
  | start B => exact al.elim
  | toss en =>
    simp only [Act.across, act, seenAct, serve_seq, serve_sample, serve_pure, mean_lawWith_seq, mean_lawWith_map,
      mean_lawWith_sample, mean_lawWith_pure]
    exact mean_congr _ fun ω _ => congrArg φ (Prod.ext rfl (Prod.ext rfl (keep _ (by rfl) (by rfl) (by rfl))))
  | release n =>
    simp only [Act.across, act, seenAct, serve_pure, mean_lawWith_pure]
    refine congrArg φ (Prod.ext (Prod.ext (congrArg (fun y => some (y + _)) (sum_congr rfl fun j _ => ?_)) rfl)
      (Prod.ext rfl (keep _ (by rfl) (by rfl) (by rfl))))
    simp only [vis]; cases z.drawn j <;> rfl
  | draw i tw =>
    simp only [Act.across, act, seenAct, serve_seq, serve_sample, serve_pure, mean_lawWith_seq, mean_lawWith_map,
      mean_lawWith_sample, mean_lawWith_pure]
    refine Eq.trans ?_ (opened i tw al.1 al.2 _).symm
    exact mean_congr _ fun d _ => congrArg φ (Prod.ext rfl (Prod.ext (visO i tw d) rfl))
  | last i tw msg shift =>
    simp only [Act.across, act, seenAct, serve_seq, serve_call, answerAll]
    split_ifs with c
    swap
    · rw [mean_lawWith_pure]
      exact (mean_lawWith_pure ..).trans (congrArg φ (Prod.ext rfl (Prod.ext rfl (keep z rfl rfl rfl))))
    simp only [mean_lawWith_seq, mean_lawWith_sample, mean_lawWith_pure, mean_map]
    refine mean_congr _ fun mu _ => Eq.trans ?_ (opened i tw al.1 al.2.1 _).symm
    refine mean_congr _ fun d _ => ?_
    simp only [steer, mean_lawWith_seq, Option.getD_some]
    refine mean_congr _ fun o _ => ?_
    rw [serve_seq, challenges, challenges, serve_each _ _ _ _ (fun j => sampleInBall <$> call (List.ofFn (seedOf
      ((o.1[j.val]?.map (·.2)).getD 0)))) fun j => by simp only [serve_map, serve_call, answerAll, Functor.map_map]]
    simp only [mean_lawWith_seq, mean_lawWith_map, serve_pure, mean_lawWith_pure]
    refine mean_congr _ fun ch _ => ?_
    refine congrArg φ (Prod.ext rfl (Prod.ext (congrArg (fun v : Vis T => ({ v with closed := _ } : Vis T)) (visO i tw d)) ?_))
    exact (congrArg (hidden N draw score) (update_idem ..).symm).trans
      (hidden_same (s := update s a (some (z.opened k.1.2 i tw d))) (update_self ..) rfl fun _ => rfl)
  | score i c =>
    have hi := (ok i).2.1 al.1
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (mt (ok i).1.2 al.1)
    have dr : member draw score z i = .drawn z.team i d.2.1 := by
      rw [member, hd, show z.scored i = none from al.2.1]; rfl
    simp only [Act.across, act, hd, seenAct, serve_seq, serve_sample, mean_lawWith_seq, mean_lawWith_map,
      mean_lawWith_sample]
    rw [use, dif_pos ⟨la, hi⟩, Common.lawWith_call, Ladder.joint, Common.mean_map']
    refine Eq.trans ?_ (congrArg (fun u => mean (unit κ k draw score (.score c) u) _) ((hidden_at la e hi).trans dr)).symm
    rw [unit, if_pos al.2.2, mean_map]
    refine mean_congr _ fun n _ => ?_
    have sc : (fun j => (update z.scores i (some n) j).map (·.1)) = update (fun j => (z.scores j).map (·.1)) i (some n.1) :=
      funext fun j => by by_cases c : j = i <;> simp [c]
    have up : ∀ z' : (T.redraw L draw score).Slot, z'.team = z.team → z'.drawn = z.drawn → z'.scored = update z.scored i (some c) →
        hidden N draw score (update s a (some z')) =
          @update _ _ (fun _ _ => propDecidable _) (hidden N draw score s) (⟨a, la⟩, place hh z.team i hi) .done :=
      fun z' e1 e2 e3 => by
        rw [hidden_update (hh := hh) la e hi e1 fun j hj => by simp only [member, e1, e2, e3, update_of_ne hj]]
        simp only [member, e2, e3, hd, update_self, Option.elim]
    by_cases o : z.Others i (z.scored · ≠ none)
    · rw [if_pos o, if_pos (show (vis draw score z).Others i ((vis draw score z).scored · ≠ none) from o)]
      simp only [serve_seq, serve_sample, serve_pure, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_sample,
        mean_lawWith_pure]
      refine mean_congr _ fun E _ => ?_
      have sm : ∑ j ∈ T.crew z.team, (update z.scores i (some n) j).elim 0 (·.1) =
          ∑ j ∈ T.crew z.team, (update (fun j => (z.scores j).map (·.1)) i (some n.1) j).getD 0 :=
        sum_congr rfl fun j _ => by rw [← sc]; dsimp only; cases update z.scores i (some n) j <;> rfl
      refine congrArg φ (Prod.ext (Prod.ext (congrArg (fun y => some (E.1 + y)) sm) rfl) (Prod.ext ?_ (up _ (by rfl) (by rfl) (by rfl))))
      simp only [vis, sc, sm, Option.getD_some]
    · rw [if_neg o, if_neg (show ¬ (vis draw score z).Others i ((vis draw score z).scored · ≠ none) from o)]
      simp only [serve_pure, mean_lawWith_pure]
      refine congrArg φ (Prod.ext rfl (Prod.ext ?_ (up _ (by rfl) (by rfl) (by rfl))))
      simp only [vis, sc, Option.getD_some]

theorem act_sound {z} (ok : Sound draw score z) (x : (T.redraw L draw score).Act) (al : z.toSeen.Allows x) :
    Leaves (fun r => Sound draw score r.2) ((T.redraw L draw score).act κ k x z) := by
  have opened : ∀ i tw d, i ∈ T.crew z.team → z.images i = none → Sound draw score (z.opened k.1.2 i tw d) :=
    fun i tw d hi im j => by
      by_cases c : j = i
      · subst c; simp only [Slot.opened, update_self]; exact ⟨by simp, fun _ => hi, by simp⟩
      · simp only [Slot.opened, update_of_ne c]; exact ok j
  cases x with
  | start B => exact ok
  | toss e => exact fun _ => ok
  | release n => exact ok
  | draw i tw => exact fun d => opened i tw d al.1 al.2
  | last i tw msg shift =>
    rw [act]
    refine leaves_bind _ fun r => ?_
    rcases r with _ | ⟨o, d⟩
    · exact ok
    · have := opened i tw d al.1 al.2.1
      split
      · exact ok
      · rename_i e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
        generalize challenges (fun ct => call (R := Ask.Ans) (Ask.ball ct)) _ = p
        exact leaves_bind p fun _ => this
  | score i c =>
    have up : ∀ j, z.images j = none → update z.scored i (some c) j = none := fun j im => by
      rw [update_of_ne fun e : j = i => al.1 (e ▸ im), (ok j).2.2 im]
    rw [act]
    split
    · exact ok
    · intro n
      show Leaves _ (ite ..)
      split_ifs
      · exact fun _ j => ⟨(ok j).1, (ok j).2.1, up j⟩
      · exact fun j => ⟨(ok j).1, (ok j).2.1, up j⟩

theorem leaves_serve {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} (g : (x : Q) → σ → Prog Q' R' (R x × σ))
    {p : Prog Q R α} (h : Leaves P p) (s : σ) : Leaves (fun r => P r.1) (p.serve g s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b) s
  | ask x f ih => exact leaves_bind _ fun r => ih r.1 (h r.1) r.2

theorem allows_iff (z : (T.redraw L draw score).Slot) (x : T.Act) :
    z.toSeen.Allows x.across ↔ (vis draw score z).toSeen.Allows x := by cases x <;> rfl

variable (hh N draw score) in
theorem game_eq (o : T.Open) (key) (A : T.Player (Bytes × Sig)) :
    law (do
      let r ← (Player.across (draw := draw) (score := score) A o).serve (hostAll ((T.redraw L draw score).signer κ o N key) ⟨N.a, 64, 0⟩ k) ((fun _ => none, 0), [])
      pure ((← accepts call 75 k.pub.pk r.1.1 r.1.2) ∧ r.1.1 ∉ r.2.2)) (fun _ => none) True =
    (lawWith (Ladder.joint fun _ => unit κ k draw score) (whole k hh N (A o)) fun _ => .fresh).toOuterMeasure {y | y.1 ∈ {v | v}} := by
  rw [Common.law_eq_lazy, lazy_eq_lawWith, ← mean_ind_true, mean_map, ← mean_ind_set, whole, Player.across, serve_via]
  refine (mean_lawWith_seq ..).trans ((mean_lawWith_serve ..).trans ?_)
  simp only [mean_lawWith_seq, mean_lawWith_pure, mean_lawWith_sample, mean_lawWith_serve]
  have key := lawWith_abs_inv (h' := under (Ladder.joint fun _ => unit κ k draw score) (router k hh N))
    (h := under rom fun x s => Prog.serve (hostAll ((T.redraw L draw score).signer κ o N key) ⟨N.a, 64, 0⟩ k) (match x with
      | .inl x => call (R := Two (fun _ => Out) (T.redraw L draw score).Reply) (.inl x)
      | .inr (.inl u) => call (R := Two (fun _ => Out) (T.redraw L draw score).Reply) (.inr (.inl u))
      | .inr (.inr (a, x)) => x.back <$> call (R := Two (fun _ => Out) (T.redraw L draw score).Reply) (.inr (.inr (a, x.across)))) s)
    (fun S => (((fun b => (S.1.1.1 b).map (vis draw score), S.1.1.2), S.1.2, S.2), hidden N draw score S.1.1.1))
    (fun S => ∀ a z, S.1.1.1 a = some z → a < N.a ∧ Sound draw score z) ?_ ?_ (A o)
    (s := (((fun _ => none, 0), []), fun _ => none)) (fun _ _ e => nomatch e)
  · refine Eq.trans ?_ (congrArg (mean · _) key)
    rw [mean_map]; rfl
  · rintro (b | u | ⟨a, x⟩) ⟨⟨⟨s, m⟩, l⟩, t⟩ inv <;> refine ext_mean fun φ => ?_ <;>
      simp only [under, router, hostAll, serve_call, serve_map, mean_map, mean_lawWith_map, mean_lawWith_sample,
        mean_lawWith_pure, Common.lawWith_call, serve_pure]
    cases e : s a with
    | none =>
      have u1 : update s a none = s := by rw [← e, update_eq_self]
      have u2 : update (fun b => (s b).map (vis draw score)) a none = fun b => (s b).map (vis draw score) :=
        update_eq_self_iff.2 (by rw [e]; rfl)
      rw [route_none e, route_none (congrArg (Option.map (vis draw score)) e)]
      simp only [serve_pure, mean_lawWith_pure]
      by_cases c : a < N.a
      · rw [if_pos c, if_pos c]
        cases x
        case start B =>
          have : hidden (h := h) N draw score (update s a (some { team := B })) = hidden N draw score s := funext fun j => by
            by_cases q : j.1.val = a
            · simp only [hidden, q, update_self, e, Option.elim]; cases who (T := T) B j.2 <;> rfl
            · simp only [hidden, update_of_ne q]
          simp only [Act.across, vis_update, this]; rfl
        all_goals simp only [Act.across, u1, u2]; rfl
      · rw [if_neg c, if_neg c]; cases x <;> rfl
    | some z =>
      rw [route_some e, route_some (congrArg (Option.map (vis draw score)) e)]
      have rel : (x.across : (T.redraw L draw score).Act).isRelease = x.isRelease := by cases x <;> rfl
      rw [rel]
      by_cases c : (vis draw score z).toSeen.Allows x ∧ (x.isRelease → m < N.s)
      · rw [if_pos ⟨(allows_iff z x).2 c.1, c.2⟩, if_pos c]
        simp only [serve_map, mean_lawWith_map, vis_update]
        exact act_eq κ k hh (inv a z e).1 e (inv a z e).2 x c.1 l t fun r => φ (r.1.1,
          ((update (fun b => (s b).map (vis draw score)) a (some r.2.1), m + x.isRelease.toNat), r.1.2), r.2.2)
      · rw [if_neg fun c' => c ⟨(allows_iff z x).1 c'.1, c'.2⟩, if_neg c]
        simp only [serve_pure, mean_lawWith_pure]
        cases x <;> rfl
  · rintro (b | u | ⟨a, x⟩) ⟨⟨⟨s, m⟩, l⟩, t⟩ inv r hr <;> obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    · exact (lawWith_leaves (P := fun r : _ × ((ℕ → Option (T.redraw L draw score).Slot) × ℕ) × List Bytes => r.2.1.1 = s)
        (by exact fun _ => rfl) _ y hy).symm ▸ inv
    · exact (lawWith_leaves (P := fun r : _ × ((ℕ → Option (T.redraw L draw score).Slot) × ℕ) × List Bytes => r.2.1.1 = s)
        (by exact rfl) _ y hy).symm ▸ inv
    · refine lawWith_leaves (P := fun r : _ × ((ℕ → Option (T.redraw L draw score).Slot) × ℕ) × List Bytes =>
        ∀ a z, r.2.1.1 a = some z → a < N.a ∧ Sound draw score z) ?_ _ y hy
      simp only [serve_map, serve_call]
      refine leaves_map (leaves_map (leaves_serve (P := fun r : _ × (ℕ → Option (T.redraw L draw score).Slot) × ℕ =>
        ∀ a z, r.2.1 a = some z → a < N.a ∧ Sound draw score z) _ ?_ _))
      show Leaves _ ((T.redraw L draw score).route (F := id) N (·.toSeen) (fun A => { team := A }) Act.refuse
        ((T.redraw L draw score).act κ k) a x.across (s, m))
      have put : ∀ z', a < N.a → Sound draw score z' → ∀ b z, update s a (some z') b = some z → b < N.a ∧ Sound draw score z :=
        fun z' la ok b z q => by
          by_cases c : b = a
          · subst c; rw [update_self] at q; exact ⟨la, Option.some.inj q ▸ ok⟩
          · rw [update_of_ne c] at q; exact inv b z q
      cases e : s a with
      | none =>
        rw [route_none e]
        split_ifs with c
        · cases x
          case start B => exact put _ c fun i => ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun n => (n rfl).elim, fun _ => rfl⟩
          all_goals exact fun b z q => inv b z ((congrFun (update_eq_self_iff.2 e.symm) b).symm.trans q)
        · exact inv
      | some z =>
        rw [route_some e]
        split_ifs with c
        · refine leaves_map ?_
          have := act_sound κ k (inv a z e).2 x.across c.1
          generalize (T.redraw L draw score).act κ k x.across z = p at this
          induction p with
          | ret v => exact put _ (inv a z e).1 this
          | draw _ _ ih => exact fun b => ih b (this b)
          | ask _ _ ih => exact fun b => ih b (this b)
        · exact inv

theorem across_self {α : Type} (A : T.Player α) : Player.across (draw := T.draw) (score := T.score) A = A := funext fun o => by
  rw [Player.across]
  generalize A o = p
  induction p with
  | ret a => rfl
  | draw l f ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x f ih =>
    rcases x with b | u | ⟨a, x⟩
    · exact congrArg (Prog.ask _) (funext ih)
    · exact congrArg (Prog.ask _) (funext ih)
    · cases x <;> exact congrArg (Prog.ask _) (funext ih)

variable (hh N draw score) in
theorem forgery_eq (deal : PMF (T.Known × Pair)) (A : T.Player (Bytes × Sig)) :
    (T.redraw L draw score).forgery N deal A.across = (mean (Common.unif (Rho × Mat)) fun a => mean deal fun d =>
      (lawWith (Ladder.joint fun _ => unit d.1 (a, d.2) draw score) (whole (a, d.2) hh N (A (T.seen d.1))) fun _ => .fresh).toOuterMeasure
        {y | y.1 ∈ {v | v}}).toReal := by
  refine congrArg ENNReal.toReal (mean_congr _ fun a _ => mean_congr _ fun d _ => ?_)
  rw [← game_eq (T := T) d.1 (a, d.2) hh N draw score (T.seen d.1) (pure (a, d.2)) A]
  show law ((Prog.serve _ _ _ >>= _) >>= _) _ True = _
  rw [bind_assoc]; rfl
end Redraw

theorem Redraw.over_keys {X Y : Type} (u : PMF X) (v : PMF Y) {f g : X → Y → ℝ≥0∞} {E : X → Y → Prop} {K θ : ℝ} (K0 : 0 ≤ K)
    (θ0 : 0 < θ) (θ1 : θ ≤ 1) (g1 : ∀ x y, g x y ≤ 1) (one : ∀ x y, f x y ≤ ind (E x y) + .ofReal K * g x y ^ θ) :
    (mean u fun x => mean v (f x)).toReal ≤
      (mean u fun x => mean v fun y => ind (E x y)).toReal + K * (mean u fun x => mean v (g x)).toReal ^ θ := by
  have t1 : (mean u fun x => mean v fun y => ind (E x y)) ≠ ⊤ := mean_ne_top _ fun _ => mean_ind_le_one _ _
  have t2 : ENNReal.ofReal K * (mean u fun x => mean v (g x)) ^ θ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg θ0.le (mean_ne_top _ fun _ => mean_le_one _ (g1 _)))
  rw [ENNReal.toReal_rpow, ← ENNReal.toReal_ofReal K0, ← ENNReal.toReal_mul, ← ENNReal.toReal_add t1 t2]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨t1, t2⟩) ((mean_mono _ fun x _ => mean_mono _ fun y _ => one x y).trans ?_)
  simp only [mean_add, mean_mul]
  exact add_le_add_right (mul_le_mul_right ((mean_mono _ fun x _ => mean_rpow_le _ _ θ0 θ1).trans (mean_rpow_le _ _ θ0 θ1)) _) _

open Redraw in
theorem redraws : Redraws := by
  intro T L draw score good h a d N deal A ha d0 hh near
  have a0 : 0 < a := by linarith
  have θ0 : 0 < 1 - 1 / a := by rw [sub_pos, div_lt_one a0]; exact ha
  have θ1 : 1 - 1 / a ≤ 1 := sub_le_self _ (by positivity)
  rw [← congrArg (T.forgery N deal) (across_self A), forgery_eq hh N T.draw T.score, forgery_eq hh N draw score, spoilt]
  set u := Common.unif (Rho × Mat)
  set K := exp (N.a * h * d)
  have one : ∀ (x : Rho × Mat) (y : T.Known × Pair), (lawWith (Ladder.joint fun _ => unit y.1 (x, y.2) T.draw T.score)
      (whole (x, y.2) hh N (A (T.seen y.1))) fun _ => .fresh).toOuterMeasure {y | y.1 ∈ {v | v}} ≤ ind (¬ good y.1 (x, y.2)) +
      .ofReal K * (lawWith (Ladder.joint fun _ => unit y.1 (x, y.2) draw score) (whole (x, y.2) hh N (A (T.seen y.1)))
        fun _ => .fresh).toOuterMeasure {y | y.1 ∈ {v | v}} ^ (1 - 1 / a) := fun x y => by
    by_cases g : good y.1 (x, y.2)
    swap; · exact le_add_right ((measure_le_one ..).trans_eq (ind_pos g).symm)
    refine le_add_left ?_
    have := (Ladder.interleaved (Fin N.a × Fin h) _ _ _ _ (fun _ => unit y.1 (x, y.2) T.draw T.score)
      (fun _ => unit y.1 (x, y.2) draw score) (fun _ => .fresh) (fun _ => .fresh) a (fun _ => .ofReal (exp ((a - 1) * d))) _
      (whole (x, y.2) hh N (A (T.seen y.1))) {v | v} ha fun _ => ENNReal.ofReal_ne_top).2 fun _ =>
        unit_near _ _ ha (ENNReal.one_le_ofReal.2 (one_le_exp (mul_nonneg (by linarith) d0))) (near _ _ g)
    rw [prod_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
    have k := ENNReal.rpow_le_rpow this (one_div_pos.2 a0).le
    rw [← ENNReal.rpow_mul, mul_one_div_cancel a0.ne', ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 a0).le,
      ← ENNReal.rpow_mul, show (a - 1) * (1 / a) = 1 - 1 / a by field_simp, ← ENNReal.ofReal_pow (exp_pos _).le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← exp_nat_mul, ← exp_mul] at k
    refine k.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)) _)
    have : (0 : ℝ) ≤ N.a * h * d := by positivity
    calc _ = N.a * h * d * (1 - 1 / a) := by push_cast; field_simp
      _ ≤ _ := mul_le_of_le_one_right this θ1
  exact over_keys u deal (exp_pos _).le θ0 θ1 (fun _ _ => event_le_one ..) one

end JointTest.Proof

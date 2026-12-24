-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagTop`.
import Common.Hops.Proof.LawSim
import MoulinHelped.Adaptive.Static.Proof.Fast.TagOpen
open Common.Hop
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
set_option exponentiation.threshold 400
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Hand
open Common.Hop (val)
open Common.Hop (val_ret val_draw val_ask val_le_falls)
open Moulin.Proof.Box (X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w w' : World G} {s : State G} {ds : List (Due G)} {Γ : Ghost G} {pad : Pad G}

theorem lookup_isSome {α γ : Type} [BEq α] [LawfulBEq α] (l : List (α × γ)) (a : α) : (l.lookup a).isSome ↔ a ∈ l.map (·.1) := by
  simp only [List.lookup_isSome_iff, List.mem_map, beq_iff_eq, eq_comm (a := a)]

variable (η : Hooks G X) (aim : Aim G)
variable (g) in
def stepOn (x : Move G) (z : Z3 G) : PMF (x.Reply × Z3 G) := step Task.plan (modeOn g η aim) x z
def firstOn (w : World G) (a : PrepRun G) (κ : PrepResult G) (z : State G × Bool) : PMF ((Party G → OutputShares) × State G × Bool) :=
  if ¬ w.Sound Task.plan a.transcript then pure (0, z.1, true) else if ∃ n ∈ w.index a.transcript, n < G.maxRuns then
    ((aim w a κ).bind fun x => (unif (Table G)).bind fun π => pure (w.added a κ x π)).map (·, z) else pure (0, z)
variable (g) in
def restOn (w : World G) (z : State G × Bool) {x : Move G} : MoveOutcome x → PMF (x.Reply × Z3 G)
  | .said r w' => pure (r, w', z)
  | .late y f => (fixed g (State.answer η y z.1)).map fun r => (f r.1, w, r.2, z.2)
  | .pass w' a κ f => a.transcript.sid.elim (pure (f .quiet, w', z)) fun I =>
    (if (w'.committed.lookup I).isSome then pure (w', z) else (firstOn aim w' a κ z).map fun r => (w'.with I r.1, r.2)).bind fun y =>
      (fixed g (State.enter η (y.1.entryAt I a κ) y.2.1)).map fun r => (f r.1, y.1, r.2, y.2.2)
theorem first_eq (a κ) (z : State G × Bool) : (modeOn g η aim).firstCommit w a κ z = firstOn aim w a κ z := by
  show (if true = true ∧ ¬ w.Sound Task.plan a.transcript then _ else if ∃ n ∈ w.index a.transcript, n < G.maxRuns then _ else _ :
    Laws (laterOn G g η) (Party G → OutputShares)) z = _
  simp only [true_and, firstOn]
  split_ifs <;> rfl
theorem stepOn_eq (parts : Parts) (x : Move G) (z : State G × Bool) :
    stepOn g η aim x (w, z) = (w.ahead z.1.takes x).bind (restOn g η aim w z) := by
  refine ((parts G).1 (laterOn G g η) (modeOn g η aim) x w z ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩).trans
    (congrArg (w.ahead z.1.takes x).bind (funext fun y => ?_))
  cases y with
  | said r w' => rfl
  | late y f => exact PMF.map_comp ..
  | pass w' a κ f =>
    refine congrArg (a.transcript.sid.elim _) (funext fun I => ?_)
    rw [first_eq]
    exact congrArg (PMF.bind _) (funext fun y => PMF.map_comp ..)
theorem lost_step (parts : Parts) (x : Move G) : ∀ r ∈ (stepOn g η aim x (w, s, true)).support, r.2.2.2 = true := by
  intro r hr
  rw [stepOn_eq η aim parts, PMF.mem_support_bind_iff] at hr
  obtain ⟨y, -, hr⟩ := hr
  cases y with
  | said _ _ => rw [(PMF.mem_support_pure_iff ..).1 hr]
  | late y f => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl
  | pass w' a κ f =>
    unfold restOn at hr
    rcases e : a.transcript.sid with _ | I <;> simp only [e, Option.elim] at hr
    · rw [(PMF.mem_support_pure_iff ..).1 hr]
    obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    show z.2.2 = true
    split_ifs at hz
    · rw [(PMF.mem_support_pure_iff ..).1 hz]
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
    unfold firstOn at hv
    split_ifs at hv
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv; rfl
    all_goals rw [(PMF.mem_support_pure_iff ..).1 hv]
theorem takes_lift (Δ : Gap G) (dr) (s : State G) : (lift Δ dr s).takes = s.takes := by
  funext t j
  have key (k : KeyInfo) : ((lift Δ dr s).stored.find? fun x => x.1 = j ∧ x.2.1 = k).isSome = (s.stored.find? fun x => x.1 = j ∧ x.2.1 = k).isSome := by
    show ((s.stored.map _).find? _).isSome = _
    rw [List.find?_map, Option.isSome_map]; rfl
  unfold State.takes State.share
  split
  rotate_left 2
  · rfl
  all_goals
    split_ifs
    · rw [Option.isSome_map, Option.isSome_map, key]
    · rfl

variable {η aim} (stays : Stays) (laters : Laters) (entries : Entries) (passes : Passes) (hG : G.Ok) (parts : Parts) (fronts : Fronts)
  (firsts : Firsts) (kept : Kept') (L : Local g pad) (aims : Aims aim)
include stays laters entries passes hG parts fronts firsts kept L aims
theorem step_le (x : Move G) {F F' : x.Reply × Z3 G → ℝ≥0∞} (B : Bounds g F F') (good : Good s Γ g w ds) :
    avg (unif (Noise G)) (fun n => avg (stepOn g (plainly pad) aim x (member s Γ w ds n)) F) ≤
      avg (unif (Noise G)) (fun n => avg (stepOn g (ideally pad) aim.untagged x (ideal s Γ w ds n)) F') + pot s Γ w ds := by
  have e (η aim F) (z : Z3 G) (h1 : z.1 = { w with committed := z.1.committed }) (h2 : z.2.1.takes = s.takes) : avg (stepOn g η aim x z) F =
      avg (w.ahead s.takes x) fun y => avg (restOn g η aim z.1 z.2 (y.put z.1.committed)) F := by
    rw [show z = (z.1, z.2) from rfl, stepOn_eq η aim parts, Up.mean_bind, h2, h1]
    exact (congrArg (avg · _) ((parts G).2 w s.takes x _)).trans (Up.mean_map ..)
  have t1 (n) : (ideal s Γ w ds n).2.1.takes = s.takes := takes_lift _ id s
  have t2 (n) : (member s Γ w ds n).2.1.takes = s.takes := (takes_lift _ (fun _ => []) (ideal s Γ w ds n).2.1).trans (t1 n)
  simp only [fun n => e (plainly pad) aim F (member s Γ w ds n) rfl (t2 n),
    fun n => e (ideally pad) aim.untagged F' (ideal s Γ w ds n) rfl (t1 n)]
  rw [Up.mean_comm, Up.mean_comm (unif _), ← Up.mean_const (w.ahead s.takes x) (pot s Γ w ds), ← Up.mean_add]
  refine Up.mean_mono _ fun y hy => ?_
  have sane : w.Sane Task.plan := sane_passed good.well.sane (world_rids _ w).symm
  have front := (fronts G w s.takes x hG sane).2 y hy
  have front' := (fronts G (virt w s) s.takes x hG good.well.sane).2 (y.put (virt w s).committed) (by
    rw [show virt w s = { w with committed := (virt w s).committed } from rfl, (parts G).2]; exact (PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩)
  have moved {w' : World G} (h : w.Goes s.takes w') (W : Well { w' with committed := (virt w s).committed } g s ds) :
      Good s Γ g w' ds ∧ pot s Γ w' ds ≤ pot s Γ w ds ∧ ∀ n, member s Γ w' ds n = ({ w' with committed := (member s Γ w ds n).1.committed }, (member s Γ w ds n).2) ∧
        ideal s Γ w' ds n = ({ w' with committed := (ideal s Γ w ds n).1.committed }, (ideal s Γ w ds n).2) := by
    obtain ⟨g', le, e⟩ := (stays G g s s Γ w w' ds hG good (by rwa [← virt_passed h.passed] at W) h.passed h.parted).1 ⟨rfl, .inl rfl⟩
    refine ⟨g', le, fun n => ?_⟩
    simp only [member, ideal, (e n).1, (e n).2, shift_congr h.passed, Gap.world, h.passed, and_self]
  cases y with
  | said r w' =>
    obtain ⟨g', le, e⟩ := moved front.2.1 (((kept G g hG).2 _ _ _ good.well).1 _ front'.1 front'.2.1)
    have := (B.fam r s Γ w' ds g').trans (add_le_add le_rfl le)
    simp only [(e _).1, (e _).2] at this
    exact (congrArg _ (funext fun n => Up.mean_pure ..)).trans_le (this.trans_eq (congrArg (· + _) (congrArg _ (funext fun n => (Up.mean_pure ..).symm))))
  | late y f =>
    have := laters G _ g pad F F' s Γ w ds y f hG L B good
    simp only [MoveOutcome.put, restOn, Up.mean_map]
    exact this
  | pass w' a κ f =>
    obtain ⟨I, P⟩ := front
    obtain ⟨I', P'⟩ := front'
    obtain rfl : I = I' := Option.some.inj (P.run.2.2.symm.trans P'.run.2.2)
    have same := P.grows.passed
    have R := ((kept G g hG).2 _ _ _ good.well).2.1 _ a κ I P'
    have look {p : List (SessionId G × (Party G → OutputShares))} (h : p.map (·.1) = w.committed.map (·.1)) : (p.lookup I).isSome ↔ (w.committed.lookup I).isSome := by
      rw [lookup_isSome, lookup_isSome, h]
    have vw : virt w' s = { w' with committed := (virt w s).committed } := by rw [← virt_passed same]; rfl
    simp only [MoveOutcome.put, restOn, P.run.2.2, Option.elim] at R ⊢
    by_cases h : (w.committed.lookup I).isSome
    · rw [if_pos ((look (p := (virt w s).committed) (world_rids ..)).2 h)] at R
      obtain ⟨g', le, e⟩ := moved P.grows R.well
      have := (entries G _ g pad F F' s Γ w' ds f I a κ hG B g' (vw ▸ R)).trans (add_le_add le_rfl le)
      simp only [entered, (e _).1, (e _).2] at this
      have l1 (n) := (look (p := (member s Γ w ds n).1.committed) ((world_rids ..).trans (world_rids ..))).2 h
      have l2 (n) := (look (p := (ideal s Γ w ds n).1.committed) (world_rids ..)).2 h
      simp only [if_pos (l1 _), if_pos (l2 _)]
      have pb {α γ : Type} (a : α) (φ : α → PMF γ) : (pure a : PMF α).bind φ = φ a := PMF.pure_bind a φ
      refine le_trans (le_of_eq (congrArg _ (funext fun n => ?_))) (this.trans_eq (congrArg (· + _) (congrArg _ (funext fun n => ?_))))
      all_goals rw [pb, Up.mean_map]; rfl
    have l1 (n) : ¬ _ := fun c => h ((look (p := (member s Γ w ds n).1.committed) ((world_rids ..).trans (world_rids ..))).1 c)
    have l2 (n) : ¬ _ := fun c => h ((look (p := (ideal s Γ w ds n).1.committed) (world_rids ..)).1 c)
    simp only [if_neg (l1 _), if_neg (l2 _)]
    have sane' := P.sane
    rw [if_neg h] at sane'
    have owes : w'.Owes ds := by
      rw [World.Owes, same]; exact (owes_passed good.well.owes (world_rids _ w).symm).imp fun _ _ x => ⟨x.1, P.grows.pays _ x.2⟩
    obtain ⟨-, -, index, -⟩ := firsts G w' ds a κ I s hG sane' owes P.run.1 P.run.2.1 P.run.2.2
    by_cases sound : w'.Sound Task.plan a.transcript
    swap
    · refine le_trans (le_of_eq ((congrArg _ (funext fun n => ?_)).trans (Up.mean_const _ 0))) zero_le
      rw [firstOn, if_pos (show ¬ World.Sound Task.plan { w' with committed := (member s Γ w ds n).1.committed } a.transcript from sound), Up.mean_bind, Up.mean_map]
      exact (Up.mean_pure ..).trans ((Up.mean_map ..).trans ((congrArg _ (funext fun r => B.lost ..)).trans (Up.mean_const _ 0)))
    have first (η aim F) (z : Z3 G) (hz : z.2.2 = false) (ha : ∀ p, aim { w' with committed := p } a κ = aim w' a κ) :
        avg (((firstOn aim { w' with committed := z.1.committed } a κ z.2).map fun r => (World.with { w' with committed := z.1.committed } I r.1, r.2)).bind fun y =>
          (fixed g (State.enter η (y.1.entryAt I a κ) y.2.1)).map fun r => (f r.1, y.1, r.2, y.2.2)) F =
        avg (aim w' a κ) fun x => avg (unif (Table G)) fun π => entered g η F f I a κ (World.with { w' with committed := z.1.committed } I (w'.added a κ x π), z.2) := by
      rw [firstOn, if_neg (not_not.2 (show World.Sound Task.plan { w' with committed := z.1.committed } a.transcript from sound)),
        if_pos (show ∃ n ∈ World.index { w' with committed := z.1.committed } a.transcript, n < G.maxRuns from index),
        Up.mean_bind, Up.mean_map, Up.mean_map, Up.mean_bind, ha]
      refine congrArg _ (funext fun x => (Up.mean_bind ..).trans (congrArg _ (funext fun π => (Up.mean_pure ..).trans ?_)))
      rw [Up.mean_map, hz]; rfl
    have eq (n) : member s Γ w' ds n = ({ w' with committed := (member s Γ w ds n).1.committed }, (member s Γ w ds n).2) ∧
        ideal s Γ w' ds n = ({ w' with committed := (ideal s Γ w ds n).1.committed }, (ideal s Γ w ds n).2) := by
      simp only [member, ideal, crowds, crowds_passed (virt_passed same s), shift_congr same, Gap.world, same, and_self]
    have := passes G g aim s Γ w w' ds a κ I (entered g (plainly pad) F f I a κ) (entered g (ideally pad) F' f I a κ) (pot s Γ w ds) hG aims good
      (vw ▸ P') same (Option.not_isSome_iff_eq_none.1 h) sound fun Γ' v g' R' le =>
        (entries G _ g pad F F' s Γ' _ _ f I a κ hG B g' R').trans (add_le_add le_rfl le)
    simp only [(eq _).1, (eq _).2] at this
    simp only [fun n => first (plainly pad) aim F (member s Γ w ds n) rfl fun p => aims.2 w' p a κ,
      fun n => first (ideally pad) aim.untagged F' (ideal s Γ w ds n) rfl fun p => congrArg (PMF.map _) (aims.2 w' p a κ)]
    exact this
theorem family_le {α : Type} {pay pay' : α → State G × Bool → ℝ≥0∞} (one : ∀ a z, pay a z ≤ 1) (lost : ∀ a s, pay a (s, true) = 0)
    (last : ∀ a s Γ w ds n, Good s Γ g w ds → ¬ Bad s Γ w ds → pay a (member s Γ w ds n).2 ≤ pay' a (ideal s Γ w ds n).2)
    (A : Prog (Move G) Move.Reply α) : ∀ s Γ w ds, Good s Γ g w ds →
    avg (unif (Noise G)) (fun n => Hop.val (stepOn g (plainly pad) aim) (fun a z => pay a z.2) A (member s Γ w ds n)) ≤
      avg (unif (Noise G)) (fun n => Hop.val (stepOn g (ideally pad) aim.untagged) (fun a z => pay' a z.2) A (ideal s Γ w ds n)) + pot s Γ w ds := by
  have falls (A : Prog (Move G) Move.Reply α) (z) :
      Hop.val (stepOn g (plainly pad) aim) (fun a z => pay a z.2) A z ≤ if z.2.2 = true then 0 else 1 := by
    refine val_le_falls (fun z : Z3 G => if z.2.2 = true then 0 else 1) (fun a z => ?_) (fun x z => ?_) A z
    · obtain ⟨w, s, _ | _⟩ := z
      exacts [one .., (lost a s).le]
    · obtain ⟨w, s, _ | _⟩ := z
      · exact Up.mean_le _ fun r _ => by rw [if_neg (show ¬ false = true from nofun)]; split_ifs; exacts [zero_le, le_rfl]
      · exact Up.mean_le _ fun r hr => by rw [if_pos (lost_step _ _ parts x r hr)]; exact zero_le
  induction A with
  | ret a =>
    intro s Γ w ds good
    simp only [val_ret]
    by_cases bad : Bad s Γ w ds
    exacts [bad_le bad _ (fun n => one ..) _, (Up.mean_mono _ fun n _ => last a s Γ w ds n good bad).trans le_self_add]
  | draw q k ih =>
    intro s Γ w ds good
    simp only [val_draw]
    rw [Up.mean_comm, Up.mean_comm (unif _), ← Up.mean_const q (pot s Γ w ds), ← Up.mean_add]
    exact Up.mean_mono _ fun b _ => ih b s Γ w ds good
  | ask x k ih =>
    intro s Γ w ds good
    simp only [val_ask]
    exact step_le stays laters entries passes hG parts fronts firsts kept L aims x
      ⟨fun r => (falls ..).trans (by split_ifs; exacts [zero_le, le_rfl]), fun r w s => le_zero_iff.1 ((falls ..).trans_eq (if_pos rfl)), fun r => ih r⟩ good
omit hG L aims in
theorem retags_of : Retags := fun G α g pad aim pay pay' A hG L aims one lost last => by
  have := family_le stays laters entries passes hG parts fronts firsts kept L aims one lost last A (GameState.init (G := G)).2 ⟨0, 0, 0, fun _ => False⟩
    World.empty [] ⟨(kept G g hG).1, Nat.zero_le _, ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩, nofun⟩
  refine ((Up.mean_const _ _).symm.trans_le this).trans (add_le_add (Up.mean_const ..).le ?_)
  have nb : ¬ Bad (GameState.init (G := G)).2 ⟨0, 0, 0, fun _ => False⟩ World.empty [] := fun ⟨_, h, _⟩ => nomatch h
  rw [pot, if_neg nb, zero_add, budget]
  simp only [List.length_nil, range_zero, sum_empty, Nat.sub_zero, add_zero, Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_comm 200, mul_assoc, div_eq_mul_inv (G.maxRuns : ℝ≥0∞)]
  refine mul_le_mul_right ?_ _
  rw [one_div, show (2 : ℝ≥0∞) ^ 346 = 2 ^ 9 * 2 ^ 337 by rw [← pow_add], ENNReal.mul_inv (.inl (by simp)) (.inl (by simp)), ← mul_assoc]
  refine mul_le_of_le_one_left' ?_
  rw [← div_eq_mul_inv]
  exact ENNReal.div_le_of_le_mul (by norm_num)
end MoulinHelped.Adaptive.Tags

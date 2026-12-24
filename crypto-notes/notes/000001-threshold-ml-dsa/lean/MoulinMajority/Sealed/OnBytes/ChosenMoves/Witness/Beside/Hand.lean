import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.Beside.HandNfM
/-! # The move beside a corrupt member: Hand -/
open MoulinMajority.ResharingField
noncomputable section
namespace MoulinMajority.Moved.ByteMove.Hand
open MoulinMajority.ByteMove
open MoulinMajority.ByteMove.Hand hiding Early' Fits Has KeyRun Kind Late' Plain Sc Sit Tri act all_rounds at' commonOf handB handB_entry handOf handOwn handP handSc handW hand_blank hand_ok heard keyRun_zero listOf list_blank listed lvl lvl_next lvl_other lvl_out lvl_self member_hand outOf out_zero ownOf privateOf rosterOf sumOf tH tK
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Witness hiding keyReplies2 keyReplies2_nonce make_ok_trio2 th trio trio2_card trio2_inj trio2_le trio2_union trio_ok
open MoulinMajority.Moved.Witness
open MoulinMajority.Linking (passAt)
open MoulinMajority.ByteMove.Hand.OnBytes (Sup sup_bind sup_pure sup_settle wideAt settle_wide)
variable (g : Oracles) (key : KeyInfo) (v : Sit → Vals) (r : ℕ → Broadcast Tri)
def handOwn (j : Sit) : OutputShares := fun x => if j ∈ Tri.members 0 ∧ x = .key then v j else 0
def handB (n : ℕ) (j : Sit) : Message Tri := if n = 3 then (sent0 (tH key) j).body (handOwn v j) else {}
def handP (j : Sit) : ℕ → PreCommit Tri (PrepResult Tri)
  | 0 => (tH key).plan.party (tH key) j
  | 1 => .send { body := fun o => { deal := fun b => (tH key).plan.entry (tH key) j o b } } fun _ _ => .send { echo := act (tH key), step := .commit }
      fun _ _ => .done (handKept (tH key))
  | 2 => .send { echo := act (tH key), step := .commit } fun _ _ => .done (handKept (tH key))
  | _ => .done (handKept (tH key))
theorem member_hand (j : Sit) : (tH key).plan.party (tH key) j = .send {} fun _ _ => handP key j 1 := by
  have hne : (tH key).receivers ≠ ∅ := by show Tri.members 1 ≠ ∅; decide
  simp only [Plan.party, if_neg hne, if_neg (not_not.2 (Task.plain_of_new hne))]; rfl
def handW (j : Sit) (n : ℕ) : List Ask × PostCommit Tri (Option ReadyBatch) :=
  walkLog g ((fun _ => none) <$> resharing (tH key) j key 1 1) ((List.range n).map fun i => (r (3 + i), (r (3 + i)).list))
def handSc (before : List (SessionId Tri × (Sit → OutputShares))) : Sc :=
  ⟨g, tH key, 0, handB key v, 0, { key with runNo := 1, committee := 1 }, fun _ => handKept (tH key), handOwn v, fun j => if j ∈ Tri.members 0 then 2 else 3,
    fun n j => (handW g key r j n).1, fun n j => (handW g key r j n).2, fun n j => handP key j n, r, before, 9, 3,
    fun l => (∀ y ∈ l, y.1 ∈ Tri.members 0 → y.2.1 = key ∧ y.2.2 = v y.1) ∧ ∀ j ∈ Tri.members 0, (j, key, v j) ∈ l,
    fun j => cut (2944, 1280) (handOwn v j .keyMask + (r 3).sum)⟩
theorem list_blank {t F} (j : Sit) {b : Sit → Message Tri} (u : (b j).entry j = 0) : listOf t F b j = 0 := by
  unfold listOf; cases listed t F j
  exacts [rfl, by rw [Option.elim, u, cut_zero']]
theorem handB_entry (n j) : (handB key v n j).entry = 0 := by unfold handB; split_ifs <;> rfl
theorem hand_blank (j : Sit) : handOf (tH key) (at' (tH key) 1) (handB key v 1) j = 0 := by
  funext d i
  unfold handOf
  split_ifs
  · rfl
  · cases List.find? _ _ with
    | none => rfl
    | some f => rw [Option.elim]; split_ifs <;> exact cut_zero' _
theorem out_zero (j : Sit) : outOf (tH key) 0 0 (handB key v) (fun _ => handKept (tH key)) j = 0 := by
  have k : (ownOf (tH key) 0 0 (handB key v) j).streams = fun _ => (0, 0) := rfl
  have p := points_zeroK (tH key) (tH key).plan j _ k fun b i => congrFun (congrFun (hand_blank key v j) b) i
  funext x
  rw [outOf, k, padOver_zeroK, Pi.single_zero, add_zero]
  cases x <;> simp only [handKept, p, cut_zero', skip_zero', curve_zeroK _ _ _ k, outputs_zero, ite_self] <;> rfl
variable {key r} (fits : ∀ n, Fits (tH key) (at' (tH key) n) (handB key v n) (r n))
include fits
theorem hand_ok {before} (len : before.length = 1) (new : before.lookup (handSc g key v r before).I = none) : (handSc g key v r before).Ok := by
  have l0 (n) : (r n).list = fun _ => 0 := (fits n).2.1.trans (funext fun j => list_blank j (congrFun (handB_entry key v n j) j))
  obtain ⟨c, hc⟩ := fit_zero_some Tri.point (tH key).parties (tH key).f
  have c0 : c 0 = 0 := fit_zero_at _ _ (trio2_inj 0) (trio2_le 0) _ (by show (3 - 1) / 2 + 1 ≤ #(Tri.members 0); decide) (fun _ _ => rfl) hc
  obtain ⟨cy, hy⟩ := fit_zero_some Tri.point (tH key).receivers (Tri.f 1)
  have y0 : cy 0 = 0 := fit_zero_at _ _ (trio2_inj 1) (trio2_le 1) _ (by show 2 ≤ #(Tri.members 1); decide) (fun _ _ => rfl) hy
  have sum : skip (2944, 1280) (r 3).sum = 0 := by
    rw [(fits 3).1]
    funext i
    have (x : Sit) : ((handB key v 3 x).sum (2944 + i)).1 = 0 ∧ ((handB key v 3 x).sum (1280 + i)).2 = 0 := by
      simp only [handB, if_true, sent0]
      split_ifs with hx
      · constructor <;> simp [cut, heldH, hx, cat, handOwn]
      · exact ⟨rfl, rfl⟩
    show skip _ (cut _ (∑ j ∈ _, (handB key v 3 j).sum)) i = 0
    refine Prod.ext ?_ ?_ <;> simp [skip, cut, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum, this]
  have w0 (j) : (handW g key r j 0).1 = [] ∧ ∃ k, (handW g key r j 0).2 = .send (sent0 (tH key) j) k := ⟨rfl, _, rfl⟩
  have w1 (j) : (handW g key r j 1).1 = [] ∧ ∃ k, (handW g key r j 1).2 = .send (sent1 (tH key) j) k := ⟨rfl, _, rfl⟩
  have w2 (j) : (handW g key r j 2).1 = [] ∧ ∃ k, (handW g key r j 2).2 = .send (sent2 (tH key) j (ResharingField.wide (c 0))) k := by
    simp only [handW, List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append, List.cons_append, l0, walkLog, servedLog, resharing,
      listing, exchange, fitted, PartySteps.bind_eq, hc, Option.elim, PartySteps.bind, Functor.map, Function.comp, keyLate_pure]
    exact ⟨trivial, _, rfl⟩
  have w3 (j) (hj : j ∈ (tH key).receivers) : (handW g key r j 3).1 = [.store { key with runNo := 1, committee := 1 } fun o => cut (2944, 1280) (o .keyMask + (r 3).sum)] ∧
      ∃ k, (handW g key r j 3).2 = .send { echo := (tH key).receivers } k := by
    have chk : ResharingField.wide (c 0 - cy 0) = ResharingField.wide (ResharingField.fitSum (2944, 1280) (ResharingField.wide (c 0)) (r 3).sum) := by
      rw [c0, y0, ResharingField.wide_zero, sub_zero, fitSum_zero_w _ _ sum]
    simp only [handW, List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append, List.cons_append, l0, walkLog, servedLog, resharing,
      listing, storing, exchange, fitted, require, ask, PartySteps.bind_eq, hc, hy, Option.elim, PartySteps.bind, Functor.map,
      Function.comp, keyLate_pure, if_pos hj, Nat.add_zero, if_pos chk]
    exact ⟨trivial, _, rfl⟩
  have new' (j) (u : j ∉ Tri.members 0) : j ∈ (tH key).receivers := by revert j; show ∀ j, j ∉ Tri.members 0 → j ∈ Tri.members 1; decide
  have fl (j n) (u : n ≤ if j ∈ Tri.members 0 then 2 else 3) : ∃ m k, (handW g key r j n).2 = .send m k ∧ m.spread = false ∧
      m.body (handOwn v j) = handB key v (3 + n) j := by
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∧ j ∉ Tri.members 0 by split_ifs at u with e <;> simp [e] <;> omega) with rfl | rfl | rfl | ⟨rfl, e⟩
    · exact ⟨_, _, (w0 j).2.choose_spec, rfl, rfl⟩
    · exact ⟨_, _, (w1 j).2.choose_spec, rfl, by simp [sent1, handOwn, handB]; rfl⟩
    · refine ⟨_, _, (w2 j).2.choose_spec, rfl, ?_⟩
      have : ResharingField.fitSum (2944, 1280) 0 (heldH (tH key) j (handOwn v j)) = 0 := fitSum_zero_w _ _ (by
        unfold heldH; split_ifs
        · rw [skip_cat]; funext k; simp [handOwn]
        · funext k; simp [skip, handOwn])
      simp only [sent2, c0, ResharingField.wide_zero, this, ite_self]; rfl
    · exact ⟨_, _, (w3 j (new' j e)).2.choose_spec, rfl, rfl⟩
  refine ⟨⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩, fun _ => rfl, fun _ _ => rfl, le_rfl, rfl, new, show 3 ≠ 0 by decide, fun n hn j _ => ?_,
    fun j _ s f k of a b _ => ?_, fun j _ n u => let ⟨m, k, a, _, b⟩ := fl j n u; ⟨m, k, a, b⟩, fun j _ n u m k a => ?_, fun j _ n u => ?_,
    fun j _ u l b => ?_⟩
  · have hn : n < 3 := hn
    interval_cases n
    · exact ⟨_, _, member_hand key j, rfl, fun _ _ => rfl, nofun, rfl⟩
    · refine ⟨_, _, rfl, rfl, fun o ho => ?_, nofun, rfl⟩
      exact congrArg (fun x => ({ deal := x } : Message Tri)) (funext fun b => funext fun i => entry_zeroK _ _ j i o (ho.1 le_rfl) b)
    · exact ⟨_, _, rfl, rfl, fun _ _ => rfl, nofun, rfl⟩
  · have sh : j ∈ Tri.members 0 → (s.share (tH key) j).getD 0 = v j := fun m => by
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, b.2 j m, by simp⟩ : (s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).isSome)
      have := List.find?_some hy
      obtain ⟨a, -⟩ := of_decide_eq_true this
      simp only [State.share, Task.parties, if_pos m, hy, Option.map_some, Option.getD_some]
      rw [(b.1 y (List.mem_of_find?_eq_some hy) (a ▸ m)).2, a]
    have e : State.enter (wideAt (0 : Vals)) ⟨j, ⟨tH key, (handSc g key v r before).past 3⟩, before.length, of, (handKept (tH key)).revealed,
        outOf (tH key) 0 0 (handB key v) (fun _ => handKept (tH key)) j⟩ s = State.settle (wideAt 0) s.runs.length
        ((fun _ => none) <$> resharing (tH key) j key 1 1) { s with runs := s.runs ++ [(handSc g key v r before).start j] } := by
      simp only [State.enter, out_zero, pure_bind, Sc.start, len]
      congr 5
      refine Prod.ext len.symm (funext fun x => ?_)
      dsimp only
      by_cases m : j ∈ Tri.members 0
      · rw [if_neg (not_not.2 m)]; cases x <;> simp [handSc, handOwn, m, sh m]
      · simp [handSc, handOwn, m]
    erw [e]
    rw [settle_wide]
    exact sup_settle (a := (handSc g key v r before).start j) (by simp) (Prod.ext rfl a)
  · obtain ⟨m', k', a', sp, -⟩ := fl j n u.le
    cases a.symm.trans a'
    have a : (handW g key r j n).2 = .send m k := a
    simp only [sp, Bool.false_eq_true, if_false]
    refine ⟨fun _ => (congrFun (l0 _) j).trans (congrFun (handB_entry key v _ j) j).symm, ?_⟩
    show _ = handW g key r j (n + 1)
    rw [handW, List.range_succ, List.map_append, List.map_singleton, walkLog_append]
    unfold handW at a
    rw [a]; rfl
  · show if n = 3 then ∃ sh, stores (handW g key r j n).1 = _ ∧ _ else stores (handW g key r j n).1 = []
    have u : n ≤ if j ∈ Tri.members 0 then 2 else 3 := u
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∧ j ∉ Tri.members 0 by split_ifs at u with e <;> simp [e] <;> omega) with rfl | rfl | rfl | ⟨rfl, e⟩
    · rw [if_neg (by decide), (w0 j).1]; rfl
    · rw [if_neg (by decide), (w1 j).1]; rfl
    · rw [if_neg (by decide), (w2 j).1]; rfl
    · rw [if_pos rfl, (w3 j (new' j e)).1]; exact ⟨_, rfl, rfl⟩
  · have e : j ∉ Tri.members 0 := fun m => by have u : 3 ≤ if j ∈ Tri.members 0 then 2 else 3 := u; rw [if_pos m] at u; omega
    exact ⟨fun y m a => (List.mem_cons.1 m).elim (fun c => (e (by rw [c] at a; exact a)).elim) (b.1 y · a), fun i m => List.mem_cons_of_mem _ (b.2 i m)⟩
end MoulinMajority.Moved.ByteMove.Hand

import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Proof.LinkCoreFol
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Proof.Simulation.ShapeDigest
import MoulinHelped.Witness.ResharingOnBytes.Steps
import MoulinHelped.Witness.Runs.HandNfM
open MoulinMajority
noncomputable section
namespace MoulinHelped.ByteMove.Hand
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Witness
open MoulinHelped.Linking (passAt)
open MoulinHelped.ByteMove.Hand.OnBytes (Sup sup_bind sup_pure sup_settle wideAt settle_wide)

theorem key_ok {g T B rid wd key v} (K : KeyRun g T B rid wd key v) : ∃ κ A q p, ∀ (r : ℕ → Broadcast Tri), (∀ n, Fits tK (at' tK n) (B n) (r n)) →
    (r 0).sid = rid → Sc.Ok ⟨g, tK, T, B, wd, key, κ, fun j => outOf tK T 0 B κ j + Pi.single .wideMask (wd j), fun _ => 8, A, q, p, r, [], 3, 8,
      fun l => ∀ y ∈ l, y.2.1 = key ∧ y.2.2 = v y.1 ∧ y.1 ∈ act tK, v⟩ := by
  obtain ⟨κ, A, q, ⟨pl, p, p0, pd, pe⟩, -, -, ll, st⟩ := K
  refine ⟨κ, A, q, p, fun r fits rd => ⟨pl, p0, pd, show 3 ≤ 23 by decide, rfl, rfl, show 8 ≠ 0 by decide, fun j o e => by rwa [show tK.padSet j = tK.parties by simp [Task.padSet, Task.receivers, Task.holders]] at e, fun n hn j hj => ?_,
    fun j hj s f k of a _ c => ?_, fun j hj n hn => ?_, fun j hj n hn m k a => ?_, fun j hj n hn => ?_, fun j hj _ l u y m => ?_⟩⟩
  · obtain ⟨m, k, a, b, c, d, f⟩ := pe n hn j hj
    exact ⟨m, k, a, b, c, fun u => (congrFun (fits n).2.1 j).trans (d u), f _ (fits n)⟩
  · obtain rfl := c rfl
    refine OnBytes.sup_enter (ρ := 0) rfl ?_
    erw [Sc.past_first _ 22, rd]
    exact (ll j hj).1.trans (congrArg (Prod.mk _) a)
  · obtain ⟨m, k, a, b, -⟩ := (ll j hj).2 n hn; exact ⟨m, k, a, b⟩
  · obtain ⟨m', k', a', -, c⟩ := (ll j hj).2 n hn.le
    cases a.symm.trans a'
    have : (r (passAt tK + n)).list = _ := (fits _).2.1
    show let l := if m.spread then handOf tK (at' tK (passAt tK + n)) (B (passAt tK + n)) j false else (r (passAt tK + n)).list; _
    rw [this]
    exact ⟨(c hn).1, (c hn).2 _ (fits _)⟩
  · split_ifs with e
    · exact (show n = 8 from e) ▸ (st j hj).2
    · exact (st j hj).1 n (lt_of_le_of_ne hn e)
  · rcases List.mem_cons.1 m with rfl | m
    exacts [⟨rfl, rfl, hj⟩, u y m]

variable (g : Oracles) (key : KeyInfo) (v : Sit → Vals) (r : ℕ → Broadcast Tri)
theorem act_hand : act (tH key) = univ := trio2_union
def handOwn (j : Sit) : OutputShares := fun x => if j ∈ Tri.members 0 ∧ x = .key then v j else 0
def handD : Vals := sumOf (at' (tH key) 3) fun j => (sent0 (tH key) 1 j).body (handOwn v j)
def handKey : Vals := entryKey (heldH (handD key v)) moreH 0 (0 : OutputShares)
def handB (n : ℕ) (j : Sit) : Message Tri := if n = 3 then (sent0 (tH key) 1 j).body (handOwn v j)
  else if n = 5 then { entry := fun _ => if j ∈ (tH key).testers then handKey key v else 0 } else {}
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
  ⟨g, tH key, 0, handB key v, 0, { key with runNo := 1, committee := 1 }, fun _ => handKept (tH key), handOwn v, fun j => if j ∈ Tri.members 0 then 0 else 5,
    fun n j => (handW g key r j n).1, fun n j => (handW g key r j n).2, fun n j => handP key j n, r, before, 9, 5,
    fun l => (∀ y ∈ l, y.1 ∈ Tri.members 0 → y.2.1 = key ∧ y.2.2 = v y.1) ∧ ∀ j ∈ Tri.members 0, (j, key, v j) ∈ l,
    fun j => heldH (r 3).sum (handOwn v j)⟩
theorem list_blank {t F} (j : Sit) {b : Sit → Message Tri} (u : (b j).entry j = 0) : listOf t F b j = 0 := by
  unfold listOf; cases listed t F j
  exacts [rfl, by rw [Option.elim, u, cut_zero']]
theorem handB_entry (n j) (u : n ≠ 5) : (handB key v n j).entry = 0 := by unfold handB; rw [if_neg u]; split_ifs <;> rfl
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
  cases x <;> simp only [handKept, p, curve_zeroK _ _ _ k, outputs_zero, ite_self] <;> rfl
variable {key r} (fits : ∀ n, Fits (tH key) (at' (tH key) n) (handB key v n) (r n))
include fits
theorem hand_ok {before} (len : before.length = 1) (new : before.lookup (handSc g key v r before).I = none) : (handSc g key v r before).Ok := by
  have l0 (n) (u : n ≠ 5) : (r n).list = fun _ => 0 := (fits n).2.1.trans (funext fun j => list_blank j (congrFun (handB_entry key v n j u) j))
  have new' (j) (u : j ∉ Tri.members 0) : j ∈ (tH key).receivers := by revert j; show ∀ j, j ∉ Tri.members 0 → j ∈ Tri.members 1; decide
  have te : (tH key).testers = Tri.members 1 := if_neg (show Tri.members 1 ≠ ∅ by decide)
  have own0 (j) (u : j ∉ Tri.members 0) : handOwn v j = 0 := funext fun x => if_neg fun c => u c.1
  have l5 (i) (u : i ∈ Tri.members 1) : (r 5).list i = handKey key v := by
    have m : i ∈ (tH key).receiverList := (mem_sort _).2 u
    have : listed (tH key) (at' (tH key) 5) i = some (.echo "tag key" (tH key).receiverList (tH key).receiverList (List.replicate 3 [(false, 8), (true, 16)]).flatten) :=
      List.find?_cons_of_pos (by simpa [Field.senders] using m)
    rw [(fits 5).2.1, listOf, this, Option.elim]
    simp only [handB, te, if_pos u, Field.entry, ite_self, List.append_nil, show ¬ (5 = 3) by decide, if_false, if_true]
    exact ((Linking.Core.van_cat (Linking.Core.van_cat (Linking.Core.van_narrow _))).mono (by simp [Form.span, span]) (by simp [Form.span, span])).cut.symm
  have fit' (l : Sit → Vals) (x) (u : ∀ i ∈ Tri.members 1, l i = x) : ∃ c, fit Tri.point (tH key).testers ((tH key).degree true) l = some c ∧ c 0 = x :=
    te ▸ fit_const_at _ _ (trio2_inj 1) (trio2_le 1) _ (show 1 + 1 ≤ #(Tri.members 1) by decide) u
  obtain ⟨c1, h1, z1⟩ := fit' (r 4).list 0 fun i _ => congrFun (l0 4 (by decide)) i
  obtain ⟨c2, h2, z2⟩ := fit' (r 5).list _ l5
  obtain ⟨c3, h3, z3⟩ := fit' (r 6).list 0 fun i _ => congrFun (l0 6 (by decide)) i
  obtain ⟨c4, h4, z4⟩ := fit' (r 7).list 0 fun i _ => congrFun (l0 7 (by decide)) i
  have d3 : (r 3).sum = handD key v := (fits 3).1
  have rest : restH (r 3).sum = 0 := by
    rw [d3]
    funext i
    have (x : Sit) : ((handB key v 3 x).sum (5912 + i)).1 = 0 ∧ ((handB key v 3 x).sum (2608 + i)).2 = 0 := by
      simp only [handB, if_true, sent0]
      split_ifs with hx
      · constructor <;> simp [cut]
      · rw [own0 x hx]; constructor <;> simp [cut, cat, triples, element_zero, narrow_zero]
    show skip _ (cut _ (∑ j ∈ _, (handB key v 3 j).sum)) i = 0
    refine Prod.ext ?_ ?_ <;> simp [skip, cut, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum, this]
  have k1 : element (handKey key v) 1 = 0 := by
    rw [handKey, entryKey, element_cat_succ, element_cat_zero, weighedBy_zero]; simp [element_zero]
  have w0 (j) : (handW g key r j 0).1 = [] ∧ ∃ k, (handW g key r j 0).2 = .send (sent0 (tH key) 1 j) k := ⟨rfl, _, rfl⟩
  have quiet (j) (hj : j ∈ (tH key).receivers) : (handW g key r j 1).1 = [] ∧ (handW g key r j 2).1 = [] ∧ (handW g key r j 3).1 = [] ∧ (handW g key r j 4).1 = [] := by
    simp only [handW, List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append, List.cons_append, walkLog, servedLog, resharing,
      exchange, require, if_pos hj, tested_eq, testedKey, testedGap, testedTest, tagList, listing, fitted, h1, h2, h3, Option.elim,
      PartySteps.bind_eq, PartySteps.bind, Functor.map, Function.comp_apply, late_pure_bind, and_self]
  have w5 (j) (hj : j ∈ (tH key).receivers) : ∃ k, handW g key r j 5 = ([.store { key with runNo := 1, committee := 1 } (heldH (r 3).sum)], .send { echo := (tH key).receivers } k) :=
    walk_h5 g (tH key) key 1 1 j hj _ _ _ _ _ h1 h2 h3 h4 (by rw [z4, wide_zero])
  have cases6 {j n} (u : n ≤ if j ∈ Tri.members 0 then 0 else 5) : n = 0 ∨ j ∉ Tri.members 0 ∧ (n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) := by
    split_ifs at u with e <;> simp [e] <;> omega
  have fl (j n) (u : n ≤ if j ∈ Tri.members 0 then 0 else 5) : ∃ m k, (handW g key r j n).2 = .send m k ∧ m.spread = false ∧
      m.body (handOwn v j) = handB key v (3 + n) j := by
    have blank {x : Vals} (e : x = 0) : ({ entry := fun _ => if j ∈ (tH key).testers then x else 0 } : Message Tri) = {} := by rw [e, ite_self]; rfl
    rcases cases6 u with rfl | ⟨e, rfl | rfl | rfl | rfl | rfl⟩
    · exact ⟨_, _, (w0 j).2.choose_spec, rfl, rfl⟩
    · exact ⟨_, _, (walk_h1 g (tH key) key 1 1 j (new' j e) _).choose_spec, rfl, blank (by simp [own0 j e, entryCoin, element_zero, narrow_zero])⟩
    · exact ⟨_, _, (walk_h2 g (tH key) key 1 1 j (new' j e) _ _ h1).choose_spec, rfl, by simp only [listH, own0 j e, z1, wide_zero, d3]; rfl⟩
    · refine ⟨_, _, (walk_h3 g (tH key) key 1 1 j (new' j e) _ _ _ h1 h2).choose_spec, rfl, blank ?_⟩
      simp only [own0 j e, z1, z2, wide_zero, entryGap, k1, Nat.add_zero, rest, weighedBy_zero, element_zero, Pi.zero_apply]
      simp [narrow_zero]
    · refine ⟨_, _, (walk_h4 g (tH key) key 1 1 j (new' j e) _ _ _ _ h1 h2 h3).choose_spec, rfl, blank ?_⟩
      simp only [own0 j e, z3, wide_zero, entryTest, Nat.add_zero, rest, element_zero, Pi.zero_apply]
      simp [narrow_zero]
    · exact ⟨_, _, congrArg Prod.snd (w5 j (new' j e)).choose_spec, rfl, rfl⟩
  refine ⟨⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩, fun _ => rfl, fun _ _ => rfl, le_rfl, rfl, new, show 5 ≠ 0 by decide,
    fun _ _ e => ((padOver_zeroK ..).trans (padOver_zeroK ..).symm).trans e, fun n hn j _ => ?_,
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
      · cases x <;> simp [handSc, handOwn, m, sh m, cut_zero']
      · cases x <;> simp [handSc, handOwn, m, cut_zero', skip_zero']
    erw [e]
    rw [settle_wide]
    exact sup_settle (a := (handSc g key v r before).start j) (by simp) (Prod.ext rfl a)
  · obtain ⟨m', k', a', sp, -⟩ := fl j n u.le
    cases a.symm.trans a'
    have a : (handW g key r j n).2 = .send m k := a
    simp only [sp, Bool.false_eq_true, if_false]
    refine ⟨fun _ => ?_, ?_⟩
    · show (r (3 + n)).list j = (handB key v (3 + n) j).entry j
      by_cases e : 3 + n = 5
      · have u : n < if j ∈ Tri.members 0 then 0 else 5 := u
        have m : j ∈ Tri.members 1 := new' j fun c => by simp [c] at u
        rw [e, l5 j m]; simp [handB, te, m]
      · exact (congrFun (l0 _ e) j).trans (congrFun (handB_entry key v _ j e) j).symm
    show _ = handW g key r j (n + 1)
    rw [handW, List.range_succ, List.map_append, List.map_singleton, walkLog_append]
    unfold handW at a
    rw [a]; rfl
  · show if n = 5 then ∃ sh, stores (handW g key r j n).1 = _ ∧ _ else stores (handW g key r j n).1 = []
    rcases cases6 u with rfl | ⟨e, rfl | rfl | rfl | rfl | rfl⟩
    · rw [if_neg (by decide), (w0 j).1]; rfl
    · rw [if_neg (by decide), (quiet j (new' j e)).1]; rfl
    · rw [if_neg (by decide), (quiet j (new' j e)).2.1]; rfl
    · rw [if_neg (by decide), (quiet j (new' j e)).2.2.1]; rfl
    · rw [if_neg (by decide), (quiet j (new' j e)).2.2.2]; rfl
    · rw [if_pos rfl, (w5 j (new' j e)).choose_spec]; exact ⟨_, rfl, rfl⟩
  · have e : j ∉ Tri.members 0 := fun m => by have u : 5 ≤ if j ∈ Tri.members 0 then 0 else 5 := u; rw [if_pos m] at u; omega
    exact ⟨fun y m a => (List.mem_cons.1 m).elim (fun c => (e (by rw [c] at a; exact a)).elim) (b.1 y · a), fun i m => List.mem_cons_of_mem _ (b.2 i m)⟩
end MoulinHelped.ByteMove.Hand

import Aggregate.Inner.Proof.FoldGame.Wit
import Aggregate.Unregistered.Proof.Games.Fold
import Aggregate.Unregistered.Proof.Games.MessageWit
/-! # Witnesses for the fold of claims with unregistered keys

This module builds one instance of the security game for the fold of 6 k claims (section 8 of specs/aggregate-proof-system.md, as changed by section 6 of
specs/unregistered-keys.md). The instance takes the layout of
system 13, with one inner proof and an empty list of table entries, so the table is zero and a claim is true exactly
when its value is zero. A run has 44 inputs of the hash, one for the start of the fold and one for each of the 43 free
coordinates. An honest fold is accepted on a record of hash values with no clash (two cells of one label with one
digest). A fold with one false value and first draw 0 is also accepted with no clash, so the bad event `Miss` holds
there, while it fails on the empty record. -/
open Aggregate.Circuit.Unregistered.Gm Compressed

open Classical Aggregate.Iop.ClaimFold Aggregate.Iop.Oracle Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Iop.MessageClaim (E4 card_E4)
open Aggregate.Circuit.Unregistered.KDefine (GameK ViewK RunK RulesK)
open Aggregate.Circuit.Unregistered.Gm (claimK)
open Aggregate.Circuit.Unregistered.Gm.Wit (key muW)
open Aggregate.Iop.FoldGame (val val_inj)

namespace Aggregate.Iop.FoldGame.Any

/-- The types of the instance: one salt, Boolean labels, tags and list entries, and hashed inputs that are lists of at
most 1,008 bits. A prover message is either a pair in `E4` or such a pair with seven further elements of `E4`. Hash
values, digests and chaining values are pairs in `E4`, which have 512 bits. -/
abbrev TW : Sorts :=
  ⟨Unit, Bool, Bool, {l : List Bool // l.length ≤ 1008},
    (E4 × E4) ⊕ ((E4 × E4) × (Fin 7 → E4)), E4 × E4, E4 × E4, E4 × E4, Bool⟩

/-- The base game of the instance, in which a hash value is its own digest and its own chaining value. Message lists have
the label `false`, and a list is coded as itself if it has at most 1,008 entries and as the empty list otherwise.
Every predicate is false, every number is zero, `shape` is always `none`, and the other lists are empty. -/
noncomputable def frameW : Game TW where
  dig := id
  cv := id
  len _ := 0
  msgLab := false
  code ρ := if h : ρ.length ≤ 1008 then ⟨ρ, h⟩ else ⟨[], Nat.zero_le _⟩
  inner _ := False
  weight _ := 0
  room _ := 0
  msgPtrs _ := []
  shape _ _ := none
  caps _ := []
  kids _ := []
  isCom _ _ := False
  derived _ _ := False
  runs _ := False
  before _ := False
  after _ _ := False
  ext _ := False
  line _ := 0
  accepts _ _ _ := False
  holds _ _ _ := False

/-- The game for unregistered keys over `frameW`. Keys have the label `true`, an input is a key exactly if it has one bit,
and `kd` is always zero. The five remaining predicates are false, so this game accepts nothing by itself. -/
noncomputable def GW : GameK TW where
  frame := frameW
  keyLab := true
  isKey w := w.1.length = 1
  kd _ := 0
  before _ := False
  after _ _ := False
  ext _ := False
  accepts _ _ _ := False
  holds _ _ _ := False

/-- The layout of system 13 for unregistered keys: MU = 20, MR = 19, CZ = 20, nu = 8, k = 1, mu = 20, sl = 8 and cut =
294912. Its first field is zero, its list `key` of table entries is empty, and its set `S` holds all coordinates. -/
noncomputable def sysW : Pinned TW E4 := ⟨0, 20, 19, 20, 8, 1, 20, 8, 294912, [], Finset.univ⟩

/-- This extends seven values to all natural numbers. It gives value `i` of `vs` for `i < 7` and zero otherwise. -/
noncomputable def ex (vs : Fin 7 → E4) (i : ℕ) : E4 := if h : i < 7 then vs ⟨i, h⟩ else 0

/-- The data that an inner proof leaves to the fold. It is `innerW` at zero, with the values `v` replaced by `ex vs`. -/
noncomputable def innerV (vs : Fin 7 → E4) : InnerK E4 := { Wit.innerW (0 : E4) with v := ex vs }

/-- The reader of the fold, with tag `true`, the one system `sysW`, `X` equal to 1, `mu` equal to `muW`, and the first
part of a hash value as the draw. A message with seven values opens a fold with the count 6, the key zero and `innerV`
of these values for each inner proof, and gives zero as the coefficients of a round, while a message that is only a
pair opens none and gives that pair. A key is read from the first bit of its input (`false` for an empty input),
digests read as seven zeros, and each entry of a list gives seven zeros and then the words of its `muW`. -/
noncomputable def FW : Reader TW E4 where
  tag := true
  systems := [sysW]
  opening m := match m with
    | .inl _ => none
    | .inr p => some ⟨6, 0, fun _ => innerV p.2⟩
  pair m := match m with
    | .inl c => c
    | .inr _ => 0
  draw u := u.1
  X := 1
  key w := key (w.1.headD false)
  mu := muW
  dig _ := List.replicate 7 0
  words w := w.1.flatMap fun t => List.replicate 7 0 ++ muWords (muW t)

theorem sysW_ok : Tested sysW :=
  ⟨by simp [sysW], by simp [sysW], by simp [sysW], by simp [sysW], by simp [sysW],
    ⟨le_rfl, by norm_num [sysW], fun _ h => by cases h⟩, fun _ _ => Finset.mem_univ _⟩

theorem FW_ok : FW.Ok GW caps 1008 where
  uniform e := by
    unfold chance
    have h : {u : E4 × E4 | FW.draw u = e} = ({e} : Set E4) ×ˢ (Set.univ : Set E4) := by
      ext u; simp [FW]
    have hq : (Fintype.card E4 : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [h, Set.ncard_prod, Set.ncard_singleton, Set.ncard_univ, Nat.card_eq_fintype_card]
    change _ / ((Fintype.card (E4 × E4) : ℕ) : ℚ) = _
    rw [Fintype.card_prod]
    push_cast
    field_simp
  coded := ⟨fun t => by cases t <;> rfl, fun ρ ρ' h h' e => by
    simpa [GW, frameW, dif_pos h, dif_pos h'] using e⟩
  keys s hs s' hs' _ := by
    rw [List.mem_singleton.1 hs, List.mem_singleton.1 hs']
  systems s hs := by
    rw [List.mem_singleton.1 hs]
    refine ⟨sysW_ok, ?_, by simp [sysW, caps], by simp [sysW]⟩
    rw [card_E4]
    norm_num [sysW, caps]

/-- The game of the fold alone. It is the fold under the reader `FW`, over the game `GW` with its inner proofs removed. -/
noncomputable abbrev HW : GameK TW := foldGame FW (noLeaves GW)

theorem okN : FW.Ok (noLeaves GW) caps 1008 := ⟨FW_ok.uniform, FW_ok.coded, FW_ok.keys, FW_ok.systems⟩

/-- The input of the hash that starts a fold. It has the tag `true`, and its message holds the pair zero and the seven
values `vs`. -/
noncomputable def stW (vs : Fin 7 → E4) : Start TW := ⟨(), true, .inr (0, vs)⟩
/-- The fold on the system `sysW` in which each inner proof leaves `innerV vs`. Its six claims have the first six values
of `vs`. -/
noncomputable def foldW (vs : Fin 7 → E4) : Fold TW E4 := ⟨sysW, fun _ => innerV vs⟩

theorem admitsW (vs : Fin 7 → E4) : FW.Admits (stW vs) (foldW vs) := ⟨rfl, List.mem_singleton.2 rfl, rfl⟩

theorem foldW_mem (vs : Fin 7 → E4) : foldW vs ∈ FW.fold (stW vs) := fold_of_admits okN.keys (admitsW vs)

theorem v_eq (vs : Fin 7 → E4) (j : Fin (6 * (foldW vs).k)) : (foldW vs).v j = ex vs j := by
  have hj : j.val < 6 := j.isLt
  simp only [Fold.v, show j.val % 6 = j.val by omega, claimK]
  split_ifs <;> rfl

theorem holds_iff (vs : Fin 7 → E4) (j : Fin (6 * (foldW vs).k)) :
    Holds (foldW vs).g ((foldW vs).P j, (foldW vs).v j) ↔ ex vs j = 0 := by
  rw [v_eq]
  show entrySum 20 19 [] _ = _ ↔ _
  simp [entrySum, eq_comm]

theorem todo_length {T : Sorts} {E : Type} [Field E] {F : Reader T E} (f : Fold T E) :
    ∀ (ch : Chain T) (vals : List (Option T.Val)) (e : E),
    (state F f ch vals e).todo.length = (order f.MU f.M f.Cz).length - ch.round
  | .first _, _, _ => rfl
  | .next ch _ m, vals, e => by
    have ih := todo_length (F := F) f ch vals.tail ((vals.headD none).elim 0 F.draw)
    simp only [state, Chain.round]
    generalize state F f ch vals.tail ((vals.headD none).elim 0 F.draw) = s at ih ⊢
    obtain ⟨γ, todo, Q, c⟩ := s
    cases todo with
    | nil => simp only [List.length_nil] at ih ⊢; omega
    | cons x xs => simp only [List.length_cons] at ih ⊢; omega

theorem wins_of_batch [CharP E4 2] {f : Fold TW E4} (ok : Tested f.toPinned) (γ : E4)
    (h : batch γ f.v = batch γ fun j => f.g (f.P j)) :
    Wins (Holds f.g) (afterGamma f.S (zOf f.MU f.M f.Cz) (order f.MU f.M f.Cz) f.P f.v γ) := by
  obtain ⟨hk, hln, h20, hCz, hM, hkey, hS⟩ := ok
  have hk4 : f.k ≤ 4 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  have held : ∀ j : Fin (6 * f.k), Held (zOf f.MU f.M f.Cz) (f.P j) := fun j =>
    (message_k E4 1 f.MU f.M f.Cz f.ln f.k f.mu f.sl f.cut f.key (fun _ => []) (j / 6)
      (f.leaves (j / 6)) hk4 (by have := j.isLt; omega) hln h20 hCz hM hkey).2.2 (j % 6)
      (by have := Nat.mod_lt j.val (show 0 < 6 by norm_num); omega)
  have hg : extension (fun y => f.g fun z => bit (y z)) = f.g := by
    funext z
    simp only [Fold.g]
    rw [← entrySum_eq_extension]
  rw [← hg] at h ⊢
  exact Tree.rounds_wins _ f.S γ f.P _ _ _
    (h.trans (many_cube E4 _ _ _ f.S _ _ f.P γ (shape_order f.S hS) held))

theorem wins_step (f : Fold TW E4) (R : _ → Prop) (ch : Chain TW) (vals : List (Option TW.Val)) (u : TW.Val)
    (h : let s := state FW f ch vals (FW.draw u); Wins R (rounds f.S s.γ f.P s.todo s.Q s.claim)) :
    ∃ m, ∀ e, let s := state FW f (.next ch u m) (some u :: vals) e
      Wins R (rounds f.S s.γ f.P s.todo s.Q s.claim) := by
  simp only [state, List.tail_cons, List.headD_cons, Option.elim] at h ⊢
  generalize state FW f ch vals (FW.draw u) = s at h ⊢
  obtain ⟨γ, todo, Q, c⟩ := s
  cases todo with
  | nil => exact ⟨.inl 0, fun _ => h⟩
  | cons x xs =>
    obtain ⟨p, hw⟩ := h
    refine ⟨.inl p, fun e => ?_⟩
    have h' := hw e
    simp only [FW] at h' ⊢
    have e1 : @Function.update (Fin (f.MU + f.M + 6)) (fun _ => E4) (fun a b => propDecidable (a = b)) Q x e =
        Function.update Q x e := by
      congr; exact Subsingleton.elim _ _
    rw [e1] at h'
    exact h'

/-- The prover still wins the fold `foldW vs` from the state `s`. It has messages for the remaining rounds such that, for
all challenges, the last check passes and the final claim on the table is true. -/
def Good (vs : Fin 7 → E4) (s : State (Fin ((foldW vs).MU + (foldW vs).M + 6)) E4) : Prop :=
  Wins (Holds (foldW vs).g) (rounds (foldW vs).S s.γ (foldW vs).P s.todo s.Q s.claim)

/-- The hash value at input `i` of a run. It is `u0` at the first input, `i = 0`, and the fixed value `val i` at each
later input. -/
noncomputable def cellVal (u0 : TW.Val) (i : ℕ) : TW.Val := if i = 0 then u0 else val i

/-- The chain after `i` rounds from the start `stW vs`, with the hash values of its earlier inputs, newest first. The step
from `i` to `i + 1` extends the chain under the value `cellVal u0 i`. It chooses a message after which `Good vs` holds
for every next draw, if such a message exists. -/
noncomputable def run (vs : Fin 7 → E4) (u0 : TW.Val) : ℕ → Chain TW × List (Option TW.Val)
  | 0 => (.first (stW vs), [])
  | i + 1 => (.next (run vs u0 i).1 (cellVal u0 i) (epsilon fun m => ∀ e,
      Good vs (state FW (foldW vs) (.next (run vs u0 i).1 (cellVal u0 i) m) (some (cellVal u0 i) :: (run vs u0 i).2) e)),
      some (cellVal u0 i) :: (run vs u0 i).2)

theorem run_good (vs : Fin 7 → E4) (u0 : TW.Val) (h0 : Good vs (state FW (foldW vs) (.first (stW vs)) [] (FW.draw u0))) :
    ∀ i, Good vs (state FW (foldW vs) (run vs u0 i).1 (run vs u0 i).2 (FW.draw (cellVal u0 i))) ∧
      ∀ e, 0 < i → Good vs (state FW (foldW vs) (run vs u0 i).1 (run vs u0 i).2 e)
  | 0 => ⟨h0, fun _ h => absurd h (lt_irrefl 0)⟩
  | i + 1 => by
    have step := epsilon_spec (wins_step (foldW vs) _ _ _ (cellVal u0 i) (run_good vs u0 h0 i).1)
    exact ⟨step _, fun e _ => step e⟩

theorem run_start (vs : Fin 7 → E4) (u0 : TW.Val) : ∀ i, (run vs u0 i).1.start = stW vs
  | 0 => rfl
  | i + 1 => run_start vs u0 i

theorem run_round (vs : Fin 7 → E4) (u0 : TW.Val) : ∀ i, (run vs u0 i).1.round = i
  | 0 => rfl
  | i + 1 => congrArg (· + 1) (run_round vs u0 i)

def Apart (u0 : TW.Val) : Prop := u0 = val 0 ∨ u0.2 ≠ 0

theorem cell_inj {u0} (hu : Apart u0) {i j : ℕ} (hi : i ≤ 43) (hj : j ≤ 43) (h : cellVal u0 i = cellVal u0 j) : i = j := by
  unfold cellVal at h
  split_ifs at h with a b b
  · omega
  · rcases hu with rfl | hu
    · exact a ▸ (val_inj (by omega) (by omega) h).symm ▸ rfl
    · exact absurd (congrArg Prod.snd h) (by simpa [val] using hu)
  · rcases hu with rfl | hu
    · exact b ▸ val_inj (by omega) (by omega) h
    · exact absurd (congrArg Prod.snd h).symm (by simpa [val] using hu)
  · exact val_inj (by omega) (by omega) h

theorem last_inj {vs u0} (hu : Apart u0) {i j : ℕ} (hi : i ≤ 43) (hj : j ≤ 43)
    (h : (run vs u0 i).1.last = (run vs u0 j).1.last) : i = j := by
  cases i <;> cases j
  · rfl
  · cases h
  · cases h
  · simp only [run, Chain.last, Cell.step.injEq] at h
    rw [cell_inj hu (by omega) (by omega) h.1]

/-- The record of the hash values of a run. An input of the hash that is the last input of the chain `run vs u0 i` for
some `i` at most 43 gets the value `cellVal u0 i` for one chosen such `i`. Every other input has no value. -/
noncomputable def runD (vs : Fin 7 → E4) (u0 : TW.Val) : DB (Cell TW) TW.Val := fun c =>
  if h : ∃ i, i ≤ 43 ∧ c = (run vs u0 i).1.last then some (cellVal u0 h.choose) else none

theorem runD_last {vs u0} (hu : Apart u0) {i : ℕ} (hi : i ≤ 43) : runD vs u0 (run vs u0 i).1.last = some (cellVal u0 i) := by
  have h : ∃ k, k ≤ 43 ∧ (run vs u0 i).1.last = (run vs u0 k).1.last := ⟨i, hi, rfl⟩
  unfold runD
  rw [dif_pos h, ← last_inj hu hi h.choose_spec.1 h.choose_spec.2]

theorem run_linked {vs u0} (hu : Apart u0) : ∀ i ≤ 43, GW.frame.Linked (runD vs u0) (run vs u0 i).1 ∧
    (run vs u0 i).1.vals (runD vs u0) = (run vs u0 i).2
  | 0, _ => ⟨trivial, rfl⟩
  | i + 1, h => ⟨⟨(run_linked hu i (by omega)).1, _, runD_last hu (by omega), rfl⟩, by
      simp only [run, Chain.vals]
      rw [runD_last hu (by omega), (run_linked hu i (by omega)).2]⟩

theorem key_last (ch : Chain TW) (u : TW.Val) : HW.system.key ch.last u = .inr u := by
  cases ch <;> rfl

theorem run_clean {vs u0} (hu : Apart u0) : ¬ HW.system.ST (runD vs u0) := by
  have cells : ∀ c u, runD vs u0 c = some u → ∃ i ≤ 43, c = (run vs u0 i).1.last ∧ u = cellVal u0 i := by
    intro c u h
    by_cases he : ∃ i, i ≤ 43 ∧ c = (run vs u0 i).1.last
    · obtain ⟨i, hi, rfl⟩ := he
      exact ⟨i, hi, rfl, Option.some.inj (h.symm.trans (runD_last hu hi))⟩
    · unfold runD at h
      rw [dif_neg he] at h
      cases h
  rintro ⟨c, c', u, u', hne, hc, hc', hl, hk⟩
  obtain ⟨i, hi, rfl, rfl⟩ := cells c u hc
  obtain ⟨j, hj, rfl, rfl⟩ := cells c' u' hc'
  rw [key_last, key_last] at hk
  exact hne (by rw [cell_inj hu (by omega) (by omega) (Sum.inr.inj hk)])

theorem linked_noLeaves {D : DB (Cell TW) TW.Val} :
    ∀ {ch : Chain TW}, GW.frame.Linked D ch → (noLeaves GW).frame.Linked D ch
  | .first _, h => h
  | .next _ _ _, h => ⟨linked_noLeaves h.1, h.2⟩

theorem order_len (vs : Fin 7 → E4) : (order (foldW vs).MU (foldW vs).M (foldW vs).Cz).length = 43 :=
  order_length (MU := 20) (M := 19) (Cz := 20) (by norm_num) (by norm_num)

theorem run_accepted {vs u0} (hu : Apart u0) (h0 : Good vs (state FW (foldW vs) (.first (stW vs)) [] (FW.draw u0))) :
    ¬ HW.system.ST (runD vs u0) ∧ HW.Accepted (runD vs u0) ⟨(run vs u0 43).1, [], fun _ => ⟨[], by simp⟩, fun _ => none⟩ := by
  refine ⟨run_clean hu, ⟨linked_iff.2 (linked_noLeaves (run_linked hu 43 le_rfl).1),
    (if_neg not_false).mpr ⟨foldW vs, (run_start vs u0 43).symm ▸ foldW_mem vs, by
      rw [order_len]; exact (run_round vs u0 43).le⟩, ⟨by simp [foldGame, foldFrame, noLeaves, FoldGame.noLeaves, RunK.pairs], fun i L h => by simp [RunK.pairs] at h⟩, fun h => h.elim, fun _ _ h => by cases h⟩,
    ⟨by simp [foldGame, foldFrame, noLeaves, FoldGame.noLeaves, (run_start vs u0 43)], fun i L h => by simp at h⟩,
    cellVal u0 43, runD_last hu le_rfl, (if_neg not_false).mpr ⟨foldW vs, (run_start vs u0 43).symm ▸ admitsW vs, ?_⟩⟩
  have good := (run_good vs u0 h0 43).1
  have none_left : (state FW (foldW vs) (run vs u0 43).1 (run vs u0 43).2 (FW.draw (cellVal u0 43))).todo = [] :=
    List.length_eq_zero_iff.1 (by rw [todo_length, order_len, run_round])
  dsimp only
  rw [(run_linked hu 43 le_rfl).2]
  unfold Good at good
  rw [none_left] at good
  obtain ⟨v, hv⟩ := good
  refine ⟨none_left, v, ?_⟩
  dsimp only [check] at hv
  split_ifs at hv with hc
  · exact ⟨hc, hv⟩
  · exact hv.elim

/-- The values of the honest fold, all zero. Each of its claims is true, since the table is zero. -/
noncomputable def vsA : Fin 7 → E4 := 0
/-- The values of a fold with one false claim. The value is 1 at claim 1, counted from 0, and zero elsewhere. -/
noncomputable def vsC : Fin 7 → E4 := fun j => if j.val = 1 then 1 else 0

theorem fold_witness :
    (¬ HW.system.ST (runD vsA (val 0)) ∧ HW.Accepted (runD vsA (val 0)) ⟨(run vsA (val 0) 43).1, [], fun _ => ⟨[], by simp⟩,
      fun _ => none⟩ ∧ ∀ j, Holds (foldW vsA).g ((foldW vsA).P j, (foldW vsA).v j)) ∧
    (¬ HW.system.ST (runD vsC (0, 1)) ∧ Miss FW (noLeaves GW) (runD vsC (0, 1))) ∧ ¬ Miss FW (noLeaves GW) (fun _ => none) := by
  have trueA : ∀ j, Holds (foldW vsA).g ((foldW vsA).P j, (foldW vsA).v j) := fun j => (holds_iff vsA j).2 (by simp [ex, vsA])
  refine ⟨⟨(run_accepted (Or.inl rfl) ?_).1, (run_accepted (Or.inl rfl) ?_).2, trueA⟩, ?_, ?_⟩
  · exact wins_of_batch sysW_ok _ (congrArg (batch _) (funext fun j => (trueA j).symm))
  · exact wins_of_batch sysW_ok _ (congrArg (batch _) (funext fun j => (trueA j).symm))
  · have hu : Apart (0, 1) := .inr one_ne_zero
    have h0 : Good vsC (state FW (foldW vsC) (.first (stW vsC)) [] (FW.draw (0, 1))) := by
      refine wins_of_batch sysW_ok _ ?_
      show batch 0 _ = batch 0 _
      simp only [batch, zero_pow_eq, v_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · have : j.val = 0 := by simpa using h
        simp [ex, vsC, this, Fold.g, entrySum, foldW, sysW]
      · simp [Fold.g, entrySum, foldW, sysW]
    obtain ⟨st, acc⟩ := run_accepted hu h0
    refine ⟨st, .inr ⟨_, acc, ?_⟩⟩
    rw [if_neg (show ¬ (noLeaves GW).frame.inner _ from not_false)]
    refine ⟨foldW vsC, (run_start vsC _ 43).symm ▸ admitsW vsC, ⟨1, by show 1 < 6 * 1; norm_num⟩, fun h => ?_⟩
    have := (holds_iff vsC _).1 h
    simp [ex, vsC] at this
  · rintro (⟨c, c', u, u', -, h, -⟩ | ⟨r, ⟨-, -, u, h, -⟩, -⟩) <;> cases h

end Aggregate.Iop.FoldGame.Any

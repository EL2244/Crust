import Refine.SeedEngineFirm.Proof.Desk.Shown
import Refine.SeedEngineFirm.Proof.Party.Base
/-! # The desk: the parts of a round, and one chain -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Proof.Codes Refine.SeedEngine.Batch.Proof.Relay
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Vectors
open Refine.SeedEngineFirm.Desk (Move naming sole partAt repliesAt shownAt)
variable {P : Plan} {r : ℕ} {m : List Bytes} {x : Desk}

/-! ## Tallies -/
theorem commitIn_some {c : ℕ} (e : commitIn P r = some c) : c < (tallies P).length ∧ (tallies P)[c]!.commit.val = r := by
  simpa using List.mem_of_getLast? e
theorem commitIn_isSome : (commitIn P r).isSome ↔ ∃ c < (tallies P).length, (tallies P)[c]!.commit.val = r := by
  simp [commitIn, List.getLast?_isSome, List.eq_nil_iff_forall_not_mem]
theorem tally_ok (h : FirmOk P) {c : ℕ} (hc : c < (tallies P).length) : TallyOk P (tallies P)[c]! := by
  rw [getElem!_pos (tallies P) c hc]; exact h.tallies.2 _ (List.getElem_mem hc)
theorem revealIn_some (h : FirmOk P) {c : ℕ} (e : revealIn P r = some c) : c < (tallies P).length ∧ 2 ≤ r ∧ commitIn P r = none := by
  unfold revealIn at e
  split at e
  · cases e
  obtain ⟨a, b⟩ := commitIn_some e
  have := (tally_ok h a).rounds.1
  refine ⟨a, by omega, Option.eq_none_iff_forall_ne_some.2 fun d e' => ?_⟩
  obtain ⟨a', b'⟩ := commitIn_some e'
  have far := List.pairwise_iff_getElem.1 h.tallies.1
  rw [getElem!_pos (tallies P) c a] at b this
  rw [getElem!_pos (tallies P) d a'] at b'
  rcases lt_trichotomy c d with q | rfl | q
  · have := far c d a a' q; omega
  · omega
  · have := far d c a' a q; omega
theorem ranks_card (h : FirmOk P) : (ranks P).length = (members (preparers P)).card := by
  rw [ranks, List.length_range, h.targets, listed_length]

/-! ## The parts of a round -/
variable (P x m r)
def tailsOf : List Bytes := (ranks P).map fun j => m[j]!.drop (loadAt (loads P r) (loads P r).length (holder P j))
def labelOf (c : ℕ) : Bytes := tallyName x.views[0]! (tallies P)[c]!.«name».val c
def chainOf : Bytes := digest "seed-engine/chain" (le 2 r ++ x.g ++ (places P r).flatMap (shownAt P m r) ++ x.more.take (appended P r))
def keptOf (L : List ℕ) (v : ℕ → Vec) : ℕ → Vec := L.foldl (init := v) fun v p =>
  (decode (step P p).ring (step P p).count.val (shownAt P m r p)).elim v (put (step P p).public · v)
def bodyOf (L : List ℕ) (v : ℕ) : Bytes := L.flatMap fun p => if Gets (step P p) (holder P v) then shownAt P m r p else []
def after : Desk := { x with
  g := chainOf P r m x, views := x.views ++ [chainOf P r m x], log := x.log ++ [m]
  commits := if (commitIn P r).isSome then tailsOf P r m else x.commits, publics := keptOf P r m (places P r) x.publics }
def firstOf (v : ℕ) : Bytes :=
  bodyOf P r m (places P r) v ++ x.more.take (appended P r) ++ (commitIn P r).elim [] fun c => rootOf (labelOf P x c) x.g (tailsOf P r m)
def ending : Move := (revealIn P r).elim (.ok ((ranks P).map (firstOf P r m x)), after P r m x) fun c =>
  Desk.listed P (after P r m x) (tailsOf P r m) (labelOf P x c) x.views[r - 2]! (ringsOf P c) fun lists =>
    if IsAudit P then (ranks P).map (firstOf P r m x) else List.zipWith (· ++ ·) ((ranks P).map (firstOf P r m x)) lists
def Missized (j : ℕ) : Prop := m[j]!.length ≠ sentFirm P r (holder P j)
def Malformed (k j : ℕ) : Prop := ∃ i < k, j ∈ Desk.sendersAt P r i ∧ partAt P m r i j = none
theorem round_eq : Desk.round P x m r = if 0 < appended P r ∧ appended P r ≠ x.more.length then (.error .order, x) else
    naming P x (Missized P r m) (naming P x (Malformed P r m (loads P r).length) (ending P r m x)) := rfl
/-- All messages have their lengths, and all parts are well formed. -/
def Good : Prop := ∀ j ∈ ranks P, ¬ Missized P r m j ∧ ¬ Malformed P r m (loads P r).length j
variable {P x m r}
theorem naming_cases (bad : ℕ → Prop) (next : Move) :
    (∃ e, naming P x bad next = (.error e, x)) ∨ (∀ j ∈ ranks P, ¬ bad j) ∧ naming P x bad next = next := by
  unfold naming
  split
  · exact .inl ⟨_, rfl⟩
  · rename_i c
    exact .inr ⟨fun j a b => c ⟨j, a, b⟩, rfl⟩
theorem round_cases : (∃ e, Desk.round P x m r = (.error e, x)) ∨
    Good P r m ∧ appended P r ≤ x.more.length ∧ Desk.round P x m r = ending P r m x := by
  rw [round_eq]
  split
  · exact .inl ⟨_, rfl⟩
  refine (naming_cases _ _).elim .inl fun ⟨a, e⟩ => ?_
  rw [e]
  exact (naming_cases _ _).imp_right fun ⟨b, e'⟩ => ⟨fun j hj => ⟨a j hj, b j hj⟩, by omega, e'⟩
theorem ending_cases : (∃ e, ending P r m x = (.error e, after P r m x)) ∨ ∃ out b, ending P r m x = (.ok out, { after P r m x with passed := b }) ∧
    out = (ranks P).map fun v => firstOf P r m x v ++ if (revealIn P r).isSome ∧ ¬ IsAudit P then ((tailsOf P r m).eraseIdx v).flatten else [] := by
  unfold ending
  cases revealIn P r with
  | none => exact .inr ⟨_, _, rfl, by simp⟩
  | some c =>
    refine (naming_cases _ _).imp_right fun ⟨_, e⟩ => ⟨_, _, e, ?_⟩
    by_cases a : IsAudit P
    · simp [a]
    · simp [a, Desk.others, tailsOf, ranks, List.zipWith_map, List.zipWith_self]
theorem Good.tail (g : Good P r m) : ∀ b ∈ tailsOf P r m, b.length = (tails P r).1 := by
  intro b hb
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
  rw [List.length_drop, not_not.1 (g j hj).1, sentFirm, Nat.add_sub_cancel_left]
theorem digest_length (s : String) (b : Bytes) : (digest s b).length = 64 := by simp [digest]

/-! ## One chain -/
variable (h : FirmOk P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P)
include h
theorem place_rules {p : ℕ} (hp : p < P.steps.val.length) : (step P p).unseen.val = 0 ∧ ∀ v, (step P p).kind ≠ .Loose v := by
  have := h.places _ (step_eq hp ▸ List.getElem_mem hp)
  tauto
theorem replied_eq {p : ℕ} (hp : p < P.steps.val.length) (v : ℕ) : replied (step P p) v = if Gets (step P p) v then size (step P p) else 0 := by
  have a := no_cut h.laid hp
  have b := (place_rules h hp).2
  have c := sent_of_kind h.toFramed hp
  unfold replied Gets
  cases e : (step P p).kind with
  | Cut k => exact (a k e).elim
  | Loose k => exact (b k e).elim
  | Input j => simp only [e] at c; simp [c nofun nofun]
  | Note j => simp only [e] at c; simp [c nofun nofun]
  | _ => simp
include h1 h2
theorem body_length {L : List ℕ} (hL : L ⊆ places P r) (v : ℕ) :
    (bodyOf P r m L v).length = (L.map fun p => replied (step P p) (holder P v)).sum := by
  rw [bodyOf, List.length_flatMap]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  rw [replied_eq h ((h.toFramed.mem_places h1 h2).1 (hL hp)).1, ← shown_length (m := m) h.carried h1 h2 (hL hp)]
  split <;> rfl
/-- The own lists of a party, in the order of the places. -/
theorem own_eq (g : Good P r m) {v : ℕ} (hv : v ∈ ranks P) : ((List.range (loads P r).length).flatMap fun i =>
      if (∃ p, (loads P r)[i]!.carry = .list p) ∧ (loads P r)[i]!.senders.testBit (holder P v) then
        piece m[v]! (loadAt (loads P r) i (holder P v)) (loads P r)[i]!.bytes else []) =
    (places P r).flatMap fun p => if IsList (step P p) ∧ Sends (step P p) (holder P v) then shownAt P m r p else [] := by
  let G (l : Load) : Bytes := if (∃ p, l.carry = .list p) ∧ l.senders.testBit (holder P v) then shownAt P m r (sole P l) else []
  have e0 : (loads P r).flatMap G = (List.range (loads P r).length).flatMap fun i => G (loads P r)[i]! := by
    conv_lhs => rw [show loads P r = (List.range (loads P r).length).map ((loads P r)[·]!) from
      List.ext_getElem (by simp) fun i a b => by simp [a], List.flatMap_map]
  refine (List.flatMap_congr fun i hi => ?_).trans (e0.symm.trans ?_)
  · refine if_ctx_congr .rfl (fun ⟨⟨p, c⟩, d⟩ => ?_) fun _ => rfl
    have hi := List.mem_range.1 hi
    have s := mem_sendersAt.2 ⟨hv, d⟩
    rw [← (list_shown h.carried h1 h2 hi c s fun n => (g v hv).2 ⟨i, hi, s, n⟩).1, sole, Load.places, c]
    rfl
  obtain ⟨S, e, f⟩ := loads_split (P := P) (r := r)
  have e1 : (bundles P r).flatMap G = [] := List.flatMap_eq_nil_iff.2 fun l hl => if_neg fun ⟨⟨p, c⟩, _⟩ => by
    obtain ⟨_, d⟩ := bundles_packed hl
    rw [c] at d; cases d
  have e2 (S L) (f : List.Forall₂ (fun l p => ∃ w, l = single P p w) S L) : S.flatMap G =
      L.flatMap fun p => if IsList (step P p) ∧ Sends (step P p) (holder P v) then shownAt P m r p else [] := by
    induction f with
    | nil => rfl
    | @cons l p _ _ a _ ih =>
      obtain ⟨w, rfl⟩ := a
      have k : sole P (single P p w) = p := by unfold single; dsimp only; split_ifs <;> rfl
      have s : (single P p w).senders = (step P p).senders.val := by unfold single; dsimp only; split_ifs <;> rfl
      simp only [List.flatMap_cons, ih, G, k, s, single_list, exists_eq_left]
      exact congrArg (· ++ _) (if_congr .rfl rfl rfl)
  rw [e, List.flatMap_append, e1, e2 _ _ f, List.nil_append, loose]
  have all : ∀ p ∈ places P r, p < P.steps.val.length := fun p hp => ((h.toFramed.mem_places h1 h2).1 hp).1
  generalize places P r = L at all
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [List.filter_cons, List.flatMap_cons, ← ih fun q hq => all q (by simp [hq])]
    split
    · rfl
    · rename_i c
      rw [if_neg, List.nil_append]
      rintro ⟨⟨j, d⟩, -⟩
      refine c (decide_eq_true (unpacked_of_kind h.toFramed (all p (by simp)) ?_ ?_)) <;> rcases d with d | d <;> rw [d] <;> nofun
theorem place_splits {p : ℕ} (hp : p ∈ places P r) (v : ℕ) : Splits (portions (step P p) v) (if Gets (step P p) v then shownAt P m r p else [])
    (if IsList (step P p) ∧ Sends (step P p) v then shownAt P m r p else []) (shownAt P m r p) := by
  have lt := ((h.toFramed.mem_places h1 h2).1 hp).1
  have len := shown_length (m := m) h.carried h1 h2 hp
  have ok := (h.steps _ lt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have list (j : Usize) (a : IsList (step P p)) (s : (step P p).senders.val = 2 ^ j.val) : Splits [(decide (j.val = v), size (step P p), true)]
      (if j.val ≠ v then shownAt P m r p else []) (if IsList (step P p) ∧ Sends (step P p) v then shownAt P m r p else []) (shownAt P m r p) := by
    by_cases c : j.val = v
    · simpa [c, a, Sends, s] using Splits.own (c := true) len
    · simpa [c, a, Sends, s] using Splits.reply (c := true) len
  unfold portions Gets
  cases e : (step P p).kind with
  | Cut k => exact (no_cut h.laid lt k e).elim
  | Loose k => exact ((place_rules h lt).2 k e).elim
  | Input j => simp only [e] at ok; dsimp only; convert list j ⟨j, .inl e⟩ ok.2.1
  | Note j => simp only [e] at ok; dsimp only; convert list j ⟨j, .inr e⟩ ok.2.1
  | _ => simpa [IsList, e] using Splits.reply (c := true) len
omit h h1 h2 in
theorem oneChain : OneChainFirm := by
  intro P x m r out y h h1 h2 _ e v hv j all own
  obtain ⟨_, c⟩ | ⟨g, more, c⟩ := round_cases (P := P) (x := x) (m := m) (r := r)
  · rw [c] at e; cases e
  rw [c] at e
  obtain ⟨_, c⟩ | ⟨o, b, c, eo⟩ := ending_cases (P := P) (x := x) (m := m) (r := r)
  · rw [c] at e; cases e
  rw [c] at e
  cases e
  have lt : v < (ranks P).length := by simpa [ranks] using hv
  have ev : out[v]! = firstOf P r m x v ++ if (revealIn P r).isSome ∧ ¬ IsAudit P then ((tailsOf P r m).eraseIdx v).flatten else [] := by
    rw [eo, getElem!_pos _ v (by simpa using lt)]; simp [ranks]
  have lb : (bodyOf P r m (places P r) v).length = repliedTo P r j := body_length h h1 h2 (List.Subset.refl _) v
  have lm : (x.more.take (appended P r)).length = appended P r := List.length_take_of_le more
  rw [ev, firstOf]
  constructor
  · simp only [List.length_append, lb, lm, repliedFirm, Nat.add_assoc, Nat.add_left_cancel_iff, tails]
    have tl := g.tail
    unfold tails at tl
    cases q : revealIn P r with
    | none => cases commitIn P r <;> simp [rootOf, digest_length]
    | some k =>
      simp only [q] at tl
      rw [(revealIn_some h q).2.2]
      by_cases a : IsAudit P
      · simp [a]
      · simp only [a, Option.isSome_some, not_false_eq_true, and_self, if_true, if_false, Option.elim_none, List.length_nil, Nat.zero_add]
        rw [flatten_length fun b hb => tl b (List.mem_of_mem_eraseIdx hb), List.length_eraseIdx_of_lt (by simpa [tailsOf] using lt), Nat.mul_comm,
          tailsOf, List.length_map, ranks_card h]
  · simp only [List.append_assoc]
    have := Splits.flatMap (L := places P r) (fun p hp => place_splits (m := m) h h1 h2 hp j) [] (x.more.take (appended P r) ++
      (((commitIn P r).elim [] fun c => rootOf (labelOf P x c) x.g (tailsOf P r m)) ++
        if (revealIn P r).isSome ∧ ¬ IsAudit P then ((tailsOf P r m).eraseIdx v).flatten else [])) []
    simp only [List.append_nil, rebuild] at this
    rw [piece, List.drop_left' lb, List.take_left' lm, rebuilt, show own = _ from own_eq h h1 h2 g hv, bodyOf, this]
    simp only [after, chainOf, List.append_assoc]

end Refine.SeedEngineFirm.Proof.Desk

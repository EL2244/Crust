import Gyre.Async.Quantum.Proof.Hashed.KeepVals
open Gyre.Async.Rename
set_option linter.unusedSectionVars false
namespace Gyre.Async.Hashed.Keep
open Gyre.Async Function Gyre.Async.Hashed.Opn
open Gyre.Async.Rename (withCalls)
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {O : Opn P A}
  {c c' : Ctx K A P} {x : Proc P A} (q : P) (s : Sid P A) (st : Step) (j run : ℕ)
theorem off (g : Flag) : Faults.none g = false := rfl
theorem res_facts (L : List (Fact P A)) : O.res q { facts := L } = { facts := L.map (O.fact q) } := rfl
theorem map_when {α β : Type} (b : Prop) [Decidable b] (f : α → β) (a : α) :
    (if b then some a else none).map f = if b then some (f a) else none := by split <;> rfl
theorem toAll_map {f g : ℕ → Pay P A} (h : ∀ l a, O.pay s a (f l) = g l) : (toAll s j f).map (O.fact q) = toAll s j g := by
  simp only [toAll, List.map_map]
  refine List.map_congr_left fun l _ => ?_
  by_cases e : l = j
  · subst e
    simp only [comp, if_true]
    exact congrArg _ (h ..)
  · simp only [comp, if_neg e]
    exact congrArg _ (h ..)
theorem toAll_fact (hj : Mv.position q s = j) (f : ℕ → Pay P A) :
    (toAll s j f).map (O.fact q) = toAll s j fun l => O.pay s j (f l) := by
  simp only [toAll, List.map_map]
  refine List.map_congr_left fun l _ => ?_
  simp only [comp_apply]
  split <;> simp only [Opn.fact, hj]
theorem toPosition_fact (hj : Mv.position q s = j) (l : ℕ) (y : Pay P A) : O.fact q (toPosition s j l y) = toPosition s j l (O.pay s j y) := by
  unfold toPosition
  split <;> simp only [Opn.fact, hj]
theorem all_toKing (v : ℕ → List A) :
    (toAll s j fun k => .toKing st (v k)).map (O.fact q) = toAll s j fun k => .toKing st (v k) :=
  toAll_map q s j fun _ _ => rfl
theorem all_fromKing (v : List A) :
    (toAll s j fun _ => .fromKing st run v).map (O.fact q) = toAll s j fun _ => .fromKing st run v :=
  toAll_map q s j fun _ _ => rfl
theorem all_shown (v : List A) : (toAll s j fun _ => .shown st v).map (O.fact q) = toAll s j fun _ => .shown st v :=
  toAll_map q s j fun _ _ => rfl
theorem all_sums (v : List A) : (toAll s j fun _ => .sums st v).map (O.fact q) = toAll s j fun _ => .sums st v :=
  toAll_map q s j fun _ _ => rfl
theorem all_ends (i : ℕ) (v : List A) :
    (toAll s j fun _ => .ends st run i v).map (O.fact q) = toAll s j fun _ => .ends st run i v :=
  toAll_map q s j fun _ _ => rfl
theorem all_digest (dg : Digest P A) :
    (toAll s j fun _ => .digest dg).map (O.fact q) = toAll s j fun _ => .digest (O.dg dg) :=
  toAll_map q s j fun _ _ => rfl
theorem all_proofEcho (i : ℕ) (pf : Proof P A) : (toAll s j fun _ => .proofEcho st run i pf).map (O.fact q) =
    toAll s j fun _ => .proofEcho st run i (O.pf s st run i pf) :=
  toAll_map q s j fun _ _ => rfl
theorem all_echo (e : Entry P A) : (toAll s j fun _ => .echo e).map (O.fact q) = toAll s j fun _ => .echo (O.entry e) :=
  toAll_map q s j fun _ _ => rfl
theorem ite_map {α β : Type} {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) {a : α} {b : β} {f : α → β}
    (e : q → b = f a) : (if p then some b else none) = (if q then some a else none).map f := by
  by_cases hq : q
  · rw [if_pos hq, if_pos (h.2 hq), e hq]; rfl
  · rw [if_neg hq, if_neg fun hp => hq (h.1 hp)]; rfl
theorem live_joined {s : Sid P A} {y} (h : c.live x s = some y) : x.joinedAt s = some y := by
  unfold Ctx.live at h
  split at h
  · exact h
  · cases h
theorem mapM_move {β γ : Type} (g : ℕ → β → γ) {f : ℕ → Option β} {f' : ℕ → Option γ} (h : ∀ j, f' j = (f j).map (g j))
    (js : List ℕ) : (js.mapM fun j => (f' j).map fun z => (j, z)) =
      (js.mapM fun j => (f j).map fun z => (j, z)).map (List.map fun z => (z.1, g z.1 z.2)) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [List.mapM_cons, ih, h j]
    cases f j with
    | none => rfl
    | some a => cases (js.mapM fun j => (f j).map fun z => (j, z)) <;> rfl
theorem lookup_move {β γ δ : Type} (g : ℕ → β → γ) (t : γ → δ) (t' : β → δ) (h : ∀ i z, t (g i z) = t' z)
    (zs : List (ℕ × β)) (j : ℕ) : ((zs.map fun z => (z.1, g z.1 z.2)).lookup j).map t = (zs.lookup j).map t' := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.map_cons, List.lookup]
    split
    · exact congrArg some (h ..)
    · exact ih
variable [Inj O]
theorem has_king : (O.proc x).has (.king s st run) = x.has (.king s st run) := has_fact x (.king s st run)
theorem has_fell : (O.proc x).has (.fellBack s) = x.has (.fellBack s) := has_fact x (.fellBack s)
theorem has_digest (dg : Digest P A) :
    (O.proc x).has (.got s j (.digest (O.dg dg))) = x.has (.got s j (.digest dg)) :=
  has_fact x (.got s j (.digest dg))
theorem has_echoed (pf : Proof P A) :
    (O.proc x).has (.proofEchoed s st run j (O.pf s st run j pf)) = x.has (.proofEchoed s st run j pf) :=
  has_fact x (.proofEchoed s st run j pf)
theorem has_echo (h : ℕ) (pf : Proof P A) : (O.proc x).has (.got s h (.proofEcho st run j (O.pf s st run j pf))) =
    x.has (.got s h (.proofEcho st run j pf)) := has_fact x (.got s h (.proofEcho st run j pf))
theorem any_same {t : Fact P A → Bool} (h : ∀ y, t (O.fact x.party y) = t y) : (O.proc x).mem.any t = x.mem.any t :=
  any_proc x t t h
variable {q s st j run}
theorem decodes_key (R : O.Rel c c') (nm js n) : c'.decodes .none (O.proc x) s nm js n = c.decodes .none x s nm js n := by
  simp only [Ctx.decodes, Ctx.looseLengths, off, Bool.false_and, vecOf_proc, onDeg_eq R]
theorem hasVecs_proc (nm hs len) : Ctx.hasVecs (O.proc x) s nm hs len = Ctx.hasVecs x s nm hs len := by
  simp only [Ctx.hasVecs, vecOf_proc]
theorem stands_proc : Ctx.stands .none (O.proc x) s st run j = (Ctx.stands .none x s st run j).map (O.pf s st run j) := by
  simp only [Ctx.stands, off, Bool.false_eq_true, if_false, heldProof_proc, endsAt_proc]
  cases x.heldProof s st run j with
  | none => rfl
  | some y => simp only [Option.map_some, Option.filter_some, map_when]
theorem dg_iff (pf : Proof P A) (d : Digest P A) : (O.pf s st run j pf).dg = some (O.dg d) ↔ pf.dg = some d :=
  (Option.map_injective dg_inj).eq_iff (b := some d)
theorem checkOf_proc (b : Bool) (dg : Digest P A) : Ctx.checkOf .none (O.proc x) s st b (O.dg dg) j =
    (Ctx.checkOf .none x s st b dg j).map (O.pf s st 1 j) := by
  have e : (if (b && !Faults.none .checkUnproved) = true then Ctx.stands .none (O.proc x) s st 1 j
      else (O.proc x).firstProof s st 1 j) = (if (b && !Faults.none .checkUnproved) = true then
        Ctx.stands .none x s st 1 j else x.firstProof s st 1 j).map (O.pf s st 1 j) := by
    split
    · exact stands_proc
    · exact firstProof_proc ..
  rw [Ctx.checkOf, Ctx.checkOf, e]
  generalize (if (b && !Faults.none .checkUnproved) = true then _ else _ : Option (Proof P A)) = o
  cases o with
  | none => rfl
  | some y => simp only [Option.map_some, Option.filter_some, map_when, dg_iff, pf_ts]; congr
theorem keyHere_proc (y : Pub P A) (z : ℕ × ℕ) : Ctx.keyHere .none (O.proc x) s (O.pub y) j z = Ctx.keyHere .none x s y j z := by
  simp only [Ctx.keyHere, off, Bool.false_eq_true, if_false, pub_deal, counted_sts, lookup_snd]
  cases (Ctx.counted .none s 1 y.deal).lookup z.1 with
  | none => rfl
  | some H =>
    simp only [Option.map_some, Option.bind_some, goodOn_proc, keyedOn_proc, dealtAt_proc]
    split
    · cases x.dealtAt s 1 with
      | none => rfl
      | some w =>
        simp only [Option.map_some, Option.filter_some, hd_inj.eq_iff]
        split <;> rfl
    · rfl
theorem hasKeys_proc (y : Pub P A) : Ctx.hasKeys .none (O.proc x) s (O.pub y) j = Ctx.hasKeys .none x s y j := by
  funext k
  simp only [Ctx.hasKeys, dealersOn_pub, keyHere_proc]
end Gyre.Async.Hashed.Keep

import Gyre.Async.Proof.Digests.CalcVals
set_option linter.unusedSectionVars false
namespace Gyre.Async.Rename.Calc
open Gyre.Async.Rename.Mv
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
  {m : Mv K A P} {c' : Ctx K A P} {x : Proc P A} (q : P) (s : Sid P A) (st : Step) (j run : ℕ)

theorem off (g : Flag) : Faults.none g = false := rfl
theorem res_facts (L : List (Fact P A)) : m.res q { facts := L } = { facts := L.map (m.fact q) } := rfl
theorem map_when {α β : Type} (b : Prop) [Decidable b] (f : α → β) (a : α) :
    (if b then some a else none).map f = if b then some (f a) else none := by split <;> rfl
theorem toAll_map {f g : ℕ → Pay P A} (h : ∀ l ex a b, m.pay ex s a b (f l) = g l) :
    (toAll s j f).map (m.fact q) = toAll s j g := by
  simp only [toAll, List.map_map]
  refine List.map_congr_left fun l _ => ?_
  by_cases e : l = j
  · simp only [Function.comp, if_pos e]
    exact congrArg _ (h ..)
  · simp only [Function.comp, if_neg e]
    exact congrArg _ (h ..)
theorem all_toKing (v : ℕ → List A) :
    (toAll s j fun k => .toKing st (v k)).map (m.fact q) = toAll s j fun k => .toKing st (v k) :=
  toAll_map q s j fun _ _ _ _ => rfl
theorem all_fromKing (v : List A) :
    (toAll s j fun _ => .fromKing st run v).map (m.fact q) = toAll s j fun _ => .fromKing st run v :=
  toAll_map q s j fun _ _ _ _ => rfl
theorem all_shown (v : List A) : (toAll s j fun _ => .shown st v).map (m.fact q) = toAll s j fun _ => .shown st v :=
  toAll_map q s j fun _ _ _ _ => rfl
theorem all_sums (v : List A) : (toAll s j fun _ => .sums st v).map (m.fact q) = toAll s j fun _ => .sums st v :=
  toAll_map q s j fun _ _ _ _ => rfl
theorem all_ends (i : ℕ) (v : List A) :
    (toAll s j fun _ => .ends st run i v).map (m.fact q) = toAll s j fun _ => .ends st run i v :=
  toAll_map q s j fun _ _ _ _ => rfl
theorem all_mulVec (v : ℕ → List A) (r : ℕ → ℕ) :
    (toAll s j fun k => .mulVec st (v k) (r k)).map (m.fact q) = toAll s j fun k => .mulVec st (v k) (r k) :=
  toAll_map q s j fun _ _ _ _ => rfl
theorem all_digest (dg : Digest P A) :
    (toAll s j fun _ => .digest dg).map (m.fact q) = toAll s j fun _ => .digest (onDigest m.leaf dg) :=
  toAll_map q s j fun _ _ _ _ => rfl
theorem all_check (pf : Proof P A) :
    (toAll s j fun _ => .check st pf).map (m.fact q) = toAll s j fun _ => .check st (onProof m.leaf pf) :=
  toAll_map q s j fun _ _ _ _ => rfl
theorem all_proof (pf : Proof P A) :
    (toAll s j fun _ => .proof st pf).map (m.fact q) = toAll s j fun _ => .proof st (onProof m.leaf pf) :=
  toAll_map q s j fun _ _ _ _ => rfl
theorem all_proofEcho (i : ℕ) (pf : Proof P A) : (toAll s j fun _ => .proofEcho st run i pf).map (m.fact q) =
    toAll s j fun _ => .proofEcho st run i (onProof m.leaf pf) :=
  toAll_map q s j fun _ _ _ _ => rfl
theorem has_king : (m.proc x).has (.king s st run) = x.has (.king s st run) := has_fact x (.king s st run)
theorem has_fell : (m.proc x).has (.fellBack s) = x.has (.fellBack s) := has_fact x (.fellBack s)
theorem has_digest (dg : Digest P A) :
    (m.proc x).has (.got s j (.digest (onDigest m.leaf dg))) = x.has (.got s j (.digest dg)) :=
  has_fact x (.got s j (.digest dg))
theorem has_echoed (pf : Proof P A) :
    (m.proc x).has (.proofEchoed s st run j (onProof m.leaf pf)) = x.has (.proofEchoed s st run j pf) :=
  has_fact x (.proofEchoed s st run j pf)
theorem has_echo (h : ℕ) (pf : Proof P A) : (m.proc x).has (.got s h (.proofEcho st run j (onProof m.leaf pf))) =
    x.has (.got s h (.proofEcho st run j pf)) := has_fact x (.got s h (.proofEcho st run j pf))
theorem any_proc {t : Fact P A → Bool} (h : ∀ y, t (m.fact x.party y) = t y) : (m.proc x).mem.any t = x.mem.any t := by
  show (x.mem.map _).any t = _
  rw [List.any_map]
  exact congrArg _ (funext h)
variable {q s st j run}
theorem onDeg_eq (R : Rel m c') : c'.onDeg = m.c.onDeg := by rw [R.same]; rfl
theorem atZero_eq (R : Rel m c') : c'.atZero = m.c.atZero := by rw [R.same]; rfl
theorem atPosition_eq (R : Rel m c') : c'.atPosition = m.c.atPosition := by rw [R.same]; rfl
theorem decodes_key (R : Rel m c') (nm js n) : c'.decodes .none (m.proc x) s nm js n = m.c.decodes .none x s nm js n := by
  simp only [Ctx.decodes, Ctx.looseLengths, off, Bool.false_and, vecOf_proc, onDeg_eq R]
theorem mulOn_key (R : Rel m c') : c'.mulOn .none (m.proc x) s st run = (m.c.mulOn .none x s st run).map m.pub := by
  simp only [Ctx.mulOn, off, Bool.false_eq_true, if_false, startedOn_proc]
  cases x.startedOn s st run with
  | none => rfl
  | some y => simp only [Option.map_some, Option.filter_some, modeOn_key R, listLen_key R, map_when]
theorem hasVecs_proc (nm hs len) : Ctx.hasVecs (m.proc x) s nm hs len = Ctx.hasVecs x s nm hs len := by
  simp only [Ctx.hasVecs, vecOf_proc]
theorem stands_proc : Ctx.stands .none (m.proc x) s st run j = (Ctx.stands .none x s st run j).map (onProof m.leaf) := by
  simp only [Ctx.stands, off, Bool.false_eq_true, if_false, heldProof_proc, endsAt_proc]
  cases x.heldProof s st run j with
  | none => rfl
  | some y => simp only [Option.map_some, Option.filter_some, map_when]
theorem dg_iff (pf : Proof P A) (dg : Digest P A) :
    (onProof m.leaf pf).dg = some (onDigest m.leaf dg) ↔ pf.dg = some dg :=
  (Option.map_injective (onDigest_injective leaf_inj)).eq_iff (b := some dg)
theorem checkOf_proc (b : Bool) (dg : Digest P A) : Ctx.checkOf .none (m.proc x) s st b (onDigest m.leaf dg) j =
    (Ctx.checkOf .none x s st b dg j).map (onProof m.leaf) := by
  have e : (if (b && !Faults.none .checkUnproved) = true then Ctx.stands .none (m.proc x) s st 1 j
      else (m.proc x).firstProof s st 1 j) = (if (b && !Faults.none .checkUnproved) = true then
        Ctx.stands .none x s st 1 j else x.firstProof s st 1 j).map (onProof m.leaf) := by
    split
    · exact stands_proc
    · exact firstProof_proc ..
  rw [Ctx.checkOf, Ctx.checkOf, e]
  generalize (if (b && !Faults.none .checkUnproved) = true then _ else _ : Option (Proof P A)) = o
  cases o with
  | none => rfl
  | some y => simp only [Option.map_some, Option.filter_some, map_when, dg_iff, onProof_ts]; congr
end Gyre.Async.Rename.Calc

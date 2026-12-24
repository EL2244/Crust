import Stateless.Steps.Statement.Game
import Stateless.Proof.Sessions.Respond.Core
/-! # Steps 6 to 9 on two records of values that differ in tags alone

An evaluator reads the same from two records on the listed attempts, but its own tags are moved by `d`, and it takes a claim under
the first record exactly if it takes the claim moved by `sh` under the second. Then each step gives the same up to these moves. -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open Stateless.Sessions hiding Forger gameOn game uncapped Unique65 UniqueAll65 facts7 facts8 facts9
open Stateless.Sessions.Reads (upTo_congr lowerFailed_congr opens_send7 ite_some_congr)

/-! ## Moved tags -/
section Move
variable {d : Item → Poly → Tag} {m : Claims} {m8 : Finals} {i : Item}
theorem moveTag_zero (cl : Claim) : moveTag 0 cl = cl := by simp [moveTag]
theorem moveClaims_zero (m : Claims) : moveClaims 0 m = m := funext fun i => by
  simp only [moveClaims, Pi.zero_apply, funext moveTag_zero, Option.map_id']
theorem moveFinals_zero (m : Finals) : moveFinals 0 m = m := funext fun i => by
  simp only [moveFinals, Pi.zero_apply, moveTag_zero, Option.map_id']
theorem exists_move {p : Claim → Prop} : (∃ cl ∈ moveClaims d m i, p cl) ↔ ∃ cl ∈ m i, p (moveTag (d i) cl) := by
  unfold moveClaims; cases m i <;> simp
theorem exists_moveF {p : _ → Prop} : (∃ e ∈ moveFinals d m8 i, p e) ↔ ∃ e ∈ m8 i, p (moveTag (d i) e.1, e.2) := by
  unfold moveFinals; cases m8 i <;> simp
theorem forall_moveF {p : _ → Prop} : (∀ e ∈ moveFinals d m8 i, p e) ↔ ∀ e ∈ m8 i, p (moveTag (d i) e.1, e.2) := by
  unfold moveFinals; cases m8 i <;> simp
theorem opens_move : Opens (moveClaims d m) = Opens m := funext fun _ => propext exists_move
theorem isSome_move : (moveClaims d m i).isSome = (m i).isSome := Option.isSome_map
theorem isSome_moveF : (moveFinals d m8 i).isSome = (m8 i).isSome := Option.isSome_map
theorem none_moveF : (∃ cl, moveFinals d m8 i = some (cl, none)) ↔ ∃ cl, m8 i = some (cl, none) := by
  unfold moveFinals; rcases m8 i with _ | ⟨cl, o⟩ <;> simp
end Move

/-- The evaluator `e`, with the other evaluator `W`, reads `u` as `v` on the listed attempts, up to the moves `d` and `sh`. -/
structure Mirrors (S : Session) (e W : Party) (u v : Values) (d sh : Item → Poly → Tag) : Prop where
  w1 : ∀ i, S.Lists i → u.w1 i = v.w1 i
  g : ∀ i, S.Lists i → u.g i.1 = v.g i.1
  seen : ∀ i, S.Lists i → ∀ cl, seen u e i cl = seen v e i cl
  claim : ∀ i, S.Lists i → ∀ ps, claimOf u e W i ps = moveTag (d i) (claimOf v e W i ps)
  opens : ∀ i j, j ≠ e → u.opens j i = v.opens j i
  ok : ∀ i, S.Lists i → ∀ cl, u.ok W e i cl ↔ v.ok W e i (moveTag (sh i) cl)

namespace Mirrors
variable {H : Bytes → Out} {A : Mat} {pk : PK} {t : Vec 6 Fq} {S : Session} {u v : Values} {d sh : Item → Poly → Tag} {i : Item}
theorem chal {e W : Party} (h : Mirrors S e W u v d sh) (hi : S.Lists i) : chal H pk u S i = chal H pk v S i := by
  simp only [Sessions.chal, h.w1 i hi]

/-! ## The first evaluator -/
section First
variable (h : Mirrors S S.E₁ S.E₂ u v d sh) (m6 : Claims) (m8 : Finals)
include h
theorem low6 (hi : S.Lists i) : low6 u S m6 i = low6 v S (moveClaims sh m6) i := by
  unfold Sessions.low6 moveClaims
  cases m6 i with
  | none => rfl
  | some cl => exact congrArg Polys.low (h.seen i hi cl)
theorem pass7 (hi : S.Lists i) : Pass7 H pk t u S m6 i ↔ Pass7 H pk t v S (moveClaims sh m6) i := by
  simp only [Pass7, h.chal hi, h.w1 i hi, h.low6 m6 hi]
theorem upTo7 : UpTo S (Pass7 H pk t u S m6) i ↔ UpTo S (Pass7 H pk t v S (moveClaims sh m6)) i :=
  upTo_congr (fun _ hi => h.pass7 m6 hi) i
theorem takes6 : Takes6 u S m6 ↔ Takes6 v S (moveClaims sh m6) :=
  forall_congr' fun i => forall_congr' fun hi => by
    rw [exists_move]; exact exists_congr fun cl => and_congr_right fun _ => and_congr_right fun _ => h.ok i hi cl
theorem send7 : send7 H pk t u S m6 = moveClaims d (send7 H pk t v S (moveClaims sh m6)) := by
  funext i; simp only [Sessions.send7, moveClaims.eq_1 d, h.upTo7 m6]
  by_cases hu : UpTo S (Pass7 H pk t v S (moveClaims sh m6)) i
  · rw [if_pos hu, if_pos hu, propext (h.pass7 m6 hu.1), h.low6 m6 hu.1, h.claim i hu.1]; rfl
  · rw [if_neg hu, if_neg hu]; rfl
theorem fails9 (hi : S.Lists i) : Fails9 u S m8 i ↔ Fails9 v S (moveFinals sh m8) i := by
  unfold Fails9; rw [exists_moveF]; simp only [h.seen i hi]; rfl
theorem lower9 (ν : Index) : LowerFailed S (Pass7 H pk t u S m6) (Fails9 u S m8) ν ↔
    LowerFailed S (Pass7 H pk t v S (moveClaims sh m6)) (Fails9 v S (moveFinals sh m8)) ν :=
  lowerFailed_congr (fun _ hi => h.pass7 m6 hi) (fun _ hu _ => h.fails9 m8 hu.1) ν
theorem takes8 : Takes8 H pk t u S m6 m8 ↔ Takes8 H pk t v S (moveClaims sh m6) (moveFinals sh m8) := by
  refine forall_congr' fun i => ?_
  rw [h.upTo7 m6]
  refine forall_congr' fun hu => ?_
  rw [h.pass7 m6 hu.1, h.lower9 m6 m8, forall_moveF, isSome_moveF, h.fails9 m8 hu.1]
  simp only [h.ok i hu.1]; rfl
theorem sig9 (hi : S.Lists i) (cl : Claim) (a : Vec 5 (ZMod 8)) (b : Vec 5 ℤ) :
    update (fun j => (u.opens j i).1) S.E₁ a = update (fun j => (v.opens j i).1) S.E₁ a ∧
    sig9 H A pk t u S m6 i cl a b = sig9 H A pk t v S (moveClaims sh m6) i (moveTag (sh i) cl) a b := by
  have h1 : update (fun j => (u.opens j i).1) S.E₁ a = update (fun j => (v.opens j i).1) S.E₁ a := by
    funext j; by_cases hj : j = S.E₁
    · subst hj; simp
    · simp [update_of_ne hj, h.opens i j hj]
  have h2 : update (fun j => (u.opens j i).2) S.E₁ b = update (fun j => (v.opens j i).2) S.E₁ b := by
    funext j; by_cases hj : j = S.E₁
    · subst hj; simp
    · simp [update_of_ne hj, h.opens i j hj]
  refine ⟨h1, ?_⟩
  unfold Sessions.sig9
  rw [h1, h2, h.w1 i hi, h.chal hi, h.g i hi, h.low6 m6 hi, h.seen i hi]; rfl
theorem sound9 : Sound9 H A pk t u S m6 m8 ↔ Sound9 H A pk t v S (moveClaims sh m6) (moveFinals sh m8) := by
  have e {p : Claim → Vec 5 (ZMod 8) → Vec 5 ℤ → Prop} (i) : (∀ cl a b, moveFinals sh m8 i = some (cl, some (a, b)) → p cl a b) ↔
      ∀ cl a b, m8 i = some (cl, some (a, b)) → p (moveTag (sh i) cl) a b := by
    unfold moveFinals; rcases m8 i with _ | ⟨cl, _ | ⟨a, b⟩⟩ <;> simp
  unfold Sound9
  refine forall_congr' fun i => ?_
  rw [e]
  refine forall_congr' fun cl => forall_congr' fun a => forall_congr' fun b => forall_congr' fun _ => ?_
  rw [h.upTo7 m6]
  refine forall_congr' fun hu => ?_
  have k := h.sig9 (H := H) (A := A) (pk := pk) (t := t) m6 hu.1 cl a b
  dsimp only
  rw [h.pass7 m6 hu.1, h.ok i hu.1, h.lower9 m6 m8, k.1, k.2, h.seen i hu.1, h.g i hu.1, h.chal hu.1, h.w1 i hu.1]; rfl
theorem send9 : send9 H A pk t u S m6 m8 = send9 H A pk t v S (moveClaims sh m6) (moveFinals sh m8) := by
  funext i
  unfold Sessions.send9
  rw [show moveFinals sh m8 i = (m8 i).map fun e => (moveTag (sh i) e.1, e.2) from rfl]
  rcases m8 i with _ | ⟨cl, _ | ⟨a, b⟩⟩
  · rfl
  · rfl
  have k (hi : S.Lists i) := (h.sig9 (H := H) (A := A) (pk := pk) (t := t) m6 hi cl a b).2
  unfold Sessions.sig9 at k
  refine ite_some_congr ?_ fun c => k c.1.1
  rw [h.upTo7 m6]
  refine and_congr_right fun hu => ?_
  rw [h.pass7 m6 hu.1, h.fails9 m8 hu.1, h.lower9 m6 m8, k hu.1]; rfl
end First

/-! ## The second evaluator -/
section Second
variable (h : Mirrors S S.E₂ S.E₁ u v d sh) (m7 : Claims)
include h
theorem send6 : send6 u S = moveClaims d (send6 v S) := by
  funext i; simp only [Sessions.send6, moveClaims]
  split_ifs with hi
  · rw [h.claim i hi]; rfl
  · rfl
theorem takes7 : Takes7 H pk t u S m7 ↔ Takes7 H pk t v S (moveClaims sh m7) := by
  unfold Takes7
  rw [opens_move]
  refine forall_congr' fun i => forall_congr' fun hu => ?_
  rw [exists_move]
  simp only [h.ok i hu.1, h.seen i hu.1, h.chal hu.1, h.w1 i hu.1]; rfl
theorem fails8 (hi : S.Lists i) : Fails8 u S m7 i ↔ Fails8 v S (moveClaims sh m7) i := by
  unfold Fails8; rw [exists_move]; simp only [h.seen i hi]; rfl
theorem resp8 (hi : S.Lists i) : resp8 u S m7 i = resp8 v S (moveClaims sh m7) i := by
  unfold Sessions.resp8 moveClaims
  cases m7 i with
  | none => rfl
  | some cl => exact congrArg Polys.resp (h.seen i hi cl)
theorem send8 (ne : S.E₁ ≠ S.E₂) : send8 u S m7 = moveFinals d (send8 v S (moveClaims sh m7)) := by
  funext i; simp only [Sessions.send8, moveFinals, opens_move]
  by_cases c : UpTo S (Opens m7) i ∧ Opens m7 i
  · have lf := lowerFailed_congr (S := S) (O := Opens m7) (fun _ _ => Iff.rfl) (fun _ hu _ => h.fails8 m7 hu.1) i.1
    rw [if_pos c, if_pos c, propext (h.fails8 m7 c.1.1), propext lf, h.resp8 m7 c.1.1, h.claim i c.1.1, h.claim i c.1.1,
      h.opens i _ ne]
    split_ifs <;> rfl
  · rw [if_neg c, if_neg c]; rfl
end Second
end Mirrors

/-! ## Messages of an honest sender -/
/-- A true claim passes, and one tag alone passes on given values. -/
structure Exact (v : Values) : Prop where
  ok : ∀ p W i ps, v.ok p W i (claimOf v p W i ps)
  one : ∀ p W i cl d, v.ok p W i cl → v.ok p W i (moveTag d cl) → moveTag d cl = cl
namespace Exact
variable {H : Bytes → Out} {pk : PK} {t : Vec 6 Fq} {S : Session} {v : Values} (h : Exact v) {d : Item → Poly → Tag} {m6 : Claims}
include h
theorem takes6 : Takes6 v S (send6 v S) := fun _ hi => ⟨_, if_pos hi, rfl, h.ok ..⟩
theorem six (k : Takes6 v S (moveClaims d (send6 v S))) : moveClaims d (send6 v S) = send6 v S := by
  funext i
  by_cases hi : S.Lists i
  · obtain ⟨cl, c, -, o⟩ := exists_move.1 (k i hi)
    obtain rfl := Option.some.inj ((if_pos hi).symm.trans c)
    rw [moveClaims, show send6 v S i = _ from c, Option.map_some, h.one _ _ _ _ _ (h.ok ..) o]
  · rw [moveClaims, show send6 v S i = none from if_neg hi]; rfl
theorem seven (k : Takes7 H pk t v S (moveClaims d (send7 H pk t v S m6))) :
    moveClaims d (send7 H pk t v S m6) = send7 H pk t v S m6 := by
  funext i
  by_cases hu : UpTo S (Pass7 H pk t v S m6) i
  · obtain ⟨cl, c, o, -⟩ := exists_move.1 (k i (by
      rw [opens_move]; exact ⟨hu.1, fun a ha hl o => hu.2 a ha hl (opens_send7.1 o).2⟩))
    obtain rfl := Option.some.inj ((if_pos hu).symm.trans c)
    rw [moveClaims, show send7 H pk t v S m6 i = _ from c, Option.map_some, h.one _ _ _ _ _ (h.ok ..) o]
  · rw [moveClaims, show send7 H pk t v S m6 i = none from if_neg hu]; rfl
end Exact
/-- An entry of step 8 is a true claim on an opened attempt, and it shows a failure unless it is a release. -/
theorem mem_send8 {v : Values} {S : Session} {m7 : Claims} {i : Item} {e} (c : send8 v S m7 i = some e) :
    UpTo S (Opens m7) i ∧ Opens m7 i ∧ (∃ ps, e.1 = claimOf v S.E₂ S.E₁ i ps) ∧ (e.2 = none → Fails8 v S m7 i) := by
  unfold send8 at c
  split_ifs at c with h₁ h₂ h₃ <;> obtain rfl := Option.some.inj c
  exacts [⟨h₁.1, h₁.2, ⟨_, rfl⟩, fun _ => h₂⟩, ⟨h₁.1, h₁.2, ⟨_, rfl⟩, nofun⟩]
theorem Exact.eight {H : Bytes → Out} {pk : PK} {t : Vec 6 Fq} {S : Session} {v : Values} (h : Exact v) {d : Item → Poly → Tag}
    {m6 : Claims} (k : Takes8 H pk t v S m6 (moveFinals d (send8 v S (send7 H pk t v S m6)))) :
    moveFinals d (send8 v S (send7 H pk t v S m6)) = send8 v S (send7 H pk t v S m6) := by
  funext i
  rcases c : send8 v S (send7 H pk t v S m6) i with _ | e
  · rw [moveFinals, c]; rfl
  · obtain ⟨-, o, ⟨ps, e₁⟩, -⟩ := mem_send8 c
    have := (forall_moveF.1 (k i (opens_send7.1 o).1 (opens_send7.1 o).2).1 e c).1
    rw [moveFinals, c, Option.map_some, h.one _ _ _ _ _ (e₁ ▸ h.ok ..) this]
end Stateless.Steps.Ops

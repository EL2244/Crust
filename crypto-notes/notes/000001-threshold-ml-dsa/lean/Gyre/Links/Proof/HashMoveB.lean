import Gyre.Links.Proof.HashTail
/-! # The moves sums, coin, message and pass -/
noncomputable section
namespace Gyre.Links.Hashed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT]
variable {g : Tables p π} {z z' : Seeds p.N π} {enc : Text p π → Bytes} {enc₀ : Links.Text p π.bare → Bytes}
  {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

theorem mirrors_sums (F : Fine z z' enc enc₀) (n o) : Mirrors g z z' enc enc₀ Γ H E (.sums n o) := by
  rintro s ⟨b, r⟩ d t b₀ h
  refine active h trivial fun x y f sid M M₀ sp V W A => ?_
  rcases x with ⟨j, job, nonce, spare, batch, out, own, fresh, objected, keys, points, seen, halted, said⟩
  rcases y with ⟨j', job', spare', members, out', own', fresh', objected', keys', points', script, halted', said'⟩
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ : (halted = false ∧ halted' = false) ∧ seen = some V ∧ script = some W ∧ j = j' :=
    ⟨A.live, A.seen.1, A.seen.2, A.twins.party.symm⟩
  have hp := place_eq (Γ := Γ) (H := H) (E := E) F h A.hx A.twins
  have hd := drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := .sums n o) A.hy A.members
  simp only [Links.step, hp, Links.Move.proc] at hd
  simp only [step, act, Move.proc, Bool.false_eq_true, Option.isNone_some, or_self, if_false]
  generalize place Γ H E s _ = c at hd ⊢
  obtain ⟨c, l⟩ := c
  cases c
  case sum v k =>
    dsimp only at hd ⊢
    split_ifs at hd ⊢
    · rw [Functor.map_map, law1_go]; exact goes F h A (by rw [hd]; rfl)
    · exact stays F h A (by rw [hd]; rfl)
  all_goals exact stays F h A (by rw [hd]; rfl)
theorem mirrors_message (F : Fine z z' enc enc₀) (n o) : Mirrors g z z' enc enc₀ Γ H E (.message n o) := by
  rintro s ⟨b, r⟩ d t b₀ h
  refine active h trivial fun x y f sid M M₀ sp V W A => ?_
  rcases x with ⟨j, job, nonce, spare, batch, out, own, fresh, objected, keys, points, seen, halted, said⟩
  rcases y with ⟨j', job', spare', members, out', own', fresh', objected', keys', points', script, halted', said'⟩
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ : (halted = false ∧ halted' = false) ∧ seen = some V ∧ script = some W ∧ j = j' :=
    ⟨A.live, A.seen.1, A.seen.2, A.twins.party.symm⟩
  have hp := place_eq (Γ := Γ) (H := H) (E := E) F h A.hx A.twins
  have hd := drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := .message n o) A.hy A.members
  simp only [Links.step, hp, Links.Move.proc] at hd
  simp only [step, act, Move.proc, Bool.false_eq_true, Option.isNone_some, or_self, if_false]
  generalize place Γ H E s _ = c at hd ⊢
  obtain ⟨c, l⟩ := c
  cases c
  case ask k => dsimp only at hd ⊢; rw [Functor.map_map, law1_go]; exact goes F h A (by rw [hd]; rfl)
  all_goals exact stays F h A (by rw [hd]; rfl)
theorem mirrors_coin (F : Fine z z' enc enc₀) (n) : Mirrors g z z' enc enc₀ Γ H E (.coin n) := by
  rintro s ⟨b, r⟩ d t b₀ h
  refine active h trivial fun x y f sid M M₀ sp V W A => ?_
  rcases x with ⟨j, job, nonce, spare, batch, out, own, fresh, objected, keys, points, seen, halted, said⟩
  rcases y with ⟨j', job', spare', members, out', own', fresh', objected', keys', points', script, halted', said'⟩
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ : (halted = false ∧ halted' = false) ∧ seen = some V ∧ script = some W ∧ j = j' :=
    ⟨A.live, A.seen.1, A.seen.2, A.twins.party.symm⟩
  have hp := place_eq (Γ := Γ) (H := H) (E := E) F h A.hx A.twins
  have hd := drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := .coin n) A.hy A.members
  simp only [Links.step, hp, Links.Move.proc] at hd
  simp only [step, act, Move.proc, Bool.false_eq_true, Option.isNone_some, or_self, if_false]
  generalize place Γ H E s _ = c at hd ⊢
  obtain ⟨c, l⟩ := c
  cases c
  case coin k =>
    dsimp only at hd ⊢
    rw [law1, lawWith_seq, ← law1, law1_calm (o := false) calm_ask, ev_quiet b h.short rfl, PMF.pure_bind, val_coin A.script, ← law1,
      Functor.map_map, law1_go]
    exact goes F h A (by rw [hd]; exact lawR_calm (o := false) (.map _ (calm_askR _)) _)
  all_goals exact stays F h A (by rw [hd]; rfl)
theorem mirrors_pass (F : Fine z z' enc enc₀) (n τ) : Mirrors g z z' enc enc₀ Γ H E (.pass n τ) := by
  rintro s ⟨b, r⟩ d t b₀ h
  refine active h trivial fun x y f sid M M₀ sp V W A => ?_
  rcases x with ⟨j, job, nonce, spare, batch, out, own, fresh, objected, keys, points, seen, halted, said⟩
  rcases y with ⟨j', job', spare', members, out', own', fresh', objected', keys', points', script, halted', said'⟩
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ : (halted = false ∧ halted' = false) ∧ seen = some V ∧ script = some W ∧ j = j' :=
    ⟨A.live, A.seen.1, A.seen.2, A.twins.party.symm⟩
  have hp := place_eq (Γ := Γ) (H := H) (E := E) F h A.hx A.twins
  have hd := drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := .pass n (passed z enc b sid (fun _ => .vouch V.V) τ)) A.hy A.members
  simp only [Links.step, hp, Links.Move.proc] at hd
  simp only [step, act, Move.proc, Bool.false_eq_true, Option.isNone_some, or_self, if_false, A.same.2.2]
  have hc : ({ d with core := r.1 } : Desk p π) = d := by cases d; cases h.core; rfl
  rw [law2_bind, law2_own F (calm_proofs ..) h.books h.core, ev_proofs, PMF.pure_bind, hc]
  generalize place Γ H E s _ = c at hd ⊢
  obtain ⟨c, l⟩ := c
  cases c
  case echo k =>
    dsimp only at hd ⊢
    have hw : r.1.claim (job', M₀) (.vouch V.V) = some (.vouch W) := by simp [Core.claim, within_eq A.script]
    rw [law1, lawWith_seq, ← law1, law1_calm (o := false) (calm_valid ..),
      ev_valid F h.short h.books A.twins A.joined (fun _ => hw), PMF.pure_bind, ← law1]
    have hR := congrArg (lawR g z · b₀) hd
    have hs : Claim.vouch V.V ∈ said.map (·.1) ↔ Links.Claim.vouch W ∈ said' := said_iff F h.good.wf A.joined hw
    simp only [lawR_calm (o := false) (Calm.map _ (calm_validR ..)), evR_map, ← hs] at hR
    dsimp only
    split_ifs at hR ⊢
    · rw [Functor.map_map, law1_go]; exact goes F h A hR
    · exact stays F h A hR
  all_goals exact stays F h A (by rw [hd]; rfl)
end Gyre.Links.Hashed

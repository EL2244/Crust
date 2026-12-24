import Glaze.Game.Quantum.Proof.Sessions.TiedDefs
import Glaze.Game.Proof.Sessions.AnswerHosts
import Glaze.Game.Proof.Sessions.StepsReal
/-! # The hosts on calls of oracles and on openings -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Pairing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Sess (ruling tabled watched Runs)
variable {Γ : Setting}
variable (F : Ctx Γ)

theorem leftIn_hash (x u) : leftIn F (.hash x) u = .pure (F.g x, u) := by
  simp only [leftIn, under, parties, hash, lawWith_map, lawWith_call, deskLaw, PMF.pure_map]
theorem leftIn_ora (z u) : leftIn F (.ora z) u = .pure (rd F u.2.under z, u) := by
  simp only [leftIn, under, parties, desk, lawWith_map, lawWith_call, deskLaw, PMF.pure_map]
theorem rightIn_hash (x v) : rightIn F (.hash x) v = .pure (F.g x, v) := by
  simp only [rightIn, under, watched, Sess.real, lawWith_map, lawWith_call, tabled, Sess.pmf_pure, PMF.pure_map]; rfl
theorem left_hash (i x u) : leftOp F i (.hash x) u = .pure (F.g x, u) := by
  simp only [leftOp, leftIn, under, parties, operate, serve_map, serve_call, hash, lawWith_map, lawWith_call, deskLaw, PMF.pure_map,
    update_eq_self]
theorem right_hash (i x v) : rightOp F i (.hash x) v = .pure (F.g x, v) := by
  simp only [rightOp, rightIn, under, watched, Sess.real, operate, serve_map, serve_call, Sess.link, lawWith_map, lawWith_call, tabled,
    Sess.pmf_pure, PMF.pure_map, update_eq_self]; rfl
theorem left_ora (i z u) : leftOp F i (.ora z) u = .pure (rd F u.2.under z, u.1, u.2.looked z (rd F u.2.under z)) := by
  simp only [leftOp, leftIn, under, parties, operate, ora, serve_map, serve_call, desk, lawWith_map, lawWith_call, deskLaw, PMF.pure_map,
    update_eq_self]
/-- The right side after a call of a typed oracle in the open. -/
abbrev asked (v : RSt Γ) (z : Ora Γ) (r : z.Ans × Sess.Table Γ) : RSt Γ := ((v.1.1, v.1.2.asked F.U v.1.1 z r.1), r.2)
theorem rightIn_ora (z v) : rightIn F (.ora z) v = (ro Ora.law z v.2).map fun r => (r.1, asked F v z r) := by
  simp only [rightIn, under, watched, Sess.real, lawWith_map, lawWith_call, Sess.tabled_ro, PMF.map_comp]; rfl
theorem right_ora (i z v) : rightOp F i (.ora z) v = (ro Ora.law z v.2).map fun r => (r.1, asked F v z r) := by
  simp only [rightOp, rightIn, under, watched, Sess.real, operate, ora, serve_map, serve_call, Sess.link, lawWith_map, lawWith_call,
    Sess.tabled_ro, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun r => ?_)
  simp only [comp_apply, update_eq_self]; rfl
theorem side_theirs (z v) : lawWith (side F) (theirs z) v = (ro Ora.law z v.2).map fun r => (r.1, asked F v z r) :=
  (lawWith_call ..).trans (rightIn_ora F z v)
/-- A point that the table holds. -/
theorem right_ora_some (i) {z : Ora Γ} {v : RSt Γ} {a} (h : v.2 z = some a) : rightOp F i (.ora z) v = .pure (a, asked F v z (a, v.2)) := by
  rw [right_ora, ro_some _ h, PMF.pure_map]
theorem side_theirs_some {z : Ora Γ} {v : RSt Γ} {a} (h : v.2 z = some a) :
    lawWith (side F) (theirs z) v = .pure (a, asked F v z (a, v.2)) := by rw [side_theirs, ro_some _ h, PMF.pure_map]
/-- The desk after a list of commitments. -/
def listAll (D : Late Γ) (id : B32) (b : ℕ) (cms : Party Γ.ρ → Dig) : Late Γ :=
  { D with listed := D.listed ∪ {x | ∃ l, D.sealed (id, b, l) = none ∧ x = ((id, b, l), cms l)} }
theorem desk_lists (id b) {n : ℕ} (e : Fin n → Party Γ.ρ) (cms : Party Γ.ρ → Dig) (D : Late Γ) :
    lawWith (deskLaw F) (each n fun m => desk (.list (id, b, e m) (cms (e m)))) D = .pure (fun _ => (), { D with
      listed := D.listed ∪ {x | ∃ m, D.sealed (id, b, e m) = none ∧ x = ((id, b, e m), cms (e m))} }) := by
  induction n generalizing D with
  | zero => simp only [each, lawWith_pure]; congr 2 <;> simp
  | succ n ih =>
    rw [each_succ, lawWith_seq, desk, lawWith_call, deskLaw, PMF.pure_bind, lawWith_seq, ih, PMF.pure_bind, lawWith_pure]
    congr 2
    unfold listAt; split_ifs with c <;> simp only [Late.mk.injEq, true_and, and_true] <;> ext x <;> simp [Fin.exists_fin_succ, c] <;> tauto
theorem left_open (i id b w u) : leftOp F i (.open id b w) u =
    .pure ((u.2.sealed (id, b, i)).elim 0 (·.1), u.1, openAt (listAll u.2 id b w.cms) (id, b, i)) := by
  simp only [leftOp, leftIn, under, parties, lawWith_seq, desk_lists F id b (fun l => l), PMF.pure_bind, lawWith_map]
  simp only [desk, lawWith_call, deskLaw, PMF.pure_map]; rfl
theorem right_open (i id b w v) : rightOp F i (.open id b w) v = .pure ((v.1.1.vault i).seed (id, b), (v.1.1, { v.1.2 with
    view := update v.1.2.view (id, b, i) (some w)
    seen := update v.1.2.seen (.padCommit id i b ((v.1.1.vault i).seed (id, b))) (v.1.2.cm (id, b, i)) }), v.2) := by
  simp only [rightOp, rightIn, under, watched, Sess.real, operate, serve_pure, map_pure, lawWith_pure, PMF.pure_map, update_eq_self]; rfl
theorem left_digest (i pk m u) : lawWith (leftOp F i) (digest (fun x => op (.hash x)) pk m) u = .pure (muOf F.g pk m, u) :=
  Sess.lawWith_digest (left_hash F i · u) pk m
theorem right_digest (i pk m v) : lawWith (rightOp F i) (digest (fun x => op (.hash x)) pk m) v = .pure (muOf F.g pk m, v) :=
  Sess.lawWith_digest (right_hash F i · v) pk m

end Glaze.Game.Quantum.Sessions.Pairing

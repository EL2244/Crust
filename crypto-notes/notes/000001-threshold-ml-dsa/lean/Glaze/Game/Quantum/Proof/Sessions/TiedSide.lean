import Glaze.Game.Quantum.Proof.Sessions.TiedDefs
import Glaze.Game.Proof.Sessions.StepsLoops
import Glaze.Game.Proof.Sessions.StepsLoop
import Glaze.Game.Proof.Sessions.Runs
/-! # The translator's calls that are no steps -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Pairing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Sess (ruling tabled watched Runs)
variable {Γ : Setting}
variable (F : Ctx Γ) {α : Type}

theorem side_mine (z : Mine Γ) (v : RSt Γ) : lawWith (side F) (mine z) v = .pure (F.M z, v) := lawWith_call ..
theorem side_hash (x : Bytes) (v : RSt Γ) : lawWith (side F) (down (.oracle (.inl x))) v = .pure (F.g x, v) := lawWith_call ..
theorem side_ideal (c : Option (Party Γ.ρ)) (x : Ask Γ) (v : RSt Γ) : lawWith (side F) (down (.ideal c x)) v =
    if ∀ i ∈ c, i ∈ F.U.1 then (rightIn F (.ask c x) v).map fun r => (some r.1, r.2) else .pure (none, v) := lawWith_call ..
theorem side_digest (pk : PK) (m : Bytes) (v : RSt Γ) :
    lawWith (side F) (digest (fun y => down (.oracle (.inl y))) pk m) v = .pure (muOf F.g pk m, v) := by
  have e (x v) : lawWith (side F) (down (.oracle (.inl x)) : Below Γ Out) v = .pure (F.g x, v) := side_hash F x v
  simp only [digest, lawWith_seq, e, PMF.pure_bind, lawWith_pure, muOf]
theorem side_read (N : Notes Γ) (z : Ora Γ) (v : RSt Γ) :
    lawWith (side F) (N.read z) v = .pure (rd F (fun a sd => (N.opened a).filter (·.1 = sd)) z, v) := by
  cases z with
  | padCommit id i b sd =>
    simp only [Notes.read, rd]
    cases (N.opened (id, b, i)).filter (·.1 = sd)
    · exact side_mine F _ v
    · rfl
  | cellPad id i b sd k =>
    simp only [Notes.read, rd]
    cases (N.opened (id, b, i)).filter (·.1 = sd)
    · exact (PMF.pure_bind ..).trans (PMF.pure_bind ..)
    · rfl
  | content => exact side_mine F _ v
  | mask => exact side_mine F _ v
/-- A call for the tag changes nothing. -/
theorem rightIn_tag (c : Option (Party Γ.ρ)) (id : B32) (v : RSt Γ) :
    rightIn F (.ask c (.tag id)) v = .pure ((v.1.1.pools id).bind (·.tag), v) := by
  have e : check c (.tag id) v.1.1.pools = pure ((v.1.1.pools id).bind (·.tag), v.1.1.pools) := by
    rcases h : v.1.1.pools id with _ | p
    · simp only [check, poolFor, Ask.pool, h, Option.elim]; rfl
    · have : ∀ {M : Type → Type 1} [Monad M] f t d, Pool.serve (M := M) f t d p c (.tag id) = pure (p.tag, p) := fun _ _ _ => by cases c <;> rfl
      simp only [check, poolFor, Ask.pool, h, Option.elim, this, map_pure]; rw [← h, update_eq_self, h]; rfl
  simp only [rightIn, under, watched, Sess.real, e, map_pure, lawWith_pure, PMF.pure_map]; rfl
theorem side_echo (N : Notes Γ) (y : Said Γ) (x : Op Γ) (v : RSt Γ) :
    lawWith (side F) (N.echo y x) v = .pure (echoed F N v.1.1.pools y x, v) := by
  cases x with
  | hash x => exact side_hash F x v
  | ora z => exact side_read F N z v
  | tag id =>
    rw [Notes.echo, lawWith_map, side_ideal, if_pos nofun, rightIn_tag, PMF.pure_map, PMF.pure_map]; rfl
  | _ => rfl
/-- A program whose calls are all answered from the state, which they keep. -/
theorem lawWith_still {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {G : (x : Q) → R x} {s : σ}
    (e : ∀ x, h x s = .pure (G x, s)) (p : Prog Q R α) : lawWith h p s = (fixed G p).map (·, s) := by
  induction p with
  | ret a => simp only [lawWith, fixed, PMF.pure_map]
  | draw l k ih => simp only [lawWith, fixed, PMF.map_bind, ih]
  | ask x k ih => simp only [lawWith, fixed, e, PMF.pure_bind, ih]
theorem side_follow (N : Notes Γ) (i : Party Γ.ρ) (run : ℕ) (x) (y : Said Γ) (v : RSt Γ) : lawWith (side F) (N.follow i run x y) v =
    (fixed (echoed F N v.1.1.pools y) (control N.key i run x (N.ledger i))).map fun r => ({ N with ledger := update N.ledger i r.2 }, v) := by
  rw [Notes.follow, lawWith_map, lawWith_via, lawWith_still (fun x => side_echo F N y x v), PMF.map_comp]; rfl

/-- The call is no step of a party. -/
def NoStep : Move (scheme Γ) ⊕ Mine Γ → Prop | .inl (.step ..) => False | _ => True
theorem below_side (x) (hx : NoStep x) (t : Sess.Top Γ) (v : RSt Γ) : below F x (t, v) = (side F x v).map fun r => (r.1, t, r.2) := by
  rcases x with ((x | z) | _ | _ | ⟨c, x⟩) | z
  · simp only [below, side, under, ruling, rightIn, watched, Sess.real, lawWith_map, lawWith_call, tabled, Sess.pmf_pure, PMF.pure_map]; rfl
  · simp only [below, side, under, ruling, lawWith_map, lawWith_call, PMF.map_comp]; rfl
  · exact hx.elim
  · simp only [below, side, under, ruling, lawWith_pure, PMF.pure_map]
  · simp only [below, side, under, ruling]
    split_ifs
    · simp only [lawWith_map, lawWith_call, PMF.map_comp]; rfl
    · simp only [lawWith_pure, PMF.pure_map]
  · simp only [below, side, PMF.pure_map]
/-- A program with no step runs under `below` as under `side`. -/
theorem below_run {P : α → Prop} {p : Below Γ α} (hp : Runs NoStep P p) (t : Sess.Top Γ) (v : RSt Γ) :
    lawWith (below F) p (t, v) = (lawWith (side F) p v).map fun r => (r.1, t, r.2) := by
  induction p generalizing v with
  | ret a => simp only [lawWith, fixed, PMF.pure_map]
  | draw l k ih => simp only [lawWith, PMF.map_bind]; exact congrArg _ (funext fun b => ih b (hp b) v)
  | ask x k ih =>
    simp only [lawWith, PMF.map_bind, below_side F x hp.1, PMF.bind_map]; exact congrArg _ (funext fun r => ih r.1 (hp.2 _) r.2)

end Glaze.Game.Quantum.Sessions.Pairing

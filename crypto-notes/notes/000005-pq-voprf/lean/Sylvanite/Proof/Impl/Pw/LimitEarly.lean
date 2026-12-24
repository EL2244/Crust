import Sylvanite.Proof.Impl.Pw.Verified
import Sylvanite.Gen.Pw.Limit
/-! The last steps of hardening settle the ledger before they call Argon2id, with the result of settling at the end. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
variable [sylvanite_core.Hasher] {η K St SK T ρ : Type} (I : host.Host η K St SK) (J : limit.Ledger T)

/-- All calls of the ledger in such a step: the unit, Finalize, the unit's return. -/
def hearing (h : η) (l : limit.Limit T) (p : harden.Waiting St) (resp : Str) :
    Result ((fail.Error ⊕ Res Buf) × η × limit.Limit T) := do
  let (r, l) ← limit.reserve J l 0#usize
  match r with
  | .Err e => .ok (.inl e, h, l)
  | .Ok _ =>
    let (y, h) ← session.agree I h p.states resp
    let b ← limit.bad y
    let l ← limit.settle J l 0#usize b
    .ok (.inr y, h, l)

/-- The step ends with `rest`, which has no ledger. -/
def afterwards (p : harden.Waiting St) (rest : η → Str → Result (Res ρ × η)) :
    (fail.Error ⊕ Res Buf) × η × limit.Limit T → Result (limit.Step (Res ρ) (harden.Waiting St) × η × limit.Limit T)
  | (.inl e, h, l) => .ok (.Refused e p, h, l)
  | (.inr (.Err e), h, l) => .ok (.Done (.Err e), h, l)
  | (.inr (.Ok y), h, l) => do let (r, h) ← rest h y.deref; .ok (.Done r, h, l)

theorem enrolled_early (h l p s r) : limit.enrolled I J h l p s r =
    hearing I J h l p r >>= afterwards p (harden.sealed I · p.account p.x p.tag p.record s) := by
  simp only [limit.enrolled, hearing, bind_assoc]
  congr 1; funext ⟨a, l⟩; cases a <;> simp only [uncurry_apply_pair, bind_assoc, bind_tc_ok, afterwards]
  congr 1; funext ⟨y, h⟩; cases y <;> simp only [uncurry_apply_pair, bind_assoc, bind_tc_ok, afterwards]

theorem verified_early (h l p s r) : limit.verified I J h l p s r =
    hearing I J h l p r >>= afterwards p (harden.opened I · p.account p.x p.tag p.record s) := by
  simp only [limit.verified, hearing, bind_assoc]
  congr 1; funext ⟨a, l⟩; cases a <;> simp only [uncurry_apply_pair, bind_assoc, bind_tc_ok, afterwards]
  congr 1; funext ⟨y, h⟩; cases y <;> simp only [uncurry_apply_pair, bind_assoc, bind_tc_ok, afterwards]

/-- Neither the generator, asked for 32 bytes, nor Argon2id blames the server. -/
structure Calm : Prop where
  rand : ∀ h g, I.rand h 32#usize ≠ .ok (.Err .BadServer, g)
  hard : ∀ h c s y g, I.hard h c s y ≠ .ok (.Err .BadServer, g)

variable {I J}
omit [sylvanite_core.Hasher] in
private theorem bind_ok {α β} {x : Result α} {f : α → Result β} {b} (e : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all

theorem Calm.rw (c : Calm I) (h k a t x y g) : envelope.rw I h k a t x y ≠ .ok (.Err .BadServer, g) := fun e => by
  unfold envelope.rw at e
  iterate 5 obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨⟨_ | _, _⟩, z, e⟩ := bind_ok e <;> simp only [uncurry_apply_pair, branch_ok, branch_err, residual_err, bind_tc_ok] at e
  · iterate 11 obtain ⟨_, -, e⟩ := bind_ok e
    cases Result.ok_injective e
  · cases Result.ok_injective e; exact c.hard _ _ _ _ _ z

theorem Calm.enclose (c : Calm I) (h k a s g) : envelope.enclose I h k a s ≠ .ok (.Err .BadServer, g) := fun e => by
  unfold envelope.enclose at e
  obtain ⟨⟨_ | _, _⟩, z, e⟩ := bind_ok e <;> simp only [uncurry_apply_pair, branch_ok, branch_err, residual_err, bind_tc_ok] at e
  · iterate 8 obtain ⟨_, -, e⟩ := bind_ok e
    cases Result.ok_injective e
  · cases Result.ok_injective e; exact c.rand _ _ z

omit [sylvanite_core.Hasher] in
private theorem bytes_calm (r) : harden.Record.bytes r ≠ .ok (.Err .BadServer) := fun e => by
  unfold harden.Record.bytes at e
  obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨⟨q, _⟩, z, e⟩ := bind_ok e
  unfold strings.put8 at z
  dsimp only at z
  split at z
  · iterate 3 obtain ⟨_, -, z⟩ := bind_ok z
    cases Result.ok_injective z
    simp only [branch_ok, bind_tc_ok, uncurry_apply_pair] at e
    iterate 4 obtain ⟨_, -, e⟩ := bind_ok e
    cases Result.ok_injective e
  · cases Result.ok_injective z; simp at e

private theorem disclose_calm (k a s) : envelope.disclose k a s ≠ .ok (.Err .BadServer) := fun e => by
  unfold envelope.disclose fail.check at e
  dsimp only at e
  split at e <;> simp only [branch_ok, branch_err, residual_err, bind_tc_ok] at e
  · iterate 4 obtain ⟨_, -, e⟩ := bind_ok e
    split at e <;> simp only [branch_ok, branch_err, residual_err, bind_tc_ok] at e
    · iterate 7 obtain ⟨_, -, e⟩ := bind_ok e
      cases Result.ok_injective e
    · cases Result.ok_injective e
  · cases Result.ok_injective e

theorem Calm.sealed (c : Calm I) (h a x t r s y g) : harden.sealed I h a x t r s y ≠ .ok (.Err .BadServer, g) := fun e => by
  unfold harden.sealed at e
  obtain ⟨⟨_ | _, _⟩, z, e⟩ := bind_ok e <;> simp only [uncurry_apply_pair, branch_ok, branch_err, residual_err, bind_tc_ok] at e
  · iterate 3 obtain ⟨_, -, e⟩ := bind_ok e
    obtain ⟨⟨_ | _, _⟩, z, e⟩ := bind_ok e <;> simp only [uncurry_apply_pair, branch_ok, branch_err, residual_err, bind_tc_ok] at e
    · obtain ⟨_, w, e⟩ := bind_ok e
      cases Result.ok_injective e; exact bytes_calm _ w
    · cases Result.ok_injective e; exact c.enclose _ _ _ _ _ z
  · cases Result.ok_injective e; exact c.rw _ _ _ _ _ _ _ z

theorem Calm.opened (c : Calm I) (h a x t r s y g) : harden.opened I h a x t r s y ≠ .ok (.Err .BadServer, g) := fun e => by
  unfold harden.opened at e
  obtain ⟨⟨_ | _, _⟩, z, e⟩ := bind_ok e <;> simp only [uncurry_apply_pair, branch_ok, branch_err, residual_err, bind_tc_ok] at e
  · iterate 4 obtain ⟨_, -, e⟩ := bind_ok e
    obtain ⟨_ | _, w, e⟩ := bind_ok e <;> simp only [branch_ok, branch_err, residual_err, bind_tc_ok] at e
    · split at e <;> cases Result.ok_injective e
    · cases Result.ok_injective e; exact disclose_calm _ _ _ w
  · cases Result.ok_injective e; exact c.rw _ _ _ _ _ _ _ z

/-- Settling at the end, as the other steps do. -/
abbrev late {σ} (J : limit.Ledger T) (x : Result (Res ρ × η)) (h : η) (l : limit.Limit T) (i : Usize) (s : σ) :
    Result (limit.Step (Res ρ) σ × η × limit.Limit T) := do
  let (r, l1) ← limit.reserve J l i
  match r with
  | .Ok _ =>
    let (r1, h1) ← x
    let b ← limit.bad r1
    let l2 ← limit.settle J l1 i b
    .ok (.Done r1, h1, l2)
  | .Err e => .ok (.Refused e s, h, l1)

omit [sylvanite_core.Hasher] in
private theorem swap {p : harden.Waiting St} {rest : η → Str → Result (Res ρ × η)} (n : ∀ h y g, rest h y ≠ .ok (.Err .BadServer, g))
    (t : ∀ l, ∃ l', limit.settle J l 0#usize false = .ok l') (h l r) {x}
    (e : x = session.agree I h p.states r >>= fun o => match o.1 with | .Ok y => rest o.2 y.deref | .Err e => .ok (.Err e, o.2)) :
    hearing I J h l p r >>= afterwards p rest = late J x h l 0#usize p := by
  subst e
  simp only [hearing, late, bind_assoc]
  congr 1; funext ⟨a, l⟩; cases a <;> simp only [uncurry_apply_pair, bind_assoc, bind_tc_ok, afterwards]
  congr 1; funext ⟨y, h⟩
  rcases y with y | e
  · obtain ⟨l', e⟩ := t l
    simp only [uncurry_apply_pair, limit.bad, e, bind_tc_ok]
    have := n h y.deref
    cases z : rest h y.deref with
    | ret o =>
      obtain ⟨_ | x, g⟩ := o
      · simp only [afterwards, z, bind_tc_ok, uncurry_apply_pair, e]
      · cases x <;> first | exact absurd z (this g) | simp only [afterwards, z, bind_tc_ok, uncurry_apply_pair, e]
    | vis a k => simp [afterwards, z]; cases a; congr 1; funext x; exact x.elim
    | div => simp [afterwards, z]
  · simp only [uncurry_apply_pair, bind_tc_ok, bind_assoc, afterwards]
    cases e <;> rfl

variable (c : Calm I) (t : ∀ l, ∃ l', limit.settle J l 0#usize false = .ok l')
include c t
theorem enrolled_late (h l p s r) : limit.enrolled I J h l p s r = late J (harden.enrolled I h p s r) h l 0#usize p := by
  rw [enrolled_early]
  refine swap (c.sealed · _ _ _ _ _) t h l r ?_
  unfold harden.enrolled
  congr 1; funext ⟨y, g⟩; cases y <;> simp

theorem verified_late (h l p s r) : limit.verified I J h l p s r = late J (harden.verified I h p s r) h l 0#usize p := by
  rw [verified_early]
  refine swap (c.opened · _ _ _ _ _) t h l r ?_
  unfold harden.verified
  congr 1; funext ⟨y, g⟩; cases y <;> simp

end Sylvanite.Impl.Pw

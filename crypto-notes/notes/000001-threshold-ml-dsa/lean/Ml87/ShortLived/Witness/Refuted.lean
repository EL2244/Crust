import Ml87.ShortLived.Statement.Rows
import Ml87.ShortLived.Witness.Sure
-- A copy of `ShortLived.Witness.Refuted` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The one-signer bound is false for a signer that fixes its key twice

A forger wins the changed game for sure. It first looks whether its second offset was taken, and
outputs nothing if it was refused. Both reductions refuse it, so both lattice terms are 0 at this forger, and the right side
of `AtRows` is `2^-720`. So the right side is not trivially large, and the claim fails for the changed signer. -/
noncomputable section
namespace ShortLived.Witness
open Common Classical Function
section Never
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem after {X : α → Prop} {Y : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves X p)
    (hf : ∀ a, X a → Leaves Y (f a)) : Leaves Y (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw p k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r)
theorem whatever (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask x k ih => exact ih
theorem afterAny {Y : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hf : ∀ a, Leaves Y (f a)) : Leaves Y (p >>= f) :=
  after (whatever p) fun a _ => hf a
theorem served {X : α → Prop} {p : Prog Q R α} (hp : Leaves X p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun r => X r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw p k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact afterAny fun r => ih r.1 (hp r.1) r.2
theorem passed {X : α → Prop} {p : Prog Q R α} (hp : Leaves X p) (h : (x : Q) → Prog Q' R' (R x)) : Leaves X (p.via h) := by
  induction p with
  | ret a => exact hp
  | draw p k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact afterAny fun r => ih r (hp r)
/-- A program that never returns a true value has the chance 0 in each environment. -/
theorem never (E : Env Q R) {p : Prog Q R Prop} (h : Leaves (¬ ·) p) : E.Pr p = 0 := by
  have : E.law p True = 0 := by
    by_contra hne
    obtain ⟨s, -, hs⟩ := (PMF.mem_support_bind_iff ..).1 (show True ∈ (E.law p).support from hne)
    obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff ..).1 hs
    exact lawWith_leaves h s r hr (e ▸ trivial)
  rw [Env.Pr, this]; rfl
end Never

variable {S : Signer}
theorem wins_none (hash : Bytes → Prg Out) (a : Rho × Mat) {out : Bytes × List Sig} (h : out.2 = []) (t) (ss) :
    Leaves (¬ ·) (winsWith S hash a out t ss) := by
  cases t with
  | none => exact not_false
  | some t => exact afterAny fun _ => afterAny fun _ => afterAny fun _ => fun w => by simpa [h] using w.2.2
/-- Both lattice terms vanish at an adversary that outputs no signature against the simulated signer. -/
theorem silent (W : Widths) (𝒜 : Adversary S)
    (h : ∀ a p, Leaves (fun r => r.1.2 = []) ((𝒜 a).serve (simStep S a p) .empty)) :
    World.rom.mlwe87 (toKey W 𝒜) = 0 ∧ World.rom.stmsis87 (toSis W 𝒜) = 0 := by
  have k : ∀ a b, Leaves (¬ ·) (toKey W 𝒜 a b) := fun a b =>
    afterAny fun _ => afterAny fun _ => after (h a _) fun _ e => wins_none _ _ e _ _
  have s : ∀ a t, Leaves (· = ([], 0, 0)) (toSis W 𝒜 a t) := fun a t =>
    afterAny fun _ => afterAny fun _ => afterAny fun _ => after (h a _) fun r e => by rw [e]; rfl
  refine ⟨?_, never _ (afterAny fun a => afterAny fun t => after (s a t) fun x e => ?_)⟩
  · rw [World.mlwe87, World.mlwe, lwe, never _ (afterAny fun a => afterAny fun _ => k a _),
      never _ (afterAny fun a => afterAny fun _ => k a _), sub_zero]
  · subst e
    exact afterAny fun _ w => by simpa using w.1

variable (S)
/-- The signer that lets the adversary fix the key again. -/
def stepAgain (a : Rho × Mat) : (x : Move S.X S.Off) → State S → Prg (x.Reply × State S)
  | .key r o, st => step S a (.key r o) { st with t := none }
  | x, st => step S a x st
def gameAgain (𝒜 : Adversary S) : Prg Prop := do
  let a ← sample (unif (Rho × Mat)); let s ← sample S.share
  let r ← (𝒜 a).serve (stepAgain S a) ⟨s, none, 0, fun _ => none⟩
  winsWith S call a r.1 r.2.t r.2.sessions
/-- It cancels the image of the share by a second offset and signs under the key 0, or gives up if that offset is refused. -/
def wary : Adversary S := fun a => do
  let t ← call (R := Move.Reply) (.key 0 0)
  match ← call (R := Move.Reply) (.key 0 (-t.getD 0)) with
  | some _ => pure ([], [← zeroSig (fun x => call (R := Move.Reply) (.hash x)) a []])
  | none => pure ([], [])
/-- The forger meets the premises of the bound with three calls of `H` and one signature, both lattice terms are 0 at it, and
it wins the changed game for sure. -/
def KeyAgainRefutes : Prop := ∀ (S : Signer) (W : Widths),
  (∀ a, (wary S a).Calls Move.isHash 3) ∧ (∀ a, Leaves (fun r => r.2.length ≤ 1) (wary S a)) ∧
  World.rom.mlwe87 (toKey W (wary S)) = 0 ∧ World.rom.stmsis87 (toSis W (wary S)) = 0 ∧ Pr (gameAgain S (wary S)) = 1

theorem keyAgainRefutes : KeyAgainRefutes := fun S W => by
  have z := silent W (wary S) fun a p => by
    simp only [wary, serve_seq, serve_call, simStep, Sim.empty, pure_bind, serve_pure]
    rfl
  refine ⟨fun a => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun r => ?_⟩⟩, fun a _ r => ?_, z.1, z.2, ?_⟩
  · cases r with
    | none => trivial
    | some _ => exact ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩⟩
  · cases r with
    | none => exact Nat.zero_le _
    | some _ => exact fun _ _ _ => le_rfl
  · rw [Pr, law_eq_lazy]
    refine sure _ fun g => ?_
    have e : ∀ x, fixed g (call x : Prg Out) = .pure (g x) := fun _ => rfl
    simp only [gameAgain, fixed_bind, fixed_sample]
    have run : ∀ (a : Rho × Mat) (s : Pair), fixed g ((wary S a).serve (stepAgain S a) ⟨s, none, 0, fun _ => none⟩) =
        .pure (([], [zeroAt g a []]), ⟨s, some 0, 0, fun _ => none⟩) := fun a s => by
      simp only [wary, zeroSig, digest, serve_seq, serve_call, serve_pure, stepAgain, step, pure_bind,
        fixed_bind, fixed_map, fixed_call, fixed_pure, PMF.pure_bind, Option.getD_some, add_zero, add_neg_cancel]
      rfl
    simp only [run, PMF.pure_bind, winsWith, points, List.mapM_cons, List.mapM_nil, fixed_bind, fixed_map, fixed_pure,
      accepts_zero e, fixed_recompute e, fixed_digest e]
    simp
end ShortLived.Witness

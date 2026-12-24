import Graupel.Flat.Proof.False.Base
import Graupel.Flat.Proof.False.Cover
/-! # Flat Graupel: the signer's steps over the box for a false key -/
open Common.Hop
noncomputable section
namespace Graupel.Flat.Signer.Swap
open Classical Function Common Graupel.Proof.Games
open Graupel.Proof.Sign (Caps Held Cover Yields values drawing chance_bare)
open Graupel.Proof.Figures (gaussAt)
open Graupel.Rejection (idealBlock)
open scoped ENNReal
attribute [local irreducible] offsetPoint firstGood
variable {α β : Type} (C : Caps) (real : Bool) (k : Holder)

/-! ## The box -/
abbrev Below := List PlainBlock × List (ℕ × Fin 7)
def answers (x : Peek) (s : Below) : PMF (x.Reply × Below) := fixed (fun _ => ()) (raise ((peeks C real).host x s))
theorem peeks_eq (B) : (peeks C real).chance B = (val (answers C real) (fun b _ => indB b) (B ()) ([], [])).toReal := by
  refine (chance_bare ..).trans (congrArg _ ((avg_pure ..).trans (congrArg (val · _ _ _) ?_)))
  exact funext fun x => funext fun s => congrArg _ (raise_lower _).symm
theorem answers_more {nb : Fin 8} {s : Below} (h : s.1.length + nb < C.blocks) : answers C real (.more nb) s =
    (each (nb + 1) fun _ => idealBlock).map fun b => (some (List.ofFn fun i => nonce (b i)), s.1 ++ List.ofFn b, s.2) := by
  refine congrArg _ (raise_lower _) |>.trans ?_
  dsimp only; rw [if_pos h]; rfl
section
variable {no : ℕ} {p : Fin 7} {s : Below} {b : PlainBlock} (h : s.1[no]? = some b) (ok : (no, p) ∉ s.2 ∧ s.2.length < C.tries)
include h ok
theorem answers_whole : answers C real (.whole no p) s =
    PMF.pure (some (modP4 (exponentialNoise b p), maskBits b p), s.1, (no, p) :: s.2) := by
  refine congrArg _ (raise_lower _) |>.trans ?_
  simp only [h, if_pos ok]; rfl
theorem answers_shifted (x : ℤ) : answers C real (.shifted no p x) s =
    (if real then pure (modP4 (exponentialNoise b p + mask (maskBits b p) + x)) else unif _ : PMF (Fin P4)).map
      fun v => (some v, s.1, (no, p) :: s.2) := by
  refine congrArg _ (raise_lower _) |>.trans ?_
  simp only [h, if_pos ok]; rfl
end

/-! ## Programs over the box -/
abbrev Over := Prog (Peek ⊕ Inner) (Two Peek.Reply Inner.Ans)
def lift (p : Prog Inner Inner.Ans α) : Over α := p.via fun z => call (Sum.inr z)
variable (g : (z : Inner) → z.Ans)
def under (t : Below) (p : Over α) : PMF (α × Below) := fixed g (p.serve (drawing (answers C real)) t)
theorem under_bind (t) (p : Over α) (f : α → Over β) :
    under C real g t (p >>= f) = (under C real g t p).bind fun r => under C real g r.2 (f r.1) :=
  (congrArg (fixed g) (Law.serve_bind p _ t)).trans (fixed_bind ..)
theorem under_map (t) (f : α → β) (p : Over α) :
    under C real g t (f <$> p) = (under C real g t p).map fun r => (f r.1, r.2) := under_bind C real g t p _
theorem under_pure (t) (a : α) : under C real g t (pure a) = PMF.pure (a, t) := rfl
theorem under_ask (t) (x : Peek) (f : x.Reply → α) :
    under C real g t (.ask (.inl x) fun v => .ret (f v)) = (answers C real x t).map fun r => (f r.1, r.2) := rfl
theorem under_lift (t) (p : Prog Inner Inner.Ans α) : under C real g t (lift p) = (fixed g p).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, t) a).symm
  | draw q f ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z f ih => exact ih _
theorem yields_lift (t) {p : Prog Inner Inner.Ans α} {a : α} (h : Yields (fixed g : Prog Inner Inner.Ans α → _) p a) :
    Yields (under (α := β) C real g t) (lift p) a := fun f => by
  rw [under_bind, under_lift, h.fixed, PMF.pure_map, PMF.pure_bind]

/-! ## The steps -/
/-- The game in which a false key shows the real v, or a uniform value. -/
def peeked : InCode PlainBlock (Cover × Unit) := late C k call (drawn k call)
  (fun set => bif real then repicked k (read call set) else blind k.toGiven (read call set)) (unlocked C k.zMatrix (unif _))
/-- An attempt with no block: its data, the number of its block, its nonce, and the pick at the opening. -/
abbrev Seen := Try × ℕ × Pair × Option Pick
/-- What the attempt keeps on the true key, from the noise and the mask bits a. -/
def heldBy (e : Seen) (c : Pick) (a : Fin P4 × ℕ) : Held :=
  (c.1, ⟨0, modP4 (a.1.val + logRatio e.2.2.1 c.2 k.s k.Γ + mask a.2 + 7661000000), Graupel.window a.2⟩,
    modq (e.1.y.1 + scale c.2 k.s.1))
def Seen.told (e : Seen) (r : Report) (h : Held) : Fin P4 × Seen := (h.2.1.v, { e.1 with report := r, held := some h }, e.2)
/-- The steps that see nonces alone, and ask the box at tell. -/
def peeking : Code (Two Peek.Reply Inner.Ans) Inner.Ans (Fin 7 → Pair) (Fin 8) (Fin 8 → Seed) Seen (Cover × Unit) where
  ora z s := lift ((peeked C true k).ora z s)
  hash s y := lift (read call s.1 y)
  more nb n s := if n + nb < C.blocks then sample (unif (Fin 8 → Seed)) >>= fun ids =>
    .ask (.inl (.more nb)) fun l => .ret (some (ids, l.getD [], s)) else pure none
  fixes x b _ := lift <| sample gateKeys >>= fun gk =>
    (fun y => (image k.A y + wMask k.wMatrix gk, { τ := x.τ, gk := gk, y := y }, x.no, b x.k, none)) <$>
      sample (gaussAt x.dev.1 x.dev.2 (scaledNonce (b x.k) - x.shift k.toGiven gk))
  opens e μ W s := lift <| sample values >>= fun o => (fun c => (e.1.gk, ({ e.1 with μ := μ, W := W }, e.2.1, e.2.2.1, c),
    s.1.put (points k.toGiven μ W e.1.gk) o, s.2)) <$> firstPick (read call s.1) o
  tells e r s := if r.Names e.1.gk then e.2.2.2.elim (pure none) fun c =>
      .ask (.inl (.whole e.2.1 e.1.k)) fun a => .ret (some (e.told r (heldBy k e c (a.getD (0, 0)))))
    else lift (pick (read call s.1) k.A e.1.μ (unmasked k.wMatrix e.1.W r.key)) >>= fun c => c.elim (pure none) fun c =>
      .ask (.inl (.shifted e.2.1 e.1.k (logRatio e.2.2.1 c.2 k.s k.Γ + 7661000000))) fun a =>
        .ret (some (e.told r (c.1, ⟨0, a.getD 0, fun _ => false⟩, 0)))
  closes x e s := lift ((peeked C true k).closes x e.1 s)
  frees x e := Released x e.1
theorem modP4_add (a b : ℤ) : modP4 ((modP4 a).val + b) = modP4 (a + b) := by
  refine Fin.ext (congrArg Int.toNat ?_)
  show (((a % P4).toNat : ℤ) + b) % P4 = (a + b) % P4
  rw [Int.toNat_of_nonneg (Int.emod_nonneg a (by decide)), Int.emod_add_emod]
end Graupel.Flat.Signer.Swap

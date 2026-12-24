import Sylvanite.Proof.Math.Quantum.PrfExp
/-! R1' and R2 as a game with veiled points, and the invariants of the server. -/
open ENNReal
namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} {M : Reg (Q S QR)} {α : Type}
  (K : Keys S u) (G : Syms S u) (Z : Outs S u) (η : Eta S u)

abbrev Veiled (S : Suite) (u : ℕ) := List (Sess S u × S.H.Dig)

/-- The veiled values after a call. -/
noncomputable def next : ∀ x : WX S u RR M, WXR x → Veiled S u → Veiled S u
  | .srv (.hide _ y), d, T => (y, d) :: T
  | .srv (.unveil y _), _, T => if (T.lookup y).isSome then T.filter (·.1 ≠ y) else T
  | _, _, T => T

/-- The answers that `G` and `η` allow. -/
def Fits : ∀ x : WX S u RR M, WXR x → Prop
  | .srv (.sym j q), r => r = G j q
  | .srv (.ht g), r => r = η.1 g
  | _, _ => True

/-- Every call satisfies `ok` and the result satisfies `P`. -/
def Safe (ok : WX S u RR M → Veiled S u → Prop) :
    Comp (WX S u RR M) WXR α → Veiled S u → (α → Veiled S u → Prop) → Prop
  | .pure a, T, P => P a T
  | .query x k, T, P => ok x T ∧ ∀ r, Fits G η x r → Safe ok (k r) (next x r T) P
  | .sample _ k, T, P => ∀ b, Safe ok (k b) T P

structure Inv (s : St S u) (T : Veiled S u) : Prop where
  rev : ∀ g a v, s.rev.lookup (g, a) = some v → ∃ h, S.H.toH (η.1 g) = some h ∧ v = G g.1 (h, a)
  tag : ∀ x ∈ s.hid, S.H.toH (η.1 (x.i, x.tag)) = some x.h
  veiled : ∀ e ∈ T, e.1 ∈ s.hid
  pending : ∀ x ∈ s.hid, s.Pending x
  uniq : ∀ x ∈ s.hid, s.sess x.i x.tag x.ct = some x

/-- What holds at each call. -/
def Ok : WX S u RR M → Veiled S u → Prop
  | .qry s _, T => Inv G η s T
  | .ask s _, T => Inv G η s T
  | .srv (.hc s ..), T => Inv G η s T
  | .srv (.hide s y), T => Inv G η s T ∧ s.Pending y ∧ s.sess y.i y.tag y.ct = none
  | .srv (.unveil y c), _ => c = trueChunks (G y.i) y
  | _, _ => True

/-- The corrupt keys at a call that carries the state. -/
def WX.cor : WX S u RR M → Option (List (Fin u))
  | .qry s _ | .ask s _ | .srv (.hc s ..) | .srv (.hide s _) => some s.cor
  | _ => none

variable [DecidableEq QR] (H : ∀ q, R S RR q)

abbrev VK (RR : QR → Type) (M : Reg (Q S QR)) (u : ℕ) := St S u × Query (R S RR) M
abbrev VJ (S : Suite) (u : ℕ) := St S u × S.H.Kid × S.H.Tag × S.H.Input × S.P.F
abbrev VX (RR : QR → Type) (M : Reg (Q S QR)) :=
  VeilX (RC S u) (reg K M).left (Sess S u) S.H.Dig (VK RR M u) (VJ S u) S.H.Out
abbrev VGame (RR : QR → Type) (M : Reg (Q S QR)) :=
  VeilGame (RC S u) (reg K M).left (Sess S u) S.H.Dig (VK RR M u) (VJ S u) S.H.Out
def vcall (x : VX K RR M) : VGame K RR M (VeilXR x) := ask (R := VeilXR) x

noncomputable def vask (s : St S u) : ∀ q : Q S QR, VGame K RR M (R S RR q)
  | .inl (.hc kid t ct y c) => (K.idx kid).elim (pure (H (.inl (.hc kid t ct y c))))
      fun i => vcall K (.inl (.inr (some (((i, t), ct), y, c))))
  | .inl (.h2 kid t x v) => vcall K (.inr (.altAsk (s, kid, t, x, v) ⟨none, fun _ =>
      (fixd K Z η (Shown G s) (.inl (.h2 kid t x v))).getD (H (.inl (.h2 kid t x v)))⟩))
  | q => pure ((fixd K Z η (Shown G s) q).getD (H q))

noncomputable def toVeil : ∀ x : WX S u RR M, VGame K RR M (WXR x)
  | .act I => vcall K (.inl (.inl (.act I)))
  | .qry s q => vcall K (.inr (.alt (s, q) ((laid K (fixd K Z η (Shown G s)) q).left H)))
  | .ask s q => vask K G Z η H s q
  | .srv (.ht g) => pure (η.1 g)
  | .srv (.sym j q) => pure (G j q)
  | .srv (.reveal ..) => pure ()
  | .srv (.out p) => pure (Z p)
  | .srv (.hc _ x c) => vcall K (.inl (.inr (x.pt c)))
  | .srv (.hide _ x) => vcall K (.inr (.hide x))
  | .srv (.unveil x c) => vcall K (.inr (.unveil x (x.pt c) (.refl _)))

noncomputable def meaning :
    Veil (RC S u) (reg K M).left (Sess S u) S.H.Dig (VK RR M u) (VJ S u) S.H.Out where
  pt x := ⟨x.pt (trueChunks (G x.i) x), .refl _⟩
  qr k := (laid K (fixd K Z η fun g => Correct G g.1) k.2).left H
  p k w := ∃ c, k.2.at' w = some c ∧
    fixd (RR := RR) K Z η (Shown G k.1) c ≠ fixd K Z η (fun g => Correct G g.1) c
  ar j := ⟨none, fun _ => (fixd K Z η (fun g => Correct G g.1)
    (.inl (.h2 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2))).getD
      (H (.inl (.h2 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2)))⟩

/-- The game on the check hash of the keys, when the rest is fixed. -/
noncomputable def vgame (B : Adv S u RR M α) : VGame K RR M α :=
  Prod.fst <$> (wired K B).subst (toVeil K G Z η H)

/-- Its value in R1' and in R2. -/
noncomputable def vval (veil : Bool) (B : Adv S u RR M α) (g : α → ℝ≥0∞) : ℝ≥0∞ :=
  if veil then cval ((vgame K G Z η H B).sim Veil.ideal []) (fun o => g o.1) [] (start _ _)
  else cval ((vgame K G Z η H B).subst (meaning K G Z η H).real) g [] (start _ _)

/-- Hash queries, classical or in superposition; requests weigh nothing. -/
def wH : Op (R S RR) M ⊕ (Q S QR ⊕ PQ S u) → ℕ := weight 1 (Sum.elim (fun _ => 1) fun _ => 0)
/-- Those that can meet a hidden input. -/
def wK : Op (R S RR) M ⊕ (Q S QR ⊕ PQ S u) → ℕ :=
  weight 1 (Sum.elim (fun | .inl (.h2 ..) | .inl (.hc ..) => 1 | _ => 0) fun _ => 0)
omit [DecidableEq QR] in
theorem wK_le (x : Op (R S RR) M ⊕ (Q S QR ⊕ PQ S u)) : wK x ≤ wH x := by
  rcases x with (_ | _) | ((_ | _ | _ | _ | _ | _) | _) | _ <;> simp [wK, wH, weight]
def wE : Op (R S RR) M ⊕ (Q S QR ⊕ PQ S u) → ℕ :=
  weight 0 (Sum.elim (fun _ => 0) fun | .eval .. => 1 | _ => 0)

end Sylvanite.Suite.QPrf

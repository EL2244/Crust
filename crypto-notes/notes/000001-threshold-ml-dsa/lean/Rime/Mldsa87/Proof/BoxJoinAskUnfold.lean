import Rime.Mldsa87.Proof.BoxJoinRel
open Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Box.Join
open Classical Finset Function Shared.Games Common
open Rime.Core.Join (fixed_bind fixed_pure fixed_map fixed_sample lawWith_bind lawWith_pure)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] (C' : PieceSet (Gs ρ W)) (O : Opener ρ Cn)
  (g : (z : Sp W) → SV W Cn z)
def rightCont (k : Relay ρ W) (n tk : Fin W.qC) (mu : Dig) (i : Fin ρ.n) (a : Slot ρ W) (u : Mixes ρ) :
    Y ρ W ((Call.ask n tk mu : Call ρ W).Reply × Relay ρ W) :=
  let gone := (some none, { k with book := k.book.stop n }); let fits := (a.full k.x tk).isSome
  if fits then (fun
      | some (some z) => (some (some fun k' => ((z k').1, (z k').2.map (· + a.mixed k.x (u k')))),
          { k with book := k.book.note n (.inl (tk, mu)) fun k' => (z k').1 })
      | some none => gone
      | none => (none, k)) <$> below (.peek tk mu i)
  else do
    let x := points k.A a.total mu (← each ρ.K fun k' => below (.offset tk mu k')) u
    let p ← each ρ.K fun k' => pick (fun y => below (.f y)) ρ.filt (x k')
    (fun f => (some (some fun k' => (f k', none)), { k with book := k.book.note n (.inl (tk, mu)) f })) <$>
      sample (tosses ρ.rate p)
theorem ih_ask (n tk : Fin W.qC) (mu : Dig) (k : Relay ρ W) : ih C' O (.ask n tk mu) k = match k.book.may n tk mu with
    | some (i, a) => do
      let g ← below (.gm (head mu)); let ct : Dig ← call (Sum.inr (tk, mu)); let u ← each ρ.K fun k' => below (.digits tk mu k')
      if Named tk mu g ∧ low ρ.wb ct ∧ narrow u then do
        if ← sample (if (a.full k.x tk).isSome ∧ n = tk then pure false else (k.x n).stops O) then
          pure (some none, { k with book := k.book.stop n })
        else rightCont k n tk mu i a u
      else pure (none, k)
    | none => pure (none, k) := rfl

section peek
variable (t : Ideal.State ρ W.qC) (d : Ideal.Data ρ) (tk : Fin W.qC) (mu : Dig) (i : Fin ρ.n)
def markOf (r : Option Dig) : Fin W.qC → Fin ρ.n → Option (Option Dig) := update t.used tk (update (t.used tk) i (some r))
def outOf (p : Fin ρ.K → Option Pick) (b : Coins ρ) (k : Fin ρ.K) : Prop :=
  (p k).isSome ∧ d.All b k ∧ ∀ j ∈ d.a.H, markOf t tk i (some mu) tk j = some (some mu)
def zLaw (u : Mixes ρ) (p : Fin ρ.K → Option Pick) (b : Coins ρ) (k : Fin ρ.K) : PMF (Option (Vec 7 Fq)) :=
  ((p k).filter fun _ => outOf t d tk mu i p b k).elim (pure none) fun y =>
    (d.law O k (u k) y.c).map fun Z => some (modq Z.1 + scale y.c ((ρ.L : Fq)⁻¹ • modq d.a.e.1))
def peekMk (x : Fin ρ.K → Bytes) (p : Fin ρ.K → Option Pick) (b : Coins ρ) (z : Fin ρ.K → Option (Vec 7 Fq)) :
    (Ideal.Call.peek tk mu i : Ideal.Call ρ W.qC).Reply × Ideal.State ρ W.qC :=
  (some (some fun k => ((p k).isSome && Ideal.heads ρ (b k i), z k)), { t with
    used := markOf t tk i (some mu), given := ((List.finRange ρ.K).filter (outOf t d tk mu i p b ·)).map x ++ t.given })
theorem fixed_view : fixed (gI g) (Ideal.view O .first d tk mu) = PMF.pure
    ⟨fun _ => none, digitsAt g (tk, mu), ptsAt g d.A d.a.total (tk, mu) (digitsAt g (tk, mu))⟩ := by
  have e := fixed_each (gI g) (p := Ideal.opened O d none) (v := fun _ => none) fun _ => rfl
  refine (fixed_bind (gI g) (each ρ.K (Ideal.opened O d none)) _).trans ?_
  rw [e]; exact PMF.pure_bind _ _
theorem mean_peek (hs : t.slots tk = some d) (hc : ¬ t.lost ∧ d.a.fits ∧ i ∈ d.a.H ∧ t.used tk i = none)
    (hn : Named tk mu (g (.inr (.gm (head mu)))))
    (Φ : (Ideal.Call.peek tk mu i : Ideal.Call ρ W.qC).Reply × Ideal.State ρ W.qC → ℝ≥0∞) :
    let u := digitsAt g (tk, mu); let x := ptsAt g d.A d.a.total (tk, mu) u; let p := fun k => pickOf g (x k)
    mean (fixed (gI g) (Ideal.answer O .first (.peek tk mu i) t)) Φ = mean (each ρ.K fun _ => Constants.coin O.φ) fun fail =>
      if i = d.a.lead ∧ ∃ k, fail k then Φ (some none, { t with used := markOf t tk i none })
      else mean (each ρ.K (zLaw O t d tk mu i u p (coinsAt g (tk, mu)))) fun z => Φ (peekMk t d tk mu i x p (coinsAt g (tk, mu)) z) := by
  intro u x p
  have e := fixed_each (gI g) (p := fun k => pick (Ideal.read O .first t.slots) ρ.filt (x k)) (v := p) fun _ => rfl
  simp only [Ideal.answer, hs]
  rw [if_pos hc, fixed_bind, show fixed (gI g) (Ideal.cell (.gm (head mu))) = PMF.pure (g (.inr (.gm (head mu)))) from rfl,
    PMF.pure_bind, if_pos hn, fixed_bind, fixed_view, PMF.pure_bind, fixed_bind, fixed_sample, mean_bind]
  refine congrArg _ (funext fun fail => ?_)
  simp only [Option.elim_none]
  by_cases c : i = d.a.lead ∧ ∃ k, fail k
  · rw [if_pos c, if_pos c]; exact mean_pure _ _
  · rw [if_neg c, if_neg c, fixed_bind, e]
    refine (congrArg (mean · Φ) (PMF.pure_bind _ _)).trans ?_
    rw [fixed_bind, show fixed (gI g) (Ideal.cell (.coins (Ideal.addr .first d tk mu))) = PMF.pure (coinsAt g (tk, mu)) from rfl,
      PMF.pure_bind, if_neg (fun h => h.1 rfl), fixed_bind, fixed_sample, mean_bind]
    simp only [fixed_pure, mean_pure', reduceCtorEq, if_false]
    unfold zLaw peekMk outOf markOf
    convert rfl <;> rfl
end peek
end Rime.Mldsa87.Box.Join

import Gyre.Async.Proof.Solvers.Reading
import Gyre.Async.Quantum.Proof.Attackers.LazyPlan
import Gyre.Async.Quantum.Proof.Attackers.StockIdeal
open Gyre.Async.Arith Gyre.Async.Circuit Gyre.Async.Game Gyre.Async.Quantum Common.Coin Quantum
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Solvers
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Classical Common
variable {G Z α β : Type} {RG : G → Type} {W : Z → Type} [Fintype Z] (g₀ : (z : Z) → W z) (B : Com) (Ex : Game.Rho → Arith.Mat)
  {h : ((z : Z) → W z) → Omega → Game.Rho} (hh : Lazy.Flat h) {out : (x : Arith.Call) → Coin.Prog G RG x.Reply}
attribute [local irreducible] prepare finish
theorem lift_bind (p : Coin.P α) (f : α → Coin.P β) : Game.lift out (p >>= f) = Game.lift out p >>= fun a => Game.lift out (f a) := by
  induction p with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.coin n) (funext ih)
  | ask x k ih =>
    unfold Game.lift at ih ⊢
    change _ <$> ((_ <$> out (.hash x)) >>= _ : Coin.Prog G RG _) = (_ <$> ((_ <$> out (.hash x)) >>= _ : Coin.Prog G RG _)) >>= _
    simp only [bind_map_left, _root_.map_bind, LawfulMonad.bind_assoc]
    exact bind_congr fun r => (ih r).trans (bind_map_left ..)
include hh g₀
theorem lz_many (ho : ∀ x, Costs (out x) 1 fun _ => True) {mix : Mix} (hm : ∀ k p, mix k = some p → Costs p 0 fun _ => True)
    (outer) (x : Ask) (m : Many) (j : ℕ) (l : Light m j) :
    Lz 1 4 (fun r => Light r.2 (j + 1)) fun g => ofCoins (many out (B, h g, Ex) mix outer x m) := by
  have c (g) := costs_many ho (B, h g, Ex) hm outer x l
  have known (f : Option Key → Coin.Prog G RG (x.Reply × Many)) (b : Option Blank)
      (e : ∀ g, many out (B, h g, Ex) mix outer x m = f (b.map (·.key (B, h g, Ex)))) :
      Lz 1 4 (fun r => Light r.2 (j + 1)) fun g => ofCoins (many out (B, h g, Ex) mix outer x m) := by
    refine .of_rd g₀ ?_ c
    simp only [e]
    cases b with
    | none => exact .of_all fun _ _ => rfl
    | some b => exact (hh b.ω).comp fun r => ofCoins (f (some ⟨r, Ex r, (Ex r).app b.s1 + b.s2⟩))
  cases x with
  | hash _ | commit | step => exact .of_rd g₀ (.of_all fun _ _ => rfl) c
  | tee κ =>
    exact known (fun k => pure (((m.passed outer κ).map (·.2)).getD ((k.map (·.t)).getD 0), m)) (m.known κ) fun g => by
      simp only [many, Option.map_map]; rfl
  | message κ i y =>
    refine known (fun k => if (m.passed outer κ).isSome then (·, m) <$> out (.message i y) else
      ((m.known κ).bind fun b => k.map (b, ·)).elim (pure ([], m)) fun z => Game.lift out do
        let tr := take 64 (← Coin.call (pkEncode z.2.rho z.2.t))
        let (v, s) ← Arith.respond tr (fun s r mu => pure (finish z.2.A z.2.t z.1.s1 r mu, s)) (.message i y) (m.st κ)
        pure (v, { m with st := Function.update m.st κ s })) (m.known κ) fun g => ?_
    simp only [many]
    cases m.known κ <;> rfl
  | omega κ =>
    have l' : Light (if κ ∉ m.order then { m with order := m.order ++ [κ] } else m) (j + 1) := by
      split
      · exact ⟨l.1, by simpa using l.2⟩
      · exact l.succ
    simp only [many]
    generalize (if κ ∉ m.order then { m with order := m.order ++ [κ] } else m) = m' at l' ⊢
    split
    · exact .of_rd g₀ (.const _) fun _ => l'
    · simp only [lift_bind, show ∀ (p : Coin.Prog G RG _) (f : Blank × Many → Coin.Prog G RG (Omega × Many)),
        ofCoins (p >>= f) = ofCoins p >>= fun a => ofCoins (f a) from ofCoins_bind]
      refine (Lz.bind g₀ (b := 0) (b' := 1) (n := 0) (n' := 0) (.of_rd g₀ (.const _) fun _ =>
        (costs_get m' κ).through fun x => ho (.hash x)) fun r hr => .of_rd g₀ ?_ fun g => ?_).mono le_rfl (by omega) fun _ v => v
      · exact (hh r.1.ω).comp fun s => ofCoins (Game.lift out (pure (r.1.ω, if κ ∉ m.order then { r.2 with
          st := Function.update r.2.st κ ⟨fun _ => prepare (Ex s), [], fun _ => none⟩ } else r.2)))
      · have hr' : Light r.2 (j + 1) := ⟨hr.1 ▸ l'.1, hr.2 ▸ l'.2⟩
        show Light (if _ then _ else _) _
        split
        · exact hr'.put κ fun _ => Calls.mono (Level.noHash_prepare _) (Nat.zero_le _)
        · exact hr'
end Gyre.Async.Solvers

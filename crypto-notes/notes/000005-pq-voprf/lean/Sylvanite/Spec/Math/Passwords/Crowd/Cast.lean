import Sylvanite.Spec.Passwords.Crowd
import Sylvanite.Spec.Passwords.Front
import Sylvanite.Spec.Math.Passwords.BridgeCost
import Sylvanite.Spec.Math.Final.TransferRefine
/-! An adversary that plays honest parties itself, on top of another game. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model
open Sylvanite.Comp hiding pure

/-- A call of the game, which also tells how many entries it added to the leakage; a call of a party that the layer
plays; a second validation of a key, whose leakage is dropped. -/
inductive Act (G K St SK : Type)
  | game (q : G)
  | own (c : Call K St SK)
  | again (pk kref : Bytes)

abbrev Act.Ans {G K St SK} (RG : G → Type) : Act G K St SK → Type
  | .game q => RG q × ℕ
  | .own c => c.Ans
  | .again .. => Option K

abbrev Acts (G : Type) (RG : G → Type) (K St SK : Type) := Comp (Act G K St SK) (Act.Ans RG)

/-- Answers the calls `G'`. -/
structure Cast (G : Type) (RG : G → Type) (G' : Type) (RG' : G' → Type) where
  ω : (K St SK : Type) → Type
  init : ∀ {K St SK}, ω K St SK
  step : ∀ {K St SK} (q : G'), ω K St SK → Acts G RG K St SK (RG' q × ω K St SK)

variable {Leak G G' K St SK α : Type} {RG : G → Type} {RG' : G' → Type} {M : Model Bytes H}
namespace Acts
def game (q : G) : Acts G RG K St SK (RG q × ℕ) := Comp.ask (R := Act.Ans RG) (.game q)
def again (pk kref : Bytes) : Acts G RG K St SK (Option K) := Comp.ask (R := Act.Ans RG) (.again pk kref)
def own (p : Hon K St SK α) : Acts G RG K St SK α := p.subst fun c => Comp.ask (R := Act.Ans RG) (.own c)
end Acts

section
variable (T : Scheme Bytes H Leak) (hard : Stretch → Bytes → Bytes → Bytes)

/-- The state is the leakage so far, and the length of the part that the game has shown. -/
noncomputable def Act.run : ∀ a : Act G T.CK T.St T.SK, List Leak × ℕ →
    Adv M Leak G RG (a.Ans RG × List Leak × ℕ)
  | .game q, s => do
    let r ← Comp.ask (R := Adv.R M Leak RG) (.inr (.inl q))
    let l ← Comp.ask (R := Adv.R M Leak RG) (.inr (.inr ()))
    pure ((r, l.length - s.2), l.take (l.length - s.2) ++ s.1, l.length)
  | .own c, s => (fun o => (o.1, o.2, s.2)) <$> alone (hon (world T hard c s.1))
  | .again pk kref, s => (fun o => (o.2, s)) <$> alone (hon (T.validate pk (some kref)))

noncomputable def Cast.handler (C : Cast G RG G' RG') : ∀ q : (M.E ⊕ Bytes) ⊕ (G' ⊕ Unit),
    C.ω T.CK T.St T.SK × List Leak × ℕ → Adv M Leak G RG (Adv.R M Leak RG' q × C.ω T.CK T.St T.SK × List Leak × ℕ)
  | .inl q, s => (·, s) <$> Comp.ask (R := Adv.R M Leak RG) (.inl q)
  | .inr (.inl q), s => (fun o => (o.1.1, o.1.2, o.2)) <$> (C.step q s.1).sim (Act.run T hard) s.2
  | .inr (.inr _), s => pure (s.2.1, s)

noncomputable def Cast.raw (C : Cast G RG G' RG') (A : Adv M Leak G' RG' α) : Adv M Leak G RG α := do
  let l ← Comp.ask (R := Adv.R M Leak RG) (.inr (.inr ()))
  Prod.fst <$> A.sim (C.handler T hard) (C.init, l, l.length)

/-- The adversary with the layer built in; its parties run the scheme `T`. -/
noncomputable def Cast.adv (C : Cast G RG G' RG') (A : Adv M Leak G' RG' α) : Adv M Leak G RG α :=
  (C.raw T hard A).prune
end

end Sylvanite.Pw

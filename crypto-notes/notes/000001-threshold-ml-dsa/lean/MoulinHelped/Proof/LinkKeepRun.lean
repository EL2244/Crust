import MoulinHelped.Proof.LinkWatch
import MoulinHelped.Proof.Packed.Base
noncomputable section
namespace MoulinHelped.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

abbrev Fix' := (z : Ora ⊕ Cell) → Two Ora.Ans Cell.Ans z
abbrev Low' (G : Setup) := GameState G × HiddenStore G × Log
variable (k : Kit G) (g : Fix')
def Moves (x : StepCall G) (z : GameState G) (y : x.Reply) (z' : GameState G) : Prop := (y, z') ∈ (fixed (fun o => g (.inl o)) (x.answer z)).support
def audits (y : Bytes) : Stream := g (.inr (.pub (.g (label "audit") y)))
def Acts (s : HiddenStore G) : (x : SecretCall G) → x.Reply → HiddenStore G → Prop
  | .ask f, y, s' => s' = s ∧ ∀ p, f = .g (label "audit") p → HEq y (audits g p)
  | .hash x, y, s' => s' = s ∧ y = List.ofFn (n := 64) (g (.inr (.pub (.hash x))))
  | .nonce, y, s' => s' = s ∧ y.length = 64
  | .seed, y, s' => y = s.names.length ∧ s' = { s with names := s.names ++ [.inl s.names.length] }
  | .enc h, y, s' => y = none ∧ s' = s ∨ ∃ ct, ct.length = 1568 ∧ y = some (ct, s.kems.length) ∧ match h with
    | .inr _ => ∃ b, s' = { s with kems := s.kems ++ [.inr b] }
    | .inl h => s' = { s with kems := s.kems ++ [.inl s.cts.length], cts := s.cts ++ [(h, ct)] }
  | .pair h ct n x y, r, s' => r = s.pairs.length ∧ match s.kems.getD n (.inr []) with
    | .inr _ => ∃ b, s' = { s with pairs := s.pairs ++ [.inr b] }
    | .inl a => s' = if ∃ c, s.dec k h ct = .inl c ∧ ((c, encode y), .inl a, encode x) ∈ s.edges then { s with pairs := s.pairs ++ [s.dec k h ct] }
      else { s with pairs := s.pairs ++ [.inl a], edges := s.edges ++ [((a, encode x), s.dec k h ct, encode y)] }
  | .run n y, r, s' => r = s.names.length ∧ match s.pairs.getD n (.inr []) with
    | .inr _ => ∃ b, s' = { s with names := s.names ++ [.inr b] }
    | .inl c => let e := (s.made.lookup (c, encode y)).getD s.names.length
      s' = { s with names := s.names ++ [.inl e], made := s.made ++ [((c, encode y), e)] }
  | .tag n y, _, s' => s' = { s with tagged := s.tagged ++ (s.pairs.getD n (.inr [])).getLeft?.toList.map (·, encode y) }
  | .check n y _, r, s' => s' = s ∧ (r = true → ∀ c, s.pairs.getD n (.inr []) = .inl c → (c, encode y) ∈ s.tagged)
  | _, _, s' => s' = s
def Goes : (x : Vault G) → Low' G → x.Reply → Low' G → Prop
  | .ora _, σ, _, σ' | .audit .., σ, _, σ' | .peek .., σ, _, σ' | .owed _, σ, _, σ' => σ' = σ
  | .count, σ, y, σ' => σ' = σ ∧ y = σ.1.1.runs.length
  | .look, σ, y, σ' => σ' = σ ∧ y = (σ.1.2.runs.map (·.log.head?.elim .other (·.1.step)), σ.1.2.stored.map fun y => (y.1, y.2.1))
  | .start j t, σ, y, σ' => σ'.2 = σ.2 ∧ Moves g (.move (.start j t)) σ.1 y σ'.1
  | .sign c ts msg, σ, y, σ' => σ'.2 = σ.2 ∧ Moves g (.move (.online (.sign c ts msg))) σ.1 y σ'.1
  | .step l r p, σ, y, σ' => σ'.2 = σ.2 ∧ l.runBelow.elim (fun e => ∃ named d v, Moves g (.reply e r { p with named := named } d v) σ.1 y σ'.1)
      fun e => if l.fast then ∃ v, Moves g (.fastNext e r v) σ.1 y σ'.1 else Moves g (.next e r p) σ.1 y σ'.1
  | .fastSign _ c ts msg, σ, y, σ' => σ'.2 = σ.2 ∧ ∃ v, Moves g (.fastSign c ts msg v) σ.1 y σ'.1
  | .abort l, σ, y, σ' => σ'.2 = σ.2 ∧ l.runBelow.elim (fun e => ∃ x, Moves g (.move (.abort e)) σ.1 x σ'.1 ∧ (y.isSome → x matches .disclosed ..))
      fun _ => σ'.1 = σ.1 ∧ y = none
  | .sec x _, σ, y, σ' => σ'.1 = σ.1 ∧ Acts k g σ.2.1 x y σ'.2.1 ∧ σ'.2.2 = σ.2.2.note k σ.2.1 x y
def Does (x : Vault G) (σ : Mach G) (y : x.Reply) (σ' : Mach G) : Prop :=
  Goes k g x σ.1 y σ'.1 ∧ σ'.2 = σ.2.note σ.1.1 σ.1.2.1 x y
def Excused (σ : Mach G) : Prop := ¬ σ.1.2.1.cts.Nodup ∨ σ.1.2.2.Clash ∨ σ.2.hit
def IsEnc (x : Vault G) : Prop := ∃ h ok, x = .sec (.enc h) ok
def Runs (P : β → Mach G → Prop) : Prog (Vault G) Vault.Reply β → Mach G → Prop
  | .ret b, σ => P b σ
  | .draw _ f, σ => ∀ b, Runs P (f b) σ
  | .ask x f, σ => (IsEnc x → σ.1.2.2.bad = false) ∧ ∀ y σ', Does k g x σ y σ' → ¬ Excused σ' → Runs P (f y) σ'
def Calm (σ : Mach G) : Prop := σ.1.2.2.bad = false ∧ σ.2.misplaced = false ∧ σ.2.misstep = false
def Sound : Prop := (∀ (G : Setup) (k : Kit G) (g : Fix'), k.Ok → ∃ Inv : Wires G → Mach G → Prop,
    (∀ pk x, Inv { pk := pk } ((.init, { seeds := x }, {}), {})) ∧ (∀ s σ, Inv s σ → Calm σ) ∧
    ∀ x s σ, Inv s σ → ¬ Excused σ → Runs k g (fun y σ' => Inv y.2 σ') (Wires.answer k x s) σ) → Kept
end MoulinHelped.Linking.Keep

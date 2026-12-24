-- Counterpart under static corruption: `MoulinHelped.Proof.LinkKeepRun`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkWatch
import MoulinHelped.Adaptive.Static.Proof.Packed.Base
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

abbrev Fix' := (z : Ora ⊕ Cell) → Two Ora.Ans Cell.Ans z
abbrev Low' (G : Setup) := Stand G × HiddenStore G × Log
variable (k : Kit G) (g : Fix')
def Moves (x : StepCall G) (z : Stand G) (y : x.Reply) (z' : Stand G) : Prop := (y, z') ∈ (fixed (fun o => g (.inl o)) (x.answer z)).support
def audits (y : Bytes) : Stream := g (.inr (.pub (.g (label "audit") y)))
/-- What a call of the safe does to the parts of the store that the invariant reads. -/
def Acts (s : HiddenStore G) : (x : SecretCall G) → x.Reply → HiddenStore G → Prop
  | .ask f, y, s' => s' = s ∧ ∀ p, f = .g (label "audit") p → HEq y (audits g p)
  | .hash x, y, s' => s' = s ∧ y = List.ofFn (n := 64) (g (.inr (.pub (.hash x))))
  | .source h, _, s' => s' = { s with owner := some h }
  | .nonce, y, s' => s' = s ∧ y.length = 64
  | .seed, y, s' => y = s.names.length ∧ s' = { s with names := s.names ++ [.inl s.names.length], namesOf := s.namesOf ++ [s.owner] }
  | .enc h, y, s' => y = none ∧ s' = s ∨ ∃ ct, ct.length = 1568 ∧ y = some (ct, s.kems.length) ∧ match h with
    | .inr _ => ∃ b, s' = { s with kems := s.kems ++ [.inr b] }
    | .inl h => ∃ o, s.owner = some o ∧ o ∉ s.down ∧ h ∉ s.down ∧
        s' = { s with kems := s.kems ++ [.inl s.cts.length], cts := s.cts ++ [(h, ct)], caps := s.caps ++ [(o, [])] }
  | .pair h ct n x y, r, s' => r = s.pairs.length ∧ match s.hiddenKem n with
    | none => ∃ b, s' = { s with pairs := s.pairs ++ [.inr b], pairsOf := s.pairsOf ++ [some h] }
    | some a => s' = if ∃ c, s.dec k h ct = .inl c ∧ c ∉ s.shownKems ∧ ((c, encode y), .inl a, encode x) ∈ s.edges then
        { s with pairs := s.pairs ++ [s.dec k h ct], pairsOf := s.pairsOf ++ [some h] }
      else { s with pairs := s.pairs ++ [.inl a], pairsOf := s.pairsOf ++ [some h], edges := s.edges ++ [((a, encode x), s.dec k h ct, encode y)] }
  | .run n y, r, s' => r = s.names.length ∧ match (s.pairs.getD n (.inr [])).getLeft?.filter (· ∉ s.shownPairs.map (·.1)) with
    | none => ∃ b, s' = { s with names := s.names ++ [.inr b], namesOf := s.namesOf ++ [s.pairsOf.getD n none] }
    | some c => let e := (s.made.lookup (c, encode y)).getD s.names.length
      s' = { s with names := s.names ++ [.inl e], namesOf := s.namesOf ++ [s.pairsOf.getD n none], made := s.made ++ [((c, encode y), e)] }
  | .tag n y, _, s' => s' = { s with tagged := s.tagged ++ (s.pairs.getD n (.inr [])).getLeft?.toList.map (·, encode y) }
  | .check n y _, r, s' => s' = s ∧ (r = true → ∀ c, s.pairs.getD n (.inr []) = .inl c → c ∉ s.shownPairs.map (·.1) → (c, encode y) ∈ s.tagged)
  | .fall h .., _, s' => ∃ P, s' = { s with down := s.down ++ [h], shownKems := s.shownKems ++ s.falling h, shownPairs := P } ∧
      ∀ c, c ∈ P.map (·.1) ↔ c ∈ s.shownPairs.map (·.1) ∨ c ∈ s.falling h ∧ c ∈ s.edges.map (·.1.1)
  | _, _, s' => s' = s
/-- The steps after the falls of the places P. -/
def dropAll (z : Stand G) (P : List (Party G)) : Stand G := P.foldl (fun z j => if z.May j then z.without j else z) z
def Goes : (x : Vault G) → Low' G → x.Reply → Low' G → Prop
  | .ora _, σ, _, σ' | .audit .., σ, _, σ' | .peek .., σ, _, σ' | .owed _, σ, _, σ' => σ' = σ
  | .count, σ, y, σ' => σ' = σ ∧ y = σ.1.w.runs.length
  | .look, σ, y, σ' => σ' = σ ∧ y = (σ.1.s.runs.map (·.log.head?.elim .other (·.1.step)), σ.1.s.stored.map fun y => (y.1, y.2.1))
  | .start j t, σ, y, σ' => σ'.2 = σ.2 ∧ Moves g (.move (.start j t)) σ.1 y σ'.1
  | .sign c ts msg, σ, y, σ' => σ'.2 = σ.2 ∧ Moves g (.move (.online (.sign c ts msg))) σ.1 y σ'.1
  | .step l r p, σ, y, σ' => σ'.2 = σ.2 ∧ l.runBelow.elim (fun e => ∃ named d v, Moves g (.reply e r { p with named := named } d v) σ.1 y σ'.1)
      fun e => if l.fast then ∃ v, Moves g (.fastNext e r v) σ.1 y σ'.1 else Moves g (.next e r p) σ.1 y σ'.1
  | .fastSign _ c ts msg, σ, y, σ' => σ'.2 = σ.2 ∧ ∃ v, Moves g (.fastSign c ts msg v) σ.1 y σ'.1
  | .abort l, σ, y, σ' => σ'.2 = σ.2 ∧ l.runBelow.elim (fun e => ∃ x, Moves g (.move (.abort e)) σ.1 x σ'.1 ∧ (y.isSome → x matches .disclosed ..))
      fun _ => σ'.1 = σ.1 ∧ y = none
  | .sec x _, σ, y, σ' => σ'.1 = σ.1 ∧ Acts k g σ.2.1 x y σ'.2.1 ∧ σ'.2.2 = σ.2.2.note k σ.2.1 x y
  | .fall h P .., σ, y, σ' => σ'.1 = dropAll σ.1 P ∧ Acts k g σ.2.1 (.fall h [] []) y.1 σ'.2.1 ∧ σ'.2.2 = σ.2.2
def Does (x : Vault G) (σ : Mach G) (y : x.Reply) (σ' : Mach G) : Prop :=
  Goes k g x σ.1 y σ'.1 ∧ σ'.2 = σ.2.note σ.1.1 σ.1.2.1 x y
def Excused (σ : Mach G) : Prop := ¬ σ.1.2.2.Fine σ.1.2.1 ∨ σ.1.2.2.Clash ∨ σ.2.hit
def IsEnc (x : Vault G) : Prop := ∃ h ok, x = .sec (.enc h) ok
def Runs (P : β → Mach G → Prop) : Prog (Vault G) Vault.Reply β → Mach G → Prop
  | .ret b, σ => P b σ
  | .draw _ f, σ => ∀ b, Runs P (f b) σ
  | .ask x f, σ => (IsEnc x → σ.1.2.2.bad = false) ∧ ∀ y σ', Does k g x σ y σ' → ¬ Excused σ' → Runs P (f y) σ'
def Calm (σ : Mach G) : Prop := σ.1.2.2.bad = false ∧ σ.2.misplaced = false ∧ σ.2.misstep = false
abbrev sh₀ (σ : Mach G) : HiddenStore G := σ.1.2.1
/-- The invariant is read on stores with no calls of the source, so that the names that a fall shows are those of its pair keys and its own. -/
def Sound : Prop := (∀ (G : Setup) (k : Kit G) (g : Fix'), k.Ok → ∃ Inv : Wires G → Mach G → Prop,
    (∀ pk x, Inv { pk := pk } ((.init, { seeds := x, pos := 0 }, {}), {})) ∧ (∀ s σ, Inv s σ → Calm σ) ∧
    ∀ x s σ, Inv s σ → (sh₀ σ).sources = [] → ¬ Excused σ → Runs k g (fun y σ' => Inv y.2 σ') (Wires.answer k x s) σ) → Kept
end MoulinHelped.Adaptive.OnBytes.Linking.Keep

import Nunatak.Engine.Keygen.Statement.Party
import Common.Tools.Prog
/-! # The rounds after the pair keys are formed

From the pair keys on, an honest party calls only the oracles and the records of its pair keys at the run's name, and it
reads its pair keys for nothing else. So its step with other pair keys `K` is its step with each record call renamed to the
key in `K` (`late`, `late_tail`). -/
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
namespace Nunatak.Engine.Keygen.Hybrids
open Classical Function Common Nunatak.Protocol
variable {G : FieldQ} {κ : Kem} {α α' β β' : Type}

/-- Passes the oracles on, asks each record under the key in `K` at the name `s`, and makes no other call. -/
def renCall (K : Party → Str32) (s : Str64) : (x : PCall G κ) → Prog (PCall G κ) PCall.Reply x.Reply
  | .oracle x => call (R := PCall.Reply) (.oracle x)
  | .seed p _ _ => call (R := PCall.Reply) (.seed p (K p) s)
  | .derive .. => pure 0
  | .keypair _ => pure (κ.keygen (Classical.arbitrary _)).1
  | .encaps _ ek => pure (κ.encaps ek (Classical.arbitrary _))
  | .decaps .. => pure 0
/-- The program `p'` is `p` with its calls renamed and its result mapped by `φ`. -/
def Par (K : Party → Str32) (s : Str64) (φ : α → α') (p : PProg G κ α) (p' : PProg G κ α') : Prop :=
  p'.run = Option.map φ <$> p.run.via (renCall K s)
/-- The party's state with the pair keys `K`. -/
abbrev rekey (st : PState G κ) (K : Party → Str32) : PState G κ := { st with keys := K }
/-- The state `st'` is `st` with the pair keys `K`, and the run's name is `s`. -/
def Alike (K : Party → Str32) (s : Str64) (st st' : PState G κ) : Prop := st' = rekey st K ∧ st.sid = s

/-- Each result of the program is a fixed point of `φ`. -/
def Ends (φ : α → α) (p : PProg G κ α) : Prop := p = φ <$> p
theorem Ends.pure {φ : α → α} {a : α} (h : a = φ a) : Ends φ (Pure.pure a : PProg G κ α) := by
  unfold Ends; rw [map_pure, ← h]
theorem Ends.fail {φ : α → α} : Ends φ (failure : PProg G κ α) := rfl
theorem Ends.seq {φ : β → β} {p : PProg G κ α} {f : α → PProg G κ β} (k : ∀ a, Ends φ (f a)) : Ends φ (p >>= f) := by
  unfold Ends at *; rw [map_bind]; exact congrArg _ (funext k)
theorem ends_take (st : PState G κ) (r : ℕ) (j : Party) (inbox : Outbox G κ) :
    Ends (fun x => (x.1, st.keep r j x.1)) (st.take r j inbox) := by
  unfold PState.take
  repeat' first
    | (with_reducible refine Ends.seq fun _ => ?_)
    | ((with_reducible refine Ends.pure ?_); rfl)
    | (with_reducible exact Ends.fail)
    | dsimp only
    | split

/-- A step's messages, and the state `st` with the stage, the bodies received and the share of the step's state. -/
def settle (st : PState G κ) (o : Outbox G κ × PState G κ) : Outbox G κ × PState G κ :=
  (o.1, { st with stage := o.2.stage, got := o.2.got, kept := o.2.kept })
/-- The end of round 2, once the run's name and the pair keys are in the state: the dealing and `E₁`'s proof. -/
def tail₂ (st : PState G κ) : PProg G κ (Outbox G κ × PState G κ) :=
  if st.role = 0 then do
    let xA ← st.digits 0
    let xB ← st.digits 1
    let o₁ ← st.dealtOne
    let o₂ := dealtTwo xA xB o₁
    let (lv, g) ← st.prove 0 (u₀ xA) (negDealt o₁) (v₀ xB) (negDealt o₂) 0 (.inl o₂)
    pure (← st.sendWith 2 [(st.roles 1, .digests g), (st.roles 2, .dealt o₂ lv)], st)
  else if st.role = 1 then do
    let o₁ ← st.dealtOne
    let xC ← st.digits 2
    let sA ← st.seedPiece 0
    let d₁ := dOf o₁ xC sA
    let δ₁ ← st.held 0 o₁
    let (lv, g) ← st.prove 1 (uOf o₁) (negPiece sA) (vOf xC) (negPiece d₁) δ₁ (.inr d₁)
    pure (← st.sendWith 2 [(st.roles 0, .digests g), (st.roles 2, .signer δ₁ d₁ lv)], st)
  else pure (fun _ => none, st)

namespace Par
variable {K : Party → Str32} {s : Str64} {φ : α → α'} {ψ : β → β'}
theorem pure {a : α} {a' : α'} (h : a' = φ a) : Par K s φ (Pure.pure a : PProg G κ α) (Pure.pure a') := by subst h; rfl
theorem fail : Par K s φ (failure : PProg G κ α) failure := rfl
theorem bind {p : PProg G κ α} {p' : PProg G κ α'} {f : α → PProg G κ β} {f' : α' → PProg G κ β'} (h : Par K s φ p p')
    (k : ∀ a, Par K s ψ (f a) (f' (φ a))) : Par K s ψ (p >>= f) (p' >>= f') := by
  unfold Par at *
  simp only [OptionT.run_bind, Option.elimM, h, via_bind, bind_map_left, map_bind]
  congr 1; funext o
  cases o with
  | none => rfl
  | some a => exact k a
theorem seq {p p' : PProg G κ α} {f : α → PProg G κ β} {f' : α → PProg G κ β'} (h : Par K s id p p')
    (k : ∀ a, Par K s ψ (f a) (f' a)) : Par K s ψ (p >>= f) (p' >>= f') := bind h k
theorem pure_seq {a : α} {a' : α'} {f : α → PProg G κ β} {f' : α' → PProg G κ β'} (k : Par K s ψ (f a) (f' a')) :
    Par K s ψ (Pure.pure a >>= f) (Pure.pure a' >>= f') := by rwa [pure_bind, pure_bind]
theorem fail_seq {f : α → PProg G κ β} {f' : α' → PProg G κ β'} : Par K s ψ (failure >>= f) (failure >>= f') := fail
theorem map {p p' : PProg G κ α} {f : α → β} (h : Par K s id p p') : Par K s id (f <$> p) (f <$> p') := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact seq h fun _ => pure rfl
theorem ask (x : Call G κ) : Par K s id (ask x) (ask x) := rfl
theorem need (b : Prop) : Par K s id (need b : PProg G κ Unit) (need b) := by
  unfold Keygen.need; split
  exacts [pure rfl, fail]
theorem mapM {f f' : α → PProg G κ β} (l : List α) (h : ∀ a, Par K s id (f a) (f' a)) : Par K s id (l.mapM f) (l.mapM f') := by
  induction l with
  | nil => exact pure rfl
  | cons a l ih => simp only [List.mapM_cons]; exact seq (h a) fun _ => seq ih fun _ => pure rfl
variable {st st' : PState G κ}
theorem valuesAt (h : Alike K s st st') (p : Party) : Par K s id (st.valuesAt p) (st'.valuesAt p) := by
  obtain ⟨rfl, rfl⟩ := h; rfl
theorem body (h : Alike K s st st') (r : ℕ) (j : Party) : Par K s id (st.body r j) (st'.body r j) := by
  obtain ⟨rfl, rfl⟩ := h
  unfold PState.body; dsimp only; split
  exacts [pure rfl, fail]
theorem expect (h : Alike K s st st') (inbox : Outbox G κ) (l : List Party) :
    Par K s id (st.expect inbox l) (st'.expect inbox l) := by
  obtain ⟨rfl, rfl⟩ := h; exact need _
theorem values (h : Alike K s st st') (L : Piece) :
    Par K s id (st.values L) (st'.values L) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.values
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | ((with_reducible apply valuesAt); exact ⟨rfl, hs⟩)
theorem digits (h : Alike K s st st') (L : Piece) :
    Par K s id (st.digits L) (st'.digits L) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.digits
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | ((with_reducible apply values); exact ⟨rfl, hs⟩)
theorem dealtOne (h : Alike K s st st') :
    Par K s id (st.dealtOne) (st'.dealtOne) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.dealtOne
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | ((with_reducible apply values); exact ⟨rfl, hs⟩)
theorem seedPiece (h : Alike K s st st') (L : Piece) :
    Par K s id (st.seedPiece L) (st'.seedPiece L) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.seedPiece
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | ((with_reducible apply values); exact ⟨rfl, hs⟩)
theorem dealtTwoAtD (h : Alike K s st st') :
    Par K s id (st.dealtTwoAtD) (st'.dealtTwoAtD) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.dealtTwoAtD
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | ((with_reducible apply digits); exact ⟨rfl, hs⟩)
    | ((with_reducible apply dealtOne); exact ⟨rfl, hs⟩)
theorem dealtTwoAtE₂ (h : Alike K s st st') :
    Par K s id (st.dealtTwoAtE₂) (st'.dealtTwoAtE₂) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.dealtTwoAtE₂
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | (with_reducible exact fail)
    | ((with_reducible apply body); exact ⟨rfl, hs⟩)
    | split
theorem held (h : Alike K s st st') (L : Piece) (o : Dealt) :
    Par K s id (st.held L o) (st'.held L o) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.held
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible apply values); exact ⟨rfl, hs⟩)
    | exact ask _
theorem dOneAtE₂ (h : Alike K s st st') :
    Par K s id (st.dOneAtE₂) (st'.dOneAtE₂) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.dOneAtE₂
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | (with_reducible exact fail)
    | ((with_reducible apply body); exact ⟨rfl, hs⟩)
    | split
theorem dTwoAtE₁ (h : Alike K s st st') :
    Par K s id (st.dTwoAtE₁) (st'.dTwoAtE₁) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.dTwoAtE₁
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | (with_reducible exact fail)
    | ((with_reducible apply body); exact ⟨rfl, hs⟩)
    | split
theorem dOneAtE₁ (h : Alike K s st st') :
    Par K s id (st.dOneAtE₁) (st'.dOneAtE₁) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.dOneAtE₁
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | ((with_reducible apply dealtOne); exact ⟨rfl, hs⟩)
    | ((with_reducible apply digits); exact ⟨rfl, hs⟩)
    | ((with_reducible apply seedPiece); exact ⟨rfl, hs⟩)
theorem dTwoAtE₂ (h : Alike K s st st') :
    Par K s id (st.dTwoAtE₂) (st'.dTwoAtE₂) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.dTwoAtE₂
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | ((with_reducible apply dealtTwoAtE₂); exact ⟨rfl, hs⟩)
    | ((with_reducible apply digits); exact ⟨rfl, hs⟩)
    | ((with_reducible apply seedPiece); exact ⟨rfl, hs⟩)
theorem pieceCAt (h : Alike K s st st') :
    Par K s id (st.pieceCAt) (st'.pieceCAt) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.pieceCAt
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | ((with_reducible apply dOneAtE₁); exact ⟨rfl, hs⟩)
    | ((with_reducible apply dTwoAtE₁); exact ⟨rfl, hs⟩)
    | ((with_reducible apply dOneAtE₂); exact ⟨rfl, hs⟩)
    | ((with_reducible apply dTwoAtE₂); exact ⟨rfl, hs⟩)
    | ((with_reducible apply digits); exact ⟨rfl, hs⟩)
    | split
theorem piece (h : Alike K s st st') (p : Party) :
    Par K s id (st.piece p) (st'.piece p) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.piece
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | ((with_reducible apply pieceCAt); exact ⟨rfl, hs⟩)
    | ((with_reducible apply seedPiece); exact ⟨rfl, hs⟩)
    | split
theorem saltOf (h : Alike K s st st') (p : Fin 3) (δ : Str64) :
    Par K s id (st.saltOf p δ) (st'.saltOf p δ) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.saltOf
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | ((with_reducible apply values); exact ⟨rfl, hs⟩)
    | split
    | exact ask _
theorem streamOf (h : Alike K s st st') (p : Fin 3) :
    Par K s id (st.streamOf p) (st'.streamOf p) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.streamOf
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | ((with_reducible apply values); exact ⟨rfl, hs⟩)
theorem pvOf (h : Alike K s st st') (p : Fin 3) :
    Par K s id (st.pvOf p) (st'.pvOf p) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.pvOf
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | ((with_reducible apply values); exact ⟨rfl, hs⟩)
theorem coinsOf (h : Alike K s st st') (g : Fin 6 → Str64) :
    Par K s id (st.coinsOf g) (st'.coinsOf g) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.coinsOf
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | split
    | exact ask _
theorem prove (h : Alike K s st st') (p : Fin 3) (u l₁ v l₂ : ℕ → Fq) (δ : Str64) (stmt : Dealt ⊕ ModPair) :
    Par K s id (st.prove p u l₁ v l₂ δ stmt) (st'.prove p u l₁ v l₂ δ stmt) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.prove
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | ((with_reducible apply saltOf); exact ⟨rfl, hs⟩)
    | ((with_reducible apply streamOf); exact ⟨rfl, hs⟩)
    | ((with_reducible apply pvOf); exact ⟨rfl, hs⟩)
    | split
    | exact ask _
theorem final₁ (h : Alike K s st st') (p : Fin 3) (u l₁ : ℕ → Fq) (g : Fin 6 → Str64) :
    Par K s id (st.final₁ p u l₁ g) (st'.final₁ p u l₁ g) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.final₁
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | ((with_reducible apply coinsOf); exact ⟨rfl, hs⟩)
    | ((with_reducible apply streamOf); exact ⟨rfl, hs⟩)
    | split
theorem digestsOf (h : Alike K s st st') (p : Fin 3) (δ : Str64) (stmt : Dealt ⊕ ModPair) (lv : Levels G) :
    Par K s id (st.digestsOf p δ stmt lv) (st'.digestsOf p δ stmt lv) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.digestsOf
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | ((with_reducible apply saltOf); exact ⟨rfl, hs⟩)
    | exact ask _
theorem final₂ (h : Alike K s st st') (p : Fin 3) (v l₂ : ℕ → Fq) (δ : Str64) (stmt : Dealt ⊕ ModPair) (lv : Levels G) :
    Par K s id (st.final₂ p v l₂ δ stmt lv) (st'.final₂ p v l₂ δ stmt lv) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.final₂
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | ((with_reducible apply digestsOf); exact ⟨rfl, hs⟩)
    | ((with_reducible apply coinsOf); exact ⟨rfl, hs⟩)
    | ((with_reducible apply pvOf); exact ⟨rfl, hs⟩)
    | split
theorem delta (h : Alike K s st st') (r : Role) :
    Par K s id (st.delta r) (st'.delta r) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.delta
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine pure_seq ?_)
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | (with_reducible exact fail)
    | ((with_reducible apply held); exact ⟨rfl, hs⟩)
    | ((with_reducible apply dealtOne); exact ⟨rfl, hs⟩)
    | ((with_reducible apply dealtTwoAtD); exact ⟨rfl, hs⟩)
    | ((with_reducible apply dealtTwoAtE₂); exact ⟨rfl, hs⟩)
    | ((with_reducible apply body); exact ⟨rfl, hs⟩)
    | split
theorem dealerFinal₁ (h : Alike K s st st') :
    Par K s id (st.dealerFinal₁) (st'.dealerFinal₁) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.dealerFinal₁
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | (with_reducible exact fail)
    | ((with_reducible apply body); exact ⟨rfl, hs⟩)
    | ((with_reducible apply dealtOne); exact ⟨rfl, hs⟩)
    | ((with_reducible apply seedPiece); exact ⟨rfl, hs⟩)
    | ((with_reducible apply final₁); exact ⟨rfl, hs⟩)
    | split
theorem dealerFinal₂ (h : Alike K s st st') :
    Par K s id (st.dealerFinal₂) (st'.dealerFinal₂) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.dealerFinal₂
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | (with_reducible exact fail)
    | ((with_reducible apply body); exact ⟨rfl, hs⟩)
    | ((with_reducible apply dealtTwoAtD); exact ⟨rfl, hs⟩)
    | ((with_reducible apply seedPiece); exact ⟨rfl, hs⟩)
    | ((with_reducible apply final₁); exact ⟨rfl, hs⟩)
    | split
theorem firstFinal₀ (h : Alike K s st st') :
    Par K s id (st.firstFinal₀) (st'.firstFinal₀) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.firstFinal₀
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | (with_reducible exact fail)
    | ((with_reducible apply body); exact ⟨rfl, hs⟩)
    | ((with_reducible apply dealtOne); exact ⟨rfl, hs⟩)
    | ((with_reducible apply digits); exact ⟨rfl, hs⟩)
    | ((with_reducible apply final₁); exact ⟨rfl, hs⟩)
    | split
theorem firstFinal₂ (h : Alike K s st st') :
    Par K s id (st.firstFinal₂) (st'.firstFinal₂) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.firstFinal₂
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | (with_reducible exact fail)
    | ((with_reducible apply body); exact ⟨rfl, hs⟩)
    | ((with_reducible apply digits); exact ⟨rfl, hs⟩)
    | ((with_reducible apply final₂); exact ⟨rfl, hs⟩)
    | split
theorem secondFinal₀ (h : Alike K s st st') :
    Par K s id (st.secondFinal₀) (st'.secondFinal₀) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.secondFinal₀
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | (with_reducible exact fail)
    | ((with_reducible apply body); exact ⟨rfl, hs⟩)
    | ((with_reducible apply digits); exact ⟨rfl, hs⟩)
    | ((with_reducible apply final₂); exact ⟨rfl, hs⟩)
    | split
theorem secondFinal₁ (h : Alike K s st st') :
    Par K s id (st.secondFinal₁) (st'.secondFinal₁) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.secondFinal₁
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | (with_reducible exact fail)
    | ((with_reducible apply body); exact ⟨rfl, hs⟩)
    | ((with_reducible apply digits); exact ⟨rfl, hs⟩)
    | ((with_reducible apply final₂); exact ⟨rfl, hs⟩)
    | split
theorem myDigests (h : Alike K s st st') (p : Fin 3) :
    Par K s id (st.myDigests p) (st'.myDigests p) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.myDigests
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | (with_reducible exact fail)
    | ((with_reducible apply body); exact ⟨rfl, hs⟩)
    | ((with_reducible apply digestsOf); exact ⟨rfl, hs⟩)
    | split
theorem headsTo (h : Alike K s st st') (r : ℕ) (j : Party) :
    Par K s id (st.headsTo r j) (st'.headsTo r j) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.headsTo
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine pure_seq ?_)
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | (with_reducible refine map ?_)
    | ((with_reducible apply delta); exact ⟨rfl, hs⟩)
    | ((with_reducible apply myDigests); exact ⟨rfl, hs⟩)
    | split
theorem sendWith (h : Alike K s st st') (r : ℕ) (ms : List (Party × Body G)) :
    Par K s id (st.sendWith r ms) (st'.sendWith r ms) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.sendWith
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | (with_reducible refine mapM _ fun _ => ?_)
    | ((with_reducible apply headsTo); exact ⟨rfl, hs⟩)
theorem rhoPiece (h : Alike K s st st') (ext : Over) (p : Party) :
    Par K s id (st.rhoPiece ext p) (st'.rhoPiece ext p) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.rhoPiece
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | ((with_reducible apply valuesAt); exact ⟨rfl, hs⟩)
    | split
theorem tPiece (h : Alike K s st st') (ext : Over) (A : Mat) (p : Party) :
    Par K s id (st.tPiece ext A p) (st'.tPiece ext A p) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.tPiece
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | ((with_reducible apply piece); exact ⟨rfl, hs⟩)
    | split
theorem rhoOpening (h : Alike K s st st') (ext : Over) (j : Party) :
    Par K s id (st.rhoOpening ext j) (st'.rhoOpening ext j) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.rhoOpening
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | ((with_reducible apply rhoPiece); exact ⟨rfl, hs⟩)
    | ((with_reducible apply valuesAt); exact ⟨rfl, hs⟩)
    | split
    | exact ask _
theorem tOpening (h : Alike K s st st') (ext : Over) (A : Mat) (j : Party) :
    Par K s id (st.tOpening ext A j) (st'.tOpening ext A j) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.tOpening
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | (with_reducible refine map ?_)
    | ((with_reducible apply tPiece); exact ⟨rfl, hs⟩)
    | ((with_reducible apply valuesAt); exact ⟨rfl, hs⟩)
    | split
    | exact ask _
theorem takeRho (h : Alike K s st st') (ext : Over) (v w : Rho) :
    Par K s id (st.takeRho ext v w) (st'.takeRho ext v w) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.takeRho
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | (with_reducible exact need _)
    | ((with_reducible apply rhoPiece); exact ⟨rfl, hs⟩)
    | ((with_reducible apply valuesAt); exact ⟨rfl, hs⟩)
    | exact ask _
theorem takeT (h : Alike K s st st') (ext : Over) (A : Mat) (v w : Vec 6 Fq ⊕ Str32) :
    Par K s id (st.takeT ext A v w) (st'.takeT ext A v w) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.takeT
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | (with_reducible exact fail)
    | (with_reducible exact need _)
    | ((with_reducible apply tPiece); exact ⟨rfl, hs⟩)
    | ((with_reducible apply valuesAt); exact ⟨rfl, hs⟩)
    | split
    | exact ask _
theorem rhoReceived (h : Alike K s st st') :
    Par K s id (st.rhoReceived) (st'.rhoReceived) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.rhoReceived
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | (with_reducible exact fail)
    | ((with_reducible apply body); exact ⟨rfl, hs⟩)
    | split
theorem tReceived (h : Alike K s st st') :
    Par K s id (st.tReceived) (st'.tReceived) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.tReceived
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | (with_reducible exact fail)
    | ((with_reducible apply body); exact ⟨rfl, hs⟩)
    | split
theorem rhoNow (h : Alike K s st st') (ext : Over) :
    Par K s id (st.rhoNow ext) (st'.rhoNow ext) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.rhoNow
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible apply rhoReceived); exact ⟨rfl, hs⟩)
    | ((with_reducible apply takeRho); exact ⟨rfl, hs⟩)
    | split
theorem echoTo (h : Alike K s st st') (ρ : Rho) (t : Vec 6 Fq) (i j : Party) :
    Par K s id (st.echoTo ρ t i j) (st'.echoTo ρ t i j) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.echoTo
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible apply valuesAt); exact ⟨rfl, hs⟩)
    | ((with_reducible apply piece); exact ⟨rfl, hs⟩)
    | exact ask _
theorem pieceHashOf (h : Alike K s st st') (j : Party) :
    Par K s id (st.pieceHashOf j) (st'.pieceHashOf j) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.pieceHashOf
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible apply valuesAt); exact ⟨rfl, hs⟩)
    | ((with_reducible apply piece); exact ⟨rfl, hs⟩)
    | exact ask _
theorem take₀ (h : Alike K s st st') (r : ℕ) (j : Party) (inbox : Outbox G κ) :
    Par K s (fun x => (x.1, st'.keep r j x.1)) (st.take r j inbox) (st'.take r j inbox) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.take
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine pure_seq ?_)
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | (with_reducible exact fail)
    | (with_reducible exact need _)
    | (with_reducible refine map ?_)
    | ((with_reducible apply delta); exact ⟨rfl, hs⟩)
    | ((with_reducible apply myDigests); exact ⟨rfl, hs⟩)
    | split
theorem take {r : ℕ} {j : Party} {inbox : Outbox G κ} {f : Body G × PState G κ → PProg G κ β}
    {f' : Body G × PState G κ → PProg G κ β'} (h : Alike K s st st')
    (k : ∀ b g, Par K s ψ (f (b, { st with got := g })) (f' (b, { st' with got := g }))) :
    Par K s ψ (st.take r j inbox >>= f) (st'.take r j inbox >>= f') := by
  rw [ends_take st r j inbox, bind_map_left]
  refine bind (take₀ h r j inbox) fun a => ?_
  obtain ⟨rfl, -⟩ := h
  exact k _ _
theorem takes {r : ℕ} {inbox : Outbox G κ} {f : PState G κ → PProg G κ β} {f' : PState G κ → PProg G κ β'} (l : List Party)
    (h : Alike K s st st') (k : ∀ g, Par K s ψ (f { st with got := g }) (f' { st' with got := g })) :
    Par K s ψ (l.foldlM (fun st j => do Pure.pure (← st.take r j inbox).2) st >>= f)
      (l.foldlM (fun st j => do Pure.pure (← st.take r j inbox).2) st' >>= f') := by
  induction l generalizing st st' with
  | nil =>
    obtain ⟨rfl, -⟩ := h
    exact pure_seq (k st.got)
  | cons j l ih =>
    simp only [List.foldlM_cons, bind_assoc, pure_bind]
    refine take h fun b g => ih ?_ k
    obtain ⟨rfl, hs⟩ := h
    exact ⟨rfl, hs⟩
theorem round₃ (h : Alike K s st st') (inbox : Outbox G κ) :
    Par K s (settle st') (st.round₃ inbox) (st'.round₃ inbox) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.round₃
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | ((with_reducible refine take ?_ fun _ _ => ?_); exact ⟨rfl, hs⟩)
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | ((with_reducible apply expect); exact ⟨rfl, hs⟩)
    | ((with_reducible apply dealerFinal₁); exact ⟨rfl, hs⟩)
    | ((with_reducible apply firstFinal₀); exact ⟨rfl, hs⟩)
    | ((with_reducible apply secondFinal₀); exact ⟨rfl, hs⟩)
    | ((with_reducible apply secondFinal₁); exact ⟨rfl, hs⟩)
    | ((with_reducible apply dealtTwoAtE₂); exact ⟨rfl, hs⟩)
    | ((with_reducible apply digits); exact ⟨rfl, hs⟩)
    | ((with_reducible apply seedPiece); exact ⟨rfl, hs⟩)
    | ((with_reducible apply held); exact ⟨rfl, hs⟩)
    | ((with_reducible apply prove); exact ⟨rfl, hs⟩)
    | ((with_reducible apply sendWith); exact ⟨rfl, hs⟩)
    | split
theorem round₄ (h : Alike K s st st') (inbox : Outbox G κ) :
    Par K s (settle st') (st.round₄ inbox) (st'.round₄ inbox) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.round₄
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine pure_seq ?_)
    | ((with_reducible refine take ?_ fun _ _ => ?_); exact ⟨rfl, hs⟩)
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | (with_reducible exact fail)
    | (with_reducible exact need _)
    | ((with_reducible apply expect); exact ⟨rfl, hs⟩)
    | ((with_reducible apply dealerFinal₁); exact ⟨rfl, hs⟩)
    | ((with_reducible apply dealerFinal₂); exact ⟨rfl, hs⟩)
    | ((with_reducible apply firstFinal₀); exact ⟨rfl, hs⟩)
    | ((with_reducible apply firstFinal₂); exact ⟨rfl, hs⟩)
    | ((with_reducible apply secondFinal₀); exact ⟨rfl, hs⟩)
    | ((with_reducible apply secondFinal₁); exact ⟨rfl, hs⟩)
    | ((with_reducible apply sendWith); exact ⟨rfl, hs⟩)
    | split
theorem round₅ (h : Alike K s st st') (ext : Over) (inbox : Outbox G κ) :
    Par K s (settle st') (st.round₅ ext inbox) (st'.round₅ ext inbox) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.round₅
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine pure_seq ?_)
    | (with_reducible exact fail_seq)
    | ((with_reducible refine take ?_ fun _ _ => ?_); exact ⟨rfl, hs⟩)
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | (with_reducible exact fail)
    | (with_reducible exact need _)
    | (with_reducible refine mapM _ fun _ => ?_)
    | ((with_reducible apply expect); exact ⟨rfl, hs⟩)
    | ((with_reducible apply dealerFinal₂); exact ⟨rfl, hs⟩)
    | ((with_reducible apply firstFinal₂); exact ⟨rfl, hs⟩)
    | ((with_reducible apply rhoOpening); exact ⟨rfl, hs⟩)
    | ((with_reducible apply sendWith); exact ⟨rfl, hs⟩)
    | split
theorem round₆ (h : Alike K s st st') (ext : Over) (A : Rho → Mat) (inbox : Outbox G κ) :
    Par K s (settle st') (st.round₆ ext A inbox) (st'.round₆ ext A inbox) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.round₆
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | ((with_reducible refine take ?_ fun _ _ => ?_); exact ⟨rfl, hs⟩)
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | (with_reducible refine mapM _ fun _ => ?_)
    | ((with_reducible apply expect); exact ⟨rfl, hs⟩)
    | ((with_reducible apply rhoNow); exact ⟨rfl, hs⟩)
    | ((with_reducible apply rhoOpening); exact ⟨rfl, hs⟩)
    | ((with_reducible apply tOpening); exact ⟨rfl, hs⟩)
    | ((with_reducible apply sendWith); exact ⟨rfl, hs⟩)
    | split
theorem round₇ (h : Alike K s st st') (ext : Over) (A : Rho → Mat) (inbox : Outbox G κ) :
    Par K s (settle st') (st.round₇ ext A inbox) (st'.round₇ ext A inbox) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.round₇
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | ((with_reducible refine take ?_ fun _ _ => ?_); exact ⟨rfl, hs⟩)
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | (with_reducible refine mapM _ fun _ => ?_)
    | ((with_reducible apply expect); exact ⟨rfl, hs⟩)
    | ((with_reducible apply rhoNow); exact ⟨rfl, hs⟩)
    | ((with_reducible apply tOpening); exact ⟨rfl, hs⟩)
    | ((with_reducible apply sendWith); exact ⟨rfl, hs⟩)
    | split
theorem round₈ (h : Alike K s st st') (ext : Over) (A : Rho → Mat) (inbox : Outbox G κ) :
    Par K s (settle st') (st.round₈ ext A inbox) (st'.round₈ ext A inbox) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.round₈
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | ((with_reducible refine takes _ ?_ fun _ => ?_); exact ⟨rfl, hs⟩)
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | (with_reducible refine mapM _ fun _ => ?_)
    | ((with_reducible apply expect); exact ⟨rfl, hs⟩)
    | ((with_reducible apply rhoNow); exact ⟨rfl, hs⟩)
    | ((with_reducible apply tReceived); exact ⟨rfl, hs⟩)
    | ((with_reducible apply takeT); exact ⟨rfl, hs⟩)
    | ((with_reducible apply echoTo); exact ⟨rfl, hs⟩)
    | ((with_reducible apply pieceHashOf); exact ⟨rfl, hs⟩)
    | ((with_reducible apply sendWith); exact ⟨rfl, hs⟩)
    | split
theorem last (h : Alike K s st st') (ext : Over) (A : Rho → Mat) (inbox : Outbox G κ) :
    Par K s (settle st') (st.last ext A inbox) (st'.last ext A inbox) := by
  obtain ⟨rfl, hs⟩ := h
  unfold PState.last
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | ((with_reducible refine takes _ ?_ fun _ => ?_); exact ⟨rfl, hs⟩)
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | (with_reducible exact fail)
    | (with_reducible exact need _)
    | ((with_reducible apply expect); exact ⟨rfl, hs⟩)
    | ((with_reducible apply rhoNow); exact ⟨rfl, hs⟩)
    | ((with_reducible apply tReceived); exact ⟨rfl, hs⟩)
    | ((with_reducible apply takeT); exact ⟨rfl, hs⟩)
    | ((with_reducible apply echoTo); exact ⟨rfl, hs⟩)
    | ((with_reducible apply body); exact ⟨rfl, hs⟩)
    | ((with_reducible apply piece); exact ⟨rfl, hs⟩)
    | split
theorem tail (h : Alike K s st st') : Par K s (settle st') (tail₂ st) (tail₂ st') := by
  obtain ⟨rfl, hs⟩ := h
  unfold tail₂
  repeat' first
    | dsimp +instances only [PState.role, PState.lacker, PState.letter, PState.others]
    | (with_reducible refine seq ?_ fun _ => ?_)
    | ((with_reducible refine pure ?_); rfl)
    | ((with_reducible apply digits); exact ⟨rfl, hs⟩)
    | ((with_reducible apply dealtOne); exact ⟨rfl, hs⟩)
    | ((with_reducible apply seedPiece); exact ⟨rfl, hs⟩)
    | ((with_reducible apply held); exact ⟨rfl, hs⟩)
    | ((with_reducible apply prove); exact ⟨rfl, hs⟩)
    | ((with_reducible apply sendWith); exact ⟨rfl, hs⟩)
    | split
theorem step (h : Alike K s st st') (h3 : 3 ≤ st.stage) (ext : Over) (A : Rho → Mat) (inbox : Outbox G κ) :
    Par K s (settle st') (st.step ext A inbox) (st'.step ext A inbox) := by
  have e : st'.stage = st.stage := by rw [h.1]
  unfold PState.step
  rw [e]
  split
  iterate 3 omega
  exacts [round₃ h _, round₄ h _, round₅ h _ _, round₆ h _ _ _, round₇ h _ _ _, round₈ h _ _ _, last h _ _ _, fail]
end Par

/-- A step from round 3 on, with any pair keys. -/
theorem late (st : PState G κ) (h3 : 3 ≤ st.stage) (K : Party → Str32) (ext : Over) (A : Rho → Mat) (inbox : Outbox G κ) :
    ((rekey st K).step ext A inbox).run =
      Option.map (settle (rekey st K)) <$> (st.step ext A inbox).run.via (renCall K st.sid) :=
  Par.step ⟨rfl, rfl⟩ h3 ext A inbox
/-- The end of round 2, with any pair keys. -/
theorem late_tail (st : PState G κ) (K : Party → Str32) :
    (tail₂ (rekey st K)).run = Option.map (settle (rekey st K)) <$> (tail₂ st).run.via (renCall K st.sid) :=
  Par.tail ⟨rfl, rfl⟩
end Nunatak.Engine.Keygen.Hybrids

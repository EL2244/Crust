import RobustTables.Statement.Coded.Sworn.Game
import RobustTables.Proof.Sworn.Defs

/-! # Accounts on finite data: the steps of the proof -/
noncomputable section
namespace RobustTables.Coded
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Checks Accounting holding only veil Mask)
open Adaptive.Records (Scheme)

/-! ## General tools -/
/-- Each result on a path that can occur meets `P`. -/
def Yields {Z α : Type} {V : Z → Type} (P : α → Prop) : Prog Z V α → Prop
  | .ret a => P a | .draw l k => ∀ b ∈ l.support, Yields P (k b) | .ask _ k => ∀ v, Yields P (k v)
/-- A private table on a finite domain may be drawn whole. -/
def Eager : Prop := ∀ (Q S α : Type) (R : Q → Type) (U : S → Type) [Fintype S] [∀ s, Fintype (U s)] [∀ s, Nonempty (U s)] (P : Prog (Q ⊕ S) (Two R U) α),
  (aside (fun s => unif (U s)) P).Same (sample (unif ((s : S) → U s)) >>= fun T => P.via fun | .inl z => call z | .inr s => pure (T s))
/-- One-to-one names for the points of a private table change nothing. -/
def Renames : Prop := ∀ (Q Z Z' α : Type) (R : Q → Type) (V : Z → Type) (V' : Z' → Type) (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (e : Z' → Z)
  (m : (z : Z') → V (e z) → V' z), Injective e → (∀ z, (ν (e z)).map (m z) = ν' z) → ∀ P : Prog (Q ⊕ Z') (Two R V') α,
  (aside ν' P).Same (aside ν (P.via fun | .inl z => call (R := Two R V) (.inl z) | .inr z => m z <$> call (R := Two R V) (.inr (e z))))
/-- The same for random oracles beside the service for signatures. -/
def RenamesBeside : Prop := ∀ (Z Z' : Type) (V : Z → Type) (V' : Z' → Type) (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (e : Z' → Z)
  (m : (z : Z') → V (e z) → V' z), Injective e → (∀ z, (ν (e z)).map (m z) = ν' z) → ∀ (Γ : Scheme) (n : ℕ) (logs : Prop) (α : Type)
  (P : Prog (Z' ⊕ Γ.Call n) (Two V' (Scheme.Call.Reply Γ n)) α),
  (Γ.beside n logs (Env.random ν')).law P = (Γ.beside n logs (Env.random ν)).law (P.via fun
    | .inl z => m z <$> call (R := Two V (Scheme.Call.Reply Γ n)) (.inl (e z)) | .inr y => call (R := Two V (Scheme.Call.Reply Γ n)) (.inr y))
/-- Programs with one law under each host have the same counts of calls. -/
def SameCalls : Prop := ∀ (Q α : Type) (R : Q → Type) (o : Q → Bool) (P P' : Prog Q R α) (n : ℕ), (∀ x, Nonempty (R x)) → P.Same P' → Law.Calls o P n → Law.Calls o P' n
/-- Two hosts that agree call by call on a common view of their states agree along a run. -/
def Follows : Prop := ∀ (Q Z σ σ' τ α : Type) (R : Q → Type) (V : Z → Type) (h : (x : Q) → σ → Prog Z V (R x × σ)) (h' : (x : Q) → σ' → Prog Z V (R x × σ'))
  (φ : σ → τ) (φ' : σ' → τ) (I : σ → Prop),
  (∀ x s s', I s → φ s = φ' s' → ((fun r => (r.1, φ r.2)) <$> h x s).Same ((fun r => (r.1, φ' r.2)) <$> h' x s') ∧ Yields (fun r => I r.2) (h x s)) →
  ∀ (A : Prog Q R α) s s', I s → φ s = φ' s' → ((fun r => (r.1, φ r.2)) <$> A.serve h s).Same ((fun r => (r.1, φ' r.2)) <$> A.serve h' s')
/-- A bind may use what the first part yields. -/
def YieldsRight : Prop := ∀ (Z α β : Type) (V : Z → Type) (P : α → Prop) (x : Prog Z V α) (f f' : α → Prog Z V β), Yields P x → (∀ a, P a → (f a).Same (f' a)) →
  (x >>= f).Same (x >>= f')

/-! ## Messages of honest provers -/
/-- No list of the part ends in zero or has more than `n` entries. -/
def Part.Short {G : Checks} (n : ℕ) (e : Part G) : Prop := ∀ c, trim (e c) = e c ∧ (e c).length ≤ n
def Talk.Short {G : Checks} (n : ℕ) (t : Talk G) : Prop := ∀ y ∈ t, y.1.Short n
/-- At most `n` inputs, and block counts up to 8. -/
def Small {G : Checks} {W : G.Rg → Type} (n : ℕ) (S : Sheets G W) : Prop := ∀ c, (S c).inner.length ≤ n ∧ ∀ b ∈ (S c).blocks, b ≤ 8
/-- A short message is read back, and the honest and the simulated message on lists are those on functions. -/
def Talks : Prop := (∀ (G : Checks) (n : ℕ) (t : Talk G), t.Short n → Talk.write n t.read = t) ∧
  (∀ (G : Checks) (W : G.Rg → Type) (pt : ∀ c, G.η c → W c → G.K c) (S : Sheets G W) (Q Dg : Type) (R : Q → Type)
    (hash : ℕ → Dg → G.Part → Prog Q R (Dg × G.Coins)) (h : G.Hand) (st : Dg) (n : ℕ), 16 ≤ n → Small n S →
    let x := prove S (fun r g e => hash r g e.mark) (fun c => (pt c (h c).1, (h c).2)) st
    Checks.prove (S.read pt) hash h st = Option.map Talk.read <$> x ∧ Yields (fun r => ∀ t ∈ r, t.Short n) x) ∧
  ∀ (H : Type) [Fintype H] (f : ℕ) (G : Accounting H f) (W : G.Rg → Type) (pt : ∀ c, G.η c → W c → G.K c) (S : Sheets G.toChecks W) (Q : Type) (R : Q → Type)
    (hash : ℕ → G.Dg → G.Part → Prog Q R (G.Dg × G.Coins)) (st : G.Dg) (n k : ℕ), 16 ≤ n → Small n S →
    let x := talk S (fun r g e => hash r g e.mark) (fun t => sample (drawn S t)) k st []
    (Checks.talk (S.read pt) hash (fun t => sample (Accounting.drawn (S.read pt) t)) k st []).Same (Option.map Talk.read <$> x) ∧
      Yields (fun r => ∀ t ∈ r, t.Short n) x

namespace Sworn
open Firm Firm.Ledger
variable {p : Profile} {X : Firm p} [X.Letters] {Y : X.Ledger} [Y.Letters] {C : Finset p.Party}
/-- The statement for a claim is tidy and small, and it is the statement of the game on functions. -/
def Stated : Prop := ∀ (p : Profile) (X : Firm p) [X.Letters] (Y : X.Ledger) (C : Finset p.Party) (Q : Type) (A : Q → Type)
  (early : (z : X.Early) → Prog Q A z.Val) (late : (z : X.Late) → Prog Q A z.Val) (F : X.Front) (j : p.Party) (c : X.Fore ⊕ X.Aft), Y.Ok C →
  Ledger.statement (Y := Y) early late F j c = Statement.read <$> statement early late F j c ∧
    Yields (fun S : Statement Y => S.tidy = S ∧ Small (G := (Y.accounting C).toChecks) 16 S) (statement early late F j c)
/-- The points of an answer read the streams under the labels of the summary alone. -/
def Points : Prop := ∀ (p : Profile) (X : Firm p) [X.Letters] (Y : X.Ledger) [Y.Letters] (C C' : Finset p.Party) (s : Brief Y C) (K : Y.Streams C) (W : X.World) (sm : Y.Sm)
  (w : (Y.accounting C).Masks) (k v : p.Party × Y.Dg → Pieces (Y.accounting C)), (∀ z ∈ s.labels, k z = K.1 z.1 z.2 ∧ v z = w z.1 z.2) →
  s.read.points C' K W sm w = s.points C' k (K.2 s.prover sm) W v
/-- A whole table, label by label. -/
def tab (T : Y.Streams C) : (z : Label Y C) → z.Val | .inl z => T.1 z.1 z.2 | .inr z => T.2 z.1 z.2
/-- The record of the game on functions. -/
def Oath.read (T : Y.Streams C) (O : Oath Y C) : Y.Oath C :=
  ⟨O.fixed.map fun n => (n.side, n.streams T), fun j c => (O.proved j c).map (Option.map (Prod.map Talk.read id))⟩
def Oath.Good (O : Oath Y C) : Prop := ∀ j c t σ, O.proved j c = some (some (t, σ)) → Talk.Short 16 t
/-- The calls of the game on data, with whole tables `T` of known and `t` of hidden streams. -/
def tabled (T t : Y.Streams C) : (z : Inside Y C ⊕ Y.Γ.Call p.N) → Prog (Y.Oracle C ⊕ Y.Γ.Call p.N) (Two Ledger.Oracle.Val (Scheme.Call.Reply Y.Γ p.N))
    (Two Inside.Val (Scheme.Call.Reply Y.Γ p.N) z)
  | .inl (.inl z) => renamed (.inl z) | .inl (.inr (.inl z)) => pure (tab T z) | .inl (.inr (.inr z)) => pure (tab t z) | .inr y => renamed (.inr y)
/-- Code of the game on functions passes through both translations as it is. -/
def Kept : Prop := ∀ (p : Profile) (X : Firm p) [X.Letters] (Y : X.Ledger) [Y.Letters] (C : Finset p.Party) (T t : Y.Streams C),
  (∀ (α : Type) (x : X.Whole α), (lift (kept (routed x))).via (tabled T t) = lift (routed (Y := Y) (C := C) x)) ∧
  ∀ key s src side, (lift (kept (trueWorld key s src side))).via (tabled T t) = lift (trueWorld (Y := Y) (C := C) key s src side)
/-- One call in both games. -/
def GameCall (P : ∀ {p : Profile} {X : Firm p} [X.Letters] {Y : X.Ledger} [Y.Letters] {C : Finset p.Party}, Bytes ⊕ Deed Y C → Prop) : Prop :=
  ∀ (p : Profile) (X : Firm p) [X.Letters] (Y : X.Ledger) [Y.Letters] (C C' : Finset p.Party) (Q : ℕ) (key : Key) (T t : Y.Streams C) (x : Bytes ⊕ Deed Y C)
    (s : X.State) (O : Oath Y C), Y.Ok C → P x → O.Good →
    let left := (steps (host C' Q key x (s, O))).via (tabled T t)
    ((fun r => (r.1, r.2.1, r.2.2.read T)) <$> left).Same (((decoding T x).serve (Ledger.host C' Q key) (s, O.read T)).via
      (Accounting.real (fun r g e => lift (extra (.inl (.step r g e)))) t.1 t.2)) ∧ Yields (fun r => r.2.2.Good) left
/-- The calls of the simulator on data, with the whole table `T` of known streams. -/
def feignedBy (T : Y.Streams C) : (z : Inner Y C) → Prog (Y.Inner C) Ledger.Inner.Val z.Val
  | .inl z => call (R := Ledger.Inner.Val) (.inl z) | .inr (.inr z) => pure (tab T z) | .inr (.inl (.inr _)) => own (V := Ledger.Extra.Val) (.inr ())
  | .inr (.inl (.inl (.name j c))) => own (V := Ledger.Extra.Val) (.inl (More.name j c).read)
  | .inr (.inl (.inl (.step r g e))) => own (V := Ledger.Extra.Val) (.inl (More.step r g e).read)
  | .inr (.inl (.inl (.summary s))) => own (V := Ledger.Extra.Val) (.inl (More.summary s).read)
  | .inr (.inl (.inl (.sketch e d))) => own (V := Ledger.Extra.Val) (.inl (More.sketch e d).read)
  | .inr (.inl (.inl (.pad l e k))) => own (V := Ledger.Extra.Val) (.inl (More.pad l e k).read)
/-- One call in both simulators. -/
def SimCall (P : ∀ {p : Profile} {X : Firm p} [X.Letters] {Y : X.Ledger} [Y.Letters] {C : Finset p.Party}, Bytes ⊕ Deed Y C → Prop) : Prop :=
  ∀ (p : Profile) (X : Firm p) [X.Letters] (Y : X.Ledger) [Y.Letters] (C C' : Finset p.Party) (T : Y.Streams C) (x : Bytes ⊕ Deed Y C)
    (s : X.Front × Set Item × Prop) (O : Oath Y C) (L : (Y.accounting C).Log) (b : Y.Γ.Book p.N), Y.Ok C → P x → O.Good →
    let left := (feignedSteps (feigned C' x (s, O)) L.said b).via (feignedBy T)
    ((fun r => (r.1.1.1, r.1.1.2.1, r.1.1.2.2.read T, r.1.2, r.2)) <$> left).Same ((fun r => (r.1.1.1, r.1.1.2.1, r.1.1.2.2, r.1.2.said, r.2)) <$>
      RobustTables.Sworn.lowered (own (V := Ledger.Extra.Val)) ((decoding T x).serve (feigned' C') (s, O.read T)) L b) ∧ Yields (fun r => r.1.1.2.2.Good) left
def IsProve (x : Bytes ⊕ Deed Y C) : Prop := ∃ j c, x = .inr (.prove j c)
def IsAnswer (x : Bytes ⊕ Deed Y C) : Prop := ∃ l s σ, x = .inr (.answer l s σ)
def GameProve : Prop := GameCall fun x => IsProve x
def GameAnswer : Prop := GameCall fun x => IsAnswer x
def GameRest : Prop := GameCall fun x => ¬ IsProve x ∧ ¬ IsAnswer x
def SimProve : Prop := SimCall fun x => IsProve x
def SimAnswer : Prop := SimCall fun x => IsAnswer x
def SimRest : Prop := SimCall fun x => ¬ IsProve x ∧ ¬ IsAnswer x
/-- Whole runs. -/
def GameSame : Prop := ∀ (p : Profile) (X : Firm p) [X.Letters] (Y : X.Ledger) [Y.Letters] (C C' : Finset p.Party) (Q : ℕ) (key : Key) (α : Type) (A : Player Y C α)
  (test : X.Look α), Y.Ok C → ((tested C' Q key A test).via renamed).Same (Ledger.tested C' Q key (decoded A) test)
def GameNames : Prop := ∀ (p : Profile) (X : Firm p) [X.Letters] (Y : X.Ledger) [Y.Letters] (C : Finset p.Party) η ν logs (G : Game Y C Prop),
  (Y.Γ.beside p.N logs (oraclesBy Y C η ν)).law G = (Y.Γ.beside p.N logs (Y.oraclesBy C η ν)).law (G.via renamed)
def SimSame : Prop := ∀ (p : Profile) (X : Firm p) [X.Letters] (Y : X.Ledger) [Y.Letters] (C C' : Finset p.Party) (α : Type) (A : Player Y C α), Y.Ok C →
  (unsworn C' A).Same (Ledger.unsworn C' (decoded A))
/-- Counts. -/
def DecodedCalls : Prop := ∀ (p : Profile) (X : Firm p) [X.Letters] (Y : X.Ledger) [Y.Letters] (C : Finset p.Party) (α : Type) (A : Player Y C α) (h h' m : ℕ),
  A.Calls h h' m → (decoded A).Calls h h' m
def BareOnly : Prop := ∀ (p : Profile) (X : Firm p) [X.Letters] (Y : X.Ledger) [Y.Letters] (C C' : Finset p.Party) (α : Type) (A : Player Y C α),
  Law.Calls (fun | .inr x => ¬ Bare x | _ => false) (unsworn C' A) 0
def ForgerSigns : Prop := ∀ (p : Profile) (X : Firm p) [X.Letters] (Y : X.Ledger) [Y.Letters] (C C' : Finset p.Party) (Q : ℕ)
  (A : KeyShown → Player Y C (Bytes × Sig)) (h h' m : ℕ), Y.Ok C → (∀ w, (A w).Calls h h' m) → ∀ j k, Law.Calls Sum.isRight (Scheme.forger (sworn C' Q A) j k) m
end Sworn
end RobustTables.Coded

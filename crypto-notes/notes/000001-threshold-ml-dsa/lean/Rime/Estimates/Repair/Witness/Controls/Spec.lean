import Rime.Estimates.Repair.Witness.Live.Spec
import Rime.Estimates.Witness.Controls.Spec
/-! # Suites 7 and 11: controls

Each control shows that a check refuses what it must, most of them beside a case that passes. The controls on the game
stand at 5 of 7 with four corrupt parties and toy primitives. -/
open Rime.Estimates.Masked
noncomputable section
namespace Rime.Estimates.Repair.Control
open Classical Finset Function Shared.Games Common Rime.Estimates.Repair.Live
variable {G : Setting} {T : Signer G} [M : Caps]
abbrev Table (T : Signer G) := (z : Ora T) → z.Ans
/-- On the table g the game can go from its start to the state s by the calls and replies of l. -/
inductive Reach (g : Table T) : Play (Call.Reply (T := T)) → State T → Prop
  | start {y} : y ∈ (fixed (V := Two Nothing Ora.Ans) (fun | .inl _ => () | .inr z => g z) ((game T .weak).first ())).support →
      Reach g [] y.2
  | next {l s x r s'} : Reach g l s → (r, s') ∈ (fixed g (answer x s)).support → Reach g (l ++ [⟨x, r⟩]) s'
/-- A step ends its run. -/
def Refused : (x : Call T) → x.Reply → Prop
  | .step .., r => ∃ k x p, r = some (.failed k x p)
  | _, _ => False
/-- The call can get a reply that meets ok. -/
def Gets (g : Table T) (s : State T) (x : Call T) (ok : x.Reply → Prop) : Prop :=
  ∃ o ∈ (fixed g (answer x s)).support, ok o.1
/-- Each reply of the call meets bad. -/
def Only (g : Table T) (s : State T) (x : Call T) (bad : x.Reply → Prop) : Prop :=
  ∀ o ∈ (fixed g (answer x s)).support, bad o.1
variable {ρ : Row} {W : World ρ.n}
/-- The table g with the label lab at the input of estimates for sid. -/
def relabel (g : Table (Masked.signer ρ W)) (sid lab : Dig) : Table (Masked.signer ρ W) :=
  update g (.s (.estimate sid)) lab
/-- The last step of a run certifies on a table and fails once the label of estimates is changed, at a label where no draw
of noise fails. -/
def LoadEnds (shown : Pair → Prop) : Prop := ∃ g : Table (Masked.signer ρ W), (∀ z, g z ∈ (Ora.law z).support) ∧
  ∃ sid lab, (∀ K (i j : Fin ρ.n) v, ρ.noise i j = some v → ∃ y, gaussianSample (v.1, 1) (v.2, 1) (W.prf.use K (.dither lab)) = some y ∧ shown y) ∧
  ∃ l s m e, Reach g l s ∧ Reach (relabel g sid lab) l s ∧
    (∃ V P y s', (some (.certification V P y), s') ∈ (fixed g (answer (.step m (.four e)) s)).support) ∧
    ∀ o ∈ (fixed (relabel g sid lab) (answer (.step m (.four e)) s)).support, Refused (.step m (.four e)) o.1
/-- The table g with another identifier for one seed. -/
def reid (g : Table (Masked.signer ρ W)) (x : Key) (sid : Dig) (C : PieceSet (Masked.setting ρ W)) (d : Dig) :
    Table (Masked.signer ρ W) :=
  update g (.h (.pieceKey x sid C)) ((g (.h (.pieceKey x sid C))).1, d)
/-- The last step of a run certifies on a table and fails once the identifier of one seed is changed. -/
def IdEnds : Prop := ∃ g : Table (Masked.signer ρ W), (∀ z, g z ∈ (Ora.law z).support) ∧
  ∃ x sid C d, d ≠ (g (.h (.pieceKey x sid C))).2 ∧ ∃ l s m e, Reach g l s ∧ Reach (reid g x sid C d) l s ∧
    (∃ V P y s', (some (.certification V P y), s') ∈ (fixed g (answer (.step m (.four e)) s)).support) ∧
    ∀ o ∈ (fixed (reid g x sid C d) (answer (.step m (.four e)) s)).support, Refused (.step m (.four e)) o.1
/-- The table g with the digest d for the coin c of party j. -/
def recoin (g : Table (Masked.signer ρ W)) (pid : Dig) (j : Fin ρ.n) (c : Key) (d : Coin) : Table (Masked.signer ρ W) :=
  update g (.h (.coin pid j c)) d
/-- The step on the reply to round 2 passes on a table and fails once one digest of a coin is changed in its last byte. -/
def CoinEnds : Prop := ∃ g : Table (Masked.signer ρ W), (∀ z, g z ∈ (Ora.law z).support) ∧ ∃ l s m e p j d, s.description = some p ∧
  (let pid := g (.h (.description p)); let g' := recoin g pid j (e j).1.coin d; let d₀ := g (.h (.coin pid j (e j).1.coin))
   (∀ b : Fin 95, d b.castSucc = d₀ b.castSucc) ∧ d (Fin.last 95) ≠ d₀ (Fin.last 95) ∧ Reach g l s ∧ Reach g' l s ∧
   (∃ x q t s', (some (.three x q t), s') ∈ (fixed g (answer (.step m (.two e)) s)).support) ∧
   ∀ o ∈ (fixed g' (answer (.step m (.two e)) s)).support, Refused (.step m (.two e)) o.1)
/-- A helper refuses a key that publish gave for another party alone, and answers once publish has given it for q. -/
def Unshown : Prop := ∃ g : Table (Masked.signer ρ W), (∀ z, g z ∈ (Ora.law z).support) ∧ ∃ l s n a q q' ek k r s',
  Honest q ∧ q' ≠ q ∧ s.signers[n]? = some a ∧ (a.1.gid, q', ek) ∈ s.shown ∧ (a.1.gid, q, ek) ∉ s.shown ∧
    Reach g l s ∧ Only g s (.give n q ek) (· = none) ∧ Reach g (l ++ [⟨.publish k r q, some ek⟩]) s' ∧
    Gets g s' (.give n q ek) (·.isSome)
/-- take on T messages can return a box. -/
def Takes (g : Table (Masked.signer ρ W)) (l : Play (Call.Reply (T := Masked.signer ρ W))) (s : State (Masked.signer ρ W))
    (k : ℕ) (r : RecoveryData (Masked.setting ρ W)) (q : Fin ρ.n) (ps : List (Fin ρ.n × Parcel (Masked.setting ρ W))) : Prop :=
  Reach g l s ∧ Helpers (G := Masked.setting ρ W) ρ.t q ps ∧ Gets g s (.take k r q ps) (·.1.isSome)
/-- take found no seed for some set. -/
def Unfound (o : Option _root_.Rime.Box × List Bool × List Key) : Prop := o.1 = none ∧ o.2.2 = []
/-- take finds no seed for some set when one of the T messages is dropped. -/
def Short : Prop := ∃ g : Table (Masked.signer ρ W), (∀ z, g z ∈ (Ora.law z).support) ∧ ∃ l s k r q ps a,
  Takes g l s k r q ps ∧ a < ps.length ∧ Only g s (.take k r q (ps.eraseIdx a)) Unfound
/-- take finds no seed for some set when one hidden value is changed. -/
def Changed : Prop := ∃ g : Table (Masked.signer ρ W), (∀ z, g z ∈ (Ora.law z).support) ∧ ∃ l s k r q ps a b v x w,
  Takes g l s k r q ps ∧ ps[a]? = some x ∧ x.2.2[b]? = some w ∧ w ≠ v ∧
    Only g s (.take k r q (ps.set a (x.1, x.2.1, x.2.2.set b v))) Unfound
/-- take returns the same box when a changed copy of a message comes last. -/
def Later : Prop := ∃ g : Table (Masked.signer ρ W), (∀ z, g z ∈ (Ora.law z).support) ∧ ∃ l s k r q ps, ∃ a b : ℕ, ∃ v,
  ∃ x : Fin ρ.n × Parcel (Masked.setting ρ W), ∃ w bx,
  Reach g l s ∧ Helpers ρ.t q ps ∧ Gets g s (.take k r q ps) (·.1 = some bx) ∧ ps[a]? = some x ∧ x.2.2[b]? = some w ∧ w ≠ v ∧
    Gets g s (.take k r q (ps ++ [(x.1, x.2.1, x.2.2.set b v)])) (fun o => o.1 = some bx ∧ false ∈ o.2.1)
/-- take finds no seed for some set when a message names another sender. -/
def Relabelled : Prop := ∃ g : Table (Masked.signer ρ W), (∀ z, g z ∈ (Ora.law z).support) ∧ ∃ l s k r q ps a j x,
  Takes g l s k r q ps ∧ ps[a]? = some x ∧ j ≠ q ∧ j ∉ ps.map (·.1) ∧ Only g s (.take k r q (ps.set a (j, x.2))) Unfound
/-- reload refuses a box with one byte changed, and shows nothing. -/
def Rebroken : Prop := ∃ g : Table (Masked.signer ρ W), (∀ z, g z ∈ (Ora.law z).support) ∧ ∃ l s k r q b p v w,
  Reach g l s ∧ Gets g s (.reload k r q b) (·.1 = true) ∧ b.1[p]? = some w ∧ w ≠ v ∧
    Only g s (.reload k r q (b.1.set p v, b.2)) (· = (false, []))
/-- The call x passes, and is refused once the call c has used up a cap. -/
def Capped (g : Table T) (l : Play (Call.Reply (T := T))) (s : State T) (c : (x : Call T) × x.Reply) (x : Call T)
    (ok bad : x.Reply → Prop) : Prop :=
  Reach g l s ∧ Gets g s x ok ∧ ∃ s', Reach g (l ++ [c]) s' ∧ Only g s' x bad
/-- The cap on key pairs refuses. -/
def NeEnds : Prop := ∃ g : Table (Masked.signer ρ W), (∀ z, g z ∈ (Ora.law z).support) ∧ ∃ l s k r q q' ek,
  q' ≠ q ∧ Capped g l s ⟨.publish k r q', some ek⟩ (.publish k r q) (·.isSome) (· = none)
/-- The caps on messages of helpers refuse. -/
def GiftEnds : Prop := ∃ g : Table (Masked.signer ρ W), (∀ z, g z ∈ (Ora.law z).support) ∧ ∃ l s n n' q ek y,
  s.gifts = [] ∧ (∃ a a', s.signers[n]? = some a ∧ s.signers[n']? = some a' ∧ a.2.i ≠ a'.2.i) ∧
    Capped g l s ⟨.give n' q ek, some y⟩ (.give n q ek) (·.isSome) (· = none)
/-- The cap on calls of take refuses. -/
def NtEnds : Prop := ∃ g : Table (Masked.signer ρ W), (∀ z, g z ∈ (Ora.law z).support) ∧ ∃ l s k r q ps c,
  Helpers (G := Masked.setting ρ W) ρ.t q ps ∧ Capped g l s ⟨.take k r q [], c⟩ (.take k r q ps) (·.1.isSome) (·.1 = none)
export Rime.Estimates.Control (VoidRefused RestRefused)
section
open Rime.Estimates.Masked
open Rime.Estimates.Repair.Masked (step)
variable (g : Group (setting ρ W)) (a : Share (setting ρ W)) (room : Room)
/-- Before Sign, Respond gives nothing and changes nothing. -/
def Early : Prop := ∀ u want (s : Link ρ W), (∀ k f, s.other ≠ some (k, .flagged f)) →
  step g a room (.answer u want) s = pure (none, s, [])
/-- A Respond that answered ends the session, and a second one gives nothing. -/
def Again : Prop := ∀ (h : (x : Ask (setting ρ W) (Masked.Point ρ W)) → x.Reply Masked.Point.Ans) u want u' want' (s : Link ρ W) o,
  o ∈ (fixed h (step g a room (.answer u want) s)).support → o.1.isSome →
    o.2.1.other = none ∧ step g a room (.answer u' want') o.2.1 = pure (none, o.2.1, [])
/-- Under another handle, Respond gives nothing and changes nothing. -/
def Taken : Prop := ∀ u want (s : Link ρ W), (∀ x ∈ s.other, x.1.1 ≠ u) → step g a room (.answer u want) s = pure (none, s, [])
/-- A Respond that names more than four attempts gives nothing and changes nothing. -/
def Five : Prop := ∀ u want (s : Link ρ W), 4 < #{m | want m} → step g a room (.answer u want) s = pure (none, s, [])
/-- An attempt with no kept challenge gets no response. -/
def Unflagged : Prop := ∀ (h : (x : Ask (setting ρ W) (Masked.Point ρ W)) → x.Reply Masked.Point.Ans) u want (s : Link ρ W) o z m,
  o ∈ (fixed h (step g a room (.answer u want) s)).support → o.1 = some z →
    (∀ k f, s.other = some (k, .flagged f) → f.c m = none) → z m = none
/-- After a Sign that did not set the flag of attempt m, Respond gives no response at m. -/
def Unsent : Prop := ∀ (h h' : (x : Ask (setting ρ W) (Masked.Point ρ W)) → x.Reply Masked.Point.Ans) u sd u' want (s : Link ρ W)
  o o' fl z m, o ∈ (fixed h (step g a room (.sign u sd) s)).support → o.1 = some fl → fl m = false →
    o' ∈ (fixed h' (step g a room (.answer u' want) o.2.1)).support → o'.1 = some z → z m = none
/-- After a Sign that sent flags, a Respond that names at most four attempts answers exactly the named attempts whose
flags are set. -/
def Four : Prop := ∀ (h h' : (x : Ask (setting ρ W) (Masked.Point ρ W)) → x.Reply Masked.Point.Ans) u sd want (s : Link ρ W)
  o o' fl, o ∈ (fixed h (step g a room (.sign u sd) s)).support → o.1 = some fl → #{m | want m} ≤ 4 →
    o' ∈ (fixed h' (step g a room (.answer u want) o.2.1)).support →
      ∃ z, o'.1 = some z ∧ ∀ m, (z m).isSome ↔ want m ∧ fl m
end
/-- The controls of Load, of the coin and of repair stand at 5 of 7 with four corrupt parties. The others hold at all
rows. -/
def Claims : Prop := VoidRefused ∧ RestRefused ∧
  (∃ ρ ∈ rows, ρ.t = 5 ∧ ρ.n = 7 ∧ 5 ≤ ρ.K ∧ Hinted ρ ∧ ∃ W : World ρ.n, Fair W 5 4 ∧ Sound W ∧ ∀ M : Caps,
    LoadEnds (M := M) (W := W) (fun _ => True) ∧
    IdEnds (M := M) (W := W) ∧ CoinEnds (M := M) (W := W) ∧
    (Roomy M ρ.t → Unshown (M := M) (W := W) ∧ Short (M := M) (W := W) ∧ Changed (M := M) (W := W) ∧
      Later (M := M) (W := W) ∧ Relabelled (M := M) (W := W) ∧ Rebroken (M := M) (W := W)) ∧
    (M.keys = 1 → 1 ≤ M.devices → NeEnds (M := M) (W := W)) ∧
    (M.perKey = 1 → 2 ≤ M.messages → 1 ≤ M.devices → 1 ≤ M.keys → GiftEnds (M := M) (W := W)) ∧
    (M.messages = 1 → 2 ≤ M.perKey → 1 ≤ M.devices → 1 ≤ M.keys → GiftEnds (M := M) (W := W)) ∧
    (M.restores = 1 → 1 ≤ M.devices → 1 ≤ M.keys → ρ.t ≤ M.messages → ρ.t ≤ M.perKey → NtEnds (M := M) (W := W))) ∧
  ∀ (ρ : Row) (W : World ρ.n) g a room, Early (W := W) g a room ∧ Again (W := W) g a room ∧ Five (W := W) g a room ∧
    Unflagged (W := W) g a room ∧ Unsent (W := W) g a room ∧ Four (W := W) g a room ∧ Taken (W := W) g a room
end Rime.Estimates.Repair.Control

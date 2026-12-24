import Ogive.Proof.Plan.PairsTerms
/-! # Two pairs: calls on names, events, and the rules of a trace

Code on names makes the calls Op. Its trace lists them, the last one first. Fine is what later games read off a trace, Lawful what keeps hidden values hidden, and
Clean what holds on the one oracle g as long as no call meets a hidden value and no two digests are equal. -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Finset Function Common
open Ogive.Pairs.Front (InB)
variable {slots : Bool} {Γ : Setting} {α : Type}

/-- The set of a pool, the pool of a digest, the block of a token, the shift δ of a link key, a List, an opening, an Open (owner, partner, block, content), whether the piece of
A in a coin is true, the flag of A at a place, the place of an open and of a shut chain value, the piece of A, a digest with no preimage, the sum of an attempt, its live
place, a use of its response, and the μ of the forgery. -/
inductive Event (slots : Bool) (Γ : Setting)
  | seat (pid : Hash) (S : Seats slots Γ) | home (d pid : Hash) (S : Seats slots Γ) | token (i : Γ.Party) (label pid : Hash) (a K : ℕ)
  | took (i : Γ.Party) (pid : Hash) (δ : Key) | listed (i : Γ.Party) (d₁ : Hash) | opened (d₁ : Hash) | opens (i l : Γ.Party) (pid : Hash) (a K : ℕ) (ct : Hash)
  | side (d : Hash) (b : Bool) | bit (d : Hash) (k : ℕ) (b : Bool) | link (ch d : Hash) (k : ℕ) | step (d : Hash) (c : Node) (k : ℕ) | known (d₁ : Hash) (κ : Key)
  | void (pid : Hash) (a K : ℕ) (i : Γ.Party) (cm : Hash) | summed (pid : Hash) (j : ℕ) (w : Vec 6 Fq)
  | placed (pid : Hash) (j : ℕ) (w : Vec 6 Fq) (mu : Bytes) (c : Option Rime.Challenge) (b : Bool) | frees (pid : Hash) (j : ℕ) (c : Rime.Challenge) | fresh (mu : Bytes)
inductive Op (slots : Bool) (Γ : Setting)
  | pub (z : Ora slots Γ) | make (h : Hd slots Γ) | get (h : Hd slots Γ) | once (h : Hd slots Γ) | look (b : Look slots Γ) | test (t : Test slots Γ)
  | unlock (l : List (Hd slots Γ)) | note (cm : Hash) | check (p : Prop) | mark (e : Event slots Γ)
abbrev Op.Reply : Op slots Γ → Type
  | pub z => z.Ans | get h | once h => h.V | look b => b.Y | test _ => Bool | make _ | unlock _ | note _ | check _ | mark _ => Unit
abbrev Below (slots : Bool) (Γ : Setting) := Prog (Op slots Γ) Op.Reply
abbrev Trace (slots : Bool) (Γ : Setting) := List (Op slots Γ)
namespace Hd
/-- Handles that are written to the public oracle later, that are read once, and that get may show. -/
def late : Hd slots Γ → Prop | com .. | shf .. => True | _ => False
def single : Hd slots Γ → Prop | str _ _ (.fill ..) | bod .. | slo _ _ _ (.inr _) .. => True | _ => False
def plain : Hd slots Γ → Prop | str _ _ (.half ..) | str _ _ (.mate ..) | under .. | gate .. | shf .. | slo _ _ _ (.inl _) .. => True | _ => False
end Hd

/-! ## What later games read off a trace -/
variable (ℓ : Trace slots Γ)
def Event.Fine : Event slots Γ → Prop
  | seat pid S => Seated _ S ∧ ∀ S', .mark (seat pid S') ∈ ℓ → S' = S
  | home d pid S => .mark (seat pid S) ∈ ℓ ∧ ∀ pid' S', .mark (home d pid' S') ∈ ℓ → pid' = pid ∧ S' = S
  | token i label pid a K => ∀ pid' a' K', .mark (token i label pid' a' K') ∈ ℓ → pid' = pid ∧ a' = a ∧ K' = K
  | took i pid δ => ∀ δ', .mark (took i pid δ') ∈ ℓ → δ' = δ
  | opens i _ pid a K ct => (∀ l' ct', .mark (opens i l' pid a K ct') ∉ ℓ) ∧ ∀ l' pid' a' K', .mark (opens i l' pid' a' K' ct) ∉ ℓ
  | side d b => .mark (side d !b) ∉ ℓ | bit d k b => .mark (bit d k !b) ∉ ℓ
  | link ch d k => ∀ d' k', .mark (link ch d' k') ∈ ℓ → d' = d ∧ k' = k | step d c k => ∀ k', .mark (step d c k') ∈ ℓ → k' = k
  | known d₁ κ => ∀ κ', .mark (known d₁ κ') ∈ ℓ → κ' = κ | summed pid j _ => ∀ w', .mark (summed pid j w') ∉ ℓ
  | placed pid j w _ _ _ => .mark (summed pid j w) ∈ ℓ ∧ ∀ w' mu' c' b', .mark (placed pid j w' mu' c' b') ∉ ℓ
  | frees pid j c => ∃ w mu, .mark (placed pid j w mu (some c) true) ∈ ℓ | fresh mu => ∀ pid j w c b, .mark (placed pid j w mu c b) ∉ ℓ
  | listed .. | opened _ | void .. => True
/-- The handle was made and not written. -/
def Shut (h : Hd slots Γ) : Prop := .make h ∈ ℓ ∧ ∀ l, .unlock l ∈ ℓ → h ∉ l
def Fine : Op slots Γ → Prop
  | .make h => h.late → .make h ∉ ℓ | .get h => h.plain | .once h => h.single ∧ .once h ∉ ℓ
  | .unlock l => l.Nodup ∧ ∀ h ∈ l, h.late ∧ Shut ℓ h | .check p => p | .mark e => e.Fine ℓ | _ => True
def Sound : Trace slots Γ → Prop | [] => True | x :: ℓ => Fine ℓ x ∧ Sound ℓ
/-- The caller with its trace. It wins only on a sound one. -/
def logged (B : Below slots Γ Bool) : Below slots Γ Bool :=
  (fun r => decide (r.1 ∧ Sound r.2)) <$> B.serve (fun x ℓ => (·, x :: ℓ) <$> Common.call x) []

/-! ## The way to the box -/
namespace Hd
/-- The point of the handle is known to u. -/
def Open : Hd slots Γ → Prop | tok .. => True | pad _ m _ => m = Γ.u | under _ S l .. => S l = Γ.u | _ => False
variable (pid : Hash) (S : Seats slots Γ)
def linked (x : Under) : List (Hd slots Γ) := [key (S.group (hidden Γ)) pid, str pid S (.link (S (inA Γ 0))), under pid S (inA Γ 0) 0 x,
  str pid S (.link (S (inA Γ 1))), under pid S (inA Γ 1) 0 x]
/-- What is made before a handle, in order. An earlier chain value is not listed. -/
def before : Hd slots Γ → List (Hd slots Γ)
  | key .. | tok .. | gate .. | pad .. | bod .. | ch _ _ _ (.next _ false _) => [] | tag pid a K i => [tok pid a K i]
  | str pid S _ => [key (S.group (hidden Γ)) pid] | under pid S l .. => [key (S.group (hidden Γ)) pid, str pid S (.link (S l))]
  | com pid S p a K => [tok pid a K (S p), tag pid a K (S p)]
  | shf pid S d .. => linked pid S (.across d) ++ [str pid S (.half d (S (inB Γ 0))), str pid S (.half d (S (inB Γ 1)))]
  | ch pid S d .first => linked pid S (.start d) ++ [str pid S (.mate d (S (inB Γ 0))), str pid S (.mate d (S (inB Γ 1)))]
  | ch pid S d (.root _ k) | ch pid S d (.next _ true k) => linked pid S (.key d k false)
  | sho pid S d _ k => linked pid S (.key d k true) | slo pid S d c k .. => linked pid S (.key d k true) ++ [sho pid S d c k]
end Hd
variable (A : Mat) (s : Pair)
abbrev Boxed (slots : Bool) (Γ : Setting) (A : Mat) (s : Pair) := Prog (terms slots Γ A s).Call Terms.Call.Reply
/-- Makes the listed handles, each after what it needs. -/
def use (l : List (Hd slots Γ)) : Boxed slots Γ A s Unit := (l.flatMap fun h => h.before ++ [h]).forM fun h =>
  if h.Open then Common.call (Terms.Call.bind (𝒯 := terms slots Γ A s) h) else Common.call (Terms.Call.make (𝒯 := terms slots Γ A s) h)
def route : (x : Op slots Γ) → Boxed slots Γ A s x.Reply
  | .pub z => Common.call (Terms.Call.ask (𝒯 := terms slots Γ A s) z) | .make h => use A s [h]
  | .get h | .once h => do use A s [h]; Common.call (Terms.Call.get (𝒯 := terms slots Γ A s) h)
  | .look b => do use A s b.reads; Common.call (Terms.Call.look (𝒯 := terms slots Γ A s) b)
  | .test t => do use A s t.uses; Common.call (Terms.Call.test (𝒯 := terms slots Γ A s) t)
  | .unlock l => Common.call (Terms.Call.unlock (𝒯 := terms slots Γ A s) (· ∈ l)) | .note cm => Common.call (Terms.Call.note (𝒯 := terms slots Γ A s) (.inr cm))
  | .check _ | .mark _ => pure ()

/-! ## What keeps hidden values hidden -/
/-- No cell under a key of B alone. -/
def Askable : Ora slots Γ → Prop
  | .inr (.inr (.tag i _)) => ¬ InB i | .inr (.inr (.pool G _)) => ∃ i ∈ G, ¬ InB i | .inr (.inr (.gate l m _)) => ¬ (InB l ∧ InB m)
  | .inr (.inr (.link l m _)) => ¬ InB l ∨ m = Γ.u | _ => True
/-- The string sd of a block has not shown, and the piece of B for a list has not shown. -/
def Sealed (pid : Hash) (a K : ℕ) (i : Γ.Party) : Prop :=
  ∀ l ct, .mark (.opens i l pid a K ct) ∈ ℓ → ∀ pid' a' K', .mark (.opens l i pid' a' K' ct) ∉ ℓ
def Secret (S : Seats slots Γ) (d₁ : Hash) : Prop := (∀ l, .unlock l ∈ ℓ → ∀ pid S' κ k, .shf pid S' d₁ κ k ∉ l) ∧ .mark (.opened d₁) ∉ ℓ ∧
  ∃ l, S l ≠ Γ.u ∧ .mark (.listed (S l) d₁) ∉ ℓ
def Guarded : Prop := (∀ pid S p a K, Shut ℓ (.com pid S p a K) → Sealed ℓ pid a K (S p)) ∧ ∀ pid S d₁ κ k, Shut ℓ (.shf pid S d₁ κ k) → Secret ℓ S d₁
abbrev Table (slots : Bool) (Γ : Setting) := (z : Ora slots Γ) → z.Ans
variable (g : Table slots Γ)
/-- The place k follows the chain value c under d. If c is open, the flag of A there is b. -/
def Follows (pid : Hash) (S : Seats slots Γ) (d : Hash) (k : ℕ) (b : Bool) : Hash ⊕ Node → Prop
  | .inl x => .mark (.link x d k) ∈ ℓ ∧ .mark (.bit d k b) ∈ ℓ | .inr c => .mark (.step d c k) ∈ ℓ ∧ .make (.ch pid S d c) ∈ ℓ
/-- The name of a handle rests on events. -/
def Proper : Hd slots Γ → Prop
  | .key G _ => ∀ i ∈ G, InB i | .tok .. => True | .gate l m _ => InB l ∧ InB m | .pad l m _ => InB l ∧ ¬ InB m
  | .tag pid a K i => InB i ∧ .mark (.token i (g (onH (.token pid a K i))) pid a K) ∈ ℓ | .str pid S _ => .mark (.seat pid S) ∈ ℓ
  | .under pid S l δ x => groupOf l ≠ hidden Γ ∧ .mark (.home x.digest pid S) ∈ ℓ ∧ (δ = 0 ∨ .mark (.took (S l) pid δ) ∈ ℓ)
  | .com pid S p a K => groupOf p = hidden Γ ∧ .mark (.seat pid S) ∈ ℓ ∧ .mark (.token (S p) (g (onH (.token pid a K (S p)))) pid a K) ∈ ℓ
  | .shf pid S d₁ κ _ => .mark (.home d₁ pid S) ∈ ℓ ∧ .mark (.known d₁ κ) ∈ ℓ
  | .ch pid S d .first => .mark (.home d pid S) ∈ ℓ ∧ .mark (.side d false) ∈ ℓ
  | .ch pid S d (.root x k) => .mark (.home d pid S) ∈ ℓ ∧ Follows ℓ pid S d k true (.inl x)
  | .ch pid S d (.next c _ k) => .mark (.home d pid S) ∈ ℓ ∧ Follows ℓ pid S d k true (.inr c)
  | .sho pid S d c k | .slo pid S d c k .. => .mark (.home d pid S) ∈ ℓ ∧ Follows ℓ pid S d k false c
  | .bod pid S d c .. => .mark (.home d pid S) ∈ ℓ ∧ .make (.ch pid S d c) ∈ ℓ
/-- The value of a handle may show. -/
def Shows : Hd slots Γ → Prop
  | .str _ _ (.half d₁ i) => .mark (.listed i d₁) ∈ ℓ ∨ .mark (.opened d₁) ∈ ℓ
  | .under _ S l δ x => δ ≠ 0 ∨ S l = Γ.u ∨ match x with
    | .across d₁ => .mark (.listed (S l) d₁) ∈ ℓ ∨ .mark (.opened d₁) ∈ ℓ | .start d => .mark (.side d true) ∈ ℓ | .key d k b => .mark (.bit d k b) ∈ ℓ
  | .gate i l ct => ∃ pid a K, .mark (.opens i l pid a K ct) ∈ ℓ | .shf pid S d₁ κ k => .make (.shf pid S d₁ κ k) ∈ ℓ | _ => True
def Lawful (x : Op slots Γ) : Prop := Fine ℓ x ∧ match x with
  | .pub z => Askable z
  | .make h => Proper ℓ g h ∧ match h with | .com pid S p a K => Sealed ℓ pid a K (S p) | .shf _ S d₁ .. => Secret ℓ S d₁ | .ch .. => True | _ => False
  | .get h => Proper ℓ g h ∧ Shows ℓ h | .once h => Proper ℓ g h
  | .look b => (∀ h ∈ b.reads, Proper ℓ g h) ∧ match b with
    | .sent pid S p a K => .make (.com pid S p a K) ∈ ℓ | .salted pid a K i l ct => .mark (.opens i l pid a K ct) ∈ ℓ
    | .string _ _ p => groupOf p = hidden Γ | _ => True
  | .test t => (∀ h ∈ t.uses, Proper ℓ g h) ∧ match t with | .coin _ S d₁ _ => Secret ℓ S d₁ | _ => True
  | .unlock _ | .mark (.opens ..) | .mark (.listed ..) | .mark (.opened _) => Guarded (x :: ℓ)
  | .mark (.void pid a K i cm) => .note cm ∈ ℓ ∧ ¬ InB i ∧ ∀ sd, .pub (onH (.commit pid a K i sd)) ∈ ℓ → (g (onH (.commit pid a K i sd))).1 ≠ cm
  | _ => True

/-! ## The one oracle -/
/-- The values solve the equations of the handles on g. -/
def Solves (v : Vals slots Γ) : Prop := ∀ h, v h = cast (h.same v) (g (h.point v))
variable (v : Vals slots Γ)
def answers : (x : Op slots Γ) → x.Reply
  | .pub z => g z | .get h | .once h => v h | .look b => b.view A s v | .test t => decide (t.Holds v)
  | .make _ | .unlock _ | .note _ | .check _ | .mark _ => ()
structure Clean : Prop where
  sound : Sound ℓ
  guarded : Guarded ℓ
  apart : ∀ z z' m, .pub z ∈ ℓ → .pub z' ∈ ℓ → markOf z (g z) = some m → markOf z' (g z') = some m → z = z'
  bound : ∀ pid S p a K z, .make (.com pid S p a K) ∈ ℓ → .pub z ∈ ℓ → markOf z (g z) = some (.inr (v (.com pid S p a K)).1) →
    z = (Hd.com pid S p a K).point v ∧ ¬ Shut ℓ (.com pid S p a K)
  void : ∀ pid a K i cm sd, .mark (.void pid a K i cm) ∈ ℓ → .pub (onH (.commit pid a K i sd)) ∈ ℓ → (g (onH (.commit pid a K i sd))).1 ≠ cm
  tests : ∀ t, .test t ∈ ℓ → ¬ t.Holds v
/-- Each call of the code is lawful as long as the trace is clean, and then the result and the last trace meet P. -/
def Safe : Below slots Γ α → Trace slots Γ → (α → Trace slots Γ → Prop) → Prop
  | .ret a, ℓ, P => P a ℓ
  | .draw p k, ℓ, P => ∀ b ∈ p.support, Safe (k b) ℓ P
  | .ask x k, ℓ, P => Lawful ℓ g x ∧ (Clean (x :: ℓ) g v → Safe (k (answers A s g v x)) (x :: ℓ) P)
end Ogive.Pairs.Sym

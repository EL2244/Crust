import Sylvanite.Spec.Oracle
/-!
The schemes of Appendix G, as the verifier knows them. `V` holds the values of 128 bits: hashes, links, nodes and secret seeds.
-/
open Sylvanite
namespace Upgrade.ManyKeys

/-- A computation of the verifier: a value that the signature gives for a position, or a hash of earlier values. -/
inductive Plan (Pos Tw : Type) (ar : Tw → ℕ)
  | given (p : Pos)
  | hash (t : Tw) (below : Fin (ar t) → Plan Pos Tw ar)

/-- The four functions that take the message: the PRF for randomizers and the message hash, in each mode. -/
inductive Use | prfL | hashL | prfF | hashF

/-- What the verifier knows. The suffix `L` marks the stateless mode, and `F` the stateful one. -/
structure Scheme (V : Type) where
  /- Positions, tweaks, PRF inputs, names of secret seeds, one-time keys, messages, strings that hold a message,
  randomizers and digests. -/
  (Pos Tw Ad Seed KL KF Msg Str RL RF DL DF : Type)
  [finPos : Finite Pos] [finTw : Finite Tw] [finAd : Finite Ad] [finSeed : Finite Seed]
  [finKL : Finite KL] [finKF : Finite KF] [finMsg : Finite Msg] [finStr : Finite Str]
  [finRL : Fintype RL] [finRF : Fintype RF] [finDL : Fintype DL] [finDF : Fintype DF]
  [neRL : Nonempty RL] [neRF : Nonempty RF] [neDL : Nonempty DL] [neDF : Nonempty DF]
  /-- A bound on all WOTS+C counters, and the number of tries for a randomizer. -/
  (counters tries : ℕ)
  /-- The seed that each PRF uses. -/
  seedV : Ad → Seed
  (seedL seedF : Seed)
  /-- A tweak fixes the position of the output and of each input. -/
  ar : Tw → ℕ
  out : Tw → Pos
  ins : ∀ t, Fin (ar t) → Pos
  (rootL rootF : Pos)
  /-- A message, with any part of the key's two roots. -/
  bind : Use → V × V → Msg ↪ Str
  /-- A one-time key: the hash of its chains' ends, with one input for each chain, the links and the steps between them. -/
  ends : KL ⊕ KF → Tw
  len : KL ⊕ KF → ℕ
  link : ∀ k, Fin (ar (ends k)) → Fin (len k + 1) → Pos
  step : ∀ k, Fin (ar (ends k)) → Fin (len k) → Tw
  /-- Its digits, as a function of the signed root or of the counter hash. -/
  digit : ∀ k, V → Fin (ar (ends k)) → Fin (len k + 1)
  /-- The stateless keys that use WOTS+C, each key's number of counters, and the counter hashes that the verifier accepts. -/
  grindL : KL → Prop
  cap : KL ⊕ KF → ℕ
  accept : KL ⊕ KF → V → Prop
  /-- Its Merkle path: each parent's tweak, with the place of the child on the path. -/
  path : KL ⊕ KF → List (Σ t, Fin (ar t))
  /-- The root of its tree, and the root that it signs. -/
  top : KL ⊕ KF → Pos
  signs : KL → Pos
  /-- What a stateless digest determines: whether it is allowed, the computation of the few-time root, the order of the
  values that it opens, the padding after them, and the one-time keys above, from the bottom up. -/
  allowed : DL → Prop
  few : DL → Plan Pos Tw ar
  opens : DL → List Pos
  pad : DL → List V
  route : DL → List KL
  /-- The positions inside few-time keys, below their roots. -/
  inner : Pos → Prop

attribute [instance] Scheme.finPos Scheme.finTw Scheme.finAd Scheme.finSeed Scheme.finKL Scheme.finKF Scheme.finMsg
  Scheme.finStr Scheme.finRL Scheme.finRF Scheme.finDL Scheme.finDF Scheme.neRL Scheme.neRF Scheme.neDL Scheme.neDF

namespace Scheme
variable {V : Type} (S : Scheme V)

/-- Inputs of the oracles under one public seed. -/
inductive In
  | hash (t : S.Tw) (x : Fin (S.ar t) → V)
  | prf (s : V) (a : S.Ad)
  | ctr (k : S.KL ⊕ S.KF) (x : V ⊕ S.DF) (c : Fin S.counters)
  | prfL (s : V) (b : S.Str) (j : Fin S.tries)
  | prfF (s : V) (p : S.KF) (b : S.Str)
  | hashL (r : S.RL) (b : S.Str)
  | hashF (r : S.RF) (p : S.KF) (b : S.Str)

instance [Finite V] : Finite S.In :=
  .of_surjective (α := (Σ t, Fin (S.ar t) → V) ⊕ V × _ ⊕ _ × _ × _ ⊕ V × _ × _ ⊕ V × _ × _ ⊕ _ × _ ⊕ _ × _ × _)
    (Sum.elim (fun x => .hash x.1 x.2) <| Sum.elim (fun x => .prf x.1 x.2) <| Sum.elim (fun x => .ctr x.1 x.2.1 x.2.2) <|
      Sum.elim (fun x => .prfL x.1 x.2.1 x.2.2) <| Sum.elim (fun x => .prfF x.1 x.2.1 x.2.2) <|
      Sum.elim (fun x => .hashL x.1 x.2) fun x => .hashF x.1 x.2.1 x.2.2)
    (by
      rintro (_ | _ | _ | _ | _ | _ | _)
      exacts [⟨.inl ⟨_, _⟩, rfl⟩, ⟨.inr (.inl (_, _)), rfl⟩, ⟨.inr (.inr (.inl (_, _, _))), rfl⟩,
        ⟨.inr (.inr (.inr (.inl (_, _, _)))), rfl⟩, ⟨.inr (.inr (.inr (.inr (.inl (_, _, _))))), rfl⟩,
        ⟨.inr (.inr (.inr (.inr (.inr (.inl (_, _)))))), rfl⟩, ⟨.inr (.inr (.inr (.inr (.inr (.inr (_, _, _)))))), rfl⟩])

abbrev Out : S.In → Type
  | .hash .. | .prf .. | .ctr .. => V
  | .prfL .. => S.RL
  | .prfF .. => S.RF
  | .hashL .. => S.DL
  | .hashF .. => S.DF

/-- A one-time signature with its Merkle path: the counter, if any, and the values. -/
abbrev Layer := Option (Fin S.counters) × List V

/-- A signature, in its parts. -/
inductive Sig
  | stateless (r : S.RL) (opened : List V) (layers : List S.Layer)
  | stateful (p : S.KF) (r : S.RF) (layer : S.Layer)

variable {S}
abbrev P (S : Scheme V) := Plan S.Pos S.Tw S.ar

/-- The position of the value that a plan computes. -/
def pos : S.P → S.Pos
  | .given p => p
  | .hash t _ => S.out t
/-- The plan reads the value given for `p`. -/
def Reads (p : S.Pos) : S.P → Prop
  | .given p' => p = p'
  | .hash _ k => ∃ i, Reads p (k i)
/-- The plan hashes under the tweak `t`. -/
def Calls (t : S.Tw) : S.P → Prop
  | .given _ => False
  | .hash t' k => t = t' ∨ ∃ i, Calls t (k i)
/-- Each input of each hash is the value at the position that the tweak names. -/
def Fits : S.P → Prop
  | .given _ => True
  | .hash t k => ∀ i, pos (k i) = S.ins t i ∧ Fits (k i)

def Grinds : S.KL ⊕ S.KF → Prop
  | .inl k => S.grindL k
  | .inr _ => True

open Classical
noncomputable section

/-- From link `d` of a chain to link `j`. -/
def chain (k : S.KL ⊕ S.KF) (c : Fin (S.ar (S.ends k))) (d j : Fin (S.len k + 1)) : S.P :=
  j.induction (.given (S.link k c 0)) fun i below =>
    if i.succ = d then .given (S.link k c d) else .hash (S.step k c i) fun _ => below
/-- Up a Merkle path. -/
def climb : List (Σ t, Fin (S.ar t)) → S.P → S.P
  | [], x => x
  | ⟨t, i⟩ :: l, x => climb l (.hash t fun j => if j = i then x else .given (S.ins t j))
/-- From the links that `y` names to the root of the key's tree. -/
def plan (k : S.KL ⊕ S.KF) (y : V) : S.P := climb (S.path k) (.hash (S.ends k) fun c => chain k c (S.digit k y c) (.last _))
def siblings (k : S.KL ⊕ S.KF) : List S.Pos :=
  (S.path k).flatMap fun e => ((List.finRange _).filter (· ≠ e.2)).map (S.ins e.1)
/-- The order of a layer's values: one link for each chain, then the path. -/
def order (k : S.KL ⊕ S.KF) (y : V) : List S.Pos := List.ofFn (fun c => S.link k c (S.digit k y c)) ++ siblings k

/-- Runs `n` programs in order. -/
def each {Q R α} : ∀ {n}, (Fin n → Comp Q R α) → Comp Q R (Fin n → α)
  | 0, _ => pure Fin.elim0
  | _ + 1, f => do
    let a ← f 0
    let x ← each fun i => f i.succ
    pure (Fin.cons a x)

/-- Runs a plan. -/
def eval (v : S.Pos → V) : S.P → Comp S.In S.Out V
  | .given p => pure (v p)
  | .hash t k => do Comp.ask (R := S.Out) (.hash t (← each fun i => eval v (k i)))

variable [Inhabited V]

/-- Puts the values at their positions, if they are one for each position and then the padding, and runs the plan. -/
def root (pl : S.P) (ord : List S.Pos) (pad x : List V) : OptionT (Comp S.In S.Out) V :=
  let v p := ((ord.zip x).lookup p).getD default
  if x = ord.map v ++ pad then OptionT.lift (eval v pl) else failure

/-- The string whose digits name the links: the signed root, or the counter hash. -/
def digits (k : S.KL ⊕ S.KF) (x : V ⊕ S.DF) : Option (Fin S.counters) → OptionT (Comp S.In S.Out) V
  | some c => if Grinds k ∧ c < S.cap k then do
      let y ← OptionT.lift (Comp.ask (R := S.Out) (.ctr k x c))
      if S.accept k y then pure y else failure
    else failure
  | none => if Grinds k then failure else OptionT.mk (pure x.getLeft?)

def layer (k : S.KL ⊕ S.KF) (x : V ⊕ S.DF) (l : S.Layer) : OptionT (Comp S.In S.Out) V := do
  let y ← digits k x l.1
  root (plan k y) (order k y) [] l.2

def layers : List S.KL → V → List S.Layer → OptionT (Comp S.In S.Out) V
  | [], x, [] => pure x
  | k :: ks, x, l :: ls => do layers ks (← layer (.inl k) (.inl x) l) ls
  | _, _, _ => failure

/-- The verifier, for the public roots `pk`. -/
def verify (pk : V × V) (m : S.Msg) : S.Sig → Comp S.In S.Out Bool
  | .stateless r opened ls => do
    let d ← Comp.ask (R := S.Out) (.hashL r (S.bind .hashL pk m))
    let x ← OptionT.run (if S.allowed d then do
      layers (S.route d) (← root (S.few d) (S.opens d) (S.pad d) opened) ls else failure)
    pure (x = some pk.1)
  | .stateful p r l => do
    let d ← Comp.ask (R := S.Out) (.hashF r p (S.bind .hashF pk m))
    let x ← (layer (.inr p) (.inr d) l).run
    pure (x = some pk.2)

end
end Scheme
end Upgrade.ManyKeys

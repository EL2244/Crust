import Spec.Scheme
import Sylvanite.Spec.Quantum
/-! Keys, the five conditions, the signer and the game of Appendix G. -/
open Sylvanite Classical ENNReal
noncomputable section
namespace Upgrade.ManyKeys
open Scheme
variable {V : Type}

def Scheme.IsLink (S : Scheme V) (p : S.Pos) : Prop := ∃ k c j, p = S.link k c j
/-- Few-time roots and nodes of the trees of one-time keys: neither links nor inside a few-time key. -/
def Scheme.Node (S : Scheme V) (p : S.Pos) : Prop := ¬ S.IsLink p ∧ ¬ S.inner p
/-- The path leads from `p` to `r`, past nodes. -/
def Scheme.Climbs (S : Scheme V) : S.Pos → List (Σ t, Fin (S.ar t)) → S.Pos → Prop
  | p, [], r => p = r
  | p, ⟨t, i⟩ :: l, r => S.ins t i = p ∧ (∀ j ≠ i, S.Node (S.ins t j)) ∧ S.Climbs (S.out t) l r
/-- Each key signs the root below it, from `p` up to `r`. -/
def Scheme.Stacks (S : Scheme V) : S.Pos → List S.KL → S.Pos → Prop
  | p, [], r => p = r
  | p, k :: l, r => S.signs k = p ∧ S.Stacks (S.top (.inl k)) l r

/-- A value is a constant, a PRF output, or a hash of earlier values. -/
inductive Def (S : Scheme V)
  | const (v : V)
  | prf (a : S.Ad)
  | hash (t : S.Tw)

/-- A key: a scheme, how each value is made, the signature limit, and the conditions. Condition 1 and the rest of
conditions 4 and 5 are in the form of the oracles, the signer and the verifier. -/
structure Key (V : Type) extends Scheme V where
  dfn : Pos → Def toScheme
  rank : Pos → ℕ
  limit : ℕ
  /- Condition 2. -/
  out_eq : ∀ {p t}, dfn p = .hash t → out t = p
  earlier : ∀ {p t} i, dfn p = .hash t → rank (ins t i) < rank p
  own : ∀ {p p' a}, dfn p = .prf a → dfn p' = .prf a → p = p'
  apart : ∀ {p t} i, inner p → dfn p = .hash t → ¬ toScheme.IsLink (ins t i)
  /- Condition 3. -/
  links : ∀ {k c j k' c' j'}, link k c j = link k' c' j' →
    (⟨k, c, j⟩ : Σ k, Fin (ar (ends k)) × Fin (len k + 1)) = ⟨k', c', j'⟩
  chains : ∀ k, 0 < ar (ends k)
  start : ∀ k c, ∃ a, dfn (link k c 0) = .prf a
  next : ∀ k c j, dfn (link k c j.succ) = .hash (step k c j) ∧ ar (step k c j) = 1 ∧
    ∀ i, ins (step k c j) i = link k c j.castSucc
  last : ∀ k c, ins (ends k) c = link k c (.last _)
  lower : ∀ k y y', (toScheme.Grinds k → accept k y ∧ accept k y') → y ≠ y' → ∃ c, digit k y c < digit k y' c
  /- Condition 5. -/
  climbs : ∀ k, toScheme.Climbs (out (ends k)) (path k) (top k)
  topF : ∀ p, top (.inr p) = rootF
  stacked : ∀ d, allowed d → toScheme.Stacks (toScheme.pos (few d)) (route d) rootL
  nodes : toScheme.Node rootL ∧ toScheme.Node rootF ∧ ∀ k, toScheme.Node (signs k)
  fits : ∀ d, allowed d → toScheme.Fits (few d)
  reads : ∀ d p, allowed d → (p ∈ opens d ↔ toScheme.Reads p (few d)) ∧ (p ∈ opens d → ¬ toScheme.IsLink p)

namespace Key
variable (K : Key V)

/-- The key's own call under `t` makes the value at its position. -/
def Own (t : K.Tw) : Prop := K.dfn (K.out t) = .hash t
/-- The one-time key is a leaf of its tree, and is not pruned. -/
def Live (k : K.KL ⊕ K.KF) : Prop := K.Own (K.ends k) ∧ ∀ e ∈ K.path k, K.Own e.1
/-- The digest is allowed and its few-time key is not pruned. -/
def Usable (d : K.DL) : Prop := K.allowed d ∧ (∀ t, Calls t (K.few d) → K.Own t) ∧ ∀ k ∈ K.route d, K.Live (.inl k)

/-- The secret seeds, and the oracles under the key's public seed. -/
structure World where
  seed : K.Seed → V
  H : ∀ i : K.In, K.toScheme.Out i

instance [Inhabited V] : Nonempty K.World := ⟨⟨default, fun i => by cases i <;> exact Classical.arbitrary _⟩⟩
instance [Finite V] : Finite K.World :=
  have (i : K.In) : Finite (K.toScheme.Out i) := by cases i <;> infer_instance
  .of_injective (fun w => (w.seed, w.H)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)

variable {K} (w : K.World)

/-- The value at a position. -/
def val (p : K.Pos) : V :=
  match _h : K.dfn p with
  | .const v => v
  | .prf a => w.H (.prf (w.seed (K.seedV a)) a)
  | .hash t => w.H (.hash t fun i => val (K.ins t i))
termination_by K.rank p
decreasing_by exact K.earlier _ _h

def roots : V × V := (val w K.rootL, val w K.rootF)

/-- The counter and the string whose digits name the links. In WOTS+C, the least counter whose hash is accepted. -/
def grind (k : K.KL ⊕ K.KF) (x : V ⊕ K.DF) : Option (Option (Fin K.counters) × V) :=
  if Grinds k then
    ((List.finRange _).find? fun c => c.val < K.cap k ∧ K.accept k (w.H (.ctr k x c))).map fun c => (some c, w.H (.ctr k x c))
  else x.getLeft?.map (none, ·)

def signLayer (k : K.KL ⊕ K.KF) (x : V ⊕ K.DF) : Option K.Layer :=
  (grind w k x).map fun y => (y.1, (order k y.2).map (val w))

def digestL (m : K.Msg) (r : K.RL) : K.DL := w.H (.hashL r (K.bind .hashL (roots w) m))

/-- The first randomizer whose digest is usable. -/
def search (m : K.Msg) : Option K.RL :=
  (List.ofFn fun j => w.H (.prfL (w.seed K.seedL) (K.bind .prfL (roots w) m) j)).find? fun r => K.Usable (digestL w m r)

/-- The stateless signature with randomizer `r` and digest `d`. -/
def finishL (r : K.RL) (d : K.DL) : Option K.Sig :=
  ((K.route d).mapM fun k => signLayer w (.inl k) (.inl (val w (K.signs k)))).map
    (.stateless r ((K.opens d).map (val w) ++ K.pad d))

def signF (p : K.KF) (m : K.Msg) : Option K.Sig :=
  let r := w.H (.prfF (w.seed K.seedF) p (K.bind .prfF (roots w) m))
  (signLayer w (.inr p) (.inr (w.H (.hashF r p (K.bind .hashF (roots w) m))))).map (.stateful p r)

/-! ### The game -/

variable (K) in
/-- Calls that concern one key. -/
inductive Call
  | query (i : K.In)
  | pub
  | signL (m : K.Msg)
  | signF (p : K.KF) (m : K.Msg)
  | demand

variable (K) in
/-- The reply to a request: a signature or none, and whether the search for a randomizer was abandoned. -/
abbrev Answer : K.Call → Type
  | .query i => K.toScheme.Out i
  | .pub => V × V
  | .signL _ => Option K.Sig × Bool
  | .signF .. => Option K.Sig
  | .demand => K.Seed → V

variable (K) in
/-- The calls so far and their answers, newest first. -/
abbrev Past := List (Σ c, K.Answer c)

def count (s : K.Past) : ℕ := s.countP fun e => ∃ m, e.1 = .signL m
def Used (s : K.Past) (p : K.KF) : Prop := ∃ e ∈ s, ∃ m, e.1 = .signF p m
def Demanded (s : K.Past) : Prop := ∃ e ∈ s, e.1 = .demand
def Abandoned (s : K.Past) : Prop := ∃ m σ, ⟨.signL m, (σ, true)⟩ ∈ s
def Issued (s : K.Past) (m : K.Msg) (σ : K.Sig) : Prop :=
  (∃ b, ⟨.signL m, (some σ, b)⟩ ∈ s) ∨ ∃ p, ⟨.signF p m, some σ⟩ ∈ s

def answer (s : K.Past) : ∀ c, K.Answer c
  | .query i => w.H i
  | .pub => roots w
  | .signL m => if count s < K.limit then
      match search w m with
      | some r => (finishL w r (digestL w m r), false)
      | none => (none, true)
    else (none, false)
  | .signF p m => if K.Live (.inr p) ∧ ¬ Used s p then signF w p m else none
  | .demand => w.seed

/-! ### Covered digests -/

/-- The positions whose values follow from those in `B` and the constants by the key's hashes. -/
inductive Follows (B : K.Pos → Prop) : K.Pos → Prop
  | base {p} : B p → Follows B p
  | const {p v} : K.dfn p = .const v → Follows B p
  | hash {p t} : K.dfn p = .hash t → (∀ i, Follows B (K.ins t i)) → Follows B p

variable (K) in
/-- As many usable digests as the limit. -/
abbrev Draw := Fin K.limit → {d // K.Usable d}

def Covered (D : K.Draw) (d : K.DL) : Prop :=
  K.Usable d ∧ ∀ p ∈ K.opens d, Follows (fun p => K.Node p ∨ ∃ j, p ∈ K.opens (D j)) p

/-- The covered fraction of all digests, and `2^-ρ`. -/
def exposure (D : K.Draw) : ℝ≥0∞ := Pr (PMF.uniformOfFintype K.DL) (Covered D) + (Fintype.card K.RL : ℝ≥0∞)⁻¹

end Key

variable {U : Type} (K : U → Key V)

abbrev Call := Σ u, (K u).Call
abbrev Answer (c : Call K) : Type := (K c.1).Answer c.2
abbrev Forgery := Σ u, (K u).Msg × (K u).Sig
abbrev Attacker := Comp (Call K) (Answer K) (Forgery K)

variable {K}
/-- Only queries to the oracles are counted. -/
def cost : Call K → ℕ
  | ⟨_, .query _⟩ => 1
  | _ => 0

/-- The verifier on a forgery. -/
def check [Inhabited V] (f : Forgery K) : Comp (Call K) (Answer K) (Forgery K × Bool) := do
  let pk : V × V ← Comp.ask (R := Answer K) ⟨f.1, .pub⟩
  let ok ← (verify pk f.2.1 f.2.2).subst fun i => Comp.ask (R := Answer K) ⟨f.1, .query i⟩
  pure (f, ok)

/-- The attacker, and then the verifier. -/
def play [Inhabited V] (A : Attacker K) : Comp (Call K) (Answer K) (Forgery K × Bool) := A >>= check

/-- The uniform law on a finite type that is not empty. -/
def uniform (α : Type) [Finite α] [Nonempty α] : PMF α := @PMF.uniformOfFintype α (Fintype.ofFinite α) _

def reply (w : ∀ u, (K u).World) (c : Call K) (s : ∀ u, (K u).Past) : Answer K c × ∀ u, (K u).Past :=
  let a := Key.answer (w c.1) (s c.1) c.2
  (a, Function.update s c.1 (⟨c.2, a⟩ :: s c.1))

abbrev Outcome (K : U → Key V) := (Forgery K × Bool) × ∀ u, (K u).Past

def game [Fintype V] [Inhabited V] [Finite U] (A : Attacker K) : PMF (Outcome K) :=
  (uniform (∀ u, (K u).World)).bind fun w => (play A).run (fun c s => pure (reply w c s)) fun _ => []

/-- A valid signature that was not issued, under a key whose seeds were not demanded. -/
def Wins (o : Outcome K) : Prop :=
  o.1.2 = true ∧ ¬ Key.Demanded (o.2 o.1.1.1) ∧ ¬ Key.Issued (o.2 o.1.1.1) o.1.1.2.1 o.1.1.2.2
def Abandons (o : Outcome K) : Prop := ∃ u, Key.Abandoned (o.2 u)

/-! ### Quantum attackers -/

abbrev Input (K : U → Key V) := Σ u, (K u).In
abbrev Output (x : Input K) : Type := (K x.1).toScheme.Out x.2
instance [Inhabited V] (x : Input K) : Nonempty (Output x) := ⟨(Classical.arbitrary (K x.1).World).H x.2⟩

/-- A program that queries the oracles in superposition with the register `G`, and makes the other calls classically. -/
abbrev QProg (K : U → Key V) (G : Quantum.Reg (Input K)) := Quantum.Prog Output G (Call K) (Answer K)

/-- The attacker as the game meets it. -/
def QProg.den [Inhabited V] {G α} (A : QProg K G α) : Comp (Call K) (Answer K) α :=
  Quantum.den (fun x : Input K => Comp.ask (R := Answer K) ⟨x.1, .query x.2⟩) A

/-- The attacker, and then the verifier. -/
def qplay [Inhabited V] {G} (A : QProg K G (Forgery K)) : QProg K G (Forgery K × Bool) :=
  A >>= fun f => (check f).subst fun c => Comp.ask (R := SumR Quantum.OpR (Answer K)) (.inr c)

variable (K)
/-- The mean of the largest exposure, or of `2^-127` if that is larger. A key with no usable digest has limit 0. -/
def eps [Fintype V] [Finite U] [∀ u, Nonempty (K u).Draw] : ℝ≥0∞ :=
  Ex (uniform (∀ u, (K u).Draw)) fun D => max (2 / (Fintype.card V : ℝ≥0∞)) (⨆ u, Key.exposure (D u))
/-- The largest `2^-ρ` among keys with both usable and unusable digests. -/
def sigma : ℝ≥0∞ :=
  ⨆ u, ⨆ _ : (∃ d, (K u).Usable d) ∧ ∃ d, ¬ (K u).Usable d, (Fintype.card (K u).RL : ℝ≥0∞)⁻¹

end Upgrade.ManyKeys

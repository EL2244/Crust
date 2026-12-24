import Block.Engine.Proof.RedrawCalc
import Block.Engine.Proof.RedrawRear
import Block.Engine.Proof.RunInv
open Common Moulin.Base Moulin.Sampler
noncomputable section
namespace MoulinBlock.Engine
export Moulin (Sampler.w)
export Moulin.Engine (Base.each_apply Redraw.Step)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G}

def Ran (L : Layout G) (κ : Kept G) (g₀ : Coin) : Prop :=
  ∃ out ∈ κ.out, (program L κ.cells g₀ κ.signs).Ran ⟨g₀, 0, []⟩ κ.seen (some out) κ.h
theorem mem_support_prior (u : Secrets) : u ∈ prior.support := by
  have hs : spread 13.2 (weights 13 0) ≠ 0 := by
    refine mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.2 ?_)
    norm_num [weights, List.range', Sampler.w]
  simp only [prior, mem_support_bind', mem_support_pure']
  refine ⟨u.1, mem_support_flat _, (u.2.1, u.2.2.1), mem_support_flat _, u.2.2.2, ?_, rfl⟩
  rw [PMF.mem_support_iff, Base.each_apply]
  exact prod_ne_zero_iff.2 fun l _ h => by
    rw [Gauss.gauss_apply hs, ENNReal.ofReal_eq_zero] at h
    exact h.not_gt (div_pos (Gauss.rho_pos _ _) (Gauss.theta_pos' hs _))

def before (_ : Task G) : ℕ := 2
def Sends (t : Task G) (j : Party G) (hs : Hist G) (m : Sent G) : Prop :=
  (hs = [] → m.echo = none) ∧ (m.echo = some .one ↔ hs.length = 1) ∧
  (m.echo = some .four → t.to.isSome ∧ hs.length = before t) ∧ m.echo ≠ some .final ∧
  (j ∈ t.old → ∀ y ∈ hs[0]?, ∀ e, y.2.body.ring (.line (.ua j e)) = y.1.body.ring (.line (.ua j e)))
def Holds (D : Scene G) (j : Party G) (lo : Inputs) (fresh : Option (Spot → Fq))
    (hs : Hist G) (o : Option (Kept G)) : Prop := ∀ κ ∈ o,
  (∃ y₁ ∈ hs[0]?, ∃ y₂ ∈ hs[1]?, κ.given = y₂.2.given ∧ (j ∈ D.t.old → y₂.1.dealing = D.dealing j κ.σ lo ∧ κ.lo = lo) ∧
    (j ∉ D.t.old → κ.σ = 0) ∧ ∀ z ∈ fresh, ∀ v,
      κ.σ (.inl v) = z v - cell (D.rest y₁.2.body.ring y₁.1.body.ring (y₁.2.rest.getD 0) (.ph v.1)) v.2) ∧
  (D.t.to.isSome → ∃ y₄ ∈ hs[before D.t]?, ∃ y₅ ∈ hs[before D.t + 1]?, y₄.1.echo = some .four ∧ κ.h.g = y₄.2.g ∧
    κ.h.y = y₅.2.body.y ∧ (j ∈ D.t.new → κ.h.y j = said κ.h.g κ.given)) ∧
  (j ∈ D.t.old → ∃ g₀, Ran D.L κ g₀)

variable (ρ : Rules G) (s : Crs G) (π : Trapdoor G) (i : ℕ) (u u' : Secrets)
abbrev mode (b : Bool) : Mode F := hybrid ρ s π i (some (veil u)) b
def upto (d : Digest G) (n : ℕ) : Digest G := (d.1, d.2.drop (d.2.length - n))
def looseOf (c : ℕ) (a : Run G) : Inputs := if c = i ∧ a.Leads then u.2 else a.x.loose
def freshOf (c : ℕ) (a : Run G) : Option (Spot → Fq) := if c = i ∧ a.Leads then some u.1 else none
def Posted (w : World G) (a : Run G) (hs : Hist G) (m : Sent G) : Prop :=
  Sends a.dg.1 a.party hs m ∧ (hs = [] → m.body.ring = a.first) ∧ ∀ e ∈ m.echo, a.party ∈ e.senders a.dg.1 →
    w.tag e (upto a.dg hs.length) a.party = some ⟨a.party, e, upto a.dg hs.length, m.dealing, m.coin⟩
structure Logged (w : World G) (c : ℕ) (a : Run G) (hs : Hist G) : Prop where
  length : hs.length = a.dg.2.length
  past : ∀ n m r, hs[n]? = some (m, r) → Posted w a (hs.take n) m ∧ (∃ y ∈ a.dg.2.reverse[n]?, r.body = y.body) ∧
    r.rest = a.rest ∧ (m.echo = some .one → r.given = a.given) ∧
    (m.echo = some .four → w.fours.lookup (upto a.dg n).near = some r.g)
  wait : ∀ e k, a.wait = some (e, k) → ∃ m, e = m.echo ∧ Posted w a hs m ∧ ∀ r, Obeys (Sends a.dg.1 a.party)
    (Holds (scene ρ s a.dg.1) a.party (looseOf i u c a) (freshOf i u c a)) (hs ++ [(m, r)]) (k r).run
  kept : Holds (scene ρ s a.dg.1) a.party (looseOf i u c a) (freshOf i u c a) hs a.kept
  sound : a.Leads → ∀ κ ∈ a.kept, (scene ρ s a.dg.1).Sound a.sums a.first a.rest κ
def Ready (w : World G) (d : Digest G) : Prop := (d.1.new \ G.C).Nonempty ∧ w.NearTagged .four d ∧ w.NearTagged .one d.rid
def Listed (w : World G) (st : Tossed G) : Prop := st.length = w.fours.length ∧ ∀ d g, w.fours.lookup d = some g →
  ∃ v, (d.1.to.getD 0, v, g) ∈ st ∧ v none = w.points ρ s d none ∧ ∀ j ∈ d.1.new \ G.C, v (some j) = w.holds d j

def AtGate (w : World G) (c : ℕ) (a : Run G) : Prop :=
  w.runs[c]? = some a ∧ a.Leads ∧ a.kept.isSome ∧ w.Tagged .final a.dg
def past (w : World G) (a : Run G) : Account G := w.past ρ s a (a.kept.getD ⟨0, 0, none, ⟨0, 0, []⟩, 0, [], 0, 0⟩)
def hid (c : ℕ) (a : Run G) : Secrets :=
  (fun v => a.kept.elim 0 (·.σ) (.inl v) + cell (a.parts ρ s (.ph v.1)) v.2, looseOf i u c a)
def entry (a : Account G) (out : Option Results) (u : Secrets) : Option (Outputs G) := out.map (a.entry u)
def Passes {σ : Type} (takes : Task G → σ → Prop) (t : Task G) (out : Option Results) (st : σ) : Prop := out.isSome ∧ takes t st

def Under (d : Digest G) : Prop := ∃ r ∈ d.2.getLast?, ∃ h ∈ (honest d.1.old).head?, r.nonces h = .inl i
def shift (t : Task G) : Points G := fun o => t.to.elim 0 fun r =>
  (fun p => (base (ρ.lay t) t p).on (Sum.elim (u'.1 - u.1) 0) +
    ∑ e ∈ range (G.t r - 1), o.elim 0 node ^ (e + 1) * nth (u'.2.1 - u.2.1) e p,
   fun l => ((u'.2.2.2 l : Common.Fq) - u.2.2.2 l) + ∑ e ∈ range (G.t r - 1), o.elim 0 nodeq ^ (e + 1) * nth (u'.2.2.1 - u.2.2.1) e l)
def Static (t : Task G) : Prop :=
  (∀ p c, (ρ.lay t).Shown t p c → (ρ.lay t).exact u.1 (.inr (p, c)) = (ρ.lay t).exact u'.1 (.inr (p, c))) ∧
  ∀ c ∈ t.new ∩ G.C, shift ρ u u' t (some c) = 0
def Agrees (t : Task G) (j : Party G) (κ : Kept G) : Prop :=
  (j ∈ t.new → said κ.h.g (shift ρ u u' t (some j)) = 0) ∧ ((honest t.old).head? = some j → Static ρ u u' t ∧
    ∀ y ∈ κ.seen, y.1.on ((ρ.lay t).exact u.1) = y.1.on ((ρ.lay t).exact u'.1))
def move (t : Task G) (j : Party G) (κ : Kept G) : Kept G := { κ with
  σ := κ.σ + if (honest t.old).head? = some j then (ρ.lay t).exact u'.1 - (ρ.lay t).exact u.1 else 0
  given := κ.given + shift ρ u u' t (some j)
  lo := if (honest t.old).head? = some j then u'.2 else κ.lo }
def Fails (t : Task G) (j : Party G) (o : Option (Kept G)) : Prop := ∀ κ ∈ o, ¬ Agrees ρ u u' t j κ
def Mates (t : Task G) (j : Party G) (p p' : Steps G (Kept G)) : Prop :=
  Twin (if (honest t.old).head? = some j then shift ρ u u' t else 0) (shift ρ u u' t (some j)) (Fails ρ u u' t j)
    (Fails ρ u u' t j) (fun o o' => o' = o.map (move ρ u u' t j) ∧ ∀ κ ∈ o, Agrees ρ u u' t j κ) p.run p'.run
def Moved (c : ℕ) (a : Run G) : Prop := c = i ∧ a.Leads ∨ Under i a.dg ∧ 2 ≤ a.dg.2.length
structure Shifted (a a' : Run G) : Prop where
  same : a' = { a with given := a'.given, wait := a'.wait, kept := a'.kept }
  given : a'.given = a.given + if 2 ≤ a.dg.2.length then shift ρ u u' a.dg.1 (some a.party) else 0
  wait : Option.Rel (fun y y' => y.1 = y'.1 ∧ ∀ r r', Akin (shift ρ u u' a.dg.1 (some a.party)) y.1 r r' →
    Mates ρ u u' a.dg.1 a.party (y.2 r) (y'.2 r')) a.wait a'.wait
  kept : a'.kept = a.kept.map (move ρ u u' a.dg.1 a.party) ∧ ∀ κ ∈ a.kept, Agrees ρ u u' a.dg.1 a.party κ
  static : a.Leads → Static ρ u u' a.dg.1
def retag (τ : Tag G) : Tag G := if (honest τ.dg.1.old).head? = some τ.party ∧ τ.echo = .one ∧ Under i τ.dg then
  { τ with dealing := τ.dealing + shift ρ u u' τ.dg.1 } else τ
structure Linked (w w' : World G) : Prop where
  (fours : w'.fours = w.fours) (passed : w'.passed = w.passed) (tags : w'.tags = w.tags.map (retag ρ i u u'))
  length : w'.runs.length = w.runs.length
  runs : ∀ c a, w.runs[c]? = some a → ∃ a', w'.runs[c]? = some a' ∧ (¬ Moved i c a → a' = a) ∧
    (Moved i c a ∨ ¬ a.Leads ∧ a.dg.2.length ≤ 1 → Shifted ρ u u' a a')
def Lost (w : World G) : Prop := ∃ c a, w.runs[c]? = some a ∧ Moved i c a ∧ Fails ρ u u' a.dg.1 a.party a.kept ∧
  ∀ y ∈ a.wait, ∀ r o, Shared.Circuit.Leaf (y.2 r).run o → Fails ρ u u' a.dg.1 a.party o
def Agreed (w : World G) : Prop := ∃ a ∈ w.runs[i]?, a.Leads ∧ ∀ j ∈ (a.dg.1.old ∪ a.dg.1.new) \ G.C,
  ∃ b ∈ w.runs, b.party = j ∧ b.dg.held j = a.dg.held j ∧ ∃ κ ∈ b.kept, Agrees ρ u u' a.dg.1 j κ

variable (H : Bytes → Out) (U : Upper F) (base : U.σ → Tossed G) (coins : U.σ → Tossed G → U.σ)
  (takes : Task G → U.σ → Prop)
def step (b : Bool) : Step (Move.Reply (F := F)) (World G × U.σ) := fun x y =>
  (lawMove H U ρ s (mode ρ s π i u b) x y.1 y.2).map fun r => (r.1.1, r.1.2, r.2)
def Inv (y : World G × U.σ) : Prop := Reach ρ s (mode (F := F) ρ s π i u false) y.1 ∧ Listed ρ s y.1 (base y.2)
def Stop (x : Move F) (y : World G × U.σ) : Prop := ∃ v a, x = .pass i v ∧ AtGate y.1 i a ∧ i ∉ y.1.passed ∧
  Passes takes a.dg.1 (a.kept.bind (·.out)) y.2
def enters (v : F.W) (e : Option (Outputs G)) (w : U.σ) : PMF (Option F.T × U.σ) :=
  e.elim (.pure (none, w)) fun e => distM H (U.enter v e w)
def anew (y : World G × U.σ) (u : Secrets) : PMF Secrets :=
  given prior (y.1.runs[i]?.elim (fun _ => True) fun a => (past ρ s y.1 a).Agrees u)
def land : (x : Move F) → World G × U.σ → Secrets → PMF (x.Reply × World G × U.σ)
  | .pass _ v, y, u => (enters H U v (y.1.runs[i]?.bind fun a => entry (past ρ s y.1 a) (a.kept.bind (·.out)) u) y.2).map
      fun r => (r.1, if r.1.isSome then { y.1 with passed := i :: y.1.passed } else y.1, r.2)
  | x, y, u => step ρ s π i u H U false x y
def Blurred (w w' : U.σ) : Prop := ∃ c, w' = coins w c ∧ c.length = (base w).length
def Sim (y y' : World G × U.σ) : Prop := Linked ρ i u u' y.1 y'.1 ∧ Blurred U base coins y.2 y'.2
def Won (y : World G × U.σ) : Prop := i ∈ y.1.passed ∧ Agreed ρ i u u' y.1
structure Ctx : Prop where
  (ok : G.Ok) (rules : ρ.Ok) (law : IdealRules H U base coins takes ρ.lay)
end MoulinBlock.Engine.Redraw

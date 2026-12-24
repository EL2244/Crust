import Gyre.Reshare.Proof.Inv
import Gyre.Engine.Proof.CarryDefs
/-! # Carrying a win from the real game to the middle game -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header opensOf Valid Twin walk together)
variable {p : Setup} {Γ : Suite} (G : Γ.Good) (H : Bytes → Out) (E : Rho → Mat)

def Name.view : Name p → View p | .born _ _ _ V .. => V | .moved _ _ _ _ V => V
/-- The prepared attempts of a signing batch in the clear, read along its transcript. -/
def readyOf (ω : Coins p) (b : Used p) : List (Γ.Ready Fq) :=
  match b.sid.1.kind, b.view with
  | .sign name _ B, .dealt D h :: V =>
    let n := size b.sid D
    ((walk (together true Γ.rounds ((List.range (min B ((n - 2944) / Γ.len))).map fun a =>
      Γ.prepare (E name.key.1) fun i => tapeClear ω b.sid D h (2944 + Γ.len * a + i))) V).getD []).filterMap
        fun | .ret r => r | _ => none
  | _, _ => []
/-- The key material of a key generation in the clear. -/
def materialOf (ω : Coins p) (b : Used p) : Option (Material Fq) :=
  match b.view with
  | .dealt D h :: V => (walk (keyPrepare fun i => tapeClear ω b.sid D h (2944 + i)) V).join
  | _ => none
/-- The honest dealers of a batch, with their processes. -/
def Used.Deals (b : Used p) (i : Party p) (m : ℕ) : Prop :=
  ∃ D h V, b.view = .dealt D h :: V ∧ i ∈ D ∧ i ∉ p.C ∧ b.sid.2 i = some m
/-- What a record looks like if some run without luck ends in it. -/
structure Record.Formed (π : Record p) (N : ℕ) : Prop where
  key : ∃ b c, π.key = some b ∧ b.sid.1.kind = .keygen c
  uses : ∀ b ∈ π.uses, b.sid.1.name.isSome
  fit : ∀ b ∈ π.batches, b.sid.1.Ok ∧ b.sid.1.Fit ∧ ∀ old new, b.sid.1.kind = .reshare old new → new.Fit
  /-- The batch that made a sharing comes before each batch that uses it, with the same dealings. -/
  order : ∀ l b r, π.batches = l ++ b :: r → ∀ n ∈ b.sid.1.name, ∃ b' ∈ l, b'.sid = n.sid ∧ b'.view.head? = n.view.head?
  nodup : (π.batches.map (·.sid)).Nodup
  head : ∀ b ∈ π.batches, ∃ D h V, b.view = .dealt D h :: V ∧ b.sid.1.com.T ≤ #D ∧ D ⊆ b.sid.1.com.members ∧ (skeleton Γ H E b.sid b.view).2 = true ∧
    (skeleton Γ H E b.sid b.view.dropLast).2 = false ∧
    (∀ i ∈ D, i ∉ p.C → (∃ k ∈ h i, k.points = none) ∧ ∃ m ∈ b.sid.2 i, m < p.procs) ∧ ∀ i ∈ D, i ∈ p.C → ∃ k ∈ h i, k.points.isSome
  apart : ∀ b ∈ π.batches, ∀ b' ∈ π.batches, ∀ i i' m, b.Deals i m → b'.Deals i' m → b = b' ∧ i = i'
  calls : π.calls.Nodup ∧ π.calls.length ≤ N ∧ ∀ c ∈ π.calls, ∃ b ∈ π.uses, b.sid = c.1 ∧ b.sid.1.kind matches .sign ..
/-- How the real coins `ω₁` stand to the coins `ω₂`, the key `k` and the draws `δ` of the middle game. -/
structure Linked (π : Record p) {N : ℕ} (ω₁ ω₂ : Coins p) (k : KeyDraw) (δ : Fin N → G.Draw) : Prop where
  same : ∀ m, (∀ b ∈ π.batches, ∀ i, ¬ b.Deals i m) → ω₁.of m = ω₂.of m
  padded : ∀ b ∈ π.batches, ∀ i m, b.Deals i m → ∀ t, ∀ c ∈ b.sid.1.com.padded,
    b.sid.1.com.at (dealt ω₁ b.sid.1.com m t) c = b.sid.1.com.at (dealt ω₂ b.sid.1.com m t) c
  /-- The sharings that batches of the record make agree on the padded set of the committee that takes them. -/
  keys : ∀ b ∈ π.batches, ∀ n : Name p, n.sid = b.sid → n.view.head? = b.view.head? → ∀ i, ∀ c ∈ n.com.padded,
    (keyPoly Γ H E ω₁ n i).eval (n.com.point c) = (keyPoly Γ H E ω₂ n i).eval (n.com.point c)
  header : ∀ b ∈ π.batches, ∀ D h V, b.view = .dealt D h :: V → ∀ i m, b.Deals i m → ∀ k ∈ h i,
    header (rowsOf b.sid) (dealt ω₁ b.sid.1.com m) k.gamma = header (rowsOf b.sid) (dealt ω₂ b.sid.1.com m) k.gamma
  true : ∀ b ∈ π.batches, ∀ D h V s1, b.view = .dealt D h :: V → (clear Γ H E ω₁ b.sid D h s1).True V →
    ∀ s2, (clear Γ H E ω₂ b.sid D h s2).True V
  key : ∀ b ∈ π.key, TrueView Γ H E ω₁ b.sid b.view → (materialOf ω₁ b).isSome → materialOf ω₁ b = some k.material
  ready : ∀ b ∈ π.uses, TrueView Γ H E ω₁ b.sid b.view → ∀ name w B, b.sid.1.kind = .sign name w B →
    ∀ (j : Fin N) a, π.calls[j.val]? = some (b.sid, a) → ∀ r ∈ (readyOf E ω₁ b)[a]?, r = G.ready (E name.key.1) (Γ.pub r) (δ j)
def ThetaExists : Prop := ∀ (p : Setup) (Γ : Suite) (G : Γ.Good) H E (N : ℕ) (π : Record p), π.Formed (Γ := Γ) H E N →
  ∃ Θ : Coins p × KeyDraw × (Fin N → G.Draw) ≃ Coins p × KeyDraw × (Fin N → G.Draw), ∀ x,
    Linked G H E π (Θ x).1 x.1 x.2.1 x.2.2

/-- The shift of a pad. In a group of a used batch, each honest member's change of its local value is moved onto its pad with
the group's first locked member. -/
def shift (π : Record p) (ω₁ ω₂ : Coins p) (x : PadIn p) : Fq :=
  let (sid, V, G', v, i, j) := x
  match π.batches.find? (·.sid = sid) with
  | none => 0
  | some b =>
    let gap (a : Party p) : Fq := sid.1.com.weight G' a *
      (((sharing Γ H E ω₂ sid V).1.front.2.1.getD v 0 - (sharing Γ H E ω₁ sid V).1.front.2.1.getD v 0).eval (sid.1.com.point a))
    if i < j ∧ i ∈ G' ∧ j ∈ G' ∧ i ∉ p.C ∧ j ∉ p.C ∧ (skeleton Γ H E sid V).2 = false then
      if (G' ∩ b.lockers).min = j then gap i else if (G' ∩ b.lockers).min = i then -gap j else 0
    else 0
/-- The oracles of the real run: the pads are shifted. -/
def shifted (π : Record p) (ω₁ ω₂ : Coins p) : (z : Ask p) → z.Reply ≃ z.Reply
  | .inl _ => Equiv.refl _
  | .inr x => Equiv.addRight (shift (Γ := Γ) H E π ω₁ ω₂ x)
abbrev Cache (p : Setup) := List (Sid p × View p × List Fq)
/-- The state of the middle game beside the real state `s`. -/
structure Beside (g : ℕ) (ω₁ ω₂ : Coins p) (s s' : State p) (z : (Cache p × ℕ) × ℕ × List Bytes) : Prop where
  state : s' = { s with disk := s.disk.map fun x => (x.1, x.2.1, if Descends g s x.2.1 then
    fun i => (keyPoly Γ H E ω₂ x.2.1 i).eval (x.2.1.com.point x.1) else x.2.2) }
  count : z.1.2 = (calls g s).length ∧ z.2.1 = (calls g s).length
  /-- The cache holds the true vectors at the places of the sets that have begun. -/
  cache : ∀ y, y ∈ z.1.1 ↔ ∃ sid V₀ k e, OnLine g s sid ∧ (sid, V₀, k) ∈ s.first ∧ k ≠ 0 ∧
    e ∈ Engine.chain (fun V => (sharing Γ H E ω₁ sid V).1.map (eval 0)) Γ.joint V₀ ∧ y = (sid, e.1, e.2)
  log : ∀ m ∈ z.2.2, ∃ name, Descends g s name ∧ (∃ i, (s.stored i name).isSome) ∧ s.Excused name.root m
/-- The real host with shifted pads, and the host of the middle game. -/
def hostReal (π : Record p) (ω₁ ω₂ : Coins p) (mv : Move p) (s : State p × Unit) :
    Act p Empty (fun _ => Unit) (List Fq × State p × Unit) :=
  (hostPlain Γ H E ω₁ mv s).via fun
    | .inl e => e.elim
    | .inr z => shifted (Γ := Γ) H E π ω₁ ω₂ z <$> call (R := Two (fun _ : Empty => Unit) Ask.Reply) (.inr z)
/-- One move, of a kind that `kind` marks, gets twin answers. -/
def StepTwin (kind : ∀ {p : Setup}, Move p → Prop) : Prop := ∀ (p : Setup) (Γ : Suite) (G : Γ.Good) H E (g N : ℕ) (π : Record p)
  (ω₁ ω₂ : Coins p) (k : KeyDraw) (δ : Fin N → G.Draw), Linked G H E π ω₁ ω₂ k δ →
  ∀ mv, kind mv → ∀ s s' z, Hopeful Γ H E g N π ω₁ s → Beside (Γ := Γ) H E g ω₁ ω₂ s s' z →
    Twin (fun y y' => Hopeful Γ H E g N π ω₁ y.2.1 → y.1 = y'.1 ∧ Beside (Γ := Γ) H E g ω₁ ω₂ y.2.1 y'.2.1 y'.2.2)
      (hostReal (Γ := Γ) H E π ω₁ ω₂ mv (s, ())) (hostMiddle Γ H E G g ω₂ k δ mv (s', z))
def StepParts : Prop := StepTwin fun mv => (mv matches .parts ..) ∨ (mv matches .pad _)
def StepRelease : Prop := StepTwin fun mv => mv matches .release _
def StepReceive : Prop := StepTwin fun mv => mv matches .receive ..
def StepOther : Prop :=
  StepTwin fun mv => ¬ ((mv matches .parts ..) ∨ (mv matches .pad _) ∨ (mv matches .release _) ∨ (mv matches .receive ..))
/-- A hopeful state has a well-formed record. -/
def HopefulFormed : Prop := ∀ (p : Setup) (Γ : Suite) (_ : Γ.Good) H E (g N : ℕ) (π : Record p) ω s,
  Hopeful Γ H E g N π ω s → π.Formed (Γ := Γ) H E N
/-- At the end the forged key is the key of the middle game. -/
def KeyIs : Prop := ∀ (p : Setup) (Γ : Suite) (G : Γ.Good) H E (g N : ℕ) (π : Record p) (ω₁ ω₂ : Coins p) (k : KeyDraw)
  (δ : Fin N → G.Draw) s name, Linked G H E π ω₁ ω₂ k δ → Hopeful Γ H E g N π ω₁ s →
  Descends g s name → ∀ i, (s.stored i name).isSome → name.key = (k.2.2, image (E k.2.2) k.key) ∧
    (fun c => (keyPoly Γ H E ω₁ name c).eval 0) = modq k.key.1
end Gyre.Reshare

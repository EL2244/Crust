import Aggregate.Counted.Statement
import Common.Laws
/-! # The forger as three steps around the player -/
noncomputable section
namespace Aggregate.Forgers
open Classical Common Cost Form Function
variable {Γ : Scheme} [Inhabited Γ.Sig] {F : Form Γ (noDigest Γ.Sig)} [Unique F.Salt] {U : ℕ} {Y : Type}
  (said : Y → F.Sub × F.proof.Pf) (u : Fin U) {Q : Type} {R : Q → Type}

abbrev Log (F : Form Γ (noDigest Γ.Sig)) := F.proof.In → Option F.proof.Out
/-- The keys, the messages signed under the guessed key, whether that key is corrupt, and the log. -/
abbrev State (F : Form Γ (noDigest Γ.Sig)) (U : ℕ) := (Fin U → Γ.PK × Γ.SK) × (Bytes → Prop) × Prop × Log F
abbrev Low (Γ : Scheme) := Prog (Empty ⊕ Bytes) (Signs Γ)
def cell (c : F.proof.In) (T : Log F) : Prog Q R (F.proof.Out × Log F) :=
  (T c).elim ((fun v => (v, update T c (some v))) <$> sample (unif F.proof.Out)) fun v => pure (v, T)
variable (F) in
def first (pk : Γ.PK) : Low Γ ((Fin U → Γ.PK) × State F U) :=
  (fun made => (fun i => (update made u (pk, (made u).2) i).1, update made u (pk, (made u).2), fun _ => False, False, fun _ => none)) <$>
    each U fun _ => inside Γ.keygen
def host : (x : Move F U) → State F U → Low Γ (Reply F U x × State F U)
  | .inl x, s => if x.1 = u then (fun r => (r, s.1, update s.2.1 x.2 True, s.2.2)) <$> call (R := Signs Γ) (.inr x.2)
      else (·, s) <$> inside (Γ.sign (s.1 x.1).2 x.2)
  | .inr (.inl i), s => pure ((s.1 i).2, s.1, s.2.1, s.2.2.1 ∨ i = u, s.2.2.2)
  | .inr (.inr c), s => (fun r => (r.1, s.1, s.2.1, s.2.2.1, r.2)) <$> cell c s.2.2.2
def pick (pk : Γ.PK) (signed : Bytes → Prop) (l : List (Γ.PK × Bytes)) : Option (Γ.PK × Bytes) :=
  l.foldl (fun a e => a.elim (if e.1 = pk ∧ ¬ signed e.2 then some e else none) some) none
def last (y : Y) (s : State F U) : Low Γ (Bytes × Γ.Sig) :=
  (fun r => forged said y (if r.1 ∧ ¬ s.2.2.1 then pick (s.1 u).1 s.2.1 (F.asserts (said y).1) else none) r.2) <$>
    (check said y).serve cell s.2.2.2
def layered (B : Player F U Y) : Γ.Forger (Bytes × Γ.Sig) := fun pk =>
  first F u pk >>= fun y => (B y.1).serve (host u) y.2 >>= fun r => last said u r.1 r.2
end Aggregate.Forgers

import Common.Hops.Gains
import Rime.Model.OpenForm
import Rime.Model.Signing
noncomputable section
namespace Rime.Recorded
open Classical Finset Function Shared.Games Common
variable {G : Setting} {Q : Type} {R : Q → Type}
abbrev Log (G : Setting) := List (Party G × Note G)
def points (l : Log G) : List Bytes := l.flatMap fun | (_, .answer _ pts) => pts.map (·.2) | _ => []
def heads (hash : Bytes → Prog Q R Out) : List Bytes → Prog Q R (List (Bytes × Bytes))
  | [] => pure []
  | x :: l => do let o ← hash x; let r ← heads hash l; pure ((x, take 48 o) :: r)
def Gave (l : Log G) (has : Bytes → Prop) (i : Party G) (ct : Dig) (k : ℕ) : Prop :=
  ∃ pts x, (i, .answer ct pts) ∈ l ∧ (k, x) ∈ pts ∧ has x
abbrev Notion (G : Setting) := Log G → (msg : Bytes) → (has : Bytes → Prop) → Prop
def Released : Notion G := fun l msg has => ∃ (S : SignerSet G) (ct : Dig) (k : ℕ),
  (∃ j, (j, .bind S ct msg) ∈ l) ∧ ∀ j ∈ S.1, Honest j → Gave l has j ct k
def Opened : Notion G := fun l msg has => ∃ (S : SignerSet G) (ct : Dig) (k : ℕ),
  (∀ j ∈ S.1, Honest j → (j, .bind S ct msg) ∈ l) ∧ ∃ i ∈ S.1, Gave l has i ct k
def zero : Bytes := List.replicate 48 0
def verdict (Trivial : Notion G) (hash : Bytes → Prog Q R Out) (k : PK) (l : Log G) (ctx M y : Bytes) : Prog Q R Bool := do
  let a ← pointOf hash k (format ctx M) y; let c ← heads hash (points l)
  pure (decide (ctx.length < 256 ∧ a.isSome ∧ ¬ (y.take 48 ≠ zero ∧ Trivial l (format ctx M) fun x => (x, y.take 48) ∈ c)))
def game (T : Signer G) (Trivial : Notion G) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  { Rime.game T .released with
    last := fun f s => Hop.lower <| s.description.elim (pure false) fun p => do
      (← (check p f.recoveryData).run).elim (pure false) fun g =>
        verdict Trivial (fun y => call (Ora.f y)) g.pk (under s.log g.gid) f.ctx f.msg f.first }

def Open : Prop := ∀ (ℓ : Line) (W : World ℓ.n) A,
  (game (Open.signer ℓ W) Opened).chance A ≤ (Rime.game (Open.signer ℓ W) .released).chance A
def Masked : Prop := ∀ (ρ : Row) (W : World ρ.n) A (v : Gains) (N : ℕ), v.Bounds Call.isOra A → Sends Call.isOra A N →
  (game (Masked.signer ρ W) Released).chance A ≤ (Rime.game (Masked.signer ρ W) .released).chance A +
    max 0 (v.search 1 ((16 * ρ.K + 12) * (N + 2)) (1 / 2 ^ 384))
def Order : Prop :=
  (∀ (ℓ : Line) (W : World ℓ.n) A, #W.C < ℓ.t → let T := Open.signer ℓ W
    (Rime.game T .weak).chance A ≤ (game T Opened).chance A ∧ (Rime.game T .weak).chance A ≤ (Rime.game T .released).chance A) ∧
  (∀ (ρ : Row) (W : World ρ.n) A, let T := Masked.signer ρ W
    (Rime.game T .weak).chance A ≤ (game T Released).chance A ∧ (Rime.game T .weak).chance A ≤ (Rime.game T .released).chance A) ∧
  ∀ (G : Setting) (T : Signer G) A, (∀ x, Countable (T.A x)) → (Rime.game T .released).chance A ≤ (Rime.game T .strong).chance A
end Rime.Recorded

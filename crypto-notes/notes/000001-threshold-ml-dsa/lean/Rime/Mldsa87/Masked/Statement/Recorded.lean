import Common.Hops.Gains
import Rime.Mldsa87.Masked.Model.Signing
/-! # The masked form at ML-DSA-87: the win on the challenge hash

A fourth win of the inner game reads c̃ in place of the challenge input. A valid signature is trivial if its c̃ is not
zero and each honest signer of a session on the message recorded, for one attempt, an input whose hash begins with
this c̃. Any other valid signature wins. Masked bounds this win by the released win plus a term for a hash that begins
with 64 zero bytes. Order places the weak win under this win and under the released win, and the released win under
the strong one. No claim places this win under the strong win. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Recorded
open Classical Finset Function Shared.Games Common
variable {G : Setting} {Q : Type} {R : Q → Type}
/-- The records under one key. -/
abbrev Log (G : Setting) := List (Party G × Note G)
/-- The challenge inputs that the records name. -/
def points (l : Log G) : List Bytes := l.flatMap fun | (_, .answer _ pts) => pts.map (·.2) | _ => []
/-- Each input with its c̃, read again from FIPS 204's hash. -/
def heads (hash : Bytes → Prog Q R Out) : List Bytes → Prog Q R (List (Bytes × Bytes))
  | [] => pure []
  | x :: l => do let o ← hash x; let r ← heads hash l; pure ((x, take 64 o) :: r)
/-- Party i recorded, for attempt k of the session ct, an input that meets has. -/
def Gave (l : Log G) (has : Bytes → Prop) (i : Party G) (ct : Dig) (k : ℕ) : Prop :=
  ∃ pts x, (i, .answer ct pts) ∈ l ∧ (k, x) ∈ pts ∧ has x
/-- A notion of a trivial signature, on the records, the formatted message and a test on inputs. -/
abbrev Notion (G : Setting) := Log G → (msg : Bytes) → (has : Bytes → Prop) → Prop
/-- Some honest party bound a session on the message, and each honest signer of that session recorded an input that meets
has for one and the same attempt. -/
def Released : Notion G := fun l msg has => ∃ (S : SignerSet G) (ct : Dig) (k : ℕ),
  (∃ j, (j, .bind S ct msg) ∈ l) ∧ ∀ j ∈ S.1, Honest j → Gave l has j ct k
/-- The string of 64 zero bytes, which stands for an attempt with no pick. -/
def zero : Bytes := List.replicate 64 0
/-- The context has under 256 bytes, and the string y verifies and is not trivial. Its first 64 bytes are its c̃, and a c̃
of zero is never trivial. -/
def verdict (Trivial : Notion G) (hash : Bytes → Prog Q R Out) (k : PK) (l : Log G) (ctx M y : Bytes) : Prog Q R Bool := do
  let a ← pointOf hash k (format ctx M) y; let c ← heads hash (points l)
  pure (decide (ctx.length < 256 ∧ a.isSome ∧ ¬ (y.take 64 ≠ zero ∧ Trivial l (format ctx M) fun x => (x, y.take 64) ∈ c)))
/-- The inner game with this verdict on the first string as its last step. -/
def game (T : Signer G) (Trivial : Notion G) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  { Mldsa87.game T .released with
    last := fun f s => Hop.lower <| s.description.elim (pure false) fun p => do
      (← (check p f.recoveryData).run).elim (pure false) fun g =>
        verdict Trivial (fun y => call (Ora.f y)) g.pk (under s.log g.gid) f.ctx f.msg f.first }

/-- The win on the challenge hash is at most the released win plus the gain of a search for an answer of FIPS 204's hash
that begins with 64 zero bytes, with (16 K + 12)(N + 2) calls beside the adversary's own. -/
def Masked : Prop := ∀ (ρ : Row) (W : World ρ.n) A (v : Gains) (N : ℕ), v.Bounds Call.isOra A → Sends Call.isOra A N →
  (game (Masked.signer ρ W) Released).chance A ≤ (Mldsa87.game (Masked.signer ρ W) .released).chance A +
    max 0 (v.search 1 ((16 * ρ.K + 12) * (N + 2)) (1 / 2 ^ 512))
/-- The weak win is no likelier than the win on the challenge hash or the released win, and the released win is no
likelier than the strong win. -/
def Order : Prop :=
  (∀ (ρ : Row) (W : World ρ.n) A, let T := Masked.signer ρ W
    (Mldsa87.game T .weak).chance A ≤ (game T Released).chance A ∧ (Mldsa87.game T .weak).chance A ≤ (Mldsa87.game T .released).chance A) ∧
  ∀ (G : Setting) (T : Signer G) A, (∀ x, Countable (T.A x)) → (Mldsa87.game T .released).chance A ≤ (Mldsa87.game T .strong).chance A
/-- The two claims together. -/
def Claims : Prop := Masked ∧ Order
end Rime.Mldsa87.MaskedForm.Recorded

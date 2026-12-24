import Refine.RimeEarned.Statement.Calls
/-! # Witness: a run of the translated calls

The further sessions of a run may repeat the seed, the fresh bytes, the requests and the replies of the first. -/
noncomputable section
namespace Refine.RimeEarned
open Aeneas Aeneas.Std Result rime_earned rime_earned.capped
open Aeneas.Std.alloc.vec (Vec)
/-- The kind of key whose secret a signer holds in memory. -/
def secretKind : signer.Secret → Kind | .Fixed _ => .fixed | .Pieces _ => .pieces | .Groups _ => .groups
variable [rime_earned.Ext]

/-- The process y gives the replies r to the requests q of Commit and Open, and ends as y' with the state s. -/
def Opens (y : process.Process) (c : Array U8 32#usize) (f : file.File) (set : U64) (fresh : Array U8 48#usize) (q r : ℕ → Vec U8)
    (s : session.Opened) (y' : process.Process) : Prop :=
  ∃ s₁ y₁, session.Process.commit y c fresh (q 0).deref = ok (.Ok (s₁, r 0), y₁) ∧ session.Committed.open s₁ y₁ c f set (q 1).deref = ok (.Ok (s, r 1), y')
/-- The process y opens n further sessions, number j on q j and r j, and ends as y'. -/
def Refills (y : process.Process) (c : Array U8 32#usize) (f : file.File) (set : U64) (q r : ℕ → ℕ → Vec U8) : ℕ → process.Process → Prop
  | 0, y' => y' = y
  | n + 1, y' => ∃ y₁ fresh s, Refills y c f set q r n y₁ ∧ Opens y₁ c f set fresh (q n) (r n) s y'
/-- A new process takes x up and runs a session to the request of Respond, at which it waits. It then opens n further sessions, on
q' and r', and gives its response. -/
def Answers (x : signer.Signer) (f : file.File) (set : U64) (ctx msg : Slice U8) (q r : ℕ → Vec U8) (n : ℕ) (q' r' : ℕ → ℕ → Vec U8) : Prop :=
  ∃ machine label c date fresh y₀ y₁ y₂ y₃ y₄ y₅ y₆ s₂ s₃ s₄ s₅ s₆ gid, process.Process.new machine label = ok y₀ ∧
    y₀.admit c = ok y₁ ∧ y₁.take_up x date = ok (true, y₂) ∧ Opens y₂ c f set fresh q r s₂ y₃ ∧
    s₂.refine y₃ c f (q 2).deref = ok (.Ok (s₃, r 2)) ∧ s₃.reveal y₃ c gid ctx msg (q 3).deref = ok (.Ok (s₄, r 3)) ∧
    s₄.sign y₃ c (q 4).deref = ok (.Ok (s₅, r 4)) ∧ s₅.respond y₃ c (q 5).deref = ok (.Err (.Wait s₅ (r 5)), y₄) ∧
    Refills y₄ c f set q' r' n y₅ ∧ s₅.respond y₅ c (q 6).deref = ok (.Ok (s₆, r 6), y₆)
/-- The coordinator y makes the requests q from the replies r, hears that signers wait, opens n further sessions, asks again and
takes the responses. -/
def Steers (y : coordinator.Coordinator) (set : U64) (ctx msg : Slice U8) (q r : ℕ → Vec (Vec U8)) (n : ℕ) (q' r' : ℕ → ℕ → Vec (Vec U8)) :
    Prop :=
  ∃ seed d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ d l z, y.begin set seed = ok (.Ok (d₀, q 0)) ∧
    d₀.committed y (r 0).deref = ok (.Ok (d₁, q 1)) ∧ d₁.opened y (r 1).deref = ok (.Ok (d₂, q 2)) ∧
    d₂.refined y (r 2).deref = ok (.Ok d₃) ∧ d₃.reveal y ctx msg = ok (.Ok (d₄, q 3)) ∧ d₄.revealed y (r 3).deref = ok (.Ok (d₅, q 4)) ∧
    d₅.flagged y (r 4).deref = ok (.Ok d₆) ∧ d₆.ask y = ok (some (d₇, q 5)) ∧ d₇.responded y (r 5).deref = ok (.Ok (d₈, .Waiting l)) ∧
    (∀ j < n, ∃ seed' e₀ e₁, y.begin set seed' = ok (.Ok (e₀, q' j 0)) ∧ e₀.committed y (r' j 0).deref = ok (.Ok (e₁, q' j 1))) ∧
    d₈.again y = ok (.Ok (d₉, q 6)) ∧ d₉.responded y (r 6).deref = ok (.Ok (d, z))
omit [rime_earned.Ext] in
/-- Under some outside calls, the signers of a group on the row with this number, which hold secrets of the kind k, and the
coordinator install a file and run a session through a wait of at most refill sessions to the responses. -/
def SessionRuns (number : ℕ) (k : Kind) : Prop := ∃ (_ : rime_earned.Ext) (φ : Fns), Computes φ ∧
  ∃ x g b f y set ctx msg q r n q' r', IsGroup x g ∧ g.ρ.number = number ∧ n ≤ g.refill ∧ file.File.install x b = ok (.Ok f) ∧
    coordinator.Coordinator.new x f = ok (.Ok y) ∧ Steers y set ctx msg q r n q' r' ∧
    ∀ l < g.ρ.T, ∃ p a, IsSigner p a ∧ secretKind p.secret = k ∧ a.g = g ∧ a.i = (g.ρ.members set.val)[l]! ∧ Answers p f set ctx msg
      (fun e => (q e).val[l]!) (fun e => (r e).val[l]!) n (fun j e => (q' j e).val[l]!) fun j e => (r' j e).val[l]!
omit [rime_earned.Ext] in
/-- Under some outside calls, a store that is held under a group of row 13 passes step 1 of Keys, and its signer can be read. -/
def StoreMet : Prop := ∃ (_ : rime_earned.Ext) (φ : Fns), Computes φ ∧ ∃ p a, IsSigner p a ∧ a.g.ρ.number = 13 ∧
  ∃ s, p.secret = .Groups s ∧ groups.store.Store.serves s p.g p.i = ok true
end Refine.RimeEarned

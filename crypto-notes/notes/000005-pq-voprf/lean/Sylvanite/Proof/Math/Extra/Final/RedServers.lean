import Sylvanite.Spec.Final.Client
/-!
An adversary against the servers as an environment for clients: the environment runs the servers
itself and leaves the honest clients' calls to the client game.
-/
namespace Sylvanite.Final.Scheme
open Model
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R} {α : Type}

/-- The servers, the client session behind each session that the adversary carries, and the number
of client sessions. -/
abbrev Carry := S.Servers × List (Option ℕ) × ℕ

/-- Loads the key as number `n` and starts session `n` under it. -/
def loadStart (sk : S.SK) (pk tag : Bytes) (xs : List Bytes) (n : ℕ) :
    Env M Leak (List Leak × Option Bytes) := do
  let a ← call (RG := Cli.Ans Leak) (.load (.full pk (some (S.ref sk))))
  let b ← call (RG := Cli.Ans Leak) (.start n tag xs)
  pure (a.1 ++ b.1, b.2)

noncomputable def carry : ∀ q : Srv, S.Carry → Env M Leak (q.Ans Leak × S.Carry)
  | .session i t xs shown, (s, m, n) =>
    match s.keys[i]? with
    | some (some k) => do
      let (l, req) ← S.loadStart k.1 k.2 t xs n
      let some req := req | pure ((l, none, none, none), s, m, n + 1)
      let (l₂, resp) ← alone (hon (S.blindEval k.1 t req))
      let some resp := resp | pure ((l ++ [l₂], some req, none, none), s, m, n + 1)
      let (l₃, out) ← call (RG := Cli.Ans Leak) (.finish n resp)
      pure ((l ++ l₂ :: l₃, some req, some resp, if shown then out else none), s, m, n + 1)
    | _ => pure (([], none, none, none), s, m, n)
  | .start i t xs, (s, m, n) =>
    match s.keys[i]? with
    | some (some k) => (·, s, m ++ [some n], n + 1) <$> S.loadStart k.1 k.2 t xs n
    | _ => pure (([], none), s, m ++ [none], n)
  | .finish j resp, (s, m, n) =>
    match m[j]? with
    | some (some a) => (fun o => ((o.1, o.2.isSome), s, m, n)) <$>
        call (RG := Cli.Ans Leak) (.finish a resp)
    | _ => pure (([], false), s, m, n)
  | q, (s, m, n) => (fun o => (o.1, o.2, m, n)) <$> alone (hon (S.servers q s))

noncomputable def asEnv (A : M.Adv Srv (Srv.Ans Leak) α) : Env M Leak α :=
  Prod.fst <$> wrap S.carry A ({}, [], 0)

end Sylvanite.Final.Scheme

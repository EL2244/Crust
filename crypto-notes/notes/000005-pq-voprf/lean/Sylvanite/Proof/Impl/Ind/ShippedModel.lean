import Sylvanite.Spec.Ind.Shipped
import Sylvanite.Proof.Impl.Tokens.View
import Sylvanite.Proof.Math.Tokens.Machine
import Sylvanite.Proof.Math.Final.Basic
/-! The client of Spec/Ind/Shipped.lean over the clients of the core games. -/
open Aeneas Aeneas.Std sylvanite_bridge
namespace Sylvanite.Ind.Shipped
open Final hiding Bytes
open Final.Model Final.Scheme Impl Impl.Tok Tok Tok.Engine Holder holder
variable (g : Config) (shows : Bool) (sh : sylvanite_core.scheme.Shape)
  {Q : Type} {R : Q → Type} {M : Model Q R} {Leak : Type} (short : Bytes → Comp Q R (Option Bytes))

/-- The ideal world, the outputs kept, the game's number of each object's key, and the loads. -/
structure Mid where
  w : (ℕ → Ideal g) × (Option Bytes × ℕ) × Seats := (fun _ => {}, (none, 0), {})
  out : ℕ → ℕ → List Bytes := fun _ _ => []
  key : ℕ → ℕ := fun _ => 0
  loads : ℕ := 0

/-- The simulator's calls as calls of the clients, on key `i` and inputs `xs`. The state counts the loads and
takes the outputs. -/
def turn (i : ℕ) (xs : List Bytes) : ∀ q : Core Unit, ℕ × List Bytes → Env M Leak (q.Ans Leak × ℕ × List Bytes)
  | .load l, s => (·, s.1 + 1, s.2) <$> call (RG := Cli.Ans _) (.load l)
  | .start _ t _, s => (·, s) <$> call (RG := Cli.Ans _) (.start i t xs)
  | .finish j resp, s => (fun o => ((o.1, o.2.map fun _ => []), s.1, o.2.getD s.2)) <$>
      call (RG := Cli.Ans _) (.finish j resp)
  | .value .., s => pure ([], s)

def jobOf : Call → ℕ | .Blind c .. | .Finalize c .. | .Cancel c => c.val | _ => 0

noncomputable def mid : ∀ q : Wire, Mid g → Env M Leak (q.Ans × Mid g)
  | .step n (.collect c), s => pure <| match (s.w.1 n).job c.val with
    | .got .. => ((0, some (.ok (if shows then s.out n c.val else []))), { s with
        w := (Function.update s.w.1 n { s.w.1 n with job := Function.update (s.w.1 n).job c.val .over }, s.w.2) })
    | _ => (unmade, s)
  | .step n (.on v c e), s =>
    let k := (((s.w.1 n).link v).join.map (·.no)).getD s.w.2.1.2
    (fun o => (o.1.1, ⟨o.1.2, Function.update s.out n (Function.update (s.out n) (jobOf c) o.2.2),
        if (s.w.2.2.seat k).loaded then s.key else Function.update s.key k s.loads, o.2.1⟩)) <$>
      wrap (turn (s.key k) (((s.w.1 n).inputs (jobOf c)).getD []))
        (Ideal.world shows () (keeper g sh short) (.step n (.on v c e)) s.w) (s.loads, s.out n (jobOf c))
  | q, s => (fun o => (o.1.1, { s with w := o.1.2, loads := o.2.1 })) <$>
      wrap (turn 0 []) (Ideal.world shows () (keeper g sh short) q s.w) (s.loads, [])

noncomputable def midPlay {α} (A : M.Adv Wire Wire.Ans α) : Env M Leak α := Prod.fst <$> wrap (mid g shows sh short) A {}

/-- The code plays the game of the model. -/
def Follows {T K St Sk E} (I : sylvanite_core.scheme.Scheme T K St Sk E) (S : Scheme Q R Leak) (M : Model Q R) : Prop :=
  ∀ {α} (A : M.Adv Wire Wire.Ans α),
    M.run (Prod.fst <$> Model.serve (real I g shows) A (fun _ => {}, {})) = S.withClients ⊤ (midPlay g shows sh short A)

end Sylvanite.Ind.Shipped

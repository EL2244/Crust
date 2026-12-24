import Sylvanite.Spec.Tokens.Unlink
/-!
Ideal tokens. The clients of Spec/Tokens/Unlink.lean run with requests on inputs of zeros, which hide nonce and
challenge, and with placeholders for the outputs. A token gets its nonce and authenticator only when it is shown, from its public parts and its key.
-/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok
open Final Final.Model

/-- The reference of each key loaded, the keys validated with their proof (oldest first), and for each session the
reference of its key and its number of inputs. -/
structure Notes where
  keys : List (Option Bytes) := []
  valid : List (Bytes × Bytes) := []
  sess : List (Bytes × ℕ) := []

def blankInput (x : Bytes) : Bytes := List.replicate x.length 0

variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}

/-- Between the clients and the OPRF. Each output of session `j` is replaced by the number `j`. -/
def blank : ∀ q : Cli (List Bytes), Notes → Scheme.Env M Leak (q.Ans Leak × Notes)
  | .load l, s => (fun r => (r, { s with
      keys := s.keys ++ [r.2]
      valid := s.valid ++ match (generalizing := false) l, r.2 with | .full pk _, some ref => [(ref, pk)] | _, _ => [] })) <$>
      call (RG := Cli.Ans Leak) (.load l)
  | .start k tag xs, s => (fun r => (r, { s with sess := s.sess ++ [((s.keys.getD k none).getD [], xs.length)] })) <$>
      call (RG := Cli.Ans Leak) (.start k tag (xs.map blankInput))
  | .finish j resp, s => (fun r => ((r.1, r.2.map fun _ => List.replicate (s.sess.getD j ([], 0)).2 (be num(digestBytes) j)), s)) <$>
      call (RG := Cli.Ans Leak) (.finish j resp)

/-- A uniform nonce, and the value at the new input of the function that the session's key defines (empty if it has
none). -/
noncomputable def fresh (s : Notes) (t : Token) (ext : Bytes) : Comp Q R Token := do
  let ref := (s.sess.getD (t.auth.foldl (fun n c => 256 * n + c.toNat) 0) ([], 0)).1
  let t := { t with nonce := List.ofFn (← Comp.coin (PMF.uniformOfFintype (Fin 32 → Byte))) }
  let y ← (s.valid.lookup ref).elim (pure none) fun pk => S.fn pk ref ext t.input
  pure { t with auth := y.getD [] }

open Classical in
/-- The header that is shown in place of `h`. -/
noncomputable def renew (s : Notes) (h : Bytes) : Comp Q R Bytes :=
  if e : ∃ p : Token × Bytes, p.1.WF ∧ h = headerOf p.1 p.2 then
    (headerOf · e.choose.2) <$> fresh S s e.choose.1 e.choose.2
  else pure []

noncomputable def renewAll (s : Notes) : ∀ q : UQ, q.Ans Leak → Comp Q R (q.Ans Leak)
  | .reveal _, some h => some <$> renew S s h
  | .pair .., some h => do pure (some (← renew S s h.1, ← renew S s h.2))
  | _, a => pure a

/-- As `tokenClients`, but the headers shown are made afresh. -/
noncomputable def idealClients (k : Kind) (lim : ℕ∞) (q : UQ) (w : World × Notes) :
    Scheme.Env M Leak (q.Ans Leak × World × Notes) := do
  let ((a, w'), s) ← wrap blank (tokenClients k lim false q w.1) w.2
  (·, w', s) <$> alone (hon (renewAll S s q a))

noncomputable def realTokens (k : Kind) (lim : ℕ∞) (b : Bool) (A : M.Adv UQ (UQ.Ans Leak) Bool) : Scheme.Env M Leak Bool :=
  Prod.fst <$> wrap (tokenClients k lim b) A {}

noncomputable def idealTokens (k : Kind) (lim : ℕ∞) (A : M.Adv UQ (UQ.Ans Leak) Bool) : Scheme.Env M Leak Bool :=
  Prod.fst <$> wrap (idealClients S k lim) A ({}, {})

end Sylvanite.Tok

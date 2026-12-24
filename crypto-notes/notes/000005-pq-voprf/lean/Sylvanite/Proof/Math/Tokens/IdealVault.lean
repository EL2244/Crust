import Sylvanite.Spec.Tokens.Ideal
import Sylvanite.Proof.Impl.Tokens.View
import Sylvanite.Proof.Math.Tokens.VaultMain
/-! The vault of the ideal tokens. -/
open ENNReal
namespace Sylvanite.Tok.Vault
open Final Final.Model Final.Scheme Client
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R} {ρ : Type}

/-- The left side of each call, answered by `cli`. -/
def leftOf (cli : ∀ q : Cli (List Bytes), ρ → Comp Q R (q.Ans Leak × ρ)) : ∀ q : Cli Sides, ρ → Comp Q R (q.Ans Leak × ρ)
  | .load l => cli (.load l)
  | .start k t x => cli (.start k t x.1)
  | .finish j r => cli (.finish j r)

/-- `blank` over the clients. -/
noncomputable def blankBe (lim : ℕ∞) :
    ∀ q : Cli (List Bytes), Notes × S.Clients → Comp Q R (q.Ans Leak × Notes × S.Clients)
  | .load l, s => (fun o => (o.1, { s.1 with
      keys := s.1.keys ++ [o.1.2]
      valid := s.1.valid ++ match l, o.1.2 with | .full pk _, some ref => [(ref, pk)] | _, _ => [] }, o.2)) <$>
      S.clients lim (.load l) s.2
  | .start k tag xs, s => (fun o => (o.1,
      { s.1 with sess := s.1.sess ++ [((s.1.keys.getD k none).getD [], xs.length)] }, o.2)) <$>
      S.clients lim (.start k tag (xs.map blankInput)) s.2
  | .finish j resp, s => (fun o => ((o.1.1, o.1.2.map fun _ =>
      List.replicate (s.1.sess.getD j ([], 0)).2 (be num(digestBytes) j)), s.1, o.2)) <$> S.clients lim (.finish j resp) s.2

/-- The new nonce and authenticator for a record. -/
noncomputable def freshOf (s : Notes) (r : Rec) : Comp Q R (Bytes × Bytes) :=
  (fun t => (t.nonce, t.auth)) <$> fresh S s ⟨r.inp.kind, [], r.inp.digest, r.inp.keyId, r.out⟩ r.tag

noncomputable def idealParty (lim : ℕ∞) :
    ∀ q : VQ, V × Notes × S.Clients → Comp Q R (q.Ans Leak × V × Notes × S.Clients)
  | .reveal i, (v, t) =>
    match v.hidden i with
    | some r => (fun o => (some o, v.close i, t)) <$> freshOf S t.1 r
    | none => pure (none, v, t)
  | .pair i i', (v, t) =>
    match v.hidden i, v.hidden i' with
    | some r, some r' => if i ≠ i' ∧ r.Same r' then do
        pure (some (← freshOf S t.1 r, ← freshOf S t.1 r'), (v.close i).close i', t)
      else pure (none, v, t)
    | _, _ => pure (none, v, t)
  | q, s => eager S (leftOf (blankBe S lim)) id false ⊤ false q s

/-- The ideal vault is the one reached after both hops, for at most `2 ^ digestBits` sessions. -/
def HopIdeal (M : Model Q R) : Prop := ∀ (lim : ℕ∞) (b : Bool) (A : VAdv M Leak Bool) (m : ℕ),
  Calls A VQ.wStart m → m ≤ 2 ^ num(digestBits) →
    M.run (Prod.fst <$> serve (idealParty S lim) A ({}, {}, {})) =
      M.run (Prod.fst <$> serve (fnParty S true lim b) A ({}, [], {}))

end Sylvanite.Tok.Vault

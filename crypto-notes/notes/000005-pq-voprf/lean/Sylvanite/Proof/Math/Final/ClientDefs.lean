import Sylvanite.Spec.Lemmas.Math.Final.ClientDefs
import Sylvanite.Proof.Math.Final.ClientTools
/-! The intermediate worlds and wrappers of the client proofs. -/
open ENNReal
namespace Sylvanite.Final
open Model
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α : Type}

/-- Clients that hold one key per reference: the first that was validated. -/
structure Canon (CK St : Type) where
  refs : Scheme.Refs := []
  tbl : List (Bytes × Bytes × CK) := []
  sessions : List (Option ((Bytes × Bytes × List Bytes) × St)) := []
  rejected : ℕ := 0

def Canon.key {CK St} (s : Canon CK St) (k : ℕ) : Option CK :=
  ((s.refs.getD k none).bind (s.tbl.lookup ·)).map (·.2)

namespace Scheme
variable (S : Scheme Q R Leak)

/-- The scheme with another client. -/
abbrev client {St : Type} (bl : S.CK → Bytes → List Bytes → Comp Q R (Leak × Option (Bytes × St)))
    (fin : St → Bytes → Comp Q R ((Leak × Option (List Bytes)) × St)) : Scheme Q R Leak :=
  { S with St := St, blind := bl, finalize := fin }

def canon (lim : ℕ∞) : ∀ q : Cli (List Bytes), Canon S.CK S.St →
    Comp Q R (q.Ans Leak × Canon S.CK S.St)
  | .load (.full pk ref), s => (fun o => (([o.1], o.2.map S.cref), { s with
      refs := s.refs ++ [o.2.map S.cref]
      tbl := s.tbl ++ o.2.toList.map fun k => (S.cref k, pk, k) })) <$> S.validate pk ref
  | .load (.short sh ref), s =>
    if ref ∉ s.tbl.map Prod.fst then pure (([], none), { s with refs := s.refs ++ [none] }) else
    (fun o => (([o.1], (o.2.map S.cref).filter (· = ref)),
      { s with refs := s.refs ++ [(o.2.map S.cref).filter (· = ref)] })) <$> S.stored sh ref
  | .start k t xs, s =>
    match s.key k with
    | some ck => (fun o => (([o.1], o.2.map Prod.fst), { s with
        sessions := s.sessions ++ [o.2.map fun o => ((S.cref ck, t, xs), o.2)] })) <$> S.blind ck t xs
    | none => pure (([], none), { s with sessions := s.sessions ++ [none] })
  | .finish j resp, s =>
    match s.sessions[j]? with
    | some (some (a, st)) => if lim ≤ s.rejected then pure (([], none), s) else
      (fun o => (([o.1.1], o.1.2), { s with
        sessions := s.sessions.set j (some (a, o.2))
        rejected := s.rejected + if o.1.2.isSome then 0 else 1 })) <$> S.finalize st resp
    | _ => pure (([], none), s)

noncomputable def withCanon (lim : ℕ∞) (A : Env M Leak α) : PMF α :=
  M.run (Prod.fst <$> serve (S.canon lim) A {})

/-- Loads short keys itself and starts every session under the first key of its reference. The
state: the references, the number of the first key of each, and the number of keys loaded. -/
def unshort : ∀ q : Cli (List Bytes), Refs × List (Bytes × ℕ) × ℕ →
    Env M Leak (q.Ans Leak × (Refs × List (Bytes × ℕ) × ℕ))
  | .load (.full pk ref), s =>
    (fun o => (o, s.1 ++ [o.2], s.2.1 ++ o.2.toList.map (·, s.2.2), s.2.2 + 1)) <$>
      call (RG := Cli.Ans Leak) (.load (.full pk ref))
  | .load (.short sh ref), s =>
    if ref ∉ s.2.1.map Prod.fst then pure (([], none), s.1 ++ [none], s.2) else
    (fun o => (([o.1], (o.2.map S.cref).filter (· = ref)),
      s.1 ++ [(o.2.map S.cref).filter (· = ref)], s.2)) <$> alone (hon (S.stored sh ref))
  | .start k t xs, s => (·, s) <$> call (RG := Cli.Ans Leak)
      (.start (((s.1.getD k none).bind (s.2.1.lookup ·)).getD s.2.2) t xs)
  | .finish j r, s => (·, s) <$> call (RG := Cli.Ans Leak) (.finish j r)

/-- Keeps the limit on errors of Finalize. -/
def limit (lim : ℕ∞) : ∀ q : Cli (List Bytes), ℕ → Env M Leak (q.Ans Leak × ℕ)
  | .finish j r, n => if lim ≤ n then pure (([], none), n) else
      (fun o => (o, n + if o.1.isEmpty || o.2.isSome then 0 else 1)) <$>
        call (RG := Cli.Ans Leak) (.finish j r)
  | q, n => (·, n) <$> call (RG := Cli.Ans Leak) q

/-- Runs the clients itself and repeats each load. -/
def loader (lim : ℕ∞) : ∀ q : Cli (List Bytes), S.Clients → Env M Leak (q.Ans Leak × S.Clients)
  | .load l, s => do
    let _ ← call (RG := Cli.Ans Leak) (Cli.load (I := List Bytes) l)
    alone (hon (S.clients lim (.load l) s))
  | q, s => alone (hon (S.clients lim q s))

/-- The judge of `keyAdv`. -/
def keyJudge (good : Bytes → Bytes → Comp Q R Bool) (s : S.Clients) : Comp Q R Bool :=
  every (s.pinned.map (fun v => pure (v.1 == v.2)) ++
    s.valid.map (fun v => (· && s.valid.lookup v.1 == some v.2) <$> good v.2 v.1) ++
    s.short.map fun v => (s.valid.lookup v.1).elim (pure false) fun pk =>
      (· == some v.2) <$> S.shorten pk)

/-- `keyAdv` with a limit. -/
noncomputable def keyBad (good : Bytes → Bytes → Comp Q R Bool) (lim : ℕ∞) (A : Env M Leak α) :
    ℝ≥0∞ := M.run (serve (S.clients lim) A {} >>= fun o => hon (S.keyJudge good o.2)) false

theorem keyAdv_eq (good) (A : Env M Leak α) : S.keyAdv good A = S.keyBad good ⊤ A := rfl

/-- The part of `KeyLaws` that does not concern sessions. -/
structure LoadLaws (H : ∀ q, R q) : Prop where
  validate : ∀ pk r, ∃ o, Gives H (S.validate pk r) o
  shorten : ∀ pk, ∃ o, Gives H (S.shorten pk) o
  stored : ∀ sh r, ∃ o, Gives H (S.stored sh r) o
  same : ∀ pk r r' l l' ck ck', Gives H (S.validate pk r) (l, some ck) →
    Gives H (S.validate pk r') (l', some ck') → S.cref ck = S.cref ck' → ck = ck'
  short : ∀ pk r l ck sh l' ck', Gives H (S.validate pk r) (l, some ck) →
    Gives H (S.shorten pk) (some sh) → Gives H (S.stored sh (S.cref ck)) (l', some ck') → ck' = ck

theorem KeyLaws.load {S : Scheme Q R Leak} {H} (h : S.KeyLaws H) : S.LoadLaws H :=
  ⟨h.validate, h.shorten, h.stored, h.same, h.short⟩

end Scheme
end Sylvanite.Final

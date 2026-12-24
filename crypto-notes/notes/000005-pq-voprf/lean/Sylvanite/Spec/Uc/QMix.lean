import Sylvanite.Spec.Uc.Quantum
import Sylvanite.Spec.Final.RedSlim
import Sylvanite.Spec.Lemmas.Eqns.Spec.Oracle
/-!
From an environment whose clients load any key to one whose clients load honest keys only. It makes
all keys first and runs the other sessions itself, on an oracle that it changes in two ways: it
programs some entries, and it answers the inputs that name another key from a table of its own.
-/
namespace Sylvanite.Final.Uc
open Quantum Model
variable {Q : Type} {R : Q → Type} {Leak α : Type} [DecidableEq Q]

/-- The query that reads `L` where it has an entry. -/
noncomputable def overQuery {M : Reg Q} (L : Log Q R) (q : Query R M) : Query R M where
  at' w := (q.at' w).filter fun c => (L.get c).isNone
  σ H := q.σ fun c => (L.get c).getD (H c)
  dom w c h := q.dom w c (Option.filter_eq_some_iff.1 h).1
  reads H H' w h := q.reads _ _ w fun c e => by
    cases e' : L.get c with
    | some r => rfl
    | none => simpa using h c (by simp [e, e'])
  keeps H w := by rw [q.keeps]

/-- A client for keys of the adversary. `start` also returns the entries that it programs. -/
structure Inside (S : Scheme Q R Leak) where
  St : Type
  /-- The inputs that name a key other than the listed ones. -/
  foreign : List Bytes → Q → Bool
  start : S.CK → Bytes → List Bytes → Comp Q R ((Leak × Option (Bytes × St)) × Log Q R)
  finish : St → Bytes → Comp Q R ((Leak × Option (List Bytes)) × St)

variable {S : Scheme Q R Leak} (I : Inside S)

namespace Inside
structure State (I : Inside S) where
  live : List (Option (Bytes × Bytes)) := []
  labels : List (ℕ × Bytes) := []
  /-- A held key is a number outside or a key inside; so is a session. -/
  held : List (Option (ℕ ⊕ S.CK)) := []
  sessions : List (Option (ℕ ⊕ I.St)) := []
  /-- The loads and starts passed on so far. -/
  loads : ℕ := 0
  starts : ℕ := 0
  /-- The references validated inside. -/
  valid : List Bytes := []
  rejected : ℕ := 0
  /-- Programmed entries, and the table. -/
  patch : Log Q R := []
  table : Log Q R := []
  /-- A client accepted the reference of a key that was not announced. -/
  early : Bool := false
  /-- The key, tag and inputs of each session started inside. -/
  asked : List (S.CK × Bytes × List Bytes) := []

variable [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q} {free : Q → Prop}
  (made : List (Scheme.Given Leak))

/-- The references of the keys made. -/
def refs (made : List (Scheme.Given Leak)) : List Bytes := made.filterMap fun g => g.2.map Prod.snd

/-- A hash query on the changed oracle. -/
noncomputable def look (P : Log Q R) (q : Q) (T : Log Q R) : Comp Q R (R q × Log Q R) :=
  match P.get q with
  | some r => pure (r, T)
  | none => if I.foreign (refs made) q then Comp.coin (ro (unif R) q T) else (·, T) <$> Comp.ask q

noncomputable def run {β} (c : Comp Q R β) (s : I.State) : Env (qrom R M) free Leak (β × I.State) :=
  (fun o => (o.1, { s with table := o.2 })) <$> alone (hon (c.sim (I.look made s.patch) s.table))

noncomputable def out (q : Call free) : Env (qrom R M) free Leak (q.Ans R Leak) := call (RG := Call.Ans R Leak) q

/-- A call on key `i`, if it was announced. -/
noncomputable def onLive (s : I.State) (i : ℕ) (q : Call free) (d : q.Ans R Leak) :
    Env (qrom R M) free Leak (q.Ans R Leak × I.State) :=
  if (s.live.getD i none).isSome then (·, s) <$> out q else pure (d, s)

/-- Passes a load on. -/
noncomputable def pass (l : Load) (s : I.State) : Env (qrom R M) free Leak ((List Leak × Option Bytes) × I.State) :=
  (fun r => (r, { s with held := s.held ++ [r.2.map fun _ => .inl s.loads], loads := s.loads + 1 })) <$>
    out (.cli (.load l))

/-- Sorts an accepted key by its reference. A key of the adversary is held inside. An honest one is passed on
under that reference if it was announced; otherwise it is refused and `early` is set. -/
noncomputable def sort (pk : Bytes) (o : Leak × Option S.CK) (s : I.State) :
    Env (qrom R M) free Leak ((List Leak × Option Bytes) × I.State) :=
  match o.2 with
  | none => pure (([o.1], none), { s with held := s.held ++ [none] })
  | some ck =>
    if S.cref ck ∉ refs made then
      pure (([o.1], some (S.cref ck)),
        { s with held := s.held ++ [some (.inr ck)], valid := S.cref ck :: s.valid })
    else if s.live.any (·.any (·.2 = S.cref ck)) then I.pass (.full pk (some (S.cref ck))) s
    else pure (([o.1], none), { s with held := s.held ++ [none], early := true })

noncomputable def answer (lim : ℕ∞) : ∀ q : Call free, I.State →
    Env (qrom R M) free Leak (q.Ans R Leak × I.State)
  | .hash q h, s => (·, s) <$> out (.hash q h)
  | .key src, s =>
    let r := if src.any (· ∈ s.labels) then ([], none) else made.getD s.live.length ([], none)
    pure (r, { s with live := s.live ++ [r.2], labels := src.toList ++ s.labels })
  | .corrupt i, s => I.onLive s i (.corrupt i) none
  | .upkeep i, s => I.onLive s i (.upkeep i) ([], none)
  | .eval i t req, s => I.onLive s i (.eval i t req) ([], none)
  | .value i t x, s => I.onLive s i (.value i t x) ([], none)
  | .check i t x y, s => I.onLive s i (.check i t x y) ([], false)
  | .cli (.load (.full pk ref)), s => do
    let (o, s) ← I.run made (S.validate pk ref) s
    I.sort made pk o s
  | .cli (.load (.short sh ref)), s =>
    if ref ∈ refs made then I.pass (.short sh ref) s
    else if ref ∉ s.valid then pure (([], none), { s with held := s.held ++ [none] }) else do
    let (o, s) ← I.run made (S.stored sh ref) s
    pure (([o.1], o.2.map S.cref), { s with held := s.held ++ [o.2.map .inr] })
  | .cli (.start k t xs), s =>
    match s.held[k]?.join with
    | none => pure (([], none), { s with sessions := s.sessions ++ [none] })
    | some (.inl k') => (fun r => (r, { s with
        sessions := s.sessions ++ [r.2.map fun _ => .inl s.starts], starts := s.starts + 1 })) <$>
        out (.cli (.start k' t xs))
    | some (.inr ck) => (fun o => (([o.1.1.1], o.1.1.2.map Prod.fst), { o.2 with
        sessions := s.sessions ++ [o.1.1.2.map fun r => .inr r.2], patch := o.1.2 ++ s.patch
        asked := (ck, t, xs) :: s.asked })) <$>
        I.run made (I.start ck t xs) s
  | .cli (.finish j resp), s =>
    match s.sessions[j]?.join with
    | none => pure (([], none), s)
    | some e => if lim ≤ s.rejected then pure (([], none), s) else
      (fun o : (List Leak × Option (List Bytes)) × I.State =>
        (o.1, { o.2 with rejected := s.rejected + if o.1.2.isSome then 0 else 1 })) <$>
      match e with
      | .inl j' => (·, s) <$> out (.cli (.finish j' resp))
      | .inr st => (fun o => (([o.1.1.1], o.1.1.2),
          { o.2 with sessions := s.sessions.set j (some (.inr o.1.2)) })) <$>
          I.run made (I.finish st resp) s

/-- A superposition query first fills the table where it may be read. -/
noncomputable def step (lim : ℕ∞) : ∀ q : (Op R M ⊕ Q) ⊕ Call free, I.State →
    Env (qrom R M) free Leak (SumR (SumR OpR R) (Call.Ans R Leak) q × I.State)
  | .inl (.inl (.act J)), s =>
    (·, s) <$> alone (Comp.ask (Q := Op R M ⊕ Q) (R := SumR OpR R) (.inl (.act J)))
  | .inl (.inl (.query q)), s => do
    let o ← Comp.coin ((readAll Comp.ask (M.D.toList.filter (I.foreign (refs made)))).run
      (ro (unif R)) s.table)
    (·, { s with table := o.2 }) <$> alone (Comp.ask (Q := Op R M ⊕ Q) (R := SumR OpR R)
      (.inl (.query (overQuery (s.patch ++ o.2) q))))
  | .inl (.inr q), s => I.run made (Comp.ask q) s
  | .inr q, s => I.answer made lim q s

/-- `u` keys from fresh seeds. -/
noncomputable def keys : ℕ → Env (qrom R M) free Leak (List (Scheme.Given Leak))
  | 0 => pure []
  | u + 1 => do let ks ← keys u; (fun r => ks ++ [r]) <$> out (.key none)

/-- The environment for `Z`, which asks for at most `u` keys. Each step gets the limit `lim` on errors. -/
noncomputable def env (u : ℕ) (lim : ℕ∞) (Z : Env (qrom R M) free Leak α) :
    Env (qrom R M) free Leak (α × I.State) :=
  keys u >>= fun made => Z.sim (I.step made lim) {}

end Inside

/-- The real client, with nothing changed. -/
def Inside.real (S : Scheme Q R Leak) : Inside S where
  St := S.St
  foreign _ _ := false
  start ck t xs := (·, []) <$> S.blind ck t xs
  finish := S.finalize

end Sylvanite.Final.Uc

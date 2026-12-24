import Sylvanite.Spec.Final.Simulator
/-!
The forger built from a POPRF adversary. It plays the ideal world, tests last queries with `check`,
and forges when the simulator would be refused.
-/
namespace Sylvanite.Final
open Model
namespace Scheme
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R} {α : Type}
  (L : S.Last) (X : S.ClientSim)

/-- Public programs: the answer to a simulated request, and the answer to a request that repeats
one with a known response. -/
structure Echo where
  reply : X.St → Comp Q R Bytes
  again : (pk tag req resp : Bytes) → Comp Q R (Leak × Option Bytes)

/-- The answer to a call of `key`, with the name of the key. -/
abbrev Named (Leak : Type) := (List Leak × Option (Bytes × Bytes)) × Option Bytes

structure Forging where
  book : Book := {}
  /-- The public key and reference of each key that the adversary has been given. -/
  live : List (Option (Bytes × Bytes)) := []
  labels : List (ℕ × Bytes) := []
  sessions : List (Option X.St) := []
  /-- The simulated requests with their responses. -/
  replies : List (Triple × Bytes) := []
  fn : Fn := {}
  /-- The outputs found for the points paid for. -/
  found : List (Triple × Bytes) := []
  forgery : Option Forgery := none

variable (E : S.Echo X) (made : List (Named Leak))

abbrev Forger (M : Model Q R) (Leak : Type) := M.Adv Srv (Srv.Ans Leak)

/-- A hash query. One that names a key is tested; if its answer holds the output, it is paid for
or completes a forgery. -/
noncomputable def forgeHash (q : Q) (s : S.Forging X) : Forger M Leak (R q × S.Forging X) := do
  let r ← alone (hon (Comp.ask q))
  let some (nm, t, x) := L.parse q | pure (r, s)
  let some i := (made.map Prod.snd).idxOf? (some nm) | pure (r, s)
  let (_, ok) ← call (RG := Srv.Ans Leak) (.check i t x (L.out q r))
  if !ok then pure (r, s) else
  let found := ((i, t, x), L.out q r) :: s.found
  let (y, f) ← if (s.live.getD i none).isSome then alone (hon (S.limited s.book (i, t, x) s.fn))
    else pure (none, s.fn)
  match y with
  | some y => pure (L.patch q r y,
      { s with fn := f, found := if f.used = s.fn.used then s.found else found })
  | none => pure (r, { s with forgery := some (i, t, found.filterMap fun o =>
      if (o.1.1, o.1.2.1) = (i, t) then some (o.1.2.2, o.2) else none) })

/-- A simulated request under key `i`, with the response that the server would give. -/
def forgeRequest (i : ℕ) (t : Bytes) (lens : List ℕ) (k : Bytes × Bytes) (s : S.Forging X) :
    Comp Q R ((List Leak × Option (Bytes × X.St × Bytes)) × S.Forging X) := do
  let (l₀, ck) ← S.validate k.1 (some k.2)
  let some ck := ck | pure (([l₀], none), s)
  let (l₁, o) ← X.start ck t lens
  let some (req, st) := o | pure (([l₀, l₁], none), s)
  let resp ← E.reply st
  pure (([l₀, l₁], some (req, st, resp)),
    { s with replies := ((i, t, S.reqId req), resp) :: s.replies })

/-- Runs `c` on key `i` if the adversary has been given it. -/
def onLive {β} (s : S.Forging X) (i : ℕ) (d : β)
    (c : Bytes × Bytes → Forger M Leak (β × S.Forging X)) : Forger M Leak (β × S.Forging X) :=
  (s.live.getD i none).elim (pure (d, s)) c

noncomputable def forgeCall : ∀ q : Srv, S.Forging X → Forger M Leak (q.Ans Leak × S.Forging X)
  | .key src, s =>
    let r := if src.any (· ∈ s.labels) then ([], none) else (made.map Prod.fst).getD s.live.length ([], none)
    pure (r, { s with live := s.live ++ [r.2], labels := src.toList ++ s.labels })
  | .corrupt i, s => S.onLive X s i none fun _ => (·, s) <$> call (RG := Srv.Ans Leak) (.corrupt i)
  | .upkeep i, s => S.onLive X s i ([], none) fun _ => (·, s) <$> call (RG := Srv.Ans Leak) (.upkeep i)
  | .eval i t req, s => S.onLive X s i ([], none) fun k =>
    match s.replies.lookup (i, t, S.reqId req) with
    | some resp => (fun r => (([r.1], r.2), s)) <$> alone (hon (E.again k.1 t req resp))
    | none => (·, s) <$> call (RG := Srv.Ans Leak) (.eval i t req)
  | .value i t x, s => S.onLive X s i ([], none) fun k => alone <| hon do
    let (l, ok) ← L.permit k.2 t x.length
    if !ok then pure (([l], none), s) else
    (fun o => (([l], some o.1), { s with fn := o.2 })) <$> Comp.coin (S.rand (i, t, x) s.fn)
  | .check i t x y, s => alone (hon (Comp.coin (S.rand (i, t, x) s.fn))) >>= fun o =>
    S.onLive X { s with fn := o.2 } i ([], false) fun k => alone <| hon do
      let (_, ok) ← L.permit k.2 t x.length
      let v := ok && decide (o.1 = y)
      (fun l => (([l], v), { s with fn := o.2 })) <$> L.verdict k.2 t x.length y.length v
  | .session i t xs shown, s => S.onLive X s i ([], none, none, none) fun k => alone <| hon do
    let ((l, o), s) ← S.forgeRequest X E i t (xs.map List.length) k s
    let some (req, st, resp) := o | pure ((l, none, none, none), s)
    let (l₂, resp) ← E.again k.1 t req resp
    let some resp := resp | pure ((l ++ [l₂], some req, none, none), s)
    let ((l₃, d), _) ← X.finish st resp
    if !(d.isSome && shown) then pure ((l ++ [l₂, l₃], some req, some resp, none), s) else
    (fun o => ((l ++ [l₂, l₃], some req, some resp, some o.1), { s with fn := o.2 })) <$>
      Comp.coin (S.rands i t xs s.fn)
  | .start i t xs, s => (fun o => ((o.1.1, o.1.2.map Prod.fst),
      { o.2 with sessions := o.2.sessions ++ [o.1.2.map fun a => a.2.1] })) <$>
    S.onLive X s i ([], none) fun k =>
      alone (hon (S.forgeRequest X E i t (xs.map List.length) k s))
  | .finish j resp, s =>
    match s.sessions[j]? with
    | some (some st) => (fun o => (([o.1.1], o.1.2.isSome),
        { s with sessions := s.sessions.set j (some o.2) })) <$> alone (hon (X.finish st resp))
    | _ => pure (([], false), s)

/-- An answer for the time after the forgery. -/
def _root_.Sylvanite.Final.Srv.idle {Leak : Type} : ∀ q : Srv, q.Ans Leak
  | .key _ => ([], none)
  | .corrupt _ => none
  | .upkeep _ => ([], none)
  | .eval .. => ([], none)
  | .value .. => ([], none)
  | .check .. => ([], false)
  | .session .. => ([], none, none, none)
  | .start .. => ([], none)
  | .finish .. => ([], false)

/-- Once it has a forgery, the forger calls no server. -/
noncomputable def forgeStep : ∀ q : (M.E ⊕ Q) ⊕ Srv, S.Forging X →
    Forger M Leak (SumR (SumR M.RE R) (Srv.Ans Leak) q × S.Forging X)
  | .inl (.inl e), s => (·, s) <$> alone (Comp.ask (Q := M.E ⊕ Q) (R := SumR M.RE R) (.inl e))
  | .inl (.inr q), s => if s.forgery.isSome then (·, s) <$> alone (hon (Comp.ask q))
      else S.forgeHash L X made q s
  | .inr q, s => if s.forgery.isSome then pure (q.idle, s) else
      (fun o => (o.1, { o.2 with book := S.note s.book q o.1 })) <$> S.forgeCall L X E made q s

/-- `u` keys from fresh seeds. -/
def makeKeys : ℕ → Forger M Leak (List (Named Leak))
  | 0 => pure []
  | u + 1 => do
    let ks ← makeKeys u
    let r ← call (RG := Srv.Ans Leak) (.key none)
    (fun n => ks ++ [(r, n)]) <$> alone (hon (S.nameOf L r.2))

/-- The forger for an adversary that asks for at most `u` keys. -/
noncomputable def forger (u : ℕ) (A : M.Adv Srv (Srv.Ans Leak) α) : Forger M Leak Forgery := do
  let made ← S.makeKeys L u
  (fun o => o.2.forgery.getD (0, [], [])) <$> A.sim (S.forgeStep L X E made) {}

end Scheme
end Sylvanite.Final

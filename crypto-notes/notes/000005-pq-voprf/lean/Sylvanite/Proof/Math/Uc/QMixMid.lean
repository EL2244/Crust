import Sylvanite.Spec.Uc.QMixSim
import Sylvanite.Proof.Math.Protocol.Omu.Queries
/-!
The game between `Inside.env` and `Mix.simulator`: sessions under keys of the adversary are still run in
front of the functionality, on an engine, and their outputs come from a program `out`.
-/
namespace Sylvanite.Final.Uc.Mix
open Quantum Model
variable {Q O : Type} {R : Q → Type} {Leak α : Type} [DecidableEq Q] {S : Scheme Q R Leak}
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q} {W : World Q R O} (D : Dummy S)
  (Y : Engine M W Leak)

/-- Reference, label, tag and input. -/
abbrev Site := Bytes × Option Bytes × Bytes × Bytes

structure Flags where
  /-- A client accepted the reference of a key that was not announced. -/
  early : Prop := False
  /-- One public key got two references, or a load passed on came back with another reference. -/
  odd : Prop := False
  /-- Two different keys of the adversary were accepted under one reference. -/
  bind : Prop := False
  reused : Prop := False
  dev : Prop := False
  zero : Prop := False

def Flags.Any (g : Flags) : Prop := g.early ∨ g.odd ∨ g.bind ∨ g.reused ∨ g.dev ∨ g.zero

structure Mid (D : Dummy S) where
  live : List (Option (Bytes × Bytes)) := []
  labels : List (ℕ × Bytes) := []
  held : List (Option (ℕ ⊕ S.CK)) := []
  sessions : List (Option (ℕ ⊕ Session × D.St)) := []
  loads : ℕ := 0
  starts : ℕ := 0
  valid : List Bytes := []
  rejected : ℕ := 0
  patch : Log Q R := []
  /-- Every public key announced or accepted, with its reference. -/
  named : List (Bytes × Bytes) := []
  flags : Flags := {}
  asked : List (S.CK × Bytes × List Bytes) := []
  loaded : List (Load × S.CK) := []

/-- The engine under the functionality for honest keys. -/
abbrev Low := Y.σ × Fn

variable (v : Bool) (out : Y.σ → Site → W.M.Prog (Option O)) (made : List (Scheme.Given Leak))

noncomputable def fn (q : Call fun _ : Q => False) (t : Low Y) : W.M.Prog (q.Ans R Leak × Low Y) :=
  functionality S Y.toSimulator v ⊤ q t

/-- A program on the oracle that the engine shows, with the entries `P` programmed. -/
noncomputable def onOracle {β} (P : Log Q R) (c : Comp Q R β) (t : Low Y) : W.M.Prog (β × Low Y) :=
  c.sim (fun q t => (P.get q).elim (sim Y.toSimulator (.inl (.inr q)) t) fun r => pure (r, t)) t

noncomputable def tell (n : Note) (t : Low Y) : W.M.Prog (Low Y) := (Y.note n t.1).sim access t.2

noncomputable def onLive (q : Call fun _ : Q => False) (i : ℕ) (d : q.Ans R Leak) (s : Mid D × Low Y) :
    W.M.Prog (q.Ans R Leak × (Mid D × Low Y)) :=
  if (s.1.live.getD i none).isSome then Prod.map id (s.1, ·) <$> fn (S := S) Y v q s.2 else pure (d, s)

noncomputable def passOn (l l' : Load) (ref : Bytes) (s : Mid D × Low Y) :
    W.M.Prog ((List Leak × Option Bytes) × (Mid D × Low Y)) :=
  (fun (r, t) => (r, { s.1 with
    held := s.1.held ++ [r.2.map fun _ => .inl s.1.loads], loads := s.1.loads + 1
    named := naming l r.2 ++ s.1.named
    flags.odd := s.1.flags.odd ∨ ∃ k ∈ r.2, k ≠ ref ∨ ¬ s.1.live.any (·.any (·.2 = k)) ∨
      ∃ w ∈ Fn.wanted { named := s.1.named } l, w ≠ k }, t)) <$> fn (S := S) Y v (.cli (.load l')) s.2

/-- Accepts a key of the adversary. -/
def keep (s : Mid D) (l : Load) (ck : S.CK) : Mid D :=
  { s with
    held := s.held ++ [some (.inr ck)], named := naming l (some (S.cref ck)) ++ s.named
    loaded := (l, ck) :: s.loaded
    flags.odd := s.flags.odd ∨ ∃ w ∈ Fn.wanted { named := s.named } l, w ≠ S.cref ck
    flags.bind := s.flags.bind ∨ ∃ ck', some (.inr ck') ∈ s.held ∧ S.cref ck' = S.cref ck ∧ ck' ≠ ck }

noncomputable def answer (lim : ℕ∞) : ∀ q : Call fun _ : Q => False, Mid D × Low Y →
    W.M.Prog (q.Ans R Leak × (Mid D × Low Y))
  | .hash _ h, _ => h.elim
  | .key src, (s, t) =>
    let r := if src.any (· ∈ s.labels) then ([], none) else made.getD s.live.length ([], none)
    pure (r, { s with
      live := s.live ++ [r.2], labels := src.toList ++ s.labels, named := r.2.toList ++ s.named
      flags.odd := s.flags.odd ∨ ∃ k ∈ r.2, s.named.lookup k.1 ≠ none }, t)
  | .corrupt i, s => onLive D Y v (.corrupt i) i none s
  | .upkeep i, s => onLive D Y v (.upkeep i) i ([], none) s
  | .eval i t req, s => onLive D Y v (.eval i t req) i ([], none) s
  | .value i t x, s => onLive D Y v (.value i t x) i ([], none) s
  | .check i t x y, s => onLive D Y v (.check i t x y) i ([], false) s
  | .cli (.load (.full pk ref)), (s, t) => do
    let ((l, ck), t) ← onOracle Y s.patch (S.validate pk ref) t
    let some ck := ck | pure (([l], none), { s with held := s.held ++ [none] }, t)
    if S.cref ck ∉ Inside.refs made then
      (fun t => (([l], some (S.cref ck)),
        { keep D s (.full pk ref) ck with valid := S.cref ck :: s.valid }, t)) <$> tell Y (.accepted pk) t
    else if s.live.any (·.any (·.2 = S.cref ck)) then passOn D Y v (.full pk ref) (.full pk (some (S.cref ck))) (S.cref ck) (s, t)
    else pure (([l], none), { s with held := s.held ++ [none], flags.early := True }, t)
  | .cli (.load (.short sh ref)), (s, t) =>
    if ref ∈ Inside.refs made then passOn D Y v (.short sh ref) (.short sh ref) ref (s, t)
    else if ref ∉ s.valid then pure (([], none), { s with held := s.held ++ [none] }, t) else
    (fun (o, t) => (([o.1], o.2.map S.cref),
      o.2.elim { s with held := s.held ++ [none] } (keep D s (.short sh ref)), t)) <$>
      onOracle Y s.patch (S.stored sh ref) t
  | .cli (.start k tag xs), (s, t) =>
    match s.held[k]?.join with
    | none => pure (([], none), { s with sessions := s.sessions ++ [none] }, t)
    | some (.inl k') => (fun (r, t) => (r, { s with
        sessions := s.sessions ++ [r.2.map fun _ => .inl s.starts], starts := s.starts + 1 }, t)) <$>
        fn (S := S) Y v (.cli (.start k' tag xs)) t
    | some (.inr ck) => (fun (o, t) => (([o.1.1], o.1.2.map Prod.fst), { s with
        sessions := s.sessions ++ [o.1.2.map fun r => .inr (⟨S.cref ck, tag, r.1, xs, true⟩, r.2)]
        patch := o.2 ++ s.patch, asked := (ck, tag, xs) :: s.asked
        flags.reused := s.flags.reused ∨ ∃ r ∈ o.1.2, ∃ e st, some (.inr (e, st)) ∈ s.sessions ∧
          (e.ref, e.tag, S.reqId e.req) = (S.cref ck, tag, S.reqId r.1) }, t)) <$>
        onOracle Y s.patch (D.start ck tag (xs.map List.length)) t
  | .cli (.finish j resp), (s, t) =>
    match s.sessions[j]?.join with
    | none => pure (([], none), s, t)
    | some e => if lim ≤ s.rejected then pure (([], none), s, t) else
      (fun o : (List Leak × Option (List Bytes)) × (Mid D × Low Y) =>
        (o.1, { o.2.1 with rejected := s.rejected + if o.1.2.isSome then 0 else 1 }, o.2.2)) <$>
      match e with
      | .inl j' => Prod.map id (s, ·) <$> fn (S := S) Y v (.cli (.finish j' resp)) t
      | .inr (e, st) => do
        let (((l, ls), st), t) ← onOracle Y s.patch (D.finish st resp) t
        let s := { s with sessions := s.sessions.set j (some (.inr (e, st))) }
        let some ls := ls | pure (([l], none), s, t)
        let ys ← (e.inputs.zip ls).mapM fun p => out t.1 (e.ref, p.2, e.tag, p.1)
        pure (([l], some (ys.map (·.elim [] W.bytes))), { s with
          flags.dev := s.flags.dev ∨ (v ∧ ∃ a ∈ ls, a ≠ none), flags.zero := s.flags.zero ∨ none ∈ ys }, t)

noncomputable def step (lim : ℕ∞) : ∀ q : (Op R M ⊕ Q) ⊕ Call fun _ : Q => False, Mid D × Low Y →
    W.M.Prog (SumR (SumR OpR R) (Call.Ans R Leak) q × (Mid D × Low Y))
  | .inl (.inl (.act I)), s => Prod.map id (s.1, ·) <$> sim Y.toSimulator (.inl (.inl (.act I))) s.2
  | .inl (.inl (.query q)), s => Prod.map id (s.1, ·) <$>
      sim Y.toSimulator (.inl (.inl (.query (overQuery s.1.patch q)))) s.2
  | .inl (.inr q), s => Prod.map id (s.1, ·) <$> onOracle Y s.1.patch (Comp.ask q) s.2
  | .inr q, s => answer D Y v out made lim q s

noncomputable def firstKeys : ℕ → Low Y → W.M.Prog (List (Scheme.Given Leak) × Low Y)
  | 0, t => pure ([], t)
  | u + 1, t => do
    let (ks, t) ← firstKeys u t
    Prod.map (fun r => ks ++ [r]) id <$> fn (S := S) Y v (.key none) t

/-- The game, as a program of the ideal world. -/
noncomputable def mid (u : ℕ) (lim : ℕ∞) (Z : Env (qrom R M) (fun _ => False) Leak α) :
    W.M.Prog (α × Mid D) := do
  let (made, t) ← firstKeys (S := S) Y v u (Y.init, {})
  let t ← tell Y (.names (Inside.refs made)) t
  Prod.map id Prod.fst <$> Z.sim (step D Y v out made lim) ({}, t)

/-- The game, and then a program `j` on the engine's oracle. -/
noncomputable def midJ {β} (u : ℕ) (lim : ℕ∞) (Z : Env (qrom R M) (fun _ => False) Leak α)
    (j : List (S.CK × Bytes × List Bytes) → Comp Q R β) : W.M.Prog ((α × Mid D) × β) := do
  let (made, t) ← firstKeys (S := S) Y v u (Y.init, {})
  let t ← tell Y (.names (Inside.refs made)) t
  let (a, s, t) ← Z.sim (step D Y v out made lim) ({}, t)
  (fun b => ((a, s), b.1)) <$> onOracle Y s.patch (j s.asked) t

/-- What the bookkeeping needs of the client, whatever the oracle answers. `Used` holds after a finish. -/
structure Dummy.Sound (Len : D.St → ℕ → Prop) (Used : D.St → Prop) : Prop where
  start : ∀ ck t lens, (D.start ck t lens).Ends fun o => ∀ r ∈ o.1.2, lens.length = S.nOut ∧ Len r.2 S.nOut
  finish : ∀ st r, (D.finish st r).Ends fun o => Used o.2 ∧ (Used st → o.1.2 = none) ∧
    ∀ n, Len st n → ∀ ls ∈ o.1.2, ls.length = n

end Sylvanite.Final.Uc.Mix

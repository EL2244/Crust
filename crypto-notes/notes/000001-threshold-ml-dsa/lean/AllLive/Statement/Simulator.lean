import AllLive.Statement.Protocol
import AllLive.Statement.Rule
/-! # The all-live signer: signing without the hidden pieces

The inner part of the reductions to MLWE and SelfTargetMSIS. It knows the matrix, the image `t*` of the sum of `h` honest
pieces, and all other pieces. It stands for the nonces, accept bits and summed responses of the honest parties, and it
answers the hash of FIPS 204. Images are uniform and accept bits are coins. When the last honest party binds a session,
each attempt with a pick whose coins are all set is made again, response and challenge first, in at most 2,700 trials,
and the hash is set at the eight challenge inputs of the trial that is kept, also where it was called before. -/
noncomputable section
namespace AllLive
open Classical Common Finset Function
open Rime (Challenge Cells cells)

/-! ## Distributions of pieces and keys -/
namespace Row
variable (r : Row)
def narrowLaw : PMF Pair := (unif _).map r.narrow
/-- One draw of the piece of party `i`. -/
def pieceLaw (i : r.Party) : PMF Pair := match r.kind with | .narrow => r.narrowLaw | .stock => Stock.key.map (r.window i)
/-- The first of `n` draws that passes its test. -/
def dealtLaw (i : r.Party) : ℕ → PMF (Option Pair)
  | 0 => pure none
  | n + 1 => (r.pieceLaw i).bind fun x => if r.Passes x then pure (some x) else dealtLaw i n
/-- The least chance that one draw of a piece passes its test. -/
def π : ℝ := ⨅ i, ((r.pieceLaw i).toOuterMeasure {x | r.Passes x}).toReal
/-- The secret of the MLWE instance: a sum of `h` untested narrow pieces, or a key of ML-DSA-65. -/
def secretLaw : PMF Pair := match r.kind with
  | .narrow => (each r.h fun _ => r.narrowLaw).map fun x => ∑ i, x i
  | .stock => Stock.key
/-- What the stock pieces of the parties in `S` add to a key of ML-DSA-65: at each coefficient, the values of all parties
of `S` but the least one that draws it. -/
def spareLaw (S : Finset r.Party) : PMF Pair := match r.kind with
  | .narrow => pure 0
  | .stock => (each r.N fun i => r.pieceLaw i).map fun x =>
      let more (j : ℕ) : Finset r.Party := {i ∈ S | ∃ i' ∈ S, i' < i ∧ r.Draws i' j}
      (fun j => ∑ i ∈ more j, (x i).1 j, fun j => ∑ i ∈ more (1280 + j), (x i).2 j)
/-- The dealt pieces of the parties outside `S`, with 0 at `S` and where 32 draws fail. -/
def othersLaw (S : Finset r.Party) : PMF (r.Party → Pair) :=
  each r.N fun i => if i ∈ S then pure 0 else (r.dealtLaw i 32).map (·.getD 0)
end Row

namespace Inner
variable (r : Row) (C : Finset r.Party) (qs : ℕ)
/-- `f` calls the hash. `start` opens a session on `mu`. `bind` shows the cells of a party's images, where `off` plus the
cells of the last party is the sum to open. `flag` gives a party's accept bits, and on a session that is not complete it
reads the challenges from the given streams. `respond` gives the sum of the honest responses with no masks, at each
wanted attempt that all honest parties have now been asked for. -/
inductive Call
  | f (y : Bytes) | start (mu : Dig) | bind (m : ℕ) (i : r.Party) (off : r.Wraps)
  | flag (m : ℕ) (i : r.Party) (streams : Fin r.K → Option Out) | respond (m : ℕ) (i : r.Party) (want : Finset (Fin r.K))
variable {r}
abbrev Call.Reply : Call r → Type
  | f _ => Out | start _ => Unit | bind .. => Option r.Wraps | flag .. => Option (Fin r.K → Bool)
  | respond .. => Option (Fin r.K → Option (Vec 5 Fq))
def Call.isOra : Call r → Bool | f _ => true | _ => false
/-- The seed and matrix, `t`, and the pieces of the corrupt parties. -/
abbrev Shown (r : Row) := (Rho × Mat) × Vec 6 Fq × (r.Party → Pair)
/-- A program against this interface. It ends with a formatted message and a signature. -/
abbrev Caller (r : Row) := Shown r → Prog (Call r) Call.Reply (Bytes × Sig)
/-- What is fixed for an attempt of a complete session: the pick, the honest parties' bits, and the sum to release. -/
structure Plan (r : Row) where (pick : Option Pick) (bits : r.Party → Bool) (sum : Option (Vec 5 Fq))
/-- A session: its `μ`, the images of the parties that bound it, the plan once it is complete, whether a party flagged it
before that, the bits that were sent, and the attempts that each party was asked for. -/
structure Content (r : Row) where
  (mu : Dig) (w : r.Party → Option (Fin r.K → Vec 6 Fq)) (plan : Option (Fin r.K → Plan r)) (spoilt : Bool)
  (flags : r.Party → Option (Fin r.K → Bool)) (asked : r.Party → Option (Finset (Fin r.K)))
/-- The points of the hash that were set. -/
abbrev Cover := Bytes → Option Out
/-- `star` is `t*`, and `rest` is the sum of the honest pieces outside it. -/
structure State (r : Row) where
  (rho : Rho) (A : Mat) (t star : Vec 6 Fq) (rest : Pair) (lost : Bool) (contents : List (Content r)) (set : Cover)
def look (hash : Bytes → P Out) (set : Cover) (y : Bytes) : P Out := (set y).elim (hash y) pure
/-- The eight challenge inputs. -/
def points (mu : Dig) (X : Cells) (j : Fin 8) : Bytes := List.ofFn mu ++ w1Encode (X.w1 j)
def Cover.put (s : Cover) (y : Fin 8 → Bytes) (o : Fin 8 → Out) : Cover :=
  fun x => if h : ∃ j, y j = x then some (o h.choose) else s x
/-- Sets the points of the attempts, in order. -/
def Cover.puts {K : ℕ} (s : Cover) (y : Fin K → Fin 8 → Bytes) (o : Fin K → Fin 8 → Out) : Cover :=
  (List.finRange K).foldl (fun s k => s.put (y k) (o k)) s
/-- The cells of steering, when the last image is `w`. -/
def cellsAt (A : Mat) (off : Pad r.bits) (w : Vec 6 Fq) : Cells := cells A r.hid (r.opened (off + r.cell w))
/-- The Gaussian of a sum of `g` nonces around `-c o`. -/
def target (r : Row) (g : ℕ) (c : Challenge) (o : Pair) : PMF Pair :=
  indep₂ (fun j => gauss √(g * (32 * r.V)) (-(shift c o).1 j)) fun j => gauss √(g * r.V) (-(shift c o).2 j)
/-- A trial: the last image, the eight values of the hash, the pick and the summed response. -/
structure Trial where (w : Vec 6 Fq) (o : Fin 8 → Out) (pick : Option Pick) (z : Option Pair)
variable (hash : Bytes → P Out) (s : State r) (off : Pad r.bits) (others : Vec 6 Fq)
def challenges (o : Fin 8 → Out) : P (Fin 8 → Challenge) := each 8 fun j => sampleInBall <$> hash (take 48 (o j))
/-- Up to `n` simulated trials. The one that is kept has its pick at the drawn index. `others` is the sum of the images
of the other honest parties. -/
def again : ℕ → P (Option Trial)
  | 0 => pure none
  | n + 1 => do
    let (J, out) ← sample (unif (Fin 8 × Out)); let c := sampleInBall (← hash (take 48 out))
    let z ← sample (target r #Cᶜ c s.rest); let w := image s.A z - (others + scale c s.star)
    let o := update (← sample (unif (Fin 8 → Out))) J out; let cs ← challenges hash o
    if r.choose s.t (cellsAt s.A off w) cs = some J then pure (some ⟨w, o, some ⟨take 48 out, c⟩, some z⟩) else again n
/-- One attempt. A uniform trial is kept unless it has a pick and all bits are set, which `ok` says. -/
def attempt (ok : Prop) : P (Option Trial) := do
  let w ← sample (unif (Vec 6 Fq)); let o ← sample (unif (Fin 8 → Out)); let cs ← challenges hash o
  let p := (r.choose s.t (cellsAt s.A off w) cs).map fun j => (⟨take 48 (o j), cs j⟩ : Pick)
  if p.isSome ∧ ok then again C hash s off others 2700 else pure (some ⟨w, o, p, none⟩)
/-- One coin of bias `p` for each honest party. -/
def coins : PMF (r.Party → Bool) := each r.N fun i => if i ∈ C then pure true else MomentMatching.coin (.ofReal r.p)
/-- The challenge of a stream, if it passes the filter. -/
def steered (streams : Fin r.K → Option Out) (k : Fin r.K) : Option Challenge := ((streams k).map sampleInBall).filter (Filter ·)
/-- Party `i` has bound fewer than `qs` sessions. -/
def Room (l : List (Content r)) (i : r.Party) : Prop := l.countP (fun c => (c.w i).isSome) < qs
/-- All honest parties were asked for attempt `k`. -/
def Content.Released (c : Content r) (k : Fin r.K) : Prop := ∀ i ∉ C, ∃ want ∈ c.asked i, k ∈ want
/-- The simulator's answers. -/
def answer : (x : Call r) → State r → P (x.Reply × State r)
  | .f y, s => (·, s) <$> look hash s.set y
  | .start mu, s => pure ((), { s with contents := s.contents ++ [⟨mu, fun _ => none, none, false, fun _ => none, fun _ => none⟩] })
  | .bind m i off, s => match s.contents[m]? with
    | some c => if ¬ s.lost ∧ i ∉ C ∧ c.w i = none ∧ Room qs s.contents i then
        if ¬ c.spoilt ∧ ∀ j ∉ C, j ≠ i → (c.w j).isSome then do
          let b ← sample (each r.K fun _ => coins C)
          let x ← each r.K fun k => attempt C hash s (off k) (∑ j ∈ Cᶜ.erase i, (c.w j).elim 0 (· k)) (∀ j, b k j)
          if ∀ k, (x k).isSome then
            let x (k : Fin r.K) : Trial := (x k).getD ⟨0, 0, none, none⟩
            let plan (k : Fin r.K) : Plan r := ⟨(x k).pick, b k, (x k).pick.bind fun p => (x k).z.map fun z => modq (z + shift p.c s.rest).1⟩
            pure (some fun k => r.cell (x k).w, { s with
              contents := s.contents.set m { c with w := update c.w i (some fun k => (x k).w), plan := some plan }
              set := s.set.puts (fun k => points c.mu (cellsAt s.A (off k) (x k).w)) fun k => (x k).o })
          else pure (none, { s with lost := true })
        else (fun w => (some fun k => r.cell (w k), { s with contents := s.contents.set m { c with w := update c.w i (some w) } }))
          <$> sample (unif (Fin r.K → Vec 6 Fq))
      else pure (none, s)
    | none => pure (none, s)
  | .flag m i streams, s => match s.contents[m]? with
    | some c => if (c.w i).isSome ∧ c.flags i = none then
        (fun f => (some f, { s with contents := s.contents.set m { c with flags := update c.flags i (some f), spoilt := c.plan.isNone } }))
          <$> sample (match c.plan with
            | some p => pure fun k => (p k).pick.isSome && (p k).bits i
            | none => each r.K fun k => (steered streams k).elim (pure false) fun _ => MomentMatching.coin (.ofReal r.p))
      else pure (none, s)
    | none => pure (none, s)
  | .respond m i want, s => pure <| match s.contents[m]? with
    | some c => if c.asked i = none ∧ ∃ f ∈ c.flags i, Wanted f want then
        let c := { c with asked := update c.asked i (some want) }
        (some fun k => if k ∈ want ∧ c.Released C k then c.plan.bind fun p => (p k).sum else none,
          { s with contents := s.contents.set m c })
      else (none, s)
    | none => (none, s)
def State.pk (s : State r) : PK := .of (s.rho, s.A) s.t
/-- No loop ran out, the verifier accepts, and `μ` is that of no complete session. -/
def ending (o : Bytes × Sig) (s : State r) : P Bool := do
  let ok ← accepts (look hash s.set) 55 s.pk o.1 o.2
  let mu ← digest (look hash s.set) s.pk o.1
  pure (decide (¬ s.lost ∧ ok ∧ ∀ c ∈ s.contents, c.plan.isSome → List.ofFn c.mu ≠ mu))
/-- The first state and what the caller is shown, from the pieces `x` of the parties outside the hidden set. -/
def begin (a : Rho × Mat) (star : Vec 6 Fq) (x : r.Party → Pair) : Shown r × State r :=
  let t := star + image a.2 (∑ i, x i)
  ((a, t, fun i => if i ∈ C then x i else 0), ⟨a.1, a.2, t, star, ∑ i ∈ Cᶜ, x i, false, [], fun _ => none⟩)
/-- Code on the hash, as code of a layer that passes the calls on. -/
def upper {α : Type} (p : P α) : Prog (Bytes ⊕ Empty) (Two (fun _ => Out) Nothing) α := p.via fun y => call (Sum.inl y)
variable (S : Finset r.Party)
/-- The distinguisher for MLWE. Its sample, plus the image of what stock pieces add, serves as `t*`. It accepts on a win. -/
def toKey : Layer (Shown r) (Call.Reply (r := r)) (Bytes × Sig) ((Rho × Mat) × Vec 6 Fq) (fun _ : Bytes => Out) Prop where
  σ := State r
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first i := do pure (begin C i.1 (i.2 + image i.1.2 (← sample (r.spareLaw S))) (← sample (r.othersLaw S)))
  host x s := upper (answer C qs call x s)
  last o s := (· = true) <$> upper (ending call o s)
/-- The solver of SelfTargetMSIS. The problem's vector is the key, and the solution is read from the forgery. -/
def toTarget : Layer (Shown r) (Call.Reply (r := r)) (Bytes × Sig) ((Rho × Mat) × Vec 6 Fq) (fun _ : Bytes => Out) World.Target where
  σ := State r
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first i := (fun x => begin C i.1 (i.2 - image i.1.2 (∑ j, x j)) x) <$> sample (r.othersLaw S)
  host x s := upper (answer C qs call x s)
  last o s := (fun y => (y.1, y.2.1, o.2.z)) <$> upper (recompute (look call s.set) s.pk o.1 o.2)
end Inner
end AllLive

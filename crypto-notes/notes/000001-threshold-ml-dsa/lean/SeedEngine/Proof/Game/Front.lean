import SeedEngine.Proof.Game.Vault
/-! The simulator with its draws for the record made by calls of the helper, and the middle worlds. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen]

variable (G) in
abbrev Plays := Prog (Ext G) Ext.Ans

def adv (c : G.Adv) : Plays G (Adv.Ans G c) := call (Sum.inl (Sum.inr c))
def usr (c : G.User) : Plays G (User.Ans G c) := call (Sum.inl (Sum.inl c))
def help (c : Help G) : Plays G (Help.Ans c) := call (Sum.inr c)
/-- A program of the simulator that needs no help. -/
def plain {α : Type} (p : G.Acts α) : Plays G α := p.via adv

def spoils₀ (M : G.Matching) (P : G.Program) (t : G.Table) (rid : G.Dg) (T : G.Track) : Plays G G.Track :=
  if T.doomed ∧ ¬ P.Sealed ∧ T.spoil = none then do
    match ← adv (.spoil rid) with
    | none => pure T
    | some (rest, car, priv) =>
      if h : ∃ j x, priv j = some x then
        let x (j : G.H) := (priv j).getD h.choose_spec.choose
        let W (a : G.Stream) : G.Hand := ⟨pick a (t.src rid), fun s c => (P.reads s c).map fun _ => car s c, car, 0⟩
        (fun a => { T with spoil := some (W a, x) }) <$> help (.world rid fun a => M.rest (W a).t = rest ∧
          ∀ p b, T.record (.prog p) = some b → ¬ P.Loose p → P.truth (W a) x (P.replies T.main.seen) p = b)
      else pure T
  else pure T

def follows₀ (P : G.Program) (v : G.View) (T : G.Track) : Plays G G.Track := do
  let r := v.len
  let ahead : Prop := ¬ T.doomed ∧ T.main = v.upto (r - 1) ∧ r = T.main.len + 1
  let T₁ : G.Track ← if ahead ∧ ¬ P.Sealed then do
      let new (p : G.Place) : Prop := P.round p = r ∧ P.Formed p ∧ T.record (.prog p) = none
      let a : G.Replies ← adv (.show v.rid {p | new p ∧ P.Asks False p})
      let u : G.Msg ← help (.reveal v.rid {y | ∃ p, y = .prog p ∧ new p ∧ ¬ P.Asks False p} (v.upto (r - 1)).seen 0 ∅)
      let record : (y : G.Spot) → Option (Spot.V G y)
        | .prog p => if new p then some (if P.Asks False p then a p else u (.prog p)) else T.record (.prog p)
        | y => T.record y
      pure { T with
        main := v, record := record
        doomed := ∃ p, P.round p = r ∧ P.Formed p ∧ record (.prog p) ≠ some (P.replies v.seen p) }
    else pure (if ahead then { T with main := v } else { T with doomed := T.doomed ∨ v ≠ T.main.upto r })
  if T.stage < r ∧ r ≤ P.span then do
    let _ ← adv (.name v.rid (P.replies v.seen))
    pure { T₁ with
      stage := T.stage + 1
      named := fun p => if P.round p = T.stage + 1 ∧ P.target p = none then P.replies v.seen p else T.named p }
  else pure T₁

/-- The places whose new value comes from the helper before the tree. -/
def Wanted (P : G.Program) (T : G.Track) : G.Spot → Prop
  | .prog p => P.Matched p ∧ if T.spoil.isSome then P.Loose p else T.record (.prog p) = none
  | .part .. => False
  | _ => True

def sendsRound₀ (s : G.Sim) (j : G.H) (n : ℕ) (L : G.Copy) (T : G.Track) : Plays G (G.Msg × G.Track) := do
  let P := L.req.prog
  let v := L.view
  let r := v.len + 1
  let las : G.H → G.Lass ← adv .points
  let ends (y : G.Spot) : Prop := P.when y = r ∧ P.Ends y j (s.sent r v.now)
  let asks (p : G.Place) : Prop := ends (.prog p) ∧ T.spoil = none ∧ T.record (.prog p) = none ∧ P.Asks T.doomed p
  let a : G.Replies ← adv (.show v.rid {p | asks p ∧ ¬ P.Matched p})
  let u : G.Msg ← help (.reveal v.rid {y | P.Recorded y ∧ (ends y ∨ (P.when y = r ∧ P.owner y = some j)) ∧ Wanted P T y}
    v.seen 0 {p | asks p ∧ P.Matched p})
  let u' ← sample (unif G.Msg)
  let κ := P.offset T (s.table P) las v
  let b : G.Replies ← adv (.enter j n (P.replies v.seen) fun p => if ends (.prog p) then
      κ (.prog p) + ((T.spoil.map fun W => P.summed W.1 (P.replies v.seen) p -
        P.summed W.1 (P.run W.1 W.2 T.named T.stage) p).getD 0)
    else u' (.prog p))
  let τ : G.Msg := fun y =>
    match y, T.spoil with
    | .prog p, some W => if P.Loose p then u (.prog p) else P.truth W.1 W.2 (P.replies v.seen) p
    | .prog p, none => (T.record (.prog p)).getD (if P.Matched p then u (.prog p) else if P.Asks T.doomed p then a p else u' (.prog p))
    | y, _ => u y
  let mine (z : ℕ → G.K.Λ) : G.Msg := fun y =>
    if h : Nonempty G.Priv then P.listed (T.world (s.table P) v.rid 0 j) h.some v.seen 0 z y else 0
  let m : G.Msg := fun y =>
    if P.when y = r ∧ (P.owner y = some j ∨ j ∈ P.senders y) then
      if P.IsSum y ∨ P.Given y then (match y with | .prog p => b p | _ => 0)
      else if P.owner y = some j then (if j ∈ G.plus.1 then mine 0 y else τ y)
      else if y.IsBundle then P.packed T (s.table P) las v (s.sent r v.now)
        (fun p => if P.Recorded (.prog p) ∧ ends (.prog p) then τ (.prog p) else T.value (.prog p)) j u' y
      else if ends y then τ y + κ y - ∑ l ∈ (P.senders y \ G.corrupt).erase j, ((s.sent r v.now l).map (· y)).getD 0
      else u' y
    else 0
  let deals : Prop := r = P.tied + 4 ∧ j ∈ P.dealers
  let g ← grow (fun c => adv (.hash c)) v.now j
    (fun i z => if j ∈ G.plus.1 then pure ((mine z).part j i)
      else (·.part j i) <$> help (.reveal v.rid {y | ∃ k, y = .part j k ∧ k.val = i} v.seen z ∅))
    (if deals then parts (P.layers j) else 0)
  let m' := if deals then m.fill j g.2.2 (parts (P.layers j)) else m
  let record : (y : G.Spot) → Option (Spot.V G y) := fun y =>
    if P.Recorded y ∧ ends y then some (τ y) else if P.Recorded y ∧ P.when y = r ∧ P.owner y = some j then some (m' y)
    else T.record y
  pure (m', { T with record := record })

def sends₀ (X : G.Profile) (M : G.Matching) (s : G.Sim) (j : G.H) (n : ℕ) (L : G.Copy) (T : G.Track) : Plays G (G.Sent × G.Sim) :=
  if L.view.len < L.req.prog.last ∧ j ∈ L.req.prog.preparers then do
    let o ← sendsRound₀ s j n L T
    pure (.round o.1, { s.note L.view.rid o.2 with
      runs := put s.runs j n (.live { L with sent := o.1 })
      sent := update s.sent (L.view.len + 1) (update (s.sent (L.view.len + 1)) L.view.now
        (update (s.sent (L.view.len + 1) L.view.now) j (some o.1))) })
  else plain (sends X M s j n L T)

def simulator₀ (X : G.Profile) (M : G.Program → G.Matching) : (c : G.Bare) → G.Sim → Plays G (Bare.Ans G c × G.Sim)
  | .fix k, s => do
    let r ← plain (simulator X M (.fix k) s)
    let _ ← help (.sides fun P => (k P).side)
    pure r
  | .join i n y, s =>
    match s.runs i n with
    | .joining L =>
      match s.tracks L.view.rid with
      | some T =>
        if Others L.req.prog.targets i T.macs ∧ y = ∑ j ∈ L.req.prog.targets.erase i,
            if j ∈ G.corrupt then (s.table L.req.prog).join L.view.rid j i else ((T.macs j).map (· i)).getD 0 then do
          let _ ← adv (.go i n)
          sends₀ X (M L.req.prog) s i n L T
        else (.stop, ·) <$> plain (fails s i n)
      | none => pure (.stop, s)
    | _ => pure (.stop, s)
  | .reply i n e, s =>
    match s.runs i n with
    | .live L =>
      match s.tracks L.view.rid with
      | some T =>
        if L.view.len < L.req.prog.last then do
          match ← advance (fun c => adv (.hash c)) X L.req.prog i L.view L.sent e with
          | none => (.stop, ·) <$> plain (fails s i n)
          | some v =>
            let T ← if i ∈ L.req.prog.preparers then
                follows₀ L.req.prog v T >>= spoils₀ (M L.req.prog) L.req.prog (s.table L.req.prog) v.rid
              else pure T
            sends₀ X (M L.req.prog) s i n { L with view := v } T
        else (.stop, ·) <$> plain (fails s i n)
      | none => pure (.stop, s)
    | _ => pure (.stop, s)
  | c, s => plain (simulator X M c s)

def front₀ (X : G.Profile) (M : G.Program → G.Matching) : (c : G.Call) → G.Sim → Plays G (Call.Ans G c × G.Sim)
  | .fix k, s => simulator₀ X M (.fix k) s
  | .join i n y entry, s => do
    let _ ← usr (.give i n entry)
    simulator₀ X M (.join i n y) s
  | .reply i n e entry, s => do
    let _ ← usr (.give i n fun _ => entry)
    simulator₀ X M (.reply i n e) s
  | c, s => (front X M c s).via fun d => call (Sum.inl d)

variable (G) in
/-- The state of a middle world. -/
abbrev Mid := G.Sim × Vault G × Tape G

def Sim₀ : G.Sim := ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩

/-- The host of the middle worlds. -/
def mid (X : G.Profile) (M : G.Program → G.Matching) (mode : Bool) : (c : G.Call) → Mid G → PMF (Call.Ans G c × Mid G) :=
  under (inner X M mode) (front₀ X M)

/-- The result and last state of a program over the helper, from uniform hidden streams. -/
def runInner (X : G.Profile) (M : G.Program → G.Matching) (mode : Bool) {α : Type} (p : Plays G α) : PMF (α × Vault G × Tape G) :=
  (unif (Omega G)).bind fun ω => lawWith (inner X M mode) p (Vault.first ω, Tape.first)

/-- The result and last state of an environment in a middle world. -/
def runMid (X : G.Profile) (M : G.Program → G.Matching) (mode : Bool) {α : Type} (A : Prog G.Call (Call.Ans G) α) :
    PMF (α × Mid G) :=
  (unif (Omega G)).bind fun ω => lawWith (mid X M mode) A (Sim₀, Vault.first ω, Tape.first)

/-- The honest parties on the tape. -/
def engine₀ (X : G.Profile) : (c : G.Call) → G.Real → Prog (Low G) Low.Ans (Call.Ans G c × G.Real)
  | .draw i, s =>
    if i ∉ G.corrupt ∧ s.known.isSome then
      (fun a => (some a, { s with
        count := update s.count i (s.count i + 1), salt := update s.salt i (some a), stood := update s.stood i s.store })) <$>
        call (Low.salt (s.store.at none))
    else pure (none, s)
  | .fix k, s => do
    let r ← lift (engine X (.fix k) s)
    let _ ← call (Low.mark fun P => ((r.2.table P).src, (r.2.table P).side))
    pure r
  | c, s => lift (engine X c s)

/-- The bad events of the middle game. Each stays once it holds. -/
def Bad (X : G.Profile) (s : Vault G × Tape G) : Prop :=
  s.2.bad ∨ s.2.Has X (fun P W v => ∃ c ∈ X.rowed, Slipped P W v c) ∨ s.2.Has X (fun P W v => ∃ j, Forged P W v j) ∨
    s.1.early ∨ (s.1.F.known.isSome ∧ s.1.kside.isSome ∧ (CoinLucky s false ∨ CoinLucky s true))

end SeedEngine.Proof.Game

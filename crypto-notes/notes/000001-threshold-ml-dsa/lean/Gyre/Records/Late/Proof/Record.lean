import Gyre.Records.Late.Proof.Defs
/-! # Records, and the translator into the game of `Gyre.Reshare`

A record fixes what honest processes hash and accept in a whole run. For one record the translator plays the game of `Gyre.Reshare`
around an adversary of the late game. On runs that end with this record the two games run alike. -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open scoped BigOperators ENNReal
variable {p : Setup} {κ : Kinds p}

/-- The state without the points of honest dealers and the shares of keys. -/
def Proc.blank (x : Proc κ) : Proc κ := { x with points := fun i => if i ∈ p.C then x.points i else 0 }
def State.blank (s : State κ) : State κ :=
  { s with procs := s.procs.map Proc.blank, disk := s.disk.map fun k => { k with s1 := 0 }, gifts := s.gifts.map fun y => (y.1, []) }
/-- A record is the blank state at the end of a run. -/
abbrev Record (κ : Kinds p) := State κ
/-- The digests of a transcript, from its first one. -/
inductive Chain (l : List (Entry κ)) (head : κ.Digest) : View p → κ.Digest → Prop
  | nil : Chain l head [] head
  | snoc {rest V e d} : Chain l head rest V → .datum (.next V e) d ∈ l → Chain l head (rest ++ [e]) d
/-- `y` is a later form of `x`. -/
def Proc.Grows (x y : Proc κ) : Prop := y.party = x.party ∧ y.job = x.job ∧ y.line = x.line ∧ y.hello = x.hello ∧ (∀ b ∈ x.batch, y.batch = some b ∧ y.own = x.own) ∧
  ∀ V ∈ x.seen, ∃ W ∈ y.seen, W.D = V.D ∧ W.head = V.head ∧ V.rest <+: W.rest ∧ y.points = x.points ∧ y.pads = x.pads
/-- The run can still end with the record. -/
def Under (ρ : Record κ) (s : State κ) : Prop :=
  s.log <:+ ρ.log ∧ (∀ (n : ℕ) x, s.procs[n]? = some x → ∃ y, ρ.procs[n]? = some y ∧ x.blank.Grows y) ∧
    s.blank.disk <+: ρ.disk ∧ s.blank.gifts <+: ρ.gifts

/-! ## The translation under a record -/
variable (ρ : Record κ)
def listOf (sid : κ.Digest) : Option (Job κ × Hellos κ × ℕ) :=
  ρ.log.zipIdx.findSome? fun | (.datum (.list job M ..) d, n) => if d = sid then some (job, M, n) else none | _ => none
/-- An honest hello is the number of its process. A corrupt one is the place of the list in the record. -/
def members (sid : κ.Digest) : Members p := fun i => (listOf ρ sid).bind fun y => (y.2.1 i).map fun m =>
  if i ∈ p.C then y.2.2 else ρ.procs.findIdx (·.hello = m)
/-- The committee of a batch. -/
def comOf (sid : κ.Digest) : Committee p := (listOf ρ sid).elim ⟨∅, 0, 0, 0⟩ (·.1.com)
def gamma (sid : κ.Digest) (i : Party p) (d : Digests κ) : Ext Fq :=
  epsilon fun γ => ∃ a, .datum (.dealt sid (num (comOf ρ sid) i) d) a ∈ ρ.log ∧ .read (.challenge a) γ ∈ ρ.log
/-- A value that no accepted header of the batch takes at `j`. -/
def miss (sid : κ.Digest) (j : Party p) : Ext Fq := epsilon fun u => ∀ a, ∀ x ∈ ρ.member sid a, ∀ h, ρ.heads x.1 h → ∀ i, ∀ k ∈ h i,
  ∀ b ∈ x.1.batch, ∑ e, x.1.job.com.point j ^ e.val • k.sigma x.1.job.com b.2 i e ≠ u
/-- The points of a corrupt header. A member that never accepts it gets points that fail every test, and the dealer's own row
names a member that accepts it. -/
def pointsFor (sid : κ.Digest) (i : Party p) (d : Digests κ) (j : Party p) : Rows p Fq :=
  if j = i then fun _ => Engine.point (epsilon (h := ⟨j⟩) fun a => ∃ v, ρ.Accepted sid i d a v)
  else if h : ∃ v, ρ.Accepted sid i d j v then h.choose
  else fun t => if p.rows ≤ t.val then nth (miss ρ sid j) (t.val - p.rows) else 0
def header' (sid : κ.Digest) (i : Party p) (k : Head κ) : Header p :=
  ⟨if i ∈ p.C then some (pointsFor ρ sid i k.digests) else none, (listOf ρ sid).elim 0 fun y => k.sigma y.1.com y.2.1 i, gamma ρ sid i k.digests,
    (listOf ρ sid).elim 0 fun y => rows y.1 y.2.1⟩
/-- The transcript with the first digest `head` and the later events `rest`. -/
def view (head : κ.Digest) (rest : View p) : View p :=
  (ρ.log.findSome? fun
    | .datum (.first sid _ _ D h _) d => if d = head then some (.dealt D (fun i => (h i).map (header' ρ sid i)) :: rest) else none
    | _ => none).getD []
def Heads (head : κ.Digest) : Prop := ∃ sid c m D h u, .datum (.first sid c m D h u) head ∈ ρ.log
def viewAt (V : κ.Digest) : View p :=
  let y := epsilon fun y : κ.Digest × View p => Heads ρ y.1 ∧ Chain ρ.log y.1 y.2 V
  view ρ y.1 y.2
def settingOf (sid : κ.Digest) : ℕ := (listOf ρ sid).elim 0 (·.1.setting)
def name' : Line κ → Name p
  | .born _ c sid V rho t => .born (κ.com c) (settingOf ρ sid) (members ρ sid) (viewAt ρ V) rho t
  | .moved _ old c sid V => .moved (name' old) (κ.next c) (settingOf ρ sid) (members ρ sid) (viewAt ρ V)
/-- The path of the sharing with this name. -/
def lineOf (a : κ.Digest) : Option (Line κ) := (ρ.disk.find? (·.line.name = a)).map (·.line)
def nameOf (a : κ.Digest) : Name p := (lineOf ρ a).elim (.born ⟨∅, 0, 0, 0⟩ 0 (fun _ => none) [] 0 0) (name' ρ)
def task' (x : Job κ) : Task p := ⟨match x with
  | .keygen c => .keygen (κ.com c) | .sign _ a w B => .sign (nameOf ρ a) w B | .reshare c a => .reshare (nameOf ρ a) (κ.next c), x.setting⟩
def sid' (sid : κ.Digest) : Sid p := ((listOf ρ sid).elim ⟨.keygen ⟨∅, 0, 0, 0⟩, 0⟩ (task' ρ ·.1), members ρ sid)
def body (d : κ.Digest) : List Fq := epsilon fun v => .datum (.body v) d ∈ ρ.log
def claim' : Claim κ → Statement p | .vouch V => .vouch (viewAt ρ V) | .shares V d => .shares (viewAt ρ V) (body ρ d) | .vote => .vote
def proc' (x : Proc κ) : Reshare.Proc p := ⟨x.party, task' ρ x.job, x.batch.map (members ρ ·.1), x.seen.elim [] fun V => view ρ V.head V.rest,
  x.halted, x.batch.bind fun b => x.own.map (header' ρ b.1 x.party)⟩

/-! ## Routes of oracles -/
variable (F : Format κ) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- A challenge of an honest dealing, of a header that a member accepts, or of a transcript. -/
def Leads (a : κ.Digest) (y : HashIn p) : Prop :=
  (∃ sid d, ∃ i ∈ (comOf ρ sid).members, .datum (.dealt sid (num (comOf ρ sid) i) d) a ∈ ρ.log ∧ if i ∈ p.C then (∃ j v, ρ.Accepted sid i d j v) ∧ y = (sid' ρ sid, .inl (i, some (pointsFor ρ sid i d)))
    else (∃ x ∈ ρ.member sid i, x.1.own.map (·.digests) = some d) ∧ y = (sid' ρ sid, .inl (i, none))) ∨
  ∃ sid c m D h u head rest, .datum (.first sid c m D h u) head ∈ ρ.log ∧ Chain ρ.log head rest a ∧ y = (sid' ρ sid, .inr (view ρ head rest))
def routeG (a : κ.Digest) : Option (HashIn p) := if h : ∃ y, Leads ρ a y then some h.choose else none
/-- A pad that an honest member reads, and its sign: the two games order the pair by numbers and by parties. -/
def Pads (k : Option κ.Key) (sid d : κ.Digest) (u : κ.Slot) (i l : ℕ) (y : PadIn p × Fq) : Prop :=
  ∃ j, ∃ x ∈ ρ.member sid j, ∃ W ∈ x.1.seen, ∃ rest V G v, ∃ a ∈ G.erase j, let c := x.1.job.com
    j ∈ G ∧ G ⊆ W.D ∧ i = min (num c a) (num c j) ∧ l = max (num c a) (num c j) ∧
    rest <+: W.rest ∧ Chain ρ.log W.head rest V ∧ .datum (.group V (G.image (num c))) d ∈ ρ.log ∧
    k = (if a ∈ p.C then some (x.1.pads a) else none) ∧
    let n := (node Γ H E ρ x.1 W.D rest).1.front.2.1.length
    v < n ∧ Set.InjOn (F.slot n #W.D) (Set.Iio n) ∧ u = F.slot n #W.D v ∧
      y = ((sid' ρ sid, view ρ W.head rest, G, v, min a j, max a j), if (j < a ↔ num c j < num c a) then 1 else -1)
def routeP (k : Option κ.Key) (sid d : κ.Digest) (u : κ.Slot) (i l : ℕ) : Option (PadIn p × Fq) :=
  if h : ∃ y, Pads ρ F Γ H E k sid d u i l y then some h.choose else none
/-- The place of each oracle value among those of `Gyre.Reshare` and a private table. -/
def route : In κ → Ask p ⊕ In κ
  | .challenge a => (routeG ρ a).elim (.inr (.challenge a)) fun y => .inl (.inl y)
  | .pad k sid d u i l => (routeP ρ F Γ H E k sid d u i l).elim (.inr (.pad k sid d u i l)) fun y => .inl (.inr y.1)
  | x => .inr x
abbrev Tables (κ : Kinds p) := ((x : Ask p) → x.Reply) × ((x : In κ) → x.Out)
def table (g : Tables κ) : (x : In κ) → x.Out
  | .challenge a => (routeG ρ a).elim (g.2 (.challenge a)) fun y => g.1 (.inl y)
  | .pad k sid d u i l => (routeP ρ F Γ H E k sid d u i l).elim (g.2 (.pad k sid d u i l)) fun y => y.2 * (g.1 (.inr y.1) : Fq)
  | x => g.2 x

/-! ## The translator -/
abbrev Outer (κ : Kinds p) := Prog (Reshare.Move p ⊕ In κ) (Two (fun _ => List Fq) In.Out)
def move (mv : Reshare.Move p) : Outer κ (List Fq) := call (R := Two (fun _ => List Fq) In.Out) (.inl mv)
def own (x : In κ) : Outer κ x.Out := call (R := Two (fun _ => List Fq) In.Out) (.inr x)
/-- A read of the oracle. The shadows of honest processes read no pad of `Gyre.Reshare`. -/
def fetch (honest : Bool) : (x : In κ) → Outer κ x.Out
  | .challenge a => (routeG ρ a).elim (own (.challenge a)) fun y => (fun o => Ext.read (nth fun i : Fin 16 => o.getD i 0) 0) <$> move (.hash y)
  | .pad k sid d u i l => if honest then pure (0 : Fq) else
      (routeP ρ F Γ H E k sid d u i l).elim (own (.pad k sid d u i l)) fun y => (y.2 * ·.getD 0 0) <$> move (.pad y.1)
  | x => own x
/-- The late game's own step on the shadow, where a release comes from `Gyre.Reshare`. -/
def shadow (ν : Fin p.procs → κ.Digest) (x : In κ ⊕ Move κ) (s : State κ) : Outer κ (Two In.Out (fun _ => Reply κ) x × State κ) :=
  (fun y => (y.1, y.2.1.blank)) <$> (answer (Q := Reshare.Move p) (R := fun _ => List Fq) F Γ H E
    (fun _ s _ _ _ _ _ _ => (·, ()) <$> call (.release (match x with | .inr mv => mv.proc s | _ => 0))) (0, ν) x (s, ())).via fun
      | .inl mv => move mv
      | .inr y => fetch ρ F Γ H E x.isRight y
def flat (σ : Fin (p.f + 1) → Ext Fq) : List Fq := (List.ofFn σ).flatMap List.ofFn
def translate (ν : Fin p.procs → κ.Digest) : (x : In κ ⊕ Move κ) → State κ → Outer κ (Two In.Out (fun _ => Reply κ) x × State κ)
  | .inl x, s => shadow ρ F Γ H E ν (.inl x) s
  | .inr (.receive j job sid V J v), s => do
    let some (c, old) := s.welcome j job sid V J | pure (([], none), s)
    if (← move (.receive j (sid' ρ sid) (viewAt ρ V) J v)) = [] then pure (([], none), s) else
      (fun y => (([1], none), { y.1 with log := y.2 })) <$> ((settle (Q := Reshare.Move p) (R := fun _ => List Fq) s j c old sid V 0).serve
        (resolve F) s.log).via fun | .inl mv => move mv | .inr y => fetch ρ F Γ H E true y
  | .inr mv, s => do
    let (o, t) ← shadow ρ F Γ H E ν (.inr mv) s
    let also (m : Reshare.Move p) : Outer κ (Reply κ × State κ) := (fun _ => (o, t)) <$> move m
    match mv, s.procs[mv.proc s]?, t.procs[mv.proc s]? with
    | .start _ job _, _, some y => also (.start y.party (task' ρ job))
    | .deal n .., some x, some y => match x.batch, y.batch, y.own with
      | none, some b, some k => do
        let r ← move (.deal n (members ρ b.1))
        let c := #(p.C ∩ y.job.com.members) * (p.rows + 16)
        let y' : Proc κ := { y with own := some { k with sums := (κ.coeff y.job.com (listed b.2) y.party).symm (epsilon fun σ => flat σ = r.drop c) } }
        pure ((r.take c, o.2.map fun z => (y'.toFace, z.2)), { t with procs := t.procs.set n y' })
      | _, _, _ => pure (o, t)
    | .test n D h .., some x, some y => match x.batch, x.seen, y.seen with
      | some b, none, some _ => also (.test n D fun i => (h i).map (header' ρ b.1 i))
      | _, _, _ => if y.halted ∧ ¬ x.halted then also (.test n ∅ fun _ => none) else pure (o, t)
    | .parts n g, _, _ => if o.1 = [] then pure (o, t) else (fun r => ((r, o.2), t)) <$> move (.parts n g)
    | .release n, _, _ => if t.gifts.length = s.gifts.length then pure (o, t) else (fun r => ((r, o.2), t)) <$> move (.release n)
    | .disclose n, _, _ => (fun r => ((r, o.2), t)) <$> move (.disclose n)
    | .sums n a, _, _ => also (.sums n a) | .coin n, _, _ => also (.coin n) | .vouch n, _, _ => also (.vouch n)
    | .pass n, _, _ => also (.pass n) | .take n P, _, _ => also (.take n P) | .message n m, _, _ => also (.message n m)
    | .vote n, _, _ => also (.vote n)
    | _, _, _ => pure (o, t)
def State.empty : State κ := ⟨[], [], [], [], [], []⟩
/-- A signature with too many hints. -/
def junk : Sig := ⟨[], 0, fun _ => true⟩
def translator (ν : Fin p.procs → κ.Digest) (𝒜 : Adversary κ) : Reshare.Adversary p :=
  (fun y => if y.2 = ρ then (nameOf ρ y.1.1, y.1.2) else (nameOf ρ y.1.1, [], junk)) <$>
    aside In.law (𝒜.serve (translate ρ F Γ H E ν) .empty)
end Gyre.Records.Late

import RimeCapped.Proof.Any.End.Stages
/-! # Any T of N: moves of the joint state, its invariant, and two changes of a state -/
noncomputable section
namespace RimeCapped.Any.End
open Classical Finset Function Common Row
open RimeCapped.End (Table)
variable {G : Sharing} {S : Source G}

/-- The attempt n belongs to the team t. -/
def Member (t : Team G) (n : Name G) : Prop := n.1 ∈ t.S.honest ∧ n.2 = t.num n.1
/-- The flag was sent set. -/
def Sent (g : Core.Stage) : Prop := g ∈ [Core.Stage.flagged, .answered]
/-- The table stays, or gets a value at the new input y. -/
def Grows (T : Table) (y : Bytes) (T' : Table) : Prop := T' = T ∨ T y = none ∧ ∃ o, T' = update T y (some o)

/-- What a step can do to the joint state and the table. -/
inductive Move (g : Bytes → Out) (A : Mat) (shown : Key G) (c : Core.Call G) (u : Joint S) (T : Table) : Joint S × Table → Prop
  | idle (books src) : (∀ i, (books i).att = (u.b.books i).att) → Move g A shown c u T ({ u with b := { u.b with books := books, src := src } }, T)
  | hash (y T') : Grows T y T' → Move g A shown c u T (u.meet y, T')
  | deal (key) : Move g A shown c u T ({ u with s := { u.s with key := key } }, T)
  | lose : Move g A shown c u T (u.lose, T)
  | draw (i ℓ join keys k coins τ t) : c = .draw i ℓ join → ¬ Refuses u i ℓ join → τ ∈ (toss g join coins).support →
    Move g A shown c u T (u.drawn i ℓ join keys k τ (armOf shown t i join τ), T)
  | put (n v v' b) : u.s.log.attempts n = some v → v'.team = v.team → ¬ Sent v.stage → ¬ Sent v'.stage →
    (b = u.b ∨ ∃ e r, u.b.entries n = some e ∧ b = refinedBox u.b n e r) → Move g A shown c u T (u.put n v' b, T)
  | aim (n aim z c' T') : c = .reveal n aim → aiming A u.s.log n aim = some z → (z.t.val.o.isSome → c' = z.t.val.c) → Grows T z.y T' →
    Move g A shown c u T (u.aimed n z c', T')
  | flag (n x) : c = .flag n → u.s.log.member n .shown = some x →
    Move g A shown c u T (u.flag n x.1 x.2.1 x.2.2.1.2 (flagOf x.2.2.1.1 x.2.1.val n.1), T)
  | respond (n x e z) : c = .respond n → u.s.log.member n .flagged = some x → ready u.b n x.2.1.val.c = some e →
    (∀ y ∈ z, u.b.armed n = some y.1) →
    Move g A shown c u T (u.put n { x.1 with stage := .answered } (answeredBox u.b n e.1 e.2 x.2.1.val.c z), T)

/-- The invariant of the joint state on the late box. -/
structure Sound (g : Bytes → Out) (x : Joint S × Table) : Prop where
  loaded : Loaded g x.2
  table : ∀ y, y.length ≠ 48 → (x.2 y).isSome → y ∈ x.1.s.met
  drawn : ∀ n v, x.1.s.log.attempts n = some v → n.2 < (x.1.b.books n.1).att
  team : ∀ n v m, x.1.s.log.attempts n = some v → v.team = some m → ∃ t, x.1.s.log.teams m = some t ∧ Member t n
  member : ∀ m t, x.1.s.log.teams m = some t → Member t m ∧ ∀ n, Member t n → ∃ v, x.1.s.log.attempts n = some v ∧ v.team = some m
  met : ∀ m t z, x.1.s.log.teams m = some t → t.aim = some z → z.2 ∈ x.1.s.met
  unique : ¬ x.1.s.lost → ∀ m t z m' t' z', x.1.s.log.teams m = some t → t.aim = some z → x.1.s.log.teams m' = some t' →
    t'.aim = some z' → z.2 = z'.2 → m = m'
  written : ∀ y, (x.1.s.written y).isSome → (∃ mu ∈ x.1.s.log.aimed, ∃ w, y = mu ++ w1Encode w) ∧
    ∃ m t I, x.1.s.log.teams m = some t ∧ t.aim = some (I, y) ∧ t.val.o.isSome
  flagged : ∀ m t z, x.1.s.log.teams m = some t → t.aim = some z →
    (∀ n, Member t n → ∃ v, x.1.s.log.attempts n = some v ∧ Sent v.stage) → z.2 ∈ x.1.s.log.flagged
  plan : ∀ m y, x.1.b.armed m = some y → y.plan = none
  lead : ∀ n e m, x.1.b.entries n = some e → e.lead = some m → ∃ v, x.1.s.log.attempts n = some v ∧ v.team = some m
  armed : ∀ m y, x.1.b.armed m = some y → ∃ t, x.1.s.log.teams m = some t ∧ t.val.o.isSome ∧ y.arm.c = t.val.c ∧
    ∀ n, Member t n → ∃ l, y.arm.members m l = n
  responded : ∀ n e, x.1.b.entries n = some e → e.responded → ∃ v, x.1.s.log.attempts n = some v ∧ v.stage = .answered

section
variable (m : Name G) (t : Team G) (τ : Sim.Toss G) (arm : Option (Box.Arm G))
def relead (n : Name G) (e : Box.Entry G) : Box.Entry G := { e with lead := if Member t n then arm.map fun _ => m else e.lead }
def rearm (b : Box.State S) : Box.State S :=
  { b with entries := fun n => (b.entries n).map (relead m t arm n), armed := update b.armed m (arm.map unused) }
def retoss (l : Log G) : Log G := { l with teams := update l.teams m (some { t with val := τ }) }
/-- The state in which the team t with the name m has the toss τ and is armed with arm. -/
def arms (u : Joint S) : Joint S := ⟨{ u.s with log := retoss m t τ u.s.log }, rearm m t arm u.b⟩
/-- The call reads neither the toss and the arm of the team m nor the new ones. -/
structure Blind (A : Mat) (c : Core.Call G) (u : Joint S) : Prop where
  team : u.s.log.teams m = some t
  aim : ∀ n aim z, c = .reveal n aim → aiming A u.s.log n aim = some z → z.m ≠ m
  flag : ∀ n x, c = .flag n → u.s.log.member n .shown = some x → x.1.team = some m → flagOf x.2.2.1.1 τ n.1 = flagOf x.2.2.1.1 t.val n.1
  respond : ∀ n x, c = .respond n → u.s.log.member n .flagged = some x → x.1.team = some m →
    arm = none ∧ τ.c = t.val.c ∧ ∃ n', Member t n' ∧ ∀ v, u.s.log.attempts n' = some v → ¬ Sent v.stage
end

def blank (y : Bytes) (u : Joint S) : Joint S := { u with s := { u.s with written := update u.s.written y none } }
/-- The value o at the input y moves from the simulator to the table. -/
def unwrite (y : Bytes) (o : Out) (x : Joint S × Table) : Joint S × Table := (blank y x.1, update x.2 y (some o))
end RimeCapped.Any.End

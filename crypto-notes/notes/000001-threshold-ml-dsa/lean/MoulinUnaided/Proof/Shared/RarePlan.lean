import MoulinUnaided.Proof.Shared.KeyPlan
import MoulinUnaided.Proof.Whole.Crs.ChainRuns
import MoulinUnaided.Proof.Whole.Crs.CoinBase
open Common MoulinUnaided.Engine.Shared MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.Relaxed
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Fourth
open Classical
open Finset hiding val
open scoped ENNReal
open Common (Tab Two Near avg)
open Common.Hop (val)
open MoulinUnaided.Whole.LatticeCommit (ComKey ComKeys Value Bits Pledge Reply piece comKey p)
open Moulin.Engine.Maj.Com (oneReal oneLoose)
open MoulinUnaided.Whole.SeedLayer (place Taking start)
open MoulinUnaided.Whole.KeyStore (Store Suits)
open MoulinUnaided.Whole.CrsLayer.Land (Blocks block write)
open MoulinUnaided.Whole.CrsLayer.Chain (seenOf)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α β τ : Type} {D : Finset (Fin 256)}

abbrev Named (F : Moulin.Engine.Face G) (D : Finset (Fin 256)) := Land.Named F D
abbrev Coins (G : Moulin.Engine.Setup) := Land.Coins G
structure Opening (G : Moulin.Engine.Setup) where (j : Moulin.Engine.Party G) (d : Moulin.Engine.Digest G) (K : ComKey) (made : Value) (y : Moulin.Engine.Piece × Bits) (seen : Moulin.Engine.Opened G)
abbrev Call (F : Moulin.Engine.Face G) (D : Finset (Fin 256)) := Land.Call F D ⊕ Opening G
abbrev Call.Reply : Call F D → Type := Two Tell.Reply fun _ => Moulin.Engine.Piece × Bits
abbrev Asking (F : Moulin.Engine.Face G) (D : Finset (Fin 256)) := Prog (Call F D) Call.Reply
def tell (x : Land.Call F D) : Asking F D x.Reply := call (R := Call.Reply) (Sum.inl x)
def seen : Asking F D (List (Moulin.Engine.Party G × Moulin.Engine.Digest G × Option Moulin.Engine.Echo)) := tell (.move .look)
def opens (c : ℕ) (u : Book G (Slot G)) : Asking F D (List ℕ × Book G (Slot G)) := do
  let l ← seen
  let some (j, d, some e) := l[c]? | pure ([], u)
  let d := d.under e
  if j ∉ e.pieces d.1 ∨ (u.notes.opened.lookup (j, e, d)).isSome then pure ([], u) else
  let some y := u.notes.kept.lookup (c, number e) | pure ([], u)
  let now := e ≠ .four ∧ (Moulin.Engine.honest d.1.old).head? = some j
  let y ← match u.rings.lookup c, u.drawn.lookup c with
    | some r, some x =>
      if now then tell (Tell.lead ⟨u.moments.length, e, d, u.rest l e d j, r.source, r.two j, (x (number e)).2, y⟩)
      else if e = .four then call (R := Call.Reply) (Sum.inr ⟨j, d, r.four j, (x 3).2, y, u.notes.opened⟩) else pure y
    | _, _ => pure y
  let u := { u with
    notes := { u.notes with kept := u.notes.kept.filter (·.1 ≠ (c, number e)), sent := ((j, e, d), opening y) :: u.notes.sent }
    moments := if now ∧ e = .two ∧ d.1.to.isSome then u.moments ++ [c] else u.moments }
  (fun _ => (opening y, u)) <$> if e = .four ∧ ∀ i ∈ d.1.new \ G.C, (u.notes.opened.lookup (i, e, d)).isSome then
    tell (Tell.last d u.notes.opened) else pure ()
variable (D) (name : Moulin.Engine.Digest G → Moulin.Engine.Piece) (gate : ℕ → ℕ) (nb : ℕ)
def layer (draw : Drawing) : (x : Moulin.Engine.Act (upper F)) → Book G (Slot G) → Asking F D (Reply x × Book G (Slot G))
  | .oracle p, u => (·, u) <$> tell (Tell.ask p)
  | .move (.base (.inr s)), u => (fun b => ((some b, []), u)) <$> tell (Tell.block s)
  | .move (.base (.inl x)), u => (fun y => ((y, []), u)) <$> tell (Tell.move (.base (x, none)))
  | .move (.coin ..), u => pure ((none, []), u)
  | .move (.start j t), u => let leads := (Moulin.Engine.honest t.old).head? = some j ∧ t.to.isSome
    if j ∈ G.C ∨ nb ≤ u.notes.made.length ∨ leads ∧ G.R ≤ u.leads then pure ((none, []), u) else do
    let some s := u.source D gate t | pure ((none, []), u)
    let c := (← seen).length
    let some y ← (tell (Tell.start j (t.at (match s with | .string _ n => n | _ => 0)) s) : Asking F D (Moulin.Engine.Seen G)) |
      pure ((none, []), u)
    let two : ComKeys G × Slot G ← tell (Tell.ring s)
    let four : ComKeys G × Slot G ← tell (Tell.ring (.fixed (t.kind matches .hand ..)))
    let o ← sample (draw ((Moulin.Engine.honest t.old).head? = some j) t.to.isSome s u.moments.length (two.1 j) (four.1 j))
    let m := own t j ((List.ofFn o).flatMap (·.2.1.list))
    pure ((some y, m), { u with
      notes := { u.notes with made := (c, m) :: u.notes.made
                              kept := .ofFn (fun e => ((c, e), (o e).1, (o e).2.2)) ++ u.notes.kept }
      rings := (c, ⟨s, two.1, two.2, four.1⟩) :: u.rings
      drawn := (c, fun e => (if e = 3 then 0 else (o e).1, (o e).2.1)) :: u.drawn
      leads := if leads then u.leads + 1 else u.leads })
  | .move (.reply c r held off), u => do
    let go (u : Book G (Slot G)) : Asking F D ((Moulin.Engine.Seen G × List ℕ) × Book G (Slot G)) := do
      let y : Moulin.Engine.Seen G ← tell (Tell.move (.reply c r held off))
      (fun z => ((y, z.1), z.2)) <$> opens c u
    let drop : Asking F D ((Moulin.Engine.Seen G × List ℕ) × Book G (Slot G)) := (fun _ => ((none, []), u)) <$> tell (Tell.move (.audit c))
    let some (j, d, e) := (← seen)[c]? | go u
    if d.2 = [] ∧ u.notes.made.lookup c ≠ some (r.aux j) then drop else
    let some e := e | go u
    let some k := u.rings.lookup c | drop
    if u.notes.Passes (if e = .four then k.four else k.two) j e d r then
      if e = .four ∨ j ∈ d.1.old then do
        let s := ∑ i ∈ e.pieces d.1, piece (r.aux i)
        let v : Moulin.Engine.Val G ← tell (Tell.ask (name d.near, e, s))
        tell (Tell.fix e d v); go (if e = .two then { u with totals := (c, s) :: u.totals } else u)
      else go u
    else drop
  | .move (.pass c v), u => do
    let some (_, d, _) := (← seen)[c]? | pure ((none, []), u)
    let some k := u.rings.lookup c | pure ((none, []), u)
    let y : Option F.T ← (tell (Tell.move (F := F) (.pass c (v, k.name))) : Asking F D _)
    let made := d.1.to.bind fun ρ => (u.totals.lookup c).map fun s => (ρ, s, u.moments.idxOf c)
    pure ((y, []), if y.isSome then { u with gates := u.gates ++ [made] } else u)
  | .move (.audit c), u => (fun y => ((y, []), u)) <$> tell (Tell.move (.audit c))
  | .move .look, u => (fun y => ((y.map fun z => (z.1, z.2.1.back, z.2.2), []), u)) <$> seen

variable (K : Taking F α)
abbrev closed (keys : Slot G → ComKeys G) : Moulin.Engine.After (coordinator (Named F D)) α :=
  ⟨K.σ × Option Moulin.Engine.Coin, K.Z, K.V, K.ν, (fun y => ((⟨0, 0, 0⟩, y.1.2), y.2, none)) <$> K.init,
    fun | .inl x, z => (fun r => (r.1, r.2, z.2)) <$> K.answer (x.1, x.2.map keys) z.1
        | .inr (some g), z => pure (none, z.1, some g) | .inr none, z => pure (z.2, z),
    fun _ _ z => pure (none, z), fun _ _ => pure false⟩
variable {D} (ρ : Moulin.Engine.Rules G) (k : Supply D G) (π : Moulin.Engine.Trapdoor (naming D G).N)
def keysOf (i : Slot G) : ComKeys G := (k.1.ring i).1
abbrev strs : Moulin.Engine.Task G → Moulin.Engine.Crs G := (naming D G).str k.2
abbrev mode (F : Moulin.Engine.Face G) : Moulin.Engine.Mode (coordinator (Named F D)) := hybrid ρ (strs k) ((naming D G).keys π) ρ.nb
abbrev Ground := Moulin.Engine.World G × (K.σ × Option Moulin.Engine.Coin) × Tab K.V
def run (y : Moulin.Engine.Move (coordinator (Named F D))) (z : Ground K) : PMF (y.Reply × Ground K) :=
  (Moulin.Engine.lawU 0 (Moulin.Engine.Toss.up (closed D K (keysOf k))) (answer ρ (strs k) (mode ρ k π F) y z.1) z.2).map fun r => (r.1.1, r.1.2, r.2)
def step : (y : Moulin.Engine.Move (Named F D)) → Ground K → PMF (y.Reply × Ground K)
  | .base y, z => run K ρ k π (.base (.inl y)) z
  | .start j t, z => run K ρ k π (.start j t) z
  | .audit c, z => run K ρ k π (.audit c) z
  | .coin e d, z => run K ρ k π (.coin e d) z
  | .pass c v, z => if ∃ a ∈ (seenOf z.1)[c]?, Suits a.2.1.1 v.2 then run K ρ k π (.pass c v) z else .pure (none, z)
  | .reply c r held off, z => run K ρ k π (.reply c r held off) z
  | .look, z => run K ρ k π .look z
def peek (w : Moulin.Engine.World G) (e : Moulin.Engine.Echo) (d : Moulin.Engine.Digest G) : Option (Moulin.Engine.Val G) := if Early w e d then some (w.coin e d, 0) else none
structure Coiner (G : Moulin.Engine.Setup) (τ : Type) where
  (ask : Moulin.Engine.Point G → τ → PMF (Moulin.Engine.Val G × τ)) (opening : Opening G → τ → PMF ((Moulin.Engine.Piece × Bits) × τ))
abbrev Base := Ground K × Blocks × Coins G
def host (S : Coiner G τ) : (x : Call F D) → Base K × τ → PMF (x.Reply × Base K × τ)
  | .inl (.move y), z => (step K ρ k π y z.1.1).map fun r => (r.1, (r.2, z.1.2), z.2)
  | .inl (.start j t _), z => (step K ρ k π (.start j t) z.1.1).map fun r => (r.1, (r.2, z.1.2), z.2)
  | .inl (.ask p), z => (z.1.2.2 p).elim ((S.ask p z.2).map fun r => (r.1, z.1, r.2)) fun v => .pure (v, z)
  | .inl (.fix e _ v), z =>
    .pure ((), (if e = .four then (z.1.1.1, (z.1.1.2.1.1, some v.2), z.1.1.2.2) else z.1.1, z.1.2), z.2)
  | .inl (.last ..), z => .pure ((), z)
  | .inl (.block s), z => (block s z.1.2.1).map fun r => (r.1, (z.1.1, r.2, z.1.2.2), z.2)
  | .inl (.ring s), z => .pure ((keysOf k s.slot, s.slot), z)
  | .inl (.lead m), z => (unif (Moulin.Engine.Val G)).bind fun v => (write k m z.1.2.1).map fun W => (m.y, (z.1.1, W,
      (peek z.1.1.1 m.e m.d).elim z.1.2.2 fun c => Function.update z.1.2.2 (Land.point name k m m.y) (some (m.e.mix c v))), z.2)
  | .inr o, z => (S.opening o z.2).map fun r => (r.1, z.1, r.2)
abbrev Event (G : Moulin.Engine.Setup) := Book G (Slot G) → (Moulin.Engine.Task G → Moulin.Engine.Crs G) → Moulin.Engine.World G → Prop
def first (w : K.σ) (T : Tab K.V) : Base K := ((.empty, (w, none), T), (k.first, fun _ => none), fun _ => none)
variable (A : F.I → Prog (Moulin.Engine.Act (upper F)) Reply α)
def played (S : Coiner G τ) (μ : Drawing) (E : Event G) (t : τ) : ℝ≥0∞ := start K fun i w T =>
  val (host name K ρ k π S) (fun r z => if E r.2 (strs k) z.1.1.1 then 1 else 0)
    ((A i).serve (layer D name gate ρ.nb μ) .empty) (first K k w T, t)
def timely : Coiner G (Coins G) := ⟨Land.drawn, fun o T => .pure (o.y, T)⟩
abbrev plainH (x : Land.Call F D) := host name K ρ k π timely (.inl x)
def atPlain (E : Event G) : ℝ≥0∞ := start K fun i w T =>
  val (plainH name K ρ k π) (fun r z => if E r.2 (strs k) z.1.1.1 then 1 else 0)
    ((A i).serve (CrsLayer.layer (X := Store D G) D name gate ρ.nb pledges) .empty) (first K k w T, fun _ => none)
variable (x : Fin 256)
def keyAt : ComKey := k.1.fixed.1 x
def loosely : Drawing := fun h keying s n two four =>
  if four = keyAt k x then each 4 fun e => if e = 3 then oneLoose four else oneReal two else pledges h keying s n two four
abbrev half (t : Moulin.Engine.Task G) : Bool := t.kind matches .hand ..
def Opening.Closes (o : Opening G) : Prop := place (half o.d.1) o.j = x ∧
  ∀ i ∈ (o.d.1.new \ G.C).erase o.j, (o.seen.lookup (i, .four, o.d)).isSome
def spotOf (l : Moulin.Engine.Opened G) (d : Moulin.Engine.Digest G) : Moulin.Engine.Point G := Moulin.Engine.spot (reader name (k.1.ring (.inl (half d.1))).2) l .four d
def Opening.spot (o : Opening G) (y : Moulin.Engine.Piece) : Moulin.Engine.Point G := spotOf name k (((o.j, .four, o.d), y) :: o.seen) o.d
def boxer (new : Bool) : Coiner G ((ℕ × Coins G) × Coins G) where
  ask p z := (z.1.2 p).elim ((Land.drawn p z.2).map fun r => (r.1, z.1, r.2)) fun v => .pure (v, z)
  opening o z := if o.K = keyAt k x then (Moulin.Engine.Maj.Com.late o.K o.made).bind fun y =>
      if o.Closes x ∧ z.1.1 < G.R then (unif (Moulin.Engine.Val G)).map fun v =>
        (y, (z.1.1 + 1, if new then Function.update z.1.2 (o.spot name k y.1) (some v) else z.1.2), z.2)
      else .pure (y, z)
    else .pure (o.y, z)
def deals (μ : Moulin.Engine.M (Store D G)) : PMF (Supply D G × Moulin.Engine.Trapdoor (naming D G).N) := (Moulin.Engine.distM 0 μ).bind fun s =>
  (Moulin.Engine.distM 0 Moulin.Engine.crs).bind fun y => (Moulin.Engine.plantLaw (naming D G).N).map fun π => ((s, Moulin.Engine.Crs.withTrapdoor y π), π)
def dropped (s : Store D G) : Store D G := { s with fixed := (s.fixed.1, Function.update s.fixed.2 x 0) }
variable (D) in
def lifted : Moulin.Engine.M (Store D G) := comKey False >>= fun y => swapped D x y.1

def Laws : Prop := ∀ (G : Moulin.Engine.Setup) (F : Moulin.Engine.Face G) (α κ : Type) D name gate (K : Taking F α) ρ A E (k : κ → Moulin.Engine.M (Store D G)) i,
  ENNReal.ofReal (odds ((bottom D name gate K ρ E k).run A i)) =
    avg (deals (k i)) fun y => atPlain name gate K ρ y.1 y.2 A E
def Parts : Prop := ∀ (G : Moulin.Engine.Setup) (F : Moulin.Engine.Face G) (α : Type) D name gate (K : Taking F α) ρ (k : Supply D G) π A bad, G.Ok → ρ.Ok →
  atPlain name gate K ρ k π A (fun _ => Hit ρ bad) ≤ ∑ x, atPlain name gate K ρ k π A (HitAt ρ bad x)
def Lifts : Prop := Laws → ∀ (G : Moulin.Engine.Setup) (F : Moulin.Engine.Face G) (α : Type) D name gate (K : Taking F α) ρ A E x,
  (avg (deals (dropped x <$> KeyStore.withTrapdoors D)) fun y => atPlain name gate K ρ y.1 y.2 A E).toReal ≤
    (if x ∈ D then Moulin.Engine.learning 64 p 6 142 ((bottom D name gate K ρ E (swapped D x)).run A) + 1 / 2 ^ 431 else 0) +
    (avg (deals (lifted D x)) fun y => atPlain name gate K ρ y.1 y.2 A E).toReal
def Copies : Prop := ∀ (G : Moulin.Engine.Setup) (F : Moulin.Engine.Face G) (α : Type) D name gate (K : Taking F α) ρ (k : Supply D G) π A bad x,
  atPlain name gate K ρ k π A (HitAt ρ bad x) = played name gate K ρ k π A timely pledges (HitAt ρ bad x) fun _ => none
def Loosens : Prop := (∀ (G : Moulin.Engine.Setup) (F : Moulin.Engine.Face G) (α : Type) D name gate (K : Taking F α) ρ (k : Supply D G) π A E x,
  played name gate K ρ k π A timely pledges E (fun _ => none) ≤
    played name gate K ρ k π A timely (loosely k x) E (fun _ => none) + ρ.nb * .ofReal (gap (keyAt k x))) ∧
  ∀ (G : Moulin.Engine.Setup) D x, avg (deals (lifted (G := G) D x)) (fun y => .ofReal (gap (keyAt y.1 x))) ≤ 1 / 2 ^ 257
def Defers : Prop := ∀ (G : Moulin.Engine.Setup) (F : Moulin.Engine.Face G) (α : Type) D name gate (K : Taking F α) ρ (k : Supply D G) π A bad x, G.Ok → ρ.Ok →
  played name gate K ρ k π A timely (loosely k x) (HitAt ρ bad x) (fun _ => none) ≤
    played name gate K ρ k π A (boxer name k x false) (loosely k x) (HitAt ρ bad x) ((0, fun _ => none), fun _ => none)
def Boxes : Prop := Each fun G _ _ D name gate K ρ A v M => ∀ E (k : Supply D G) π x,
  let q (new) := (played name gate K ρ k π A (boxer name k x new) (loosely k x) E ((0, fun _ => none), fun _ => none)).toReal
  Near (q false) (q true) (v.freshX 1 (M + 2) G.R (1 / 2 ^ 512)) (v.freshE 1 (M + 2) G.R (1 / 2 ^ 512))
def Ends : Prop := ∀ (G : Moulin.Engine.Setup) (F : Moulin.Engine.Face G) (α : Type) D name gate (K : Taking F α) ρ A bad (δ : ℝ) x, G.Ok → ρ.Ok → 0 ≤ δ →
  (∀ r y, (unif Moulin.Engine.Coin).toOuterMeasure (bad r y) ≤ .ofReal δ) → ∀ y ∈ (deals (lifted (G := G) D x)).support,
    played name gate K ρ y.1 y.2 A (boxer name y.1 x true) (loosely y.1 x) (HitAt ρ bad x) ((0, fun _ => none), fun _ => none) ≤
      G.R * .ofReal δ + G.R ^ 2 / 2 ^ 512
end MoulinUnaided.Whole.CrsLayer.Fourth

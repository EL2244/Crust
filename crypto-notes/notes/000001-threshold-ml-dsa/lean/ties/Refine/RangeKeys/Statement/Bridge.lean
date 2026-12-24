import Refine.RangeKeys.Statement.Holds
import RangeKeys.Statement.Full
/-!
# The steps on bytes beside the model

The values of RangeKeys.Full in the terms of the specification on bytes, the steps of a party as one function, and
claims on the specification alone: a dealer's coins are uniform, honest dealings pass, decoding bears f false senders, the
coordinator's decoding leaves out no true vector, and the input of a session's name fixes the numbers of the row.
-/
noncomputable section
namespace Refine.RangeKeys.Bridge
open Common Rust Spec Classical Function
open Refine.Nilas (label bodyBytes padBytes)
open _root_.RangeKeys (Setting Party Label Op Cover Coins Full.poly Full.Point)

/-! ## Values of the model -/

/-- The string of a vouch. The terms of the game are the hash of the list followed by the terms of the key. -/
def vouchString (pk : PK) (t : Bytes) : Bytes :=
  Nilas.formatted (label "range-keys/vouch") (List.ofFn (fix 64 t) ++ pk.encode ++ t.drop 64)
abbrev Share := _root_.RangeKeys.Dealt
/-- More bytes than the sampler of a lot reads, a sampler for each lot, and the dealing with eight repeats of the test. -/
abbrev Bits := Fin 270336 → Fin 256
abbrev Sampler (G : Setting) := Fin G.Λ → Bits → Pair
abbrev eight {G : Setting} (sam : Sampler G) : _root_.RangeKeys.Full.Dealing G := ⟨8, Bits, sam⟩
abbrev Table {G : Setting} (sam : Sampler G) := (z : Full.Point G (eight sam)) → z.Ans
def opBytes (op : Op) : Bytes := seedBytes (List.ofFn op)
def opAt (v : Vals) (a : ℕ) : Op := fun k => v[a + k.val]!
/-- The openings that 51 bytes each stand for. -/
def opsOf {n : ℕ} (x : Bytes) : Fin n → Op := fun j k => (number (cut x (51 * j.val + 3 * k.val) 3) : Fq)
def seedOf {G : Setting} {sam : Sampler G} (T : Table sam) (e : Label G) : Op × (Fin G.f → Op) := T (.seed e)
def coins {G : Setting} {sam : Sampler G} (T : Table sam) (e : Label G) : Coins G :=
  let y : Bits × Op := T (.draw e (seedOf T e).1); ⟨sam e.2.2 y.1, y.2, T (.coef e)⟩
/-- Shares of seeds, openings and vectors, lot by lot. -/
def flat {n : ℕ} (σ : Fin n → Op) (v : Fin n → Share) : Vals :=
  (List.ofFn fun a => List.ofFn (σ a) ++ List.ofFn (v a).1 ++ List.ofFn (v a).2).flatten
/-- The points of party l in the dealing of the honest dealer i. -/
def holding {G : Setting} {sam : Sampler G} (T : Table sam) (κ : Fin G.U) (i l : Party G) : Vals :=
  flat (fun a => Full.poly (seedOf T (κ, i, a)) l) (fun a => (coins T (κ, i, a)).share l) ++ List.ofFn (Full.poly (T (.mask κ i)) l)
def joinDigs {n : ℕ} (cm : Fin n → Dig) : Bytes := (List.ofFn fun a => List.ofFn (cm a)).flatten
def bodyOfLot {G : Setting} (a : ℕ) (c : Cover G) : Bytes := if a < G.ks then bodyBytes c.1 else padBytes c.2

def opVals {n : ℕ} (o : Fin n → Op) : Vals := (List.ofFn fun j => List.ofFn (o j)).flatten
/-- The weights of the degree test as a linear map of one holding. -/
def weighing {G : Setting} (sam : Sampler G) (w : Vals) : _root_.RangeKeys.Full.Weights G (eight sam) :=
  LinearMap.pi fun r => ∑ a : Fin G.Λ, w[r.val * (1314 + G.Λ) + 1314 + a.val]! • (
    (∑ k : Fin 17, w[r.val * (1314 + G.Λ) + k.val]! • (LinearMap.proj k ∘ₗ LinearMap.fst ..)) +
    (∑ k : Fin 17, w[r.val * (1314 + G.Λ) + 17 + k.val]! • (LinearMap.proj k ∘ₗ LinearMap.fst .. ∘ₗ LinearMap.snd ..)) +
    ∑ k : Fin (5 * 256), w[r.val * (1314 + G.Λ) + 34 + k.val]! • (LinearMap.proj k ∘ₗ LinearMap.snd .. ∘ₗ LinearMap.snd ..)) ∘ₗ
      LinearMap.proj a
/-- The scores at the base of dealer i, from the scores at the parties. -/
def atBase {n : ℕ} (g : Group) (i : ℕ) (sc : Fin n → Fin 8 → Fq) : List Vals := (g.base i).map fun b : ℕ =>
  blend ((List.ofFn fun j => List.ofFn (sc j)).take (g.f + 1)) (lagrange (points (List.range' 1 (g.f + 1))) b) 0 8
/-- The dealers with a good verdict, and their digests. -/
def goods {G : Setting} (V : ℕ → Verdict) : List (Party G × (Fin G.Λ → Dig)) := (List.finRange G.N).filterMap fun i =>
  match V (i.val + 1) with | .good _ _ c _ => some (i, fun a => fix 64 (c.drop (64 * a.val))) | _ => none
/-- The game's setting, the group, the shape, the oracles that choose spares and hash lists of digests, and the sampler. -/
structure Frame where (G : Setting) (g : Group) (sh : Shape) (O : Oracles) (sam : Sampler G)
variable {F : Frame}
/-- The deal as a value: the counted dealers, their digests, and the lots that the digest of the deal makes them keep. -/
def DealIs (x : DealEchoed) (d : _root_.RangeKeys.Deal F.G) : Prop := d.Ok ∧ ∀ i : Party F.G,
  let t := sort F.O F.g F.sh x.deal (i.val + 1)
  (i ∈ d.counted ↔ i.val + 1 ∈ x.counted) ∧ (i ∈ d.counted → x.held.points[i.val]! ≠ [] ∧ x.held.digests[i.val]! = joinDigs (d.cm i)) ∧
    (i ∉ d.counted → d.cm i = 0) ∧ (d.key i).val = t.key ∧ ∀ n, (d.kept i n).val = t.kept.getD n F.sh.keyLots
abbrev GamePlan (F : Frame) := _root_.RangeKeys.Plan F.G
def PlanIs (y : Plan) (π : GamePlan F) : Prop := π.Ok ∧ π.deal.Ok ∧ y.passing = List.ofFn (fun i => (π.P i).val + 1) ∧
  y.makers = List.ofFn (fun i => (π.K i).val + 1) ∧ y.sum = π.sum

/-! ## Processes -/

inductive Local
  | idle | greeted (x : Greeted) | joined (x : Joined) | dealt (x : Dealt) | checked (x : Checked) | echoed (x : DealEchoed) | spared (x : DealEchoed)
  | planned (x : PlanEchoed) | opened (x : KeyOpened) | signer (x : Signer) | gone
inductive Call
  | hello (me : ℕ) (seed lasting : Bytes) | join (id : Identity) (sh : Shape) (τ : Terms) (lives seed lasting rnd : Bytes)
  | deal (req seed lasting rnd : Bytes) | check (req : Bytes) | echoDeal (req : Bytes) | spares (tags : Bytes)
  | echoPlan (req : Bytes) | openKey (tags : Bytes) | vouch (id : Identity) (ops rnd : Bytes)
  | request (req : Bytes) (u : ℕ) (ctx M : Bytes) | «open» (req : Bytes) | answer (req : Bytes) | forget (v : ℕ)
/-- A reply or a refusal, or none if the state does not offer the call or the call is forget, which has no reply. -/
abbrev Told := Option (Except Abort Bytes)
/-- A step of key generation consumes its state, so a refusal ends the process. -/
def next {α : Type} (f : α → Local) : Except Abort (α × Bytes) → Local × Told
  | .ok y => (f y.1, some (.ok y.2))
  | .error e => (.gone, some (.error e))
def stays (p : Step Bytes) (x : Signer) : Local × Told := (.signer (p x).2, some (p x).1)
/-- The next state and the reply. A call that the state does not offer changes nothing. -/
def step (O : Oracles) (g : Group) : Local → Call → Local × Told
  | .idle, .hello me seed lasting => next .greeted (hello O g me seed lasting)
  | .greeted x, .join id sh τ lives seed lasting rnd => next .joined (x.join O g id sh τ lives seed lasting rnd)
  | .joined x, .deal req seed lasting rnd => next .dealt (x.deal O g req seed lasting rnd)
  | .dealt x, .check req => next .checked (x.check O g req)
  | .checked x, .echoDeal req => next .echoed (x.echo O g req)
  | .echoed x, .spares tags => next .spared (x.spares O g tags)
  | .spared x, .echoPlan req => next .planned (x.echo O g req)
  | .planned x, .openKey tags => next .opened (x.open O g tags)
  | .opened x, .vouch id ops rnd => next .signer (x.vouch O g id ops rnd)
  | .signer x, .request req u ctx M => stays (echo O g req u ctx M) x
  | .signer x, .open req => stays («open» O g req) x
  | .signer x, .answer req => stays (answer O g req) x
  | .signer x, .forget v => (.signer (x.forget v), none)
  | x, _ => (x, none)

/-- The name of the session in which a process stands. -/
def Local.sid : Local → Bytes
  | .joined x => x.sid | .dealt x => x.session.sid | .checked x => x.session.sid | .echoed x | .spared x => x.session.sid
  | .planned x => x.earlier.session.sid | .opened x => x.session.sid | .signer x => x.session.sid | _ => []
/-- The step charges index v. -/
def Charges (v : ℕ) : Local → Local → Prop
  | .signer x, .signer y => x.nonces[v]!.stage ≠ .Charged ∧ y.nonces[v]!.stage = .Charged
  | _, _ => False

/-! ## Claims on the specification -/

/-- **Coins.** The base of a dealer is zero and f distinct parties, and uniform coefficients give uniform points there. -/
def Uniform : Prop := ∀ (G : Setting) (g : Group), g.Ok → G.N = g.n → ∀ l : Party G, ∃ E : Fin G.f ↪ Party G,
  g.base (l.val + 1) = 0 :: List.ofFn (fun k => (E k).val + 1) ∧ (∀ m : Party G, g.Streams (l.val + 1) (m.val + 1) ↔ m ∈ Set.range E) ∧
    ∀ (M : Type) [AddCommGroup M] [Module Fq M] [Finite M] (v : M), Bijective fun (c : Fin G.f → M) k => Full.poly (v, c) (E k)
/-- The dealing that a request draws. -/
def dealingOf (O : Oracles) (g : Group) (x : Joined) (req seed lasting : Bytes) : Option Dealing :=
  (x.admit O g req).toOption.bind fun P => (dealing O g x.shape x.sid x.me P (req.drop g.n) seed (x.rest lasting req)).toOption
/-- The bytes by which a dealing is shown to party m: all that comes before the bodies, then the parcel. -/
def shownTo (O : Oracles) (g : Group) (x : Joined) (d : Dealing) (reply : Bytes) (m : ℕ) : Bytes :=
  reply.take (bodyAt g x.shape 0) ++ d.sent O g x.sid x.me m
/-- **Honest dealings pass.** A receiver z in the dealer's session finds the dealing good and gets its points, if it holds
the digests of the dealer's one-time key and of its own key, the seal verifies, and it finds the dealer's secret. -/
def Passes : Prop := ∀ (O : Oracles) (g : Group) (x : Joined) req seed lasting rnd y reply, g.Ok → x.shape.Fits g →
  x.me ∈ g.parties → x.deal O g req seed lasting rnd = .ok (y, reply) → ∀ d ∈ dealingOf O g x req seed lasting, ∀ z : Dealt,
  let m := z.session.links.me; let k := d.keys[m - 1]!; let header := reply.take g.headerLen
  m ∈ g.parties → z.session.sid = x.sid → z.session.shape = x.shape → k.1.length = 1568 →
  reply.length = bodyAt g x.shape (x.shape.lots g) + (g.parties.flatMap (d.sent O g x.sid x.me)).length →
  Sealed O x.sid x.me z.once[x.me - 1]! header (cut reply g.headerLen 7219) → cut z.keys (64 * (x.me - 1)) 64 = d.eks[m - 1]! →
  O.decaps z.seeds[x.me - 1]! k.1 = k.2 → z.verdict O g x.me (shownTo O g x d reply m) =
    .good (pointsAt g x.me d.rows m) (tagKey O x.sid x.me m k.2) d.cms (headerDig O x.sid x.me header)
/-- **Decoding.** Let the rows at the places T lie on polynomials p of degree f, with 2f + 1 places or more in T and f at
most outside. Then decoding succeeds and names no sender of T. If each other row fails one of the two weighted sums, it
gives the values at zero and names the other senders. -/
def Decodes : Prop := ∀ (x : List ℕ) (rows : List Vals) (f len : ℕ) (w : Vals) (p : ℕ → Polynomial Fq) (T : Finset ℕ),
  Refine.Nilas.Rising 128 x → rows.length = x.length → (∀ r ∈ rows, r.length = len) → w.length = 2 * len →
  (∀ k, (p k).natDegree ≤ f) → (∀ j ∈ T, j < x.length) → 2 * f + 1 ≤ T.card → x.length ≤ T.card + f →
  let right (j : ℕ) : Vals := (List.range len).map fun k => (p k).eval ((x[j]! : ℕ) : Fq)
  (∀ j ∈ T, rows[j]! = right j) → ∃ v liars, robust x rows f w = some (v, liars) ∧ (∀ j ∈ T, x[j]! ∉ liars) ∧
    ((∀ j < x.length, j ∉ T → inner rows[j]! (w.take len) ≠ inner (right j) (w.take len) ∨
        inner rows[j]! (w.drop len) ≠ inner (right j) (w.drop len)) →
      v = (List.range len).map (fun k => (p k).eval 0) ∧ liars = pick x ((List.range x.length).filter (· ∉ T)))

/-- The values of the polynomials p at z, on len places. -/
def valuesAt (p : ℕ → Polynomial Fq) (len z : ℕ) : Vals := (List.range len).map fun k => (p k).eval (z : Fq)
variable (g : Group) (replies : List Bytes) (len : ℕ) (p : ℕ → Polynomial Fq) (H : Set ℕ) in
/-- Among the well-formed vectors of len values, those of the parties H lie on the polynomials p of degree f, and at most f
come from other parties. -/
def Beside : Prop := let v := vectors g replies len
  (∀ k, (p k).natDegree ≤ g.f) ∧ (∀ e ∈ v.1.zip v.2, e.1 ∈ H → e.2 = valuesAt p len e.1) ∧ (v.1.filter (· ∉ H)).length ≤ g.f
variable (g : Group) (replies : List Bytes) (len : ℕ) (p : ℕ → Polynomial Fq) (H : Set ℕ) in
/-- 2f + 1 or more vectors come from H, and each other vector fails one of the two sums under the weights w. -/
def Seen (w : Vals) : Prop := let v := vectors g replies len
  2 * g.f + 1 ≤ (v.1.filter (· ∈ H)).length ∧ ∀ e ∈ v.1.zip v.2, e.1 ∉ H →
    inner e.2 (w.take len) ≠ inner (valuesAt p len e.1) (w.take len) ∨ inner e.2 (w.drop len) ≠ inner (valuesAt p len e.1) (w.drop len)
/-- **Blame in openings** (round 8, and round 2 of signing, where Planned.open and Key.open hand on this fault and list). On each
seed no party of H is named, and a dealer only if its shared opening misses its digest. Under Seen the result is that of the
shared values, and each other sender is named. From f + 1 or more vectors, all true, right openings are found. -/
def OpeningsBlame (O : Oracles) (g : Group) (x : Spec.Counted) (replies : List Bytes) (seed : Bytes) : Prop := ∀ lots p H,
  let len := 17 * (g.f + 1); let y := x.openings O g lots replies seed; let S := (vectors g replies len).1
  let ops := seedBytes (valuesAt p len 0); let bad := x.falseOpening O g lots ops
  Beside g replies len p H → (∀ l ∈ y.2, l ∉ H) ∧ (∀ i, y.1 = .error (.badLot i) → bad = some i) ∧
    (Seen g replies len p H (own O seed (2 * len)) → y = (bad.elim (.ok ops) (.error <| .badLot ·), S.filter (· ∉ H))) ∧
    ((∀ l ∈ S, l ∈ H) → g.f + 1 ≤ S.length → bad = none → y = (.ok ops, []))
/-- **Blame in round 6.** On each seed a named party is outside H or a dealer whose shared spares fail, and the call stops as
spoiled only if under f + 1 dealers pass on the shared values. Under Seen it names all these parties, stops in no other way,
and else plans on the dealers that pass, f + 1 or more. -/
def PlanBlames (O : Oracles) (g : Group) (x : Spec.Counted) (replies : List Bytes) (seed : Bytes) : Prop := ∀ p H,
  let each := 17 * x.opened.shape.spares + 2; let len := each * x.dealers.length
  let Good i := x.Passes O g i (cut (valuesAt p len 0) (each * x.dealers.idxOf i) each)
  let good := x.dealers.filter Good; let bad := x.dealers.filter (¬ Good ·)
  let r := x.plan O g replies seed; let named := match r with | .ok y => y.1.named | .error e => e.2
  let liars := (vectors g replies len).1.filter (· ∉ H)
  Beside g replies len p H → (∀ l ∈ named, l ∉ H ∨ l ∈ bad) ∧ (∀ n, r = .error (.spoiled, n) → good.length < g.f + 1) ∧
    (Seen g replies len p H ((own O seed (2 * len + g.n)).take (2 * len)) → named = liars ++ bad.filter (· ∉ liars) ∧
      match r with
      | .error e => e.1 = .spoiled
      | .ok y => g.f + 1 ≤ good.length ∧ y.1.plan.passing.Perm good ∧ ∀ i ∈ y.1.plan.makers, i ∈ good)
/-- **Blame in round 3 of signing.** Combine names no party of H. Under Seen, on an opened attempt of this key's plan, it gives
some signature and names nobody, or it gives the result of the shared response, and names each other sender if that is a signature. -/
def CombineBlames (O : Oracles) (g : Group) (x : Key) (replies : List Bytes) (seed : Bytes) : Prop := ∀ t p H,
  let r := x.combine O g t replies seed
  Beside g replies 1280 p H → (∀ σ liars, r = .ok (.signed σ liars) → ∀ l ∈ liars, l ∉ H) ∧
    (Seen g replies 1280 p H (own O seed 2560) → t.plan = x.plan → ∀ y ∈ t.found, (∃ σ, r = .ok (.signed σ [])) ∨
      r = .ok ((x.assemble y (valuesAt p 1280 0)).elim .missed (.signed · ((vectors g replies 1280).1.filter (· ∉ H)))))
/-- **Blame.** H holds senders of true vectors, and the claim knows no honest party. To clear one it needs three premises that
Lean does not give beside corrupt parties: honest shares lie on polynomials of degree f (the degree test), an honest dealer's
shared values pass, and the reply at place l is that of party l to this round and index. Names from complaints (Checking.count)
have no claim. Neither has the chance that the sums miss a false vector, which can lose a nonce or pass a false dealer. Where
decoding fails, openings that give their digests need not be the shared ones. -/
def Blames : Prop := ∀ (O : Oracles) (g : Group) replies seed, g.Ok →
  (∀ x, OpeningsBlame O g x replies seed ∧ PlanBlames O g x replies seed) ∧ ∀ x, CombineBlames O g x replies seed
/-- **Witness and controls.** For openings, Beside and Seen are met on the coordinator's own weights, and a sender is named.
Under other oracles, decoding leaves nobody out and gives values on which a dealer fails whose shared values pass, in openings
and in round 6, where this dealer is in H. So the clauses on dealers need the test place by place. -/
def TestNeeded : Prop := ∃ g : Group, g.Ok ∧ let len := 17 * (g.f + 1)
  (∃ O, ∃ x : Spec.Counted, ∃ lots replies seed p H, Beside g replies len p H ∧ Seen g replies len p H (own O seed (2 * len)) ∧
    (x.openings O g lots replies seed).2 ≠ []) ∧
  (∃ O, ∃ x : Spec.Counted, ∃ lots replies seed p H u i, let v := vectors g replies len
    Beside g replies len p H ∧ robust v.1 v.2 g.f (own O seed (2 * len)) = some (u, []) ∧
      x.falseOpening O g lots (seedBytes u) = some i ∧ x.falseOpening O g lots (seedBytes (valuesAt p len 0)) = none) ∧
  ∃ O, ∃ x : Spec.Counted, ∃ replies seed p H u, ∃ i ∈ x.dealers,
    let each := 17 * x.opened.shape.spares + 2; let len := each * x.dealers.length; let v := vectors g replies len
    let Good (y : Vals) := x.Passes O g i (cut y (each * x.dealers.idxOf i) each)
    i ∈ H ∧ Beside g replies len p H ∧ robust v.1 v.2 g.f ((own O seed (2 * len + g.n)).take (2 * len)) = some (u, []) ∧
      ¬ Good u ∧ Good (valuesAt p len 0)
/-- **The row.** Equal inputs of two names of sessions hold equal weights, widths, radii and budgets. Equal names give equal
inputs but for a collision, which no claim prices. The game has one row and one build, so no other claim rests on this. -/
def FixesRow : Prop := ∀ (g g' : Group) (x x' : Bytes), g.h.length = 64 → g'.h.length = 64 →
  g.mark ++ g.rule ++ x = g'.mark ++ g'.rule ++ x' → let w := g.row; let w' := g'.row
  w.s1 = w'.s1 ∧ w.s2 = w'.s2 ∧ w.y1 = w'.y1 ∧ w.y2 = w'.y2 ∧ w.w_bits = w'.w_bits ∧ w.radius = w'.radius ∧ w.budget = w'.budget

end Refine.RangeKeys.Bridge

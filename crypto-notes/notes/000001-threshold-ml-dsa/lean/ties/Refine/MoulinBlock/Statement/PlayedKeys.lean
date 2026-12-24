import Refine.MoulinBlock.Statement.Played
import Refine.MoulinBlock.Statement.Code
/-! # Key sessions and the coordinator's last step send what the scheme with blocks sends

Refine.MoulinUnaided claims key generation and resharing on bytes as its Making words them, and holds their steps after the final
check to the model of batches. Here the same steps are held to the machines of Block, each step alone, on a view that
is given to both sides. -/
noncomputable section
namespace Refine.MoulinBlock
open Common _root_.Moulin Classical
open _root_.MoulinUnaided (ungroup)
open Refine.MoulinUnaided (authValues wideValues)
open Refine.MoulinUnaided.Wire hiding play acts fetching PlaysKeying PlaysJoin Sums
open _root_.Block (Machine Task Fetched In τ label dqOf pubDigits)
variable [set : Grade]

/-- The five steps of a signer in key generation or resharing, and the last tests. An old signer of a resharing also makes
the new parties' test on the lists, which the model's does not. -/
def PlaysKeying : Prop := ∀ (ε ω : Type) O expand K (E : Engine ε ω) R (ch : Chan) (s : Making ε ω) g i n (m : Machine) sid (t : Task) Δ,
  let me := m.got sid false; let x : KeyKept := (me.keying, Δ); let run L := acts g (m.keying i n sid t L)
  let next ph l := (·.1) <$> { s with phase := ph }.next O expand K E ch l
  ch.party → s.gen = (t matches .keygen _) → t.first i = decide (ch.place = 0) → wideOf s.wide = me.wide →
  (∀ sd, g (.weights (label sid) sd) = weightsOf O ch.sid sd) → (∀ ρ, g (.expandA ρ) = expand ρ) →
  ((¬ s.gen → t.weight Fp i • m.sh (t.old.getD 0) = ch.parties.weight Fp ch.place • (s.old.map (·.2.2)).getD 0) →
    ∃ p v, run [] = [.send p v] ∧ (s.convert O ch x).1.data = [packMod (ch.pad O "load" (ch.dg :: if s.gen then [] else [ch.parties.lw O])
      ((if s.gen then [] else List.ofFn (authValues (v .load))) ++ List.ofFn (wideValues (v .conv))))]) ∧
  ∀ (u : MoulinUnaided.Wire.Sums) (l : Landed), (s.gen → u.D = 0) → let y := In.sums u.D u.a u.db
    (∃ p v, run [y] = [.send p v] ∧ next (.convert x) l = .ok (Making.reveal O ch [toAll 12] (List.ofFn (ungroup (m := 12) (v .seed))))) ∧
    (let sd := chunk 12 (l.values P 0) 0; ∃ p δ, run [.seed sd, y] = [.commit p δ] ∧
      (·.1) <$> { s with phase := .seed x u }.step O expand K E R ch l =
        .round <$> commits O (ch.bind O (weightsOf O ch.sid sd)) s.coins "seed-commit" "seed-open" δ) ∧
    ∀ sd, (∀ k l₀, k.settle O ch.sid l₀ l = .ok () → ∃ p p' v r, run [.go, .committed, .seed sd, y] = [.passes p, .send p' v] ∧
        next (.seedOpen x u sd k l₀) l = .ok r ∧ r.data[0]? = some (packMod (ch.pad O "reveal" [ch.dg]
          ((if s.gen then List.ofFn (coords (v .opened).2.1) else []) ++ List.ofFn (ungroup (m := 21) (v .opened).1) ++ if s.gen then
            List.ofFn (ungroup (m := 1536) fun r : Fin (256 * 2) => (v .opened).2.2 (finProdFinEquiv.symm r)) else []))) ∧
        (s.gen → wideOf s.points.2 = me.dealt.2 → ∃ z, r.data[1]? = some (packMod (List.ofFn z)) ∧
          (play g True (m.keying i n sid t [.go, .committed, .seed sd, y])).map (·.1.1.1) = some (some (sid, sd, z)))) ∧
      (let o := s.opened l; ∃ p δ, run [.opened o.2.1 o.1 o.2.2, .go, .committed, .seed sd, y] = [.commit p δ] ∧ next (.claims x u sd) l =
        commits O ch s.coins (if s.gen then "key-commit" else "convert-commit") (if s.gen then "key-open" else "convert-open") δ) ∧
      (∀ y₀ k l₀, ¬ s.gen → k.settle O ch.sid l₀ l = .ok () → ((s.close O expand ch l x u sd y₀ k l₀).isOk ↔
        _root_.MoulinUnaided.Conforms s.new.model (weightsOf O ch.sid sd) (s.opened y₀).2.1 (dqOf u.D u.a) (listsOf (l.listed q 1)))) ∧
      ∀ c y₀ k l₀, t = .keygen c → committee c = s.new.model → k.settle O ch.sid l₀ l = .ok () → let o := s.opened y₀
        (play g True (m.keying i n sid t [.listed (listsOf (y₀.listed q 1)), .committed, .opened o.2.1 o.1 o.2.2, .go, .committed, .seed sd, y])).map
          (·.1.1.2) = some (match s.close O expand ch l x u sd y₀ k l₀ with
            | .ok (_, _, { phase := .stored G _, .. }) => [.key (G.pk.rho, G.pk.t1)] | _ => [])
/-- Runs a step that fetches the output f of preprocessing and is granted each pass. It ends at any other act. -/
def fetching {α : Type} (g : (z : IdealSigner.Oracle) → z.Answer) (f : Fetched) : Block.Party α → Option α
  | .ret a => some a
  | .ask (.inl (.inl z)) k => fetching g f (k (g z))
  | .ask (.inl (.inr (.fetch ..))) k => fetching g f (k (some f))
  | .ask (.inr (.passes _)) k => fetching g f (k True)
  | _ => none
/-- A new party takes the model's weights from the seed and lists the values that the model's party lists. It passes the test
on the lists just when the model's party does. It stores a round later, once the handed values agree. -/
def PlaysJoin : Prop := ∀ (ε ω : Type) O K (E : Engine ε ω) (ch : Chan) (s : Joining) g n (m : Machine) sid t (h : Threshold.Holding τ)
  (u : MoulinUnaided.Wire.Sums) sd Xi b t' x y l, committee h.com = s.new.model → let w := g (.weights (label sid) sd)
  (w = weightsOf O ch.sid sd → sd = chunk 12 (l.values P 0) 0 →
    (·.2.2.phase) <$> (joining O K E).step ch { s with phase := .seed u } l = .ok (.seedCommit u w)) ∧
  (∀ f : Fetched, wideOf s.points.2 = f.dealt.2 → ∃ z fs, (fetching g f (m.join n sid t h false [.seed sd, x])).map (·.1.1) = some (some (sid, sd, z)) ∧
    (·.1) <$> (joining O K E).step ch { s with phase := .sumsCommit u w Xi } l = .ok (.round ⟨fs, [[], packMod (List.ofFn z)]⟩)) ∧
  (play g True (m.join n sid t h true [.listed (listsOf (l.listed q 1)), .opened Xi b t', x, y, .seed sd, .sums u.D u.a u.db])).map
    (·.1.1.2) = some (match (joining O K E).step ch { s with phase := .sumsOpen u w Xi } l with | .ok _ => [.key h.key] | _ => [])
/-- The model's party holds the share z of the holding h under the session sid. -/
def HasShare (m : Machine) (sid : ℕ) (h : Threshold.Holding τ) (z : Share) : Prop :=
  m.sh sid = z.sh ∧ m.sq sid = z.sq ∧ ∃ x ∈ m.stored sid, x.hold = h
/-- A party whose dealt points are the model's stores the shares that the model's party stores, at the end of key generation
and of a resharing. -/
def Stores : Prop := ∀ (ε ω : Type) O g n (m : Machine) sid (u : MoulinUnaided.Wire.Sums) sd (ch : Chan) l z,
  g (.weights (label sid) sd) = weightsOf O ch.sid sd →
  (∀ expand (s : Making ε ω) i c Δ y₀ k l₀ r G, let me := m.got sid false; let o := s.opened y₀
    s.gen → u.D = 0 → committee c = s.new.model → me.dealt = (authOf (List.ofFn s.points.1) + Δ, wideOf s.points.2) →
    s.close O expand ch l (me.keying, Δ) u sd y₀ k l₀ = .ok r → r.2.2.phase = .stored G (some z) →
    ∃ x ∈ play g True (m.keying i n sid (.keygen c) [.listed (listsOf (y₀.listed q 1)), .committed, .opened o.2.1 o.1 o.2.2, .go,
      .committed, .seed sd, .sums u.D u.a u.db]), HasShare x.1.2 sid ⟨(G.pk.rho, G.pk.t1), c⟩ z) ∧
  ∀ K (E : Engine ε ω) (s : Joining) t (h : Threshold.Holding τ) Xi b t' x y r ch' l' r', committee h.com = s.new.model →
    (m.got sid true).dealt = (authOf (List.ofFn s.points.1), wideOf s.points.2) →
    (joining O K E).step ch { s with phase := .sumsOpen u (weightsOf O ch.sid sd) Xi } l = .ok r →
    (joining O K E).step ch' r.2.2 l' = .ok r' → r'.2.2.phase = .stored z →
    ∃ v ∈ play g True (m.join n sid t h true [.listed (listsOf (l.listed q 1)), .opened Xi b t', x, y, .seed sd, .sums u.D u.a u.db]),
      HasShare v.1.2 sid h z
/-- These premises can be met in both sessions, for a valid committee. The witness has two members, the key 0, points and lists 0,
and a check with nothing to open. -/
def Storable : Prop := ∀ (ε ω : Type) O, ∃ (g : (z : IdealSigner.Oracle) → z.Answer) (m : Machine) (sid : ℕ) (u : MoulinUnaided.Wire.Sums),
  ∃ sd, ∃ (ch : Chan) (new : Com), ∃ l, g (.weights (label sid) sd) = weightsOf O ch.sid sd ∧ new.Valid ∧
  (∀ expand, ∃ (s : Making ε ω), ∃ c Δ y₀ k l₀ r G z, s.new = new ∧ s.gen ∧ u.D = 0 ∧ committee c = s.new.model ∧
    (m.got sid false).dealt = (authOf (List.ofFn s.points.1) + Δ, wideOf s.points.2) ∧
    s.close O expand ch l ((m.got sid false).keying, Δ) u sd y₀ k l₀ = .ok r ∧ r.2.2.phase = .stored G (some z)) ∧
  ∀ K (E : Engine ε ω), ∃ (s : Joining) (h : Threshold.Holding τ), ∃ Xi r ch' l' r' z, s.new = new ∧ committee h.com = s.new.model ∧
    (m.got sid true).dealt = (authOf (List.ofFn s.points.1), wideOf s.points.2) ∧
    (joining O K E).step ch { s with phase := .sumsOpen u (weightsOf O ch.sid sd) Xi } l = .ok r ∧
    (joining O K E).step ch' r.2.2 l' = .ok r' ∧ r'.2.2.phase = .stored z
/-- The coordinator's pick and signature for an attempt are those of Machine.gather. -/
def Gathers : Prop := ∀ g ok n (m : Machine) key msg pub W' Z (f : Fixed) (t : Item),
  let H := fun y => g (.hash y); let A := g (.expandA key.1)
  f.pk = ⟨key.1, A, key.2⟩ → t.a.pub = pubDigits A pub → t.ypub = liftVec set.size.lift₁ pub.1 0 →
  play g ok (m.gather n key msg pub W' Z) = some (match shareV H f msg t W' with
    | some (p, _) => ((none, (f.signature H msg ⟨t, W', p⟩ Z).toList.map .signature), m.set n none)
    | none => ((none, []), m), [])
omit set in
def PlayedKeys : Prop := ∀ [Grade], PlaysKeying ∧ PlaysJoin ∧ Stores ∧ Gathers
end Refine.MoulinBlock

import Refine.MoulinUnaided.Statement.Making
/-! # The sessions send what the scheme's party sends

After the final check, each padded message of Batching and Making carries the value that Machine.batch or Machine.keying
hands to the board, less the void attempts of a batch. Each check commits to the same share, receivers list the same values,
and the tests on the lists agree. Each step is claimed alone, on a view that is given to both sides. The openings of checks
and the echoes with no value have no claim here. -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Common _root_.Moulin _root_.MoulinUnaided Classical
variable {ε ω : Type}

/-- The acts of a step on the board, where each release and each pass is granted. -/
def acts {α : Type} (g : (z : IdealSigner.Oracle) → z.Answer) (x : _root_.MoulinUnaided.Party α) : List (Channels.Act rounds Val F) :=
  ((play g True x).map (·.2)).getD []
/-- The round that commits to the check share δ. -/
def commits (O : Calls) (ch : Chan) (c : Coins) (a b : String) (δ : F) : Except Abort Round :=
  (·.2) <$> Checking.start O ch a b (some (c, δ))
/-- The weight of a place among the signers is the model's weight, where the indices are the ranks in the committee. -/
def Weighted : Prop := ∀ (K : Type) [_root_.Field K] (ps S : Finset ℕ) (r n), S ⊆ ps → ∀ j ∈ S,
  Parties.weight ⟨r, (S.sort (· ≤ ·)).map (rank ps), n⟩ K ((S.sort (· ≤ ·)).idxOf j) = lagrange K ps S j
/-- The message that loads a batch, and its check. -/
def PlaysBatch : Prop := ∀ (ε ω : Type) O (ch : Chan) (s : Batching ε ω) g i n (m : Machine) sid (t : Task) old (h : Threshold.Holding τ),
  ch.party → m.sh old = s.sh → t.weight Fp i = ch.parties.weight Fp ch.place → t.first i = decide (ch.place = 0) → t.size = s.k →
  g (.expandA h.key.1) = s.pk.A →
  (∀ x, s.loadedShares O ch x = .ok (m.got sid false) → ∃ p v, acts g (m.batch i n sid t old h []) = [.send p v] ∧
    (·.1.data) <$> s.load O ch x = .ok [packMod (ch.pad O "load" [ch.dg, ch.parties.lw O]
      (List.ofFn (authValues (v .load)) ++ x.2.flatMap fun a => List.ofFn (v .dw a)))]) ∧
  ∀ l live dw, ∃ p δ, acts g (m.batch i n sid t old h [.loaded (authOf (l.values P 0)) dw]) = [.commit p δ] ∧
    (·.1) <$> s.checkKey O ch l (m.got sid false, live) = commits O ch s.coins "load-commit" "load-open" δ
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
  ∀ (u : Sums) (l : Landed), (s.gen → u.D = 0) → let y := In.sums u.D u.a u.db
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
        Conforms s.new.model (weightsOf O ch.sid sd) (s.opened y₀).2.1 (dqOf u.D u.a) (listsOf (l.listed q 1)))) ∧
      ∀ c y₀ k l₀, t = .keygen c → c = s.new.model → k.settle O ch.sid l₀ l = .ok () → let o := s.opened y₀
        (play g True (m.keying i n sid t [.listed (listsOf (y₀.listed q 1)), .committed, .opened o.2.1 o.1 o.2.2, .go, .committed, .seed sd, y])).map
          (·.1.1.2) = some (match s.close O expand ch l x u sd y₀ k l₀ with
            | .ok (_, _, { phase := .stored G _, .. }) => [.key (G.pk.rho, G.pk.t1)] | _ => [])
/-- Runs a step that fetches the output f of preprocessing and is granted each pass. It ends at any other act. -/
def fetching {α : Type} (g : (z : IdealSigner.Oracle) → z.Answer) (f : Fetched) : _root_.MoulinUnaided.Party α → Option α
  | .ret a => some a
  | .ask (.inl (.inl z)) k => fetching g f (k (g z))
  | .ask (.inl (.inr (.fetch ..))) k => fetching g f (k (some f))
  | .ask (.inr (.passes _)) k => fetching g f (k True)
  | _ => none
/-- A new party takes the model's weights from the seed and lists the values that the model's party lists. It passes the test
on the lists just when the model's party does. It stores a round later, once the handed values agree. -/
def PlaysJoin : Prop := ∀ (ε ω : Type) O K (E : Engine ε ω) (ch : Chan) (s : Joining) g n (m : Machine) sid t (h : Threshold.Holding τ)
  (u : Sums) sd Xi b t' x y l, h.com = s.new.model → let w := g (.weights (label sid) sd)
  (w = weightsOf O ch.sid sd → sd = chunk 12 (l.values P 0) 0 →
    (·.2.2.phase) <$> (joining O K E).step ch { s with phase := .seed u } l = .ok (.seedCommit u w)) ∧
  (∀ f : Fetched, wideOf s.points.2 = f.dealt.2 → ∃ z fs, (fetching g f (m.join n sid t h false [.seed sd, x])).map (·.1.1) = some (some (sid, sd, z)) ∧
    (·.1) <$> (joining O K E).step ch { s with phase := .sumsCommit u w Xi } l = .ok (.round ⟨fs, [[], packMod (List.ofFn z)]⟩)) ∧
  (play g True (m.join n sid t h true [.listed (listsOf (l.listed q 1)), .opened Xi b t', x, y, .seed sd, .sums u.D u.a u.db])).map
    (·.1.1.2) = some (match (joining O K E).step ch { s with phase := .sumsOpen u w Xi } l with | .ok _ => [.key h.key] | _ => [])
def Played : Prop := Weighted ∧ PlaysBatch ∧ PlaysKeying ∧ PlaysJoin
end Refine.MoulinUnaided.Wire

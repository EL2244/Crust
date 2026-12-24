import KeyMoves.Statement.Worlds

/-! # Moves of a key on rows: the claims on safety

`Always` claims hold after any acts and on any answers of the table, with no error, since forged signatures and tags, collisions and guessed keys do not
occur in the table game. The other claims hold over a uniform table. Their errors are those of `Comb`, of the weights and of the blinds.

**Against proofs/key-moves-by-rows.md.** That file counts resharings, and here each call that takes a reply to round 3 is counted. The facts on rings in the proof of Lemma 1
are premises here (`Rings.Ok`), and the file `Sizes` meets them. Key generation and dealers are ideal. Values are read exactly uniform, so the term for layouts
does not show, and upper digits are functions of what `piece` shows. The guess of an honest salt before it is drawn is barred (`weights`), where
proofs/seed-engine.md prices it (the event B1 in section 5). Lemma 10 (b) of the proof on rows (proofs/adaptive-moulin-majority-ahead.md), and one sheet for
each run (Lemma 16 there), have no claim. No place is read after it has erased. So what erasure deletes does
no work for secrecy, and the corollary on mobile corruption has no claim (`Gone/Statement` has one step of it). Theorem 5 of the first file also joins these steps with the proof of the signer, of which the files
`Signer` and `Engine` take parts. -/
noncomputable section
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} (D : Design T) (C : Picks T) (k : ℕ → T.V)

/-- No collision, and the premises on the rings of each profile. -/
structure Design.Ok (e₁ e₂ e₃ : ℝ) : Prop where
  names : Injective D.H
  rings : ∀ P, (D.rings P).Ok e₁ e₂ e₃
/-- The property holds in each state that the real world can reach, with the keys so far. -/
def Always (P : (ℕ → T.V) → State T → Prop) : Prop := ∀ A : Environment T Unit, Leaves (fun r => P r.2.2 r.2.1) (A.serve (keyed (real D C)) ({}, 0))
def chance {X : Type} (p : PMF X) (W : X → Prop) : ℝ := (p.toOuterMeasure {x | W x}).toReal
/-- The calls that the bounds count: replies to round 3, reads of weights, and tests of Verdict. -/
def Act.opensCoin : Act T → Bool | .openCoin .. => true | _ => false
def Act.weighs : Act T → Bool | .weights .. | .sendVerdict .. => true | _ => false
def Act.tests : Act T → Bool | .testVerdict .. => true | _ => false
/-- The reads of points and pieces, which only the signer makes. -/
def Act.reads : Act T → Bool | .point .. | .piece .. => true | _ => false
/-- The place holds the point `v` of key number `g` under this name, as a stored sharing or from before genesis. -/
def Local.Holds (x : Local T) (name : T.Name) (g : ℕ) (v : T.V) : Prop :=
  (∃ G ∈ x.gen, G.key = g ∧ ∃ row ∈ x.rows.lookup name, row.point = v) ∨ x.firsts name = some (g, v)

/-- **Coins open toward lines of `C_K` only.** So nothing opens toward an honest or a silent line. -/
def CoinsStay : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T), Injective D.H → Always D C fun _ st =>
  ∀ p K j n, D.named p = false → j ∈ K.all \ K.bad D → ¬ st.Knows D (.kept p K j n)
/-- **Lemma 10 (a) and (c) of the proof on rows, in part.** From the task until the run ends, its run key toward a peer in the task whose line is outside `C` is
not known, and each valid tag from such a peer was sent by an honest place. -/
def RunKeys : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T), Injective D.H → Always D C fun _ st =>
  ∀ p n, ∀ r ∈ (st.place p).runs n, 2 ≤ r.step → ∀ l ∈ roles r.sets.1 r.sets.2, l ∈ r.invite.peers r.me → l.index ∉ (r.invite.side l.new).bad D →
    ¬ st.Knows D (r.key D l) ∧ ∀ s x, r.Hears D st s l x → ∃ a ∈ r.out l, ∃ b ∈ r.got l, (a.tagKey, D.H (.tag s l r.me r.th b.ct x)) ∈ st.logs.tags
/-- **Claims are true** (Lemma 17 of the proof on rows). For each claim that a place has filed under a line outside `C_K`, the place of this line has
at some time stored a sharing under this name and key. -/
def ClaimsTrue : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T), Injective D.H → Always D C fun _ st =>
  ∀ p K j R g, (K, j, R, g) ∈ (st.place p).claims → j ∉ K.bad D → ∃ q, K.line j = some (q, q) ∧ (q, K, j, R, g) ∈ st.past.stored

/-- What line `j` wrote at Accept, under a name that an honest place has admitted. -/
def Wrote (st : State T) (su : T.Name) (j : ℕ) (s : Setup T) : Prop := su ∈ st.past.admitted ∧ st.past.accepted su j = some s
/-- **Lemma 2 (a).** Under an admitted name some line has accepted. Each member outside `C` has accepted the same task, none has disclosed or complained in
this run, each two hold the same pair key and the same seeds, and each seed has `f + 1` holders. What a place holds is what it wrote. -/
def SetupAgrees : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T), Injective D.H → Always D C fun _ st =>
  (∀ su ∈ st.past.admitted, ∃ j s, Wrote st su j s) ∧
  (∀ su j s, Wrote st su j s → j ∈ s.L \ s.K.bad D ∧ s.rid ∉ st.past.opened ∧ (∀ U ∈ (D.forest s.K s.kind s.L).family, s.K.f + 1 ≤ #(s.L \ U)) ∧
    ∀ l ∈ s.L \ s.K.bad D, ∃ s', Wrote st su l s' ∧ (s'.K, s'.kind, s'.L, s'.rid) = (s.K, s.kind, s.L, s.rid) ∧ (l ≠ j → s'.pair j = s.pair l) ∧
      ∀ U ∈ (D.forest s.K s.kind s.L).family, j ∉ U → l ∉ U → s'.node U = s.node U) ∧
  ∀ p su s K j, (st.place p).setups su = some s → (st.place p).seat = some (K, j) → s.K = K ∧ (s.admitted = true → su ∈ st.past.admitted) ∧
    ∃ s', st.past.accepted su j = some s' ∧ s' = { s with admitted := false }
/-- **Lemma 2 (b), on symbols.** The adversary never knows a pair key of two members outside `C`, or the seed of a member over `C ∩ L`. `Realizes` says what
this gives for streams. -/
def SetupHides : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T), Injective D.H → Always D C fun _ st =>
  ∀ su j s, Wrote st su j s → (∀ l ∈ (s.L \ s.K.bad D).erase j, ¬ st.Knows D (s.pair l)) ∧
    ∀ U ∈ (D.forest s.K s.kind s.L).family, j ∉ U → s.K.bad D ∩ s.L ⊆ U → ¬ st.Knows D (s.node U)

/-- **A name fixes its working key.** All places that hold it have one admitted set-up, one label and one shift. -/
def WorksAgree : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T), Injective D.H → Always D C fun _ st =>
  ∀ p q kid, ∀ w ∈ (st.place p).works kid, w.su ∈ st.past.admitted ∧ ∀ w' ∈ (st.place q).works kid, w' = w ∧ (st.place q).gen = (st.place p).gen

/-! The claims on truth read all states `tr` of a course, with the keys at its end. Each key has one birth. So a false point or shift counts also if it is
dropped, lost or erased later. -/
/-- All rows that places of `K` ever store under one name are rows of one symmetric polynomial of degree `f` in each variable. -/
def TrueRows (tr : List (State T)) : Prop := ∀ (K : Com T) name, ∃ m : ℕ → ℕ → Cell T, (∀ a b, m a b = m b a) ∧ let R := D.rings K.setting.profile
  ∀ st ∈ tr, ∀ p j, (st.place p).seat = some (K, j) → ∀ x ∈ (st.place p).rows.lookup name, ∀ y ∈ x.row, ∀ u,
    y.1 u = poly ((List.range (K.f + 1)).map fun a => poly ((List.range (K.f + 1)).map (m a)) (R.pt u)) (R.pt j)
/-- All points that places of `K` ever hold under one name and key lie on one polynomial of degree `f` with the key at 0. For a stored sharing its values on
`C⁺` are those that the simulator names, so the polynomial is fixed even if one place alone holds a point. -/
def TrueState (tr : List (State T)) : Prop := ∀ (K : Com T) name g, ∃ c : List T.V, c.length = K.f + 1 ∧ c.head? = some (k g) ∧
  let R := D.rings K.setting.profile
  ∀ st ∈ tr, ∀ p j, (st.place p).seat = some (K, j) → (∀ v, (st.place p).Holds name g v → v = poly c (R.pt j)) ∧
    ∀ G ∈ (st.place p).gen, G.key = g → ∀ row ∈ (st.place p).rows.lookup name, ∀ u ∈ C.plus K, namedPoints D C st K G row u = poly c (R.pt u)
/-- **Lemma 1 (a), at all times.** -/
def TruePoints : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (e₁ e₂ e₃ : ℝ) (q₁ : ℕ) (A : Environment T Unit),
  D.Ok e₁ e₂ e₃ → C.Ok D → Law.Calls Act.opensCoin A q₁ →
  chance (lazy (fun _ => unif (Val T)) (course D C A) fun _ => none) (fun b => ¬ (TrueState D C b.2.1.2 (statesOf b) ∧ TrueRows D (statesOf b))) ≤
    q₁ * 128 ^ 2 * e₁
/-- The place holds a working key under this name whose shift is not the key less all pieces. Else the code refuses. -/
def falseShift (st : State T) (p : Place) (kid : T.Name) : Code T Unit := do
  let (_, _, G) ← st.member D p; let w ← some? ((st.place p).works kid); let (s, _, y) ← st.admitted D p w.su
  let all ← sumOver y.members fun U => (·.1.1) <$> read D (namedSeeds D st w.su s U) (.seed w.su U w.use)
  guard (w.shift + all ≠ k G.key)
open Classical in
/-- In some state some place holds a working key with a false shift. The code reads the table for all working keys that were ever held. An infinite set of
them would count as false. -/
def falseShifts (tr : List (State T)) : Tab T Prop :=
  if h : {x : State T × Place × T.Name | x.1 ∈ tr ∧ ((x.1.place x.2.1).works x.2.2).isSome}.Finite then
    (some () ∈ ·) <$> h.toFinset.toList.mapM fun x => (falseShift D k x.1 x.2.1 x.2.2).run
  else pure True
/-- **Lemma 4, truth, at all times.** -/
def TrueShifts : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (e₁ e₂ e₃ : ℝ) (q₁ q₂ q₃ : ℕ) (A : Environment T Unit),
  D.Ok e₁ e₂ e₃ → C.Ok D → Law.Calls Act.opensCoin A q₁ → Law.Calls Act.weighs A q₂ → Law.Calls Act.tests A q₃ →
  chance (lazy (fun _ => unif (Val T)) (do let b ← course D C A; falseShifts D b.2.1.2 (statesOf b)) fun _ => none) id ≤
    q₁ * 128 ^ 2 * e₁ + q₂ * e₂ + q₃ * e₃
/-- **The moves show nothing of the keys,** with no error. If the environment reads no point and no piece, its result has one law under the keys that it hands in
and under keys of zeros. The errors of the rings may be of any size. -/
def MovesHide : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (e₁ e₂ e₃ : ℝ) (α : Type) (A : Environment T α), D.Ok e₁ e₂ e₃ → C.Ok D →
  Law.Calls Act.reads A 0 → (play (keyed (real D C)) ({}, 0) A).map (·.1) = (play (real D C 0) {} A).map (·.1)
/-- **Lemmas 1 (b), 2 (b) and 4, in all orders of events** (the part on the moves in steps 1 to 3 of Theorem 5). Set-ups, resharings, repairs, claims and both loads realize
the functionality, by the written simulator. -/
def Realizes : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (e₁ e₂ e₃ : ℝ) (q₁ q₂ q₃ : ℕ) (A : Environment T Prop),
  D.Ok e₁ e₂ e₃ → C.Ok D → Law.Calls Act.opensCoin A q₁ → Law.Calls Act.weighs A q₂ → Law.Calls Act.tests A q₃ →
  |chance (play (keyed (real D C)) ({}, 0) A) (·.1) - chance (play (keyed (ideal D C)) (({}, {}), 0) A) (·.1)| ≤
    q₁ * 128 ^ 2 * e₁ + q₂ * e₂ + q₃ * e₃
/-- Sets as the proof picks them exist for each design. -/
def PicksExist : Prop := ∀ (T : Sorts) (D : Design T), ∃ C : Picks T, C.Ok D

/-- **Theorem 6, no loss.** Let genesis stand for a setting, and let it and all blocks name voters of this setting, as the premise of one chain gives. Let the
first committee, and each committee on whose claims a place of this
setting has erased, have at most `f` lines that are not sound. Then one of these committees has a sharing of the key that `f + 1` sound places hold, none of
its sound places has erased, and it is the first committee or has voted. `TruePoints` says that the points are true. Nothing is assumed of the network. -/
def NotLost : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T), Injective D.H → Always D C fun _ st =>
  ∀ σ G, st.gens σ = some G → G.first.setting = σ → G.first.Ok D → (∀ K ∈ voters G.first (st.chain σ), K.setting = σ) →
    (∀ K, K = G.first ∨ (σ, K) ∈ st.past.triggers → #(K.all.filter fun j => ¬ Sound D st K j) ≤ K.f) →
    ∃ K, (K = G.first ∨ (σ, K) ∈ st.past.triggers ∧ K ∈ voters G.first (st.chain σ)) ∧
      (∀ j p, K.line j = some (p, p) → Sound D st K j → (st.place p).gone = false) ∧
      ∃ R Q, Q ⊆ K.all ∧ K.f + 1 ≤ #Q ∧ ∀ j ∈ Q, Sound D st K j ∧
        ∃ p v, K.line j = some (p, p) ∧ (st.place p).seat = some (K, j) ∧ (st.place p).Holds R G.key v

end KeyMoves

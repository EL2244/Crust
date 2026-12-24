import KeyMoves.Statement.Rows

/-! # Moves of a key on rows: the first key, genesis, loads and erasure

**The first key** is an ideal step. Key number `g` is `k g`. A key generation on a set-up gives points at the degree of this set-up, and the adversary names
them on the set whose seed it lacks. A dealer gives points of degree `f`, and the adversary names them on `C_K⁺`. Each key has one birth and each dealer is honest,
where proofs/key-moves-by-rows.md lets the adversary play each dealer but that of genesis. In a dealt name the key number stands for the salt and the key of the dealer.

**The padded load** is written out: salts, the request, round 1, the weights and Verdict. Join is left out. Its bytes lie under labels that nothing else
reads, and its test only refuses more. Each piece is uniform on all of `V`, so it also masks the zeros that fill the last element of a form. -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} (D : Design T)

/-- The sets that the proof picks: `C_K⁺`, and a member of each own family. -/
structure Picks (T : Sorts) where (plus : Com T → Finset ℕ) (own : Com T → Finset ℕ → Finset ℕ)
structure Picks.Ok (C : Picks T) : Prop where
  plus : ∀ K : Com T, K.Admissible D → K.bad D ⊆ C.plus K ∧ C.plus K ⊆ K.all ∧ #(C.plus K) = K.f
  own : ∀ (K : Com T) (L : Finset ℕ), K.Admissible D → (D.forest K .own L).Fits D L K .own →
    C.own K L ∈ (D.forest K .own L).family ∧ K.bad D ∩ L ⊆ C.own K L
/-- `C⁺` of a set-up. On seeds a set-up with no family hides nothing. -/
def Picks.star (C : Picks T) (K : Com T) (kind : Kind) (L : Finset ℕ) : Finset ℕ := match kind with
  | .whole => C.plus K
  | .own => C.own K L
  | .pairs => if D.large K.setting.profile then C.plus K else ∅

variable (C : Picks T) (k : ℕ → T.V) (st : State T)
namespace Birth
variable (b : Birth T)
def kid (g : ℕ) : T.Name := D.H (.first g (suOf D b.K b.kind b.L b.heard b.list))
def degree : ℕ := if b.dealer = false ∧ b.kind = .own then (D.forest b.K b.kind b.L).degree else b.K.f
def point (key : T.V) (j : ℕ) : T.V := let R := D.rings b.K.setting.profile
  poly b.zero (R.pt j) + R.off (if b.dealer then C.plus b.K else C.star D b.K b.kind b.L) j • key
end Birth
/-- A place takes one list, and only at a line with the keys that it drew for this setting and epoch. -/
def enter (p : Place) (K : Com T) (j : ℕ) : Step T := do
  guard (D.named p = false ∧ (st.place p).seat.isNone ∧ K.line j = some (p, p) ∧ (K.setting, K.epoch) = D.home p ∧ K.Admissible D)
  pure ([], st.put p { st.place p with seat := some (K, j) })
def bear (g : ℕ) (b : Birth T) : Step T := do
  guard ((st.births g).isNone ∧ b.zero.length = b.degree D + 1 ∧ b.zero.head? = some 0)
  pure ([], { st with births := update st.births g (some b) })
/-- Before genesis a place stores a key, on the kind of set-up that its signer asks for. A key generation runs among all lines, after Admit. -/
def keepFirst (p : Place) (g : ℕ) : Step T := do
  let (K, j) ← st.seat D p; let x := st.place p; let b ← some? (st.births g)
  guard (x.gen.isNone ∧ b.K = K ∧ b.kind = (if D.large K.setting.profile then .pairs else .whole) ∧
    (b.dealer = false → b.L = K.all ∧ ∃ s ∈ x.setups (suOf D K b.kind b.L b.heard b.list), s.admitted = true))
  pure ([], st.put p { x with firsts := update x.firsts (b.kid D g) (some (g, b.point D C (k g) j)) })
/-- The adversary gets the points of its own lines on a key that an honest place has stored. -/
def badPoint (p : Place) (g j : ℕ) : Step T := do
  let b ← some? (st.births g); guard (((st.place p).firsts (b.kid D g)).isSome ∧ j ∈ b.K.bad D)
  pure ([ofVec (b.point D C (k g) j)], st)

/-- A line is sound so far: it shows the keys of one honest place, which drew them for this list, took no other list and lost no sharing.
Its place may still have to take this list. -/
abbrev Sound (K : Com T) (j : ℕ) : Prop := ∃ x ∈ K.line j, x.1 = x.2 ∧ D.named x.1 = false ∧ (K.setting, K.epoch) = D.home x.1 ∧
  (∀ y ∈ (st.place x.1).seat, y = (K, j)) ∧ x.1 ∉ st.past.lost
/-- Premise (G): one genesis for a setting, and each sound place of the first committee holds the points. -/
def publish (σ : Setting T) (G : Genesis T) : Step T := do
  guard ((st.gens σ).isNone ∧ ∀ j ∈ G.first.all, Sound D st G.first j → ∃ x ∈ G.first.line j, ((st.place x.1).firsts G.kid).map (·.1) = some G.key)
  pure ([], { st with gens := update st.gens σ (some G) })
/-- A place takes genesis once. Only the points under `kid₀` become a stored sharing. It does not test that the first committee names its setting and the first epoch. -/
def takeGenesis (p : Place) : Step T := do
  let x := st.place p; let G ← some? (st.gens (D.home p).1)
  guard (D.named p = false ∧ x.gen.isNone ∧ G.profile = (D.home p).1.profile)
  if x.seat.map (·.1) = some G.first ∨ (D.home p).2 = 0 ∨ (x.firsts G.kid).isSome then
    let (K, j) ← some? x.seat; let y ← some? (x.firsts G.kid); guard (K = G.first ∧ y.1 = G.key)
    pure ([], { st.put p { x with gen := some G, firsts := fun _ => none, rows := [(G.kid, ⟨y.2, none⟩)] } with
      past.stored := (p, K, j, G.kid, G.key) :: st.past.stored })
  else pure ([], st.put p { x with gen := some G, firsts := fun _ => none })

/-! ## Loads -/
/-- The point of line `j` on the sum of pieces under `use`, for the part `part` of each entry. -/
def Setup.drawn {M : Type} [AddCommGroup M] [Module T.A M] (s : Setup T) (R : Rings T) (su : T.Name) (y : Layout) (j : ℕ) (use : Use T)
    (part : Val T → M) : Code T M :=
  sumOver (y.members.filter (j ∉ ·)) fun U => (fun v => R.off U j • part v) <$> read D (s.node U) (.seed su U use)
/-- The pads of `j` toward the other preparers. -/
def Setup.padding {M : Type} [AddCommGroup M] (s : Setup T) (su : T.Name) (P : List ℕ) (j : ℕ) (use : PairUse T) (part : Val T → M) : Code T M :=
  sumOver (P.filter (· ≠ j)) fun l => (fun v => if j < l then part v else - part v) <$> read D (s.pair l) (.link su (min j l) (max j l) use)
/-- `O(j) = S(j) - ϱ(j)` on a whole set-up. -/
def State.barePoint (p : Place) (R su : T.Name) : Code T T.V := do
  let (s, j, y) ← st.admitted D p su; let row ← some? ((st.place p).rows.lookup R)
  guard (s.kind = .whole)
  (row.point - ·) <$> s.drawn D (D.at p) su y j (.shift R) (·.1.1)
/-- (L1) -/
def bare (p : Place) (R su : T.Name) : Step T := do pure ([ofVec (← st.barePoint D p R su)], st)
/-- (L2), with `O*` as its coefficients. -/
def vouch (p : Place) (R su : T.Name) (c : List T.V) : Step T := do
  let (K, j, G) ← st.member D p; let o ← st.barePoint D p R su
  guard (c.length = K.f + 1 ∧ poly c ((D.at p).pt j) = o)
  pure ([], st.sign D p [.claim K j .loaded (D.H (.bare (D.H (.genesis G)) K R su (c.headD 0) (D.H (.rest c.tail))))])
/-- A member holds a key on the signatures of the lines in `Q`. -/
def State.hold (p : Place) (K : Com T) (kid : T.Name) (Q : Finset ℕ) (w : Work T) : Step T := do
  guard (∀ l ∈ Q, st.Signed D K l (.claim K l .loaded kid))
  pure ([], st.put p { st.place p with works := update (st.place p).works kid (some w) })
def holdBare (p : Place) (R su : T.Name) (shift : T.V) (rest : T.Name) (Q : Finset ℕ) : Step T := do
  let (K, _, G) ← st.member D p; let (s, _, _) ← st.admitted D p su
  guard (Q ⊆ s.L ∧ 2 * K.f + 1 ≤ #Q)
  st.hold D p K (D.H (.bare (D.H (.genesis G)) K R su shift rest)) Q ⟨su, .shift R, shift⟩

/-- A salt, for a sharing that the place stores and a set-up that it has admitted. -/
def drawSalt (p : Place) (R su : T.Name) : Step T := do
  let _ ← st.member D p; let (s, _, _) ← st.admitted D p su; let x := st.place p
  guard (s.kind ≠ .pairs ∧ (x.rows.lookup R).isSome)
  pure ([], st.put p { x with count := x.count + 1, salt := some ((p, x.count), R, su) })
/-- Name and round 1. -/
def sendTerm (p : Place) (o : Order T) : Step T := do
  let (K, j, G) ← st.member D p; let (s, _, y) ← st.admitted D p o.su; let x := st.place p; let R := D.at p
  let (nc, source, su) ← some? x.salt; let row ← some? (x.rows.lookup o.source); let P := o.preparers
  guard (o.gen = D.H (.genesis G) ∧ o.K = K ∧ (o.source, o.su) = (source, su) ∧ P.Nodup ∧ (∀ l ∈ P, l ∈ s.L) ∧ 2 * y.degree + 1 ≤ P.length ∧
    o.salts.length = P.length ∧ (j, nc) ∈ P.zip o.salts)
  let name := D.H (.order o); let wire := row.point - (← s.drawn D R su y j (.mask name) (·.1.1))
  pure ([ofVec (R.weight P.toFinset j 0 • wire + (← s.padding D su P j (.pad name) (·.1.1)))],
    st.put p { x with salt := none, loads := update x.loads name (some { order := o, wire }) })
/-- The reply `e`, and the messages of Verdict toward the other preparers. -/
def sendVerdict (p : Place) (name : T.Name) (e : T.V) : Step T := do
  let x := st.place p; let l ← some? (x.loads name); let (s, j, y) ← st.admitted D p l.order.su; let R := D.at p
  guard l.last.isNone
  let P := l.order.preparers; let g := D.H (.chain name e); let z := R.weigh (← read D .common (.weights g)).2 (l.wire - e)
  let term (v : ℕ) : Code T T.B := do
    pure (R.weight P.toFinset j 0 • ((← s.drawn D R l.order.su y j (.blind name v) (·.1.2)) * z) +
      (← s.padding D l.order.su P j (.verdict g v) (·.1.2)))
  pure ((← (P.filter (· ≠ j)).mapM term).map ofCheck, st.put p { x with loads := update x.loads name (some { l with last := some (g, ← term j) }) })
/-- The one test of Verdict. A preparer that passes signs. -/
def testVerdict (p : Place) (name : T.Name) (sum : T.B) : Step T := do
  let (K, j) ← st.seat D p; let x := st.place p; let l ← some? (x.loads name); let (g, own) ← some? l.last
  let st := st.put p { x with loads := update x.loads name none }
  pure ([], if sum + own = 0 then st.sign D p [.claim K j .loaded (D.H (.padded g))] else st)
def holdPadded (p : Place) (o : Order T) (e : T.V) (Q : Finset ℕ) : Step T := do
  let (K, _, G) ← st.member D p; let (s, _, _) ← st.admitted D p o.su; let name := D.H (.order o)
  guard (s.kind ≠ .pairs ∧ o.gen = D.H (.genesis G) ∧ o.K = K ∧ Q ⊆ o.preparers.toFinset ∧ K.f + 1 ≤ #Q)
  st.hold D p K (D.H (.padded (D.H (.chain name e)))) Q ⟨o.su, .mask name, e⟩

/-! ## The chain, erasure, restarts and lost sharings -/
/-- The voters of each block after genesis, which names the first committee. -/
def voters : Com T → List (Block T) → List (Com T)
  | _, [] => []
  | K, b :: bs => K :: voters ((b.map (·.1)).getD K) bs
/-- Both have voted, and the first vote of `K'` lies above that of `K`. Only the first interval of a list counts, so this says that `K'` has voted after
the last vote of `K`. -/
abbrev After (v : List (Com T)) (K K' : Com T) : Prop := K' ∈ v ∧ v.idxOf K < v.idxOf K'
/-- One chain for each setting. -/
def grow (σ : Setting T) (b : Block T) : Step T :=
  pure ([], { st with chain := update st.chain σ (st.chain σ ++ [b]) })
def see (p : Place) (n : ℕ) : Step T := do
  guard ((st.place p).view ≤ n ∧ n ≤ (st.chain (D.home p).1).length)
  pure ([], st.put p { st.place p with view := n })
/-- Rule (R5): never sooner. The adversary picks the time, and the place keeps public values only. -/
def erase (p : Place) (K' : Com T) (R : T.Name) (Q : Finset ℕ) : Step T := do
  let (K, _, G) ← st.member D p; let x := st.place p
  guard (After (voters G.first ((st.chain K.setting).take x.view)) K K' ∧ K'.Ok D ∧ K'.threshold ≤ #Q ∧ ∀ j ∈ Q, (K', j, R, G.key) ∈ x.claims)
  pure ([], { st.put p { seat := x.seat, gen := x.gen, gone := true, count := x.count, view := x.view } with
    past.triggers := (K.setting, K') :: st.past.triggers })
/-- A restart drops the memory. -/
def restart (p : Place) : Step T := pure ([], st.put p { st.place p with
  kept := fun _ _ => none, runs := fun _ => none, salt := none, loads := fun _ => none, asked := fun _ => none, cells := fun _ _ => none })
/-- A fault of the disk loses one sharing at a place that holds it and has not erased, and the place is no longer sound. -/
def lose (p : Place) (R : T.Name) : Step T := do
  let x := st.place p; guard (x.gone = false ∧ ((x.rows.lookup R).isSome ∨ (x.firsts R).isSome))
  pure ([], { st.put p { x with rows := x.rows.filter (·.1 ≠ R), firsts := update x.firsts R none } with past.lost := p :: st.past.lost })

end KeyMoves

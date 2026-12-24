import KeyMoves.Bytes.Statement.Rows

/-! # Moves of a key on bytes: the first key, genesis, loads and erasure

Step by step as in `Statement.Loads`, with its ideal births and without Join. A salt of a load is a nonce. -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} (P : Public) (C : Picks (On T)) (k : ℕ → T.V) (st : State (On T)) (ev : Proofs)

def kid (b : Birth (On T)) (g : ℕ) : Code F ℕ := do hash (.first g (← suOf b.K b.kind b.L b.heard b.list))
def enter (p : Place) (K : Com (On T)) (j : ℕ) : Step F := do
  guard (p < F.n ∧ (st.place p).seat.isNone ∧ K.line j = some (P.ek p, P.vk p) ∧ (K.setting, K.epoch) = F.home p ∧ Admissible P F K)
  pure ([], [], st.put p { st.place p with seat := some (K, j) })
def keepFirst (p g : ℕ) : Step F := do
  let (K, j) ← seat st p; let x := st.place p; let b ← need (st.births g); let su ← suOf K b.kind b.L b.heard b.list
  guard (x.gen.isNone ∧ b.K = K ∧ b.kind = (if F.large K.setting.profile then .pairs else .whole) ∧
    (b.dealer = false → b.L = K.all ∧ ∃ s ∈ x.setups su, s.admitted = true))
  pure ([], [], st.put p { x with firsts := update x.firsts (← kid b g) (some (g, b.point F.design C (k g) j)) })
def badPoint (p g j : ℕ) : Step F := do
  let b ← need (st.births g); guard (((st.place p).firsts (← kid b g)).isSome ∧ j ∈ bad P F b.K)
  pure ([ofVec (b.point F.design C (k g) j)], [], st)
def Sound (F : Frame T) (K : Com (On T)) (j : ℕ) : Prop := ∃ p ∈ owner P F K j, (K.setting, K.epoch) = F.home p ∧
  (∀ y ∈ (st.place p).seat, y = (K, j)) ∧ p.val ∉ st.past.lost
def publish (σ : Setting (On T)) (G : Genesis (On T)) : Step F := do
  guard ((st.gens σ).isNone ∧ ∀ j ∈ G.first.all, Sound P st F G.first j → ∃ p ∈ owner P F G.first j, ((st.place p).firsts G.kid).map (·.1) = some G.key)
  pure ([], [], { st with gens := update st.gens σ (some G) })

def drawn {M : Type} [AddCommGroup M] [Module T.A M] (s : Setup (On T)) (R : Rings (On T)) (su : ℕ) (y : Layout) (j : ℕ) (use : Use (On T))
    (part : Val (On T) → M) : Code F M :=
  List.sum <$> (y.members.filter (j ∉ ·)).mapM fun U => (fun v => R.off U j • part v) <$> value (s.node U) (.seed su U use)
def padding {M : Type} [AddCommGroup M] (s : Setup (On T)) (su : ℕ) (Z : List ℕ) (j : ℕ) (use : PairUse (On T)) (part : Val (On T) → M) : Code F M :=
  List.sum <$> (Z.filter (· ≠ j)).mapM fun l => (fun v => if j < l then part v else - part v) <$> value (s.pair l) (.link su (min j l) (max j l) use)
def barePoint (p R su : ℕ) : Code F T.V := do
  let (s, j, y) ← admitted st p su; let row ← need ((st.place p).rows.lookup R)
  guard (s.kind = .whole)
  (row.point - ·) <$> drawn s (F.at p) su y j (.shift R) (·.1.1)
def bare (p R su : ℕ) : Step F := do pure ([ofVec (← barePoint st p R su)], [], st)
def vouch (p R su : ℕ) (c : List T.V) : Step F := do
  let (K, j, G) ← member st p; let o ← barePoint st p R su
  guard (c.length = K.f + 1 ∧ poly c ((F.at p).pt j) = o)
  pure ([], [← sign p (.claim K j .loaded (← hash (.bare (← hash (.genesis G)) K R su (c.headD 0) (← hash (.rest c.tail)))))], st)
def hold (p : Place) (K : Com (On T)) (kid : ℕ) (Q : Finset ℕ) (w : Work (On T)) : Step F := do
  all (rising Q) fun l => signed ev K l (.claim K l .loaded kid)
  pure ([], [], st.put p { st.place p with works := update (st.place p).works kid (some w) })
def holdBare (p R su : ℕ) (shift : T.V) (rest : ℕ) (Q : Finset ℕ) : Step F := do
  let (K, _, G) ← member st p; let (s, _, _) ← admitted st p su
  guard (Q ⊆ s.L ∧ 2 * K.f + 1 ≤ #Q)
  hold st ev p K (← hash (.bare (← hash (.genesis G)) K R su shift rest)) Q ⟨su, .shift R, shift⟩
def drawSalt (p R su : ℕ) : Step F := do
  let _ ← member st p; let (s, _, _) ← admitted st p su; let x := st.place p
  guard (s.kind ≠ .pairs ∧ (x.rows.lookup R).isSome); let nc ← nonce p x.count
  pure ([], [nc.2], st.put p { x with count := x.count + 1, salt := some (nc, R, su) })
def sendTerm (p : Place) (o : Order (On T)) : Step F := do
  let (K, j, G) ← member st p; let (s, _, y) ← admitted st p o.su; let x := st.place p; let R := F.at p
  let (nc, source, su) ← need x.salt; let row ← need (x.rows.lookup o.source); let Z := o.preparers
  guard (o.gen = (← hash (.genesis G)) ∧ o.K = K ∧ (o.source, o.su) = (source, su) ∧ Z.Nodup ∧ (∀ l ∈ Z, l ∈ s.L) ∧ 2 * y.degree + 1 ≤ Z.length ∧
    o.salts.length = Z.length ∧ (j, nc) ∈ Z.zip o.salts)
  let name ← hash (.order o); let wire := row.point - (← drawn s R su y j (.mask name) (·.1.1))
  pure ([ofVec (R.weight Z.toFinset j 0 • wire + (← padding s su Z j (.pad name) (·.1.1)))], [],
    st.put p { x with salt := none, loads := update x.loads name (some { order := o, wire }) })
def sendVerdict (p name : ℕ) (e : T.V) : Step F := do
  let x := st.place p; let l ← need (x.loads name); let (s, j, y) ← admitted st p l.order.su; let R := F.at p
  guard l.last.isNone
  let Z := l.order.preparers; let g ← hash (.chain name e)
  let z := R.weigh (← ask (.val (some .common, ← hash (.weights g)))).2 (l.wire - e)
  let term (v : ℕ) : Code F T.B := do
    pure (R.weight Z.toFinset j 0 • ((← drawn s R l.order.su y j (.blind name v) (·.1.2)) * z) + (← padding s l.order.su Z j (.verdict g v) (·.1.2)))
  pure ((← (Z.filter (· ≠ j)).mapM term).map ofCheck, [], st.put p { x with loads := update x.loads name (some { l with last := some (g, ← term j) }) })
def testVerdict (p name : ℕ) (sum : T.B) : Step F := do
  let (K, j) ← seat st p; let x := st.place p; let l ← need (x.loads name); let (g, own) ← need l.last
  pure ([], ← if sum + own = 0 then do ([·]) <$> sign p (.claim K j .loaded (← hash (.padded g))) else pure [],
    st.put p { x with loads := update x.loads name none })
def holdPadded (p : Place) (o : Order (On T)) (e : T.V) (Q : Finset ℕ) : Step F := do
  let (K, _, G) ← member st p; let (s, _, _) ← admitted st p o.su; let name ← hash (.order o)
  guard (s.kind ≠ .pairs ∧ o.gen = (← hash (.genesis G)) ∧ o.K = K ∧ Q ⊆ o.preparers.toFinset ∧ K.f + 1 ≤ #Q)
  hold st ev p K (← hash (.padded (← hash (.chain name e)))) Q ⟨o.su, .mask name, e⟩

end KeyMoves.Bytes

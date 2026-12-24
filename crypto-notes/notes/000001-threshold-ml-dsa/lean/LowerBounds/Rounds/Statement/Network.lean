import LowerBounds.Rounds.Statement.Search
/-! # How many network delays must follow the message

Parties sit on hosts `0, .., n - 1` of a connected graph. Each host counts as one party. A forger against a host is also
a forger against each party on it, since it may run the host's other parties by the scheme. Time goes in ticks
`0, 1, 2, ..` and only links take time: what a host sends at one tick reaches its neighbours at the next. The message
reaches the coordinator's host at tick 0, while all other hosts sleep and nothing is in flight. A host wakes when
something reaches it, and may act at every tick from then on. One round after the message is the case of two delays:
the request goes out at tick 0, the signers answer at tick 1, and the coordinator outputs at tick 2.

The bounds count the coalition's calls to the hash, and not the work of its conversion. A conversion that finds the key
gives one class, so the bits are a fact about a protocol together with an efficient conversion. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

/-- A signing protocol on a network, from the moment at which the message arrives. -/
structure Network (n : ℕ) (Ω Key St Msg M W Y C Z : Type) where
  G : SimpleGraph (Fin n)
  connected : G.Connected
  /-- The coordinator's host. -/
  coord : Fin n
  /-- The public key and the state of each host after all earlier steps. States hold the coins of later steps too. -/
  key : Ω → Key
  init : Ω → Fin n → St
  fmt : Key → Format W Y C Z
  /-- One step of a host in the session on a message. From its state and what each other host's link delivers now, it
  queries the message's row, and returns its new state and what it sends to each host. -/
  step : M → Fin n → St → (Fin n → Option Msg) → Tree Unit W Y (St × (Fin n → Option Msg))
  /-- The signature in the coordinator's state, if there is one. -/
  out : St → Option (Y × Z)

/-- The network between two ticks: the states, the hosts that are awake, and what `a` has just sent to `b`. -/
structure Config (n : ℕ) (St Msg : Type) where
  st : Fin n → St
  awake : Fin n → Prop
  sent : Fin n → Fin n → Option Msg

namespace Network
variable {n : ℕ} {Ω Key St Msg M W Y C Z Cl : Type} (N : Network n Ω Key St Msg M W Y C Z)

/-- What the links deliver to host `h`. -/
def inbox (x : Config n St Msg) (h : Fin n) : Fin n → Option Msg := fun a => if N.G.Adj a h then x.sent a h else none
/-- The host is awake already, or something reaches it now. -/
def wakes (x : Config n St Msg) (h : Fin n) : Prop := x.awake h ∨ ∃ a, N.inbox x h a ≠ none
/-- One tick. Each host that is awake takes its step if `acts` allows it. Queries carry the name of their host. -/
def tick (μ : M) (acts : Fin n → Prop) (x : Config n St Msg) : Tree (Fin n) W Y (Config n St Msg) :=
  (Tree.all n fun h => if acts h ∧ N.wakes x h then (N.step μ h (x.st h) (N.inbox x h)).relabel (fun _ => h) id
    else .ret (x.st h, fun _ => none)).map fun r => ⟨fun h => (r h).1, N.wakes x, fun h => (r h).2⟩
/-- The ticks before tick `r`, from the states `st`. Host `h` may act at tick `r` only if `acts r h`. -/
def upTo (μ : M) (acts : ℕ → Fin n → Prop) (st : Fin n → St) : ℕ → Tree (Fin n) W Y (Config n St Msg)
  | 0 => .ret ⟨st, (· = N.coord), fun _ _ => none⟩
  | r + 1 => (upTo μ acts st r).bind (N.tick μ (acts r))
/-- The session up to tick `D`, with the coordinator's output. -/
def session (μ : M) (acts : ℕ → Fin n → Prop) (st : Fin n → St) (D : ℕ) : Tree (Fin n) W Y (Option (Y × Z)) :=
  (N.upTo μ acts st (D + 1)).map fun x => N.out (x.st N.coord)

/-- A step is *useful* if what it sends can still reach the coordinator by tick `D`. -/
def Useful (D r : ℕ) (h : Fin n) : Prop := r + N.G.dist h N.coord ≤ D
/-- A step is *clean* if it comes too early to depend on any of the honest hosts `J`. -/
def Clean (J : Fin n → Prop) (r : ℕ) (h : Fin n) : Prop := ∀ j, J j → r < N.G.dist N.coord j + N.G.dist j h
/-- The length of the walk from the coordinator to `j`, on to `g` and back. -/
def triangle (j g : Fin n) : ℕ := N.G.dist N.coord j + N.G.dist j g + N.G.dist g N.coord

variable [Inhabited St]
/-- The protocol with deadline `D` as the coalition of all hosts outside `J` meets it. Its view has blanks for `J`. -/
def against (D : ℕ) (J : Fin n → Prop) : Scheme Ω (Key × (Fin n → St)) M W Y C Z where
  view ω := (N.key ω, fun h => if J h then default else N.init ω h)
  fmt v := N.fmt v.1
  session ω μ R := (N.session μ (fun _ _ => True) (N.init ω) D).run R
/-- The coalition's lister. It runs the steps that are useful and clean from its view, with no word from `J`, and names
the points with a class that the hosts `F` query. -/
def lister (D : ℕ) (J F : Fin n → Prop) (cls : Key × (Fin n → St) → W → Option Cl) (v : Key × (Fin n → St)) (μ : M) :
    Tree Unit W Y (List (W × Y)) :=
  ((N.session μ (fun r h => N.Useful D r h ∧ N.Clean J r h) v.2 D).logged.map fun r =>
    (r.2.filter fun e => F e.2.1 ∧ cls v e.1 ≠ none).map fun e => (e.1, e.2.2)).relabel (fun _ => ()) id
/-- Useful steps make at most `q` queries in all, and the hosts `F` make at most `K` of them at points with a class. -/
def Bounded (D : ℕ) (J F : Fin n → Prop) (cls : Key × (Fin n → St) → W → Option Cl) (K q : ℕ) : Prop :=
  ∀ ω μ R, ((N.session μ (N.Useful D) (N.init ω) D).tr R).length ≤ q ∧
    ((N.session μ (N.Useful D) (N.init ω) D).tr R).countP
      (fun e => F e.2 ∧ cls ((N.against D J).view ω) e.1 ≠ none) ≤ K

/-- The signature that the session on `μ` outputs by tick `D`, with coins `ω` and row `R`. -/
def sig (D : ℕ) (μ : M) (ω : Ω) (R : W → Y) : Option (Y × Z) := (N.session μ (fun _ _ => True) (N.init ω) D).run R
/-- A host of `F` queries the point `w` in a useful step of that session. -/
def Asks (D : ℕ) (F : Fin n → Prop) (μ : M) (ω : Ω) (R : W → Y) (w : W) : Prop :=
  ∃ g, F g ∧ (w, g) ∈ (N.session μ (N.Useful D) (N.init ω) D).tr R
/-- The signature of that session, at the point `w`, moves for the coalition of all hosts outside `J`. -/
def Moves (D : ℕ) (J : Fin n → Prop) (T : Convert (Key × (Fin n → St)) W C Z Cl) (μ : M) (ω : Ω) (R : W → Y) (w : W) :
    Prop :=
  T.Moves (N.fmt (N.key ω)) ((N.against D J).view ω) (N.sig D μ ω R) w

variable [Fintype Ω] [Fintype W] [Fintype Y]
/-- The chance that the session on `μ` signs by tick `D` at a point `w` with `E ω R w`. The event reads the coins and
the row, and so the run. -/
def signs (D : ℕ) (E : Ω → (W → Y) → W → Prop) (μ : M) : ℝ :=
  pr fun x : Ω × (W → Y) => ∃ w, (N.fmt (N.key x.1)).Lands x.2 (N.sig D μ x.1 x.2) w ∧ E x.1 x.2 w
/-- The chance that it does so at a point which one of the hosts `F` queries in a useful step. -/
def hashes (D : ℕ) (F : Fin n → Prop) (E : Ω → (W → Y) → W → Prop) (μ : M) : ℝ :=
  pr fun x : Ω × (W → Y) => ∃ w, (N.fmt (N.key x.1)).Lands x.2 (N.sig D μ x.1 x.2) w ∧ E x.1 x.2 w ∧
    N.Asks D F μ x.1 x.2 w
/-- The chances of the omitted-query forgers when the hosts `F` are honest, summed over the guesses `0, .., q`. Each
forger runs the useful steps of the other hosts, and ignores what a host of `F` does after its last useful step. -/
def omitted (D : ℕ) (F : Fin n → Prop) (q : ℕ) (μ : M) : ℝ :=
  ∑ t ∈ range (q + 1), pr fun x : Ω × (W → Y) × (W → Y) =>
    (N.fmt (N.key x.1)).Valid x.2.2 (redirect F x.2.1 x.2.2 t (N.session μ (N.Useful D) (N.init x.1) D))
end Network

/-- **Light cone.** The output by tick `D` depends on useful steps alone. If `D` is below the length of the triangle through
each honest host, the points that `g` queries in useful steps do not depend on the honest states: the coalition finds
them all from its view. -/
def LightCone : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z : Type) [Inhabited St] (N : Network n Ω Key St Msg M W Y C Z) (D : ℕ)
    (J : Fin n → Prop) (g : Fin n) (μ : M) (st : Fin n → St) (R : W → Y),
    (N.session μ (N.Useful D) st D).run R = (N.session μ (fun _ _ => True) st D).run R ∧
    ((∀ j, J j → D < N.triangle j g) → ∀ w, (w, g) ∈ (N.session μ (N.Useful D) st D).tr R →
      (w, g) ∈ (N.session μ (fun r h => N.Useful D r h ∧ N.Clean J r h)
        (fun h => if J h then default else st h) D).tr R)

/-- **The triangle.** For signers on two hosts other than the coordinator's, the triangle has at least three links on any
network, and four on a star, where each link touches the coordinator. -/
def Triangle : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z : Type) (N : Network n Ω Key St Msg M W Y C Z) (j g : Fin n),
    j ≠ N.coord → g ≠ N.coord → j ≠ g →
    3 ≤ N.triangle j g ∧ ((∀ a b, N.G.Adj a b → a = N.coord ∨ b = N.coord) → N.triangle j g = 4)

/-- **Someone hashes.** For any set `F` of hosts, a session that signs does so at a point that a host of `F` queries in a
useful step, but for the chances of the omitted-query forgers against `F`. -/
def SomeoneHashes : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z : Type) [Fintype Ω] [Nonempty Ω] [Fintype W] [Fintype Y] [Nonempty Y]
    (N : Network n Ω Key St Msg M W Y C Z) (D q : ℕ) (F : Fin n → Prop) (E : Ω → (W → Y) → W → Prop) (μ : M),
    (∀ ω R, ((N.session μ (N.Useful D) (N.init ω) D).tr R).length ≤ q) →
    N.signs D E μ - N.omitted D F q μ ≤ N.hashes D F E μ

/-- **Listing.** Let `D` be below the length of each triangle through an honest host of `J` and a host of `F`. Then the
program `lister` is a lister, and a session ends on its list whenever it signs at a point that a host of `F` queries
in a useful step, with a signature that moves. -/
def Listing : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z Cl : Type) [Inhabited St] [Fintype Ω] [Nonempty Ω] [Fintype W] [Fintype Y]
    [Nonempty Y] (N : Network n Ω Key St Msg M W Y C Z) (D K q : ℕ) (J F : Fin n → Prop)
    (T : Convert (Key × (Fin n → St)) W C Z Cl), (∀ j g, J j → F g → D < N.triangle j g) →
    N.Bounded D J F T.cls K q →
    ∃ Λ : Lister (N.against D J) K q, Λ.prog = N.lister D J F T.cls ∧
      ∀ μ, N.hashes D F (N.Moves D J T μ) μ ≤ ends Λ T μ

/-- **Too few delays at ML-DSA-65, all hosts but one corrupt.** Let `D` be below the length of the triangle through `j` and
`g`, as for one round (`D = 2`) on any network and for `D = 3` on a star. Let each session sign by tick `D` with chance
at least `σ`, with a signature that moves to one of `P` classes, and let the omitted-query forgers against `g` win with summed chance at
most `η`. Then the birthday forger against `j` costs under $2^{192}$ calls for each success unless
$K q P / (\sigma - \eta)^2 \gt 2^{154.6}$. -/
def Delays65 : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z Cl : Type) [Inhabited St] [Fintype Ω] [Nonempty Ω] [Fintype M] [Fintype W]
    [Fintype Y] [Nonempty Y] [Fintype Cl] [Nonempty Cl] (N : Network n Ω Key St Msg M W Y C Z) (D K q Q : ℕ)
    (j g : Fin n) (T : Convert (Key × (Fin n → St)) W C Z Cl) (σ η : ℝ),
    let P := Fintype.card Cl
    let B := ballSize 49
    let m := requests K q P B
    let m' := targets K q P B
    ∀ (μ : Fin m → M) (μ' : Fin m' → M), Injective (Sum.elim μ μ') → D < N.triangle j g →
    N.Bounded D (· = j) (· = g) T.cls K q → (∀ k, (N.fmt k).Balanced (0.999 / B) (1.001 / B)) →
    0 < K → K ≤ q → Q ≤ 2 ^ 100 → η < σ →
    (∀ μ, σ ≤ N.signs D (N.Moves D (· = j) T μ) μ) →
    (∀ μ, N.omitted D (· = g) q μ ≤ η) → K * q * P / (σ - η) ^ 2 ≤ (2 : ℝ) ^ (154.6 : ℝ) →
    ∃ Λ : Lister (N.against D (· = j)) K q, Λ.prog = N.lister D (· = j) (· = g) T.cls ∧
      (Q + m * q + m' : ℝ) < 2 ^ 192 * success Λ T μ μ'

/-- The hosts other than the coordinator and `g`. -/
def Network.others {n : ℕ} {Ω Key St Msg M W Y C Z : Type} (N : Network n Ω Key St Msg M W Y C Z) (g h : Fin n) : Prop :=
  h ≠ N.coord ∧ h ≠ g

/-- **One corrupt signer is enough.** Let there be at least three hosts, and let `D` be below the length of each
triangle through two hosts other than the coordinator's. Let `η` bound the omitted-query forgers that hold the
coordinator alone, and let each session sign with chance at least `σ` with a signature that moves for the coordinator
with any other host that queries the point in a useful step. Then for some host `g` the birthday forger that holds the
coordinator and `g` alone costs under $2^{192}$ calls for each success, unless $K q P / p^2 \gt 2^{154.6}$ with
$p = (\sigma - \eta)/(n - 1)$. So an honest majority does not lift the bound, as long as the coordinator's host and one
other host may be corrupt. -/
def OneCorrupt65 : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z Cl : Type) [Inhabited St] [Fintype Ω] [Nonempty Ω] [Fintype M] [Fintype W]
    [Fintype Y] [Nonempty Y] [Fintype Cl] [Nonempty Cl] (N : Network n Ω Key St Msg M W Y C Z) (D K q Q : ℕ)
    (T : Convert (Key × (Fin n → St)) W C Z Cl) (σ η : ℝ),
    let P := Fintype.card Cl
    let B := ballSize 49
    let m := requests K q P B
    let m' := targets K q P B
    ∀ (μ : Fin m → M) (μ' : Fin m' → M), Injective (Sum.elim μ μ') →
    (∀ j g, g ≠ N.coord → N.others g j → D < N.triangle j g) →
    (∀ g, g ≠ N.coord → N.Bounded D (N.others g) (· = g) T.cls K q) →
    (∀ k, (N.fmt k).Balanced (0.999 / B) (1.001 / B)) → 3 ≤ n → 0 < K → K ≤ q → Q ≤ 2 ^ 100 → η < σ →
    (∀ μ, σ ≤ N.signs D (fun ω R w => ∀ g, g ≠ N.coord → N.Asks D (· = g) μ ω R w →
      N.Moves D (N.others g) T μ ω R w) μ) →
    (∀ μ, N.omitted D (· ≠ N.coord) q μ ≤ η) → K * q * P / ((σ - η) / (n - 1)) ^ 2 ≤ (2 : ℝ) ^ (154.6 : ℝ) →
    ∃ g, g ≠ N.coord ∧ ∃ Λ : Lister (N.against D (N.others g)) K q, Λ.prog = N.lister D (N.others g) (· = g) T.cls ∧
      (Q + m * q + m' : ℝ) < 2 ^ 192 * success Λ T μ μ'

/-- The hosts other than the coordinator and those of `F`. -/
def Network.outside {n : ℕ} {Ω Key St Msg M W Y C Z : Type} (N : Network n Ω Key St Msg M W Y C Z)
    (F : Finset (Fin n)) (h : Fin n) : Prop := h ≠ N.coord ∧ h ∉ F

/-- **The coordinator with `f` corrupt signers.** On the same terms, with at least one honest host besides `f` corrupt
signers and the coordinator, some set `F` of `f` hosts other than the coordinator's gives the birthday forger
$p = f (\sigma - \eta)/(n - 1)$. Votes of one message are the case in which the
coordinator is a leader that also assembles the certificate, and the other hosts are the voters of a quorum. -/
def FewCorrupt65 : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z Cl : Type) [Inhabited St] [Fintype Ω] [Nonempty Ω] [Fintype M] [Fintype W]
    [Fintype Y] [Nonempty Y] [Fintype Cl] [Nonempty Cl] (N : Network n Ω Key St Msg M W Y C Z) (f D K q Q : ℕ)
    (T : Convert (Key × (Fin n → St)) W C Z Cl) (σ η : ℝ),
    let P := Fintype.card Cl
    let B := ballSize 49
    let m := requests K q P B
    let m' := targets K q P B
    let sets := (univ.erase N.coord).powersetCard f
    ∀ (μ : Fin m → M) (μ' : Fin m' → M), Injective (Sum.elim μ μ') →
    (∀ j g, j ≠ N.coord → g ≠ N.coord → j ≠ g → D < N.triangle j g) →
    (∀ F ∈ sets, N.Bounded D (N.outside F) (· ∈ F) T.cls K q) →
    (∀ k, (N.fmt k).Balanced (0.999 / B) (1.001 / B)) → 0 < f → f + 1 < n → 0 < K → K ≤ q → Q ≤ 2 ^ 100 → η < σ →
    (∀ μ, σ ≤ N.signs D (fun ω R w => ∀ F ∈ sets, N.Asks D (· ∈ F) μ ω R w →
      N.Moves D (N.outside F) T μ ω R w) μ) →
    (∀ μ, N.omitted D (· ≠ N.coord) q μ ≤ η) → K * q * P / (f * (σ - η) / (n - 1)) ^ 2 ≤ (2 : ℝ) ^ (154.6 : ℝ) →
    ∃ F ∈ sets, ∃ Λ : Lister (N.against D (N.outside F)) K q, Λ.prog = N.lister D (N.outside F) (· ∈ F) T.cls ∧
      (Q + m * q + m' : ℝ) < 2 ^ 192 * success Λ T μ μ'

end LowerBounds.Rounds

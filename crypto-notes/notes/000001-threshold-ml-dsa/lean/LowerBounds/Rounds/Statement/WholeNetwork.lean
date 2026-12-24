import LowerBounds.Rounds.Statement.Network
import LowerBounds.Rounds.Statement.Fresh
/-! # Delays on the whole oracle

`Statement/Network` works in the row model: a session reads the row of its own message alone, and the keys and states
are a value drawn apart from the rows. Here a set-up, which may hold earlier sessions, and every step of the session may
query any point `(μ, w)` of one oracle, and the forgers draw their messages uniformly, as in `Statement/Fresh`. The
causal facts of `Statement/Network` read nothing but the points that steps query, so they hold as they stand when a
point is taken whole (`WholeNetwork.net`). The bounds then hold with the same numbers, less a term for the chance that a
run names a drawn message that nobody gave it.

The coalition's lister and its scheme are bounded for every key and every state of the hosts, since a lister of
`Statement/Fresh` must be bounded for every state. As in `Statement/Network`, the bounds count calls to the hash and not
the work of the conversion, so the bits are a fact about a protocol together with an efficient conversion. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

/-- A signing protocol on a network over the whole oracle. The set-up gives the public key and the state of each host,
with the coins of later steps. Each step of the session on `μ` may query any point `(μ', w)`. -/
structure WholeNetwork (n : ℕ) (Ω Key St Msg M W Y C Z : Type) where
  G : SimpleGraph (Fin n)
  connected : G.Connected
  /-- The coordinator's host. -/
  coord : Fin n
  /-- All steps before the message, earlier sessions included. -/
  setup : Ω → Tree Unit (M × W) Y (Key × (Fin n → St))
  /-- The verifier under a public key. -/
  fmt : Key → Format W Y C Z
  /-- One step of a host in the session on a message, as in `Network`, with points of the whole oracle. -/
  step : M → Fin n → St → (Fin n → Option Msg) → Tree Unit (M × W) Y (St × (Fin n → Option Msg))
  /-- The signature in the coordinator's state, if there is one. -/
  out : St → Option (Y × Z)

namespace WholeNetwork
variable {n : ℕ} {Ω Key St Msg M W Y C Z Cl : Type} (N : WholeNetwork n Ω Key St Msg M W Y C Z) [Inhabited St]

/-- The same protocol as a `Network` whose points are those of the whole oracle. Its sessions, useful and clean steps and
triangles are those of `N`; its key, first states and format are never read. -/
def net : Network n Unit Unit St Msg M (M × W) Y Unit Z where
  G := N.G
  connected := N.connected
  coord := N.coord
  key _ := ()
  init _ _ := default
  fmt _ := ⟨fun _ => (), fun _ _ => none⟩
  step := N.step
  out := N.out

/-- The coalition's view of the set-up's result: the public key, and the states of the hosts outside `J`. -/
def view (J : Fin n → Prop) (s : Key × (Fin n → St)) : Key × (Fin n → St) := (s.1, fun h => if J h then default else s.2 h)

/-- The set-up makes at most `Q` calls, and so does a session from any key and states. -/
def Calls (D Q : ℕ) : Prop :=
  (∀ ω H, ((N.setup ω).tr H).length ≤ Q) ∧ ∀ (st : Fin n → St) μ H, ((N.net.session μ (fun _ _ => True) st D).tr H).length ≤ Q

/-- The protocol with deadline `D` as the coalition of all hosts outside `J` meets it. -/
def against (D : ℕ) (J : Fin n → Prop) {Q : ℕ} (h : N.Calls D Q) :
    Whole Ω (Key × (Fin n → St)) (Key × (Fin n → St)) M W Y C Z Q where
  setup := N.setup
  view := view J
  fmt v := N.fmt v.1
  session s μ := (N.net.session μ (fun _ _ => True) s.2 D).relabel (fun _ => ()) id
  setup_calls := h.1
  session_calls s μ H := by rw [Tree.tr_relabel, List.length_map, Function.comp_id]; exact h.2 s.2 μ H

/-- The coalition's lister. It runs the steps that are useful and clean from its view, with no word from `J`, and names
the points in the row of `μ` with a class that the hosts `F` query. -/
def lister (D : ℕ) (J F : Fin n → Prop) (cls : Key × (Fin n → St) → W → Option Cl) (v : Key × (Fin n → St)) (μ : M) :
    Tree Unit (M × W) Y (List (W × Y)) :=
  ((N.net.session μ (fun r h => N.net.Useful D r h ∧ N.net.Clean J r h) v.2 D).logged.map fun r =>
    (r.2.filter fun e => e.1.1 = μ ∧ F e.2.1 ∧ cls v e.1.2 ≠ none).map fun e => (e.1.2, e.2.2)).relabel (fun _ => ()) id

/-- From any key and states, useful steps make at most `q` queries in all, and the hosts `F` make at most `K` of them in
the row of the message at points with a class. -/
def Bounded (D : ℕ) (J F : Fin n → Prop) (cls : Key × (Fin n → St) → W → Option Cl) (K q : ℕ) : Prop :=
  ∀ (s : Key × (Fin n → St)) μ H, ((N.net.session μ (N.net.Useful D) s.2 D).tr H).length ≤ q ∧
    ((N.net.session μ (N.net.Useful D) s.2 D).tr H).countP (fun e => e.1.1 = μ ∧ F e.2 ∧ cls (view J s) e.1.2 ≠ none) ≤ K

/-- The set-up, then the useful steps of the session on `μ`. The result holds the key, the signature and the messages
whose rows the set-up touched. Queries of the set-up carry no host. -/
def prog (D : ℕ) (ω : Ω) (μ : M) : Tree (Option (Fin n)) (M × W) Y (Key × Option (Y × Z) × List M) :=
  ((N.setup ω).relabel (fun _ => none) id).logged.bind fun r =>
    ((N.net.session μ (N.net.Useful D) r.1.2 D).relabel some id).map fun o => (r.1.1, o, r.2.map (·.1.1))

/-- The hosts other than the coordinator and `g`. -/
def others (g h : Fin n) : Prop := h ≠ N.coord ∧ h ≠ g
/-- The hosts other than the coordinator and those of `F`. -/
def outside (F : Finset (Fin n)) (h : Fin n) : Prop := h ≠ N.coord ∧ h ∉ F

/-- The signature that the session on `μ` outputs by tick `D`, from the set-up's result `s` and the oracle `H`. -/
def sig (D : ℕ) (s : Key × (Fin n → St)) (μ : M) (H : M → W → Y) : Option (Y × Z) :=
  (N.net.session μ (fun _ _ => True) s.2 D).run (uncurry H)
/-- A host of `F` queries the point `w` in the row of `μ` in a useful step of that session. -/
def Asks (D : ℕ) (F : Fin n → Prop) (s : Key × (Fin n → St)) (μ : M) (H : M → W → Y) (w : W) : Prop :=
  ∃ g, F g ∧ ((μ, w), g) ∈ (N.net.session μ (N.net.Useful D) s.2 D).tr (uncurry H)
/-- The signature of that session, at the point `w`, moves for the coalition of all hosts outside `J`. -/
def Moves (D : ℕ) (J : Fin n → Prop) (T : Convert (Key × (Fin n → St)) W C Z Cl) (s : Key × (Fin n → St)) (μ : M)
    (H : M → W → Y) (w : W) : Prop :=
  T.Moves (N.fmt s.1) (view J s) (N.sig D s μ H) w

variable [Fintype Ω] [Fintype M] [Fintype W] [Fintype Y]
/-- The chance that the session on a uniform message signs by tick `D` at a point `w` with `E s μ H w`. The event reads
the set-up's result, the message and the oracle, and so the run. -/
def signs (D : ℕ) (E : Key × (Fin n → St) → M → (M → W → Y) → W → Prop) : ℝ :=
  pr fun x : M × Ω × (M → W → Y) =>
    let (μ, ω, H) := x
    let s := (N.setup ω).run (uncurry H)
    ∃ w, (N.fmt s.1).Lands (H μ) (N.sig D s μ H) w ∧ E s μ H w
/-- The chance that it does so at a point which one of the hosts `F` queries in a useful step. -/
def hashes (D : ℕ) (F : Fin n → Prop) (E : Key × (Fin n → St) → M → (M → W → Y) → W → Prop) : ℝ :=
  pr fun x : M × Ω × (M → W → Y) =>
    let (μ, ω, H) := x
    let s := (N.setup ω).run (uncurry H)
    ∃ w, (N.fmt s.1).Lands (H μ) (N.sig D s μ H) w ∧ E s μ H w ∧ N.Asks D F s μ H w
/-- The chances of the omitted-query forgers when the hosts `F` are honest, summed over the guesses `0, .., q`. Each
forger runs the set-up and the useful steps, with the corrupt queries, among which all queries of the set-up count, redirected as in `redirect`, and wins if its
signature verifies on a uniform second message `μ'` whose row the set-up never touched. -/
def omitted (D : ℕ) (F : Fin n → Prop) (q : ℕ) : ℝ :=
  ∑ t ∈ range (q + 1), pr fun x : M × Ω × M × (M → W → Y) =>
    let (μ', ω, μ, H) := x
    let o := redirect (fun l => ∃ h, l = some h ∧ F h) (H μ) (H μ') t (onRow μ H (N.prog D ω μ))
    μ' ≠ μ ∧ μ' ∉ o.2.2 ∧ (N.fmt o.1).Valid (H μ') o.2.1
end WholeNetwork

/-- **Someone hashes, on the whole oracle.** Let the set-up make at most `Q` calls, and useful steps at most `q` from any
states. A session on a uniform message signs at a point that a host of `F` queries in a useful step, but for the chances
of the omitted-query forgers against `F` and a term for a drawn message that a run names by chance. -/
def FreshSomeoneHashes : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z : Type) [Inhabited St] [Fintype Ω] [Nonempty Ω] [Fintype M] [Nonempty M]
    [Fintype W] [Fintype Y] [Nonempty Y] (N : WholeNetwork n Ω Key St Msg M W Y C Z) (D q Q : ℕ) (F : Fin n → Prop)
    (E : Key × (Fin n → St) → M → (M → W → Y) → W → Prop),
    (∀ ω H, ((N.setup ω).tr H).length ≤ Q) →
    (∀ (st : Fin n → St) μ H, ((N.net.session μ (N.net.Useful D) st D).tr H).length ≤ q) →
    N.signs D E - N.omitted D F (Q + q) - (2 * (Q + q) + 1) / Fintype.card M ≤ N.hashes D F E

/-- **Listing, on the whole oracle.** Let `D` be below the length of each triangle through an honest host of `J` and a host
of `F`. Then `lister` is a lister of `Statement/Fresh`, and a session ends on its list whenever it signs at a point that
a host of `F` queries in a useful step, with a signature that moves. -/
def FreshListing : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z Cl : Type) [Inhabited St] [Fintype Ω] [Fintype M] [Fintype W] [Fintype Y]
    (N : WholeNetwork n Ω Key St Msg M W Y C Z) (D K q Q : ℕ) (J F : Fin n → Prop) (h : N.Calls D Q)
    (T : Convert (Key × (Fin n → St)) W C Z Cl),
    (∀ j g, J j → F g → D < N.net.triangle j g) → N.Bounded D J F T.cls K q →
    ∃ Λ : (N.against D J h).Lister K q, Λ.prog = N.lister D J F T.cls ∧
      N.hashes D F (N.Moves D J T) ≤ Whole.ends Λ T

/-- **Too few delays at ML-DSA-65 on the whole oracle, all hosts but one corrupt.** Let `D` be below the length of the
triangle through `j` and `g`. Let a session on a uniform message sign by tick `D` with chance at least `σ`, with a
signature that moves to one of `P` classes, and let the omitted-query forgers against `g` win with summed chance at most `η`. Then the
birthday forger against `j` costs under $2^{192}$ calls for each success unless $K q P / p^2 \gt 2^{154.6}$, where `p`
is `σ - η` less a term of order $Q / \lvert M \rvert$. -/
def FreshDelays65 : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z Cl : Type) [Inhabited St] [Fintype Ω] [Nonempty Ω] [Fintype M] [Nonempty M]
    [Fintype W] [Fintype Y] [Nonempty Y] [Fintype Cl] [Nonempty Cl] (N : WholeNetwork n Ω Key St Msg M W Y C Z)
    (D K q Q : ℕ) (h : N.Calls D Q) (j g : Fin n) (T : Convert (Key × (Fin n → St)) W C Z Cl) (σ η : ℝ),
    let P := Fintype.card Cl
    let B := ballSize 49
    let m := requests K q P B
    let m' := targets K q P B
    let p := σ - η - (2 * (Q + q) + 1) / Fintype.card M
    2 ^ 512 ≤ Fintype.card M → D < N.net.triangle j g → N.Bounded D (· = j) (· = g) T.cls K q →
    (∀ k, (N.fmt k).Balanced (0.999 / B) (1.001 / B)) → 0 < K → K ≤ q → Q ≤ 2 ^ 100 → 0 < p →
    σ ≤ N.signs D (N.Moves D (· = j) T) → N.omitted D (· = g) (Q + q) ≤ η →
    K * q * P / p ^ 2 ≤ (2 : ℝ) ^ (154.6 : ℝ) →
    ∃ Λ : (N.against D (· = j) h).Lister K q, Λ.prog = N.lister D (· = j) (· = g) T.cls ∧
      (2 * Q + m * q + m' : ℝ) < 2 ^ 192 * Whole.success Λ T m m'

/-- **One corrupt signer is enough, on the whole oracle.** Let `D` be below the length of each triangle through two hosts
other than the coordinator's, as for one round (`D = 2`). Let `η` bound the omitted-query forgers that hold the
coordinator alone, and let a session on a uniform message sign with chance at least `σ` with a signature that moves for
the coordinator with any other host that queries the point in a useful step. There are at least three hosts. Then for some host `g` the birthday forger that holds the coordinator and `g`
alone costs under $2^{192}$ calls for each success, unless $K q P / p^2 \gt 2^{154.6}$, where `p` is `σ - η`, less a
term of order $Q / \lvert M \rvert$, over `n - 1`. -/
def FreshOneCorrupt65 : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z Cl : Type) [Inhabited St] [Fintype Ω] [Nonempty Ω] [Fintype M] [Nonempty M]
    [Fintype W] [Fintype Y] [Nonempty Y] [Fintype Cl] [Nonempty Cl] (N : WholeNetwork n Ω Key St Msg M W Y C Z)
    (D K q Q : ℕ) (h : N.Calls D Q) (T : Convert (Key × (Fin n → St)) W C Z Cl) (σ η : ℝ),
    let P := Fintype.card Cl
    let B := ballSize 49
    let m := requests K q P B
    let m' := targets K q P B
    let p := (σ - η - (2 * (Q + q) + 1) / Fintype.card M) / (n - 1)
    2 ^ 512 ≤ Fintype.card M → (∀ j g, g ≠ N.coord → N.others g j → D < N.net.triangle j g) →
    (∀ g, g ≠ N.coord → N.Bounded D (N.others g) (· = g) T.cls K q) →
    (∀ k, (N.fmt k).Balanced (0.999 / B) (1.001 / B)) → 3 ≤ n → 0 < K → K ≤ q → Q ≤ 2 ^ 100 → 0 < p →
    σ ≤ N.signs D (fun s μ H w => ∀ g, g ≠ N.coord → N.Asks D (· = g) s μ H w →
      N.Moves D (N.others g) T s μ H w) →
    N.omitted D (· ≠ N.coord) (Q + q) ≤ η → K * q * P / p ^ 2 ≤ (2 : ℝ) ^ (154.6 : ℝ) →
    ∃ g, g ≠ N.coord ∧ ∃ Λ : (N.against D (N.others g) h).Lister K q,
      Λ.prog = N.lister D (N.others g) (· = g) T.cls ∧ (2 * Q + m * q + m' : ℝ) < 2 ^ 192 * Whole.success Λ T m m'

/-- **The coordinator with `f` corrupt signers, on the whole oracle.** On the same terms, some set `F` of `f` hosts other
than the coordinator's gives the birthday forger `p` equal to `f` times `σ - η`, less a term of order
$Q / \lvert M \rvert$, over `n - 1`. At least one host is honest besides the coordinator and `f` corrupt signers.
Votes of one message are the case of a leader that also assembles the certificate. -/
def FreshFewCorrupt65 : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z Cl : Type) [Inhabited St] [Fintype Ω] [Nonempty Ω] [Fintype M] [Nonempty M]
    [Fintype W] [Fintype Y] [Nonempty Y] [Fintype Cl] [Nonempty Cl] (N : WholeNetwork n Ω Key St Msg M W Y C Z)
    (f D K q Q : ℕ) (h : N.Calls D Q) (T : Convert (Key × (Fin n → St)) W C Z Cl) (σ η : ℝ),
    let P := Fintype.card Cl
    let B := ballSize 49
    let m := requests K q P B
    let m' := targets K q P B
    let sets := (univ.erase N.coord).powersetCard f
    let p := f * (σ - η - (2 * (Q + q) + 1) / Fintype.card M) / (n - 1)
    2 ^ 512 ≤ Fintype.card M → (∀ j g, j ≠ N.coord → g ≠ N.coord → j ≠ g → D < N.net.triangle j g) →
    (∀ F ∈ sets, N.Bounded D (N.outside F) (· ∈ F) T.cls K q) →
    (∀ k, (N.fmt k).Balanced (0.999 / B) (1.001 / B)) → 0 < f → f + 1 < n → 0 < K → K ≤ q → Q ≤ 2 ^ 100 → 0 < p →
    σ ≤ N.signs D (fun s μ H w => ∀ F ∈ sets, N.Asks D (· ∈ F) s μ H w →
      N.Moves D (N.outside F) T s μ H w) →
    N.omitted D (· ≠ N.coord) (Q + q) ≤ η → K * q * P / p ^ 2 ≤ (2 : ℝ) ^ (154.6 : ℝ) →
    ∃ F ∈ sets, ∃ Λ : (N.against D (N.outside F) h).Lister K q,
      Λ.prog = N.lister D (N.outside F) (· ∈ F) T.cls ∧ (2 * Q + m * q + m' : ℝ) < 2 ^ 192 * Whole.success Λ T m m'

end LowerBounds.Rounds

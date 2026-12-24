import Glaze.Lasting.Statement.Columns

/-!
# Worlds on dealt shares that no judge tells apart

This is Proposition N1 on names for cheaters, for the late form of the lasting pool, on rows or on samples. Step 3 of the
set-up deals the places of `tr`. Each dealer of a place takes the polynomial of degree below `T` with `-w` at 0 and with its
*points* at `T - 1` other parties, and sends its values at the remaining partners under *covers*. A share is `o` plus all
values at the point of the party. In world A all follow the set-up, and then one party `i` moves its share. In world B all
follow the set-up, `i` is honest, and `N - T + 1` others move theirs. In world C, which the proposition does not need, `i` is
honest and one dealer cheats in step 3.

What the model takes and leaves.
* Points and covers on the places of `tr` are uniform and independent. Proposition N1 of proofs/glaze-lasting-names.md takes this for streams under pair keys.
* All else that is drawn in the set-up and in sessions is one value `ω`, uniform on a finite type and independent of these
  streams. It fixes `o` and `w`, and it holds pad keys, all other streams and all other parts of the stores. So the chances
  are equal for all events. On real keys this holds for bounded judges, at terms for KMAC under all pairs and for what
  hides the pair keys. These terms are not in Lean.
* An event reads `ω`, each message of step 3 on these places and the shares that the parties use. That a whole run is a
  function of these three is read from the steps and is not in Lean. It holds in the late form since no row and no test of
  the set-up reads a share of `tr`, points and covers serve once, and all parties run one code on the shares that they use.
* A judge is such an event: it names `i` or it does not. In Proposition N1 it reads no pair key. Here it may also read the points
  and covers of a set `K` of *helpers*, and the proposition is the case of no helper. It gets no other function of points or
  covers. An opening by `i` of its own streams that the judge can test, or a proof on them, which no step of the design
  holds, would tell A from B and from C. A bare opening would not.
* World B lies among the corrupt sets that the model bears only if `N - T + 1 ≤ T - 1`. This holds at 17 of 25 and fails at 2
  of 3, 3 of 5 and 13 of 25. The equality does not need it. World B leaves `T - 1` honest parties, too few to sign.
* Not in Lean: sessions, products, the tests C7 and K9, that `o - ∑ w` is `tr`, runs in which another set signs in the worlds
  of `PairClaim`, and the count of sessions in a search with no evidence.
-/

noncomputable section

namespace Glaze.Lasting.Names

open Finset Polynomial
open scoped Classical

/-- The points of the parties, the dealers of each place, and for each dealer the parties that take a point from it. -/
structure Layout (F Place : Type) (N : ℕ) where
  x : Fin N → F
  dealers : Place → Finset (Fin N)
  after : Fin N → Finset (Fin N)

/-- One residue for each place, dealer and receiver. It is a point if the receiver is after the dealer, and else a cover. -/
abbrev Streams (F Place : Type) (N : ℕ) : Type := Place → Fin N → Fin N → F

/-- What an event reads: all else, the messages of step 3 by place, sender and receiver, the shares in use, and the
streams with a helper at one end. -/
structure View (Ω F Place : Type) (N : ℕ) where
  rest : Ω
  sent : Place → Fin N → Fin N → Option F
  used : Place → Fin N → F
  held : Place → Fin N → Fin N → Option F

section
variable {Ω F Place : Type} [Field F] {N : ℕ}

/-- The points differ and are not 0, `T - 1` other parties are after each dealer, and each place has a dealer that is not
a helper. -/
def Layout.Fits (L : Layout F Place N) (T : ℕ) (K : Finset (Fin N)) : Prop :=
  Function.Injective L.x ∧ (∀ k, L.x k ≠ 0) ∧ (∀ p, ∃ d ∈ L.dealers p, d ∉ K) ∧
    ∀ d, d ∉ L.after d ∧ (L.after d).card + 1 = T

/-- The polynomial of dealer `d`, with `-w` at 0 and the values `s` at the parties after it. -/
def Layout.poly (L : Layout F Place N) (d : Fin N) (w : F) (s : Fin N → F) : F[X] :=
  Lagrange.interpolate (L.after d).insertNone (fun k => k.elim 0 L.x) fun k => k.elim (-w) s

/-- The messages of step 3: a dealer sends its value plus the cover to each partner that is not after it. -/
def Layout.sent (L : Layout F Place N) (w : Place → Fin N → F) (s : Streams F Place N) (p : Place) (d k : Fin N) :
    Option F :=
  if d ∈ L.dealers p ∧ k ≠ d ∧ k ∉ L.after d then some ((L.poly d (w p d) (s p d)).eval (L.x k) + s p d k) else none

/-- The share that party `k` forms, if dealers read the streams `s'` and receivers read `s`. It adds its own value, its
points, and the messages to it less its covers. -/
def Layout.formed (L : Layout F Place N) (o : Place → F) (w : Place → Fin N → F) (s' s : Streams F Place N) (p : Place)
    (k : Fin N) : F :=
  o p + ∑ d ∈ L.dealers p, if k = d then (L.poly d (w p d) (s' p d)).eval (L.x k) else if k ∈ L.after d then s p d k
    else (L.sent w s' p d k).getD 0 - s p d k

/-- The view of a run in which the dealers read their streams plus `slip` in step 3, and each party `k` then takes the
share that it formed plus `move p k`. -/
def Layout.view (L : Layout F Place N) (K : Finset (Fin N)) (o : Ω → Place → F) (w : Ω → Place → Fin N → F)
    (slip : Streams F Place N) (move : Place → Fin N → F) (a : Ω × Streams F Place N) : View Ω F Place N :=
  ⟨a.1, L.sent (w a.1) (a.2 + slip), fun p k => L.formed (o a.1) (w a.1) (a.2 + slip) a.2 p k + move p k,
    fun p d k => if d ∈ K ∨ k ∈ K then some (a.2 p d k) else none⟩

/-- World A: party `i` takes its share plus `ζ`. -/
def moveA (i : Fin N) (ζ : Place → F) : Place → Fin N → F := fun p k => if k = i then ζ p else 0

/-- World B: each party `k` of `M` takes its share less `g(x_k)`. -/
def Layout.moveB (L : Layout F Place N) (M : Finset (Fin N)) (g : Place → F[X]) : Place → Fin N → F :=
  fun p k => if k ∈ M then -(g p).eval (L.x k) else 0

/-- World C: dealer `c` takes its point at `i` less `ζ`, or adds `ζ` to its message for `i`. -/
def Layout.slipC (L : Layout F Place N) (c i : Fin N) (ζ : Place → F) : Streams F Place N :=
  fun p d k => if d = c ∧ k = i then (if i ∈ L.after c then -ζ p else ζ p) else 0

/-- `g` has degree below `T`, the value `ζ` at `x_i`, and zeros at 0 and on `S` less `i` and `j`. -/
def Layout.Shift (L : Layout F Place N) (T : ℕ) (S : Finset (Fin N)) (i j : Fin N) (ζ : Place → F) (g : Place → F[X]) :
    Prop :=
  ∀ p, (g p).degree < T ∧ (g p).eval (L.x i) = ζ p ∧ (g p).eval 0 = 0 ∧ ∀ k ∈ S, k ≠ i → k ≠ j → (g p).eval (L.x k) = 0

/-- The weight `λ_k` at 0 on the points of `S`. -/
def Layout.weight (L : Layout F Place N) (S : Finset (Fin N)) (k : Fin N) : F := (Lagrange.basis S L.x k).eval 0

end

/-- **Proposition N1.** Take a set `S` of `T` with two members `i ≠ j`, helpers among its other members, and let `M` hold `j` and
all parties outside `S`. It has `N - T + 1` members, and `i` is not among them. The polynomials `g` exist, and each member
of `M` moves its share at each place where `ζ` is not 0. Each event has one chance in both worlds. So a judge names the
honest `i` in B as often as the corrupt one in A. -/
def WorldsClaim : Prop :=
  ∀ (Ω F Place : Type) [Fintype Ω] [Field F] [Fintype F] [Fintype Place] (N T : ℕ) (L : Layout F Place N)
    (o : Ω → Place → F) (w : Ω → Place → Fin N → F) (S K : Finset (Fin N)) (i j : Fin N) (ζ : Place → F),
    L.Fits T K → S.card = T → i ∈ S → j ∈ S → i ≠ j → K ⊆ S \ {i, j} →
    let M := insert j Sᶜ
    M.card = N - T + 1 ∧ i ∉ M ∧ (∃ g, L.Shift T S i j ζ g) ∧ ∀ g, L.Shift T S i j ζ g →
      (∀ p, ζ p ≠ 0 → ∀ k ∈ M, L.moveB M g p k ≠ 0) ∧
      ∀ E : View Ω F Place N → Prop,
        chance (fun a => E (L.view K o w 0 (L.moveB M g) a)) = chance (fun a => E (L.view K o w 0 (moveA i ζ) a))

/-- **One cheater each, after the set-up.** Let `j` alone move in world B. The worlds still agree on each event that reads
the shares in use on `S` only. This serves runs in which no other set signs. -/
def PairClaim : Prop :=
  ∀ (Ω F Place : Type) [Fintype Ω] [Field F] [Fintype F] [Fintype Place] (N T : ℕ) (L : Layout F Place N)
    (o : Ω → Place → F) (w : Ω → Place → Fin N → F) (S K : Finset (Fin N)) (i j : Fin N) (ζ : Place → F)
    (g : Place → F[X]), L.Fits T K → S.card = T → i ∈ S → j ∈ S → i ≠ j → K ⊆ S \ {i, j} → L.Shift T S i j ζ g →
    ∀ E : View Ω F Place N → Prop,
      (∀ v used, (∀ p, ∀ k ∈ S, used p k = v.used p k) → E v → E { v with used := used }) →
      chance (fun a => E (L.view K o w 0 (L.moveB {j} g) a)) = chance (fun a => E (L.view K o w 0 (moveA i ζ) a))

/-- **One false dealer.** Let `c ≠ i` deal each place where `ζ` is not 0, and let neither be a helper. All others may
help. In world C all use the shares that they formed. Each event on the whole view has one chance in C and in A, for all `N` and `T`. -/
def DealerClaim : Prop :=
  ∀ (Ω F Place : Type) [Fintype Ω] [Field F] [Fintype F] [Fintype Place] (N T : ℕ) (L : Layout F Place N)
    (o : Ω → Place → F) (w : Ω → Place → Fin N → F) (K : Finset (Fin N)) (c i : Fin N) (ζ : Place → F),
    L.Fits T ∅ → c ≠ i → c ∉ K → i ∉ K → (∀ p, ζ p ≠ 0 → c ∈ L.dealers p) →
    ∀ E : View Ω F Place N → Prop,
      chance (fun a => E (L.view K o w (L.slipC c i ζ) 0 a)) = chance (fun a => E (L.view K o w 0 (moveA i ζ) a))

/-- **The moved share gives a false value at 0.** In world A a share in use is `o` plus all values at the point of the
party, plus `ζ` at `i`. The weighted shares of a set of `T` or more sum to the dealt value `o - ∑ w`, plus `λ_i ζ` with
`λ_i ≠ 0` if the set holds `i`. -/
def MovedClaim : Prop :=
  ∀ (Ω F Place : Type) [Field F] (N T : ℕ) (L : Layout F Place N) (o : Ω → Place → F) (w : Ω → Place → Fin N → F)
    (S K : Finset (Fin N)) (i : Fin N) (ζ : Place → F) (a : Ω × Streams F Place N) (p : Place),
    L.Fits T K → T ≤ S.card →
    let used := (L.view K o w 0 (moveA i ζ) a).used p
    (∀ k, used k = o a.1 p + ∑ d ∈ L.dealers p, (L.poly d (w a.1 p d) (a.2 p d)).eval (L.x k) + moveA i ζ p k) ∧
    ∑ k ∈ S, L.weight S k * used k =
      o a.1 p - ∑ d ∈ L.dealers p, w a.1 p d + (if i ∈ S then L.weight S i * ζ p else 0) ∧
    (i ∈ S → L.weight S i ≠ 0)

/-- The layout of the set-up modulo `Q`: party `k` has the point `k + 1`, value number `ι` has the dealers `ι, …, ι + T - 1`
modulo `N`, and the `T - 1` next parties are after a dealer. -/
def cyclic (Q N T : ℕ) [NeZero N] {Place : Type} (number : Place → ℕ) : Layout (ZMod Q) Place N where
  x k := (k.val + 1 : ℕ)
  dealers p := (range T).image fun a => Fin.ofNat N (number p + a)
  after d := (Ico 1 T).image fun a => Fin.ofNat N (d.val + a)

/-- **The layout of proofs/glaze-lasting-pool-setup.md fits,** with `T` dealers for each value, for each prime `Q` over `N` and fewer than `T` helpers. -/
def LayoutClaim : Prop :=
  ∀ (Q N T : ℕ) [Fact Q.Prime] [NeZero N] (Place : Type) (number : Place → ℕ) (K : Finset (Fin N)),
    K.card < T → T ≤ N → N < Q → (cyclic Q N T number).Fits T K ∧ ∀ p, ((cyclic Q N T number).dealers p).card = T

end Glaze.Lasting.Names

end

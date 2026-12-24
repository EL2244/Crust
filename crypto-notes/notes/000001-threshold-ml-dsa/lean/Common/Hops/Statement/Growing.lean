import Common.Hops.Statement.Reduction
/-! # A reduction whose own calls and data grow with the messages

`Reduction` bounds the layer's own calls of oracles by `w (N + 2)` for at most `N` messages, and its data by one condition. Some
reductions keep lists that grow with the messages, or end with a test on all pairs of records. `Growing` is the same claim, with
both bounds as functions of `N`. The header of `Reduction` holds here too.

A layer's own calls are its calls below that `o'` marks and its calls of private oracles, outside the routine. The other calls below,
such as queries to sign or to decapsulate, are not counted by `Growing`, and `Sending` counts them. The number `k` of calls in a routine
does not grow, so a routine reads a growing list without calls, and that work is not counted. Nothing limits `own` or `sends`. A claim
names them and prices them at its cap on `N`, also in each term of the gains that grows with a count of calls. Private oracles at
points that routines reach need a quantum-secure pseudorandom function or, on finitely many points, an independent function, which
costs about `n ^ 2` for `n` calls by a polynomial (`Quantum/Statement/Built`). -/
noncomputable section
namespace Common.Hop
open Classical Function Quantum
variable {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type}

/-- `Reduction`, where the data meet `fits N` and the layer makes at most `own N` own calls, around an adversary with at most
`N` messages. -/
def Growing (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) (F : (I → Prog Q R α) → I' → Prog Q' R' α')
    (data : L.σ → T) (fits : ℕ → T → Prop) (ans : T → (x : Q) → Prog (Q' ⊕ L.Z) (Two R' L.V) (R x)) (kinds : List Type)
    (k : ℕ) (own : ℕ → ℕ) (c : ℕ) : Prop := let m := Sum.elim o' fun _ : L.Z => true
  (∀ A, F A = L.run A) ∧ (∀ s x, o x → L.host x s = (·, s) <$> ans (data s) x) ∧ (∀ t x, o x → Law.Plain m (ans t x) k) ∧
  Uniform L.ν kinds ∧ Small o R ∧ Small o' R' ∧
  ∀ (A : Quantum.Attacker I Q R α) q d h N, Sends o A.shadow N → let n := own N + k * h
    (A.Caps o 1 q d h → (∀ i, let x := L.wrap (fits N) ans data i
      Same (F A.shadow i) (aside L.ν ((A.wrap x).shadow ())) ∧ (A.wrap x).Meets (fun _ => false) (Law.Plain m · k) q d 0 ∧
      x.Counted o o' A.shadow (own N) ∧ ((A.wrap x).tree ()).Live m A.start n) ∧
      ∃ (G : Type) (_ : Fintype G) (_ : AddCommGroup G) (code : (β : Type) → β → G) (side : (z : L.Z) → L.V z → G), ∀ b,
        Algorithm L.ν o' code side (2 * k * q) (2 * k * d) n (F A.shadow)
          (general L o' A b n k (codes (fun y => code (R' y)) side))) ∧
    ∀ code : (β : Type) → β → A.S.V, Codes o R code → A.Usual o (fun x => code (R x)) q d h →
      ∃ (G : Type) (_ : Fintype G) (_ : AddCommGroup G) (code' : (β : Type) → β → A.S.V × G)
        (side : (z : L.Z) → L.V z → A.S.V × G), (∀ x, o x → ∀ r, code' (R x) r = (code (R x) r, 0)) ∧
        ∀ b, ∃ C ∈ circuits L o' (Widen.padded G A) b n k (codes (fun y => code' (R' y)) side),
          Algorithm L.ν o' code' side (c * q) (c * d) n (F A.shadow) C

/-- Around each program with at most `N` messages, the run of the layer makes at most `sends N` calls below that `o'` does not mark. -/
def Sending (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) (sends : ℕ → ℕ) : Prop :=
  ∀ A N, Sends o A N → Sends o' (L.run A) (sends N)

/-- A check on the definition: `Reduction` is the case of one condition on the data and `own N = w (N + 2)`. -/
def Steady : Prop := ∀ (I Q α I' Q' α' T : Type) (R : Q → Type) (R' : Q' → Type) (L : Layer I R α I' R' α') o o' F
  (data : L.σ → T) fits ans kinds k w c,
  Reduction L o o' F data fits ans kinds k w c ↔ Growing L o o' F data (fun _ => fits) ans kinds k (fun N => w * (N + 2)) c
/-- How a layer is shown to meet `Growing`. Its routine weighs `c`, and around each program with at most `N` messages it makes at
most `own N` own calls and keeps its data under `fits N`. A slot of the adversary costs what `Reduces` says. -/
def Grows : Prop := ∀ (I Q α I' Q' α' T : Type) (R : Q → Type) (R' : Q' → Type) (L : Layer I R α I' R' α') o o'
  (data : L.σ → T) (fits : ℕ → T → Prop) ans kinds c (own : ℕ → ℕ) m, L.Reads o o' data ans c →
  (∀ A N i, Sends o A N → (L.wrap (fits N) ans data i).Counted o o' A (own N)) → Uniform L.ν kinds → Small o R → Small o' R' →
  2 * c 1 ≤ m ∨ (Added o o' ans (c 1) ∧ 2 ≤ c 1 ∧ 2 * c 1 - 1 ≤ m) ∨ (Forwards L o o' ∧ 1 ≤ m) →
  Growing L o o' L.run data fits ans kinds (c 1) own m
/-- The first step makes at most `v` calls that `c` marks, and each answer to a message at most `w`, a number that does not
grow. `Inv j` holds after at most `j` messages, and the last step makes at most `f j` such calls there. -/
structure Paced (L : Layer I R α I' R' α') (o : Q → Bool) (c : Q' ⊕ L.Z → Bool) (Inv : ℕ → L.σ → Prop) (v w : ℕ) (f : ℕ → ℕ) :
    Prop where
  first : ∀ i, Law.Spends c (L.first i) v fun y _ => Inv 0 y.2
  host : ∀ x s j, ¬ o x → Inv j s → Law.Spends c (L.host x s) w fun y _ => Inv (j + 1) y.2
  last : ∀ a s j, Inv j s → Law.Calls c (L.last a s) (f j)
  up : ∀ j s, Inv j s → Inv (j + 1) s
/-- The rule on single steps. It gives the premise of `Grows` on counts and data, and it gives `Sending`. -/
def PacedCounts : Prop := ∀ (I Q α I' Q' α' T : Type) (R : Q → Type) (R' : Q' → Type) (L : Layer I R α I' R' α') o o' Inv v w f
  (n : ℕ → ℕ), (∀ N, v + w * N + f N ≤ n N) →
  (∀ (data : L.σ → T) (fits : ℕ → T → Prop) ans, Paced L o (Sum.elim o' fun _ => true) Inv v w f →
    (∀ j s, Inv j s → fits j (data s)) → ∀ A N i, Sends o A N → (L.wrap (fits N) ans data i).Counted o o' A (n N)) ∧
  ∀ c, L.Profile o o' c → Paced L o (onBelow (!o' ·)) Inv v w f → Sending L o o' n
/-- The rule composes for own calls and data, as `StepsCompose` does. `L` sends `u` messages in its first step, `m` for a message and `g j` at its end. -/
def PacedCompose : Prop := ∀ (I Q α I' Q' α' I'' Q'' α'' : Type) (R : Q → Type) (R' : Q' → Type) (R'' : Q'' → Type)
  (L : Layer I R α I' R' α') (L' : Layer I' R' α' I'' R'' α'') o o' o'' c' Inv Inv' (v w u m v' w' : ℕ) f g f',
  L'.Profile o' o'' c' → Paced L o (Sum.elim o' fun _ => true) Inv v w f → Paced L o (onBelow (!o' ·)) Inv u m g →
  Paced L' o' (Sum.elim o'' fun _ => true) Inv' v' w' f' → let K := max 1 (c' 1)
  Paced (L.comp L') o (Sum.elim o'' fun _ => true) (fun j s => Inv j s.1 ∧ Inv' (u + m * j) s.2) (v' + (v * K + u * w'))
    (w * K + m * w') fun j => f j * K + g j * w' + f' (u + m * j + g j)
/-- Counts of messages below compose. -/
def SendingCompose : Prop := ∀ (I Q α I' Q' α' I'' Q'' α'' : Type) (R : Q → Type) (R' : Q' → Type) (R'' : Q'' → Type)
  (L : Layer I R α I' R' α') (L' : Layer I' R' α' I'' R'' α'') o o' o'' s s',
  Sending L o o' s → Sending L' o' o'' s' → Sending (L.comp L') o o'' (s' ∘ s)
end Common.Hop

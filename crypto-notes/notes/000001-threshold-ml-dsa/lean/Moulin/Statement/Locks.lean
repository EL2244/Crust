import Moulin.Statement.Mac
import Moulin.Statement.Select
/-! # Locks: conditional release in three rounds

The three-round form of unaided Moulin ends an attempt two rounds after the commitment `w` opens.

* In round 2 each party sends its share of `v`, and its check share of the test row less its share of the mask `φ`. The
  check shares sum to `Δ v`. The coordinator returns the value `v'` and the sum `δ₂` of these messages (written `δ̃` in the specification), and the parties hold
  shares of the check value `δ' = φ + δ₂ - v' Δ`, which is 0 if both returns are true.
* In round 3 each party sends two *locks*, and its share of the response `z` under the stream `G(ks)` of a seed
  `ks ∈ F²`. Lock `l` has `2m + 2` rows with one-time keys `Δ_{l,j}`. Row `j` checks the element
  `y_{l,j} = Ext_j(δ') + Y F_l(x_l)` of `F`. Here `F_l` is the product of `X - j` over the set that `Select(v')` gives to
  lock `l`, `x_1` is the cell of the mask `r` and `x_2` its octet. A party at place `p` sends, for each `ι < 2m`, the sum
  over the rows of `j^ι` times its check share, and adds its seed at the places `2p` and `2p + 1`.

Summed over all parties, lock `l` is `∑_j j^ι Δ_{l,j} y_{l,j}` plus the seeds. It is 0 if `δ' = 0` and `F_l(x_l) = 0`, and
then it shows the seeds. Otherwise it is uniform over the keys. At most one lock can open, since the two sets cover
disjoint cells. So the coordinator learns the honest seed, and with it the response, only on a true reply to an attempt
that passed, and then it also learns which lock opened.

The game has one honest party `i₀` at place `p` among `m`, which is never corrupted. The environment holds all other shares,
plays the coordinator and has no bound on its running time. For each attempt it calls `second`, which names the true `v`, the
cell of `r` and the corrupt parties' shares, then `third`, which names the returned `v'` and `δ₂` and the share `z` that `i₀`
holds. It may call `hide` at any seed at any time.

*Ideal here.*
* Preprocessing gives correct shares and uniform keys, and the seed is uniform, where a party derives it from its coins.
  The game draws the keys at `second` and the seed at the first call on the attempt, since no earlier message reads them.
* The environment names the true values and the corrupt shares as late as it likes, which only helps it.
* The test row appears as its key `Δ` and the product `Δ v`, which is all of it that round 2 reads.
* `G` under the label hide is a random oracle whose input names the attempt, so a call tests the seed of one attempt. If it
  did not, the term for the seeds would be `n q P^-6`. Only the value at the honest seed matters, so `hide` returns the stream
  there and nothing at any other seed, where the environment can draw a value itself.

*Left out.*
* The share of `v`, which shows `v` alone.
* The digest in the input of `G`.
* The gate and the mask streams of round 1, which fix `w`.
* Further honest parties. Pairwise pads join them into one, at the cost of a term for the pseudorandom function.
* Adaptive corruption, and how preprocessing is realized. -/
noncomputable section
namespace Moulin.Locks
open Classical Common Finset Function Polynomial

/-! ## The algebra -/
/-- The root `Y` of `Y^3 - 7`, so that `F` has the basis `1, Y, Y^2`. -/
def Y : F := AdjoinRoot.root _
/-- The element that row `j` of a lock checks, for the check value `δ` and the value `f` of the lock's polynomial:
`Ext_j(δ) + Y f`. -/
def element (δ : F) (f : Fp) (j : ℕ) : F := algebraMap Fp F (extend δ (point j)) + Y * algebraMap Fp F f
/-- The public map of a lock: place `ι < 2m` gets `∑_j j^ι x_j` over the `2m + 2` rows. -/
def gather (m : ℕ) (x : Fin (2 * m + 2) → F) : Fin (2 * m) → F :=
  fun ι => ∑ j : Fin (2 * m + 2), algebraMap Fp F (point j ^ (ι : ℕ)) * x j
/-- The seed of the party at place `p`, at the places `2p` and `2p + 1`. -/
def place {m : ℕ} (p : Fin m) (ks : F × F) : Fin (2 * m) → F :=
  fun ι => if (ι : ℕ) = 2 * p then ks.1 else if (ι : ℕ) = 2 * p + 1 then ks.2 else 0
/-- The polynomial of a lock: the product of `X - j` over its set `J`. -/
def lockPoly (J : List ℕ) : Fp[X] := (J.map fun j : ℕ => X - C (j : Fp)).prod
/-- The point of lock `l`: the cell `cel` of `r` for the first lock, and its octet `cel / 8` for the second. -/
def arg (cel : ℕ) (l : Fin 2) : ℕ := if l = 0 then cel else cel / 8
/-- The set of lock `l` for the value `v`: the cells of `Select(v)` for the first lock, its octets for the second. -/
def set (ρ : Row) (v : Fp) (l : Fin 2) : List ℕ := if l = 0 then (Select.select ρ v).1 else (Select.select ρ v).2
/-- The outcome of an attempt with the value `v` and the cell `cel`: the lock whose set holds its point, if any. -/
def outcome (ρ : Row) (v : Fp) (cel : ℕ) : Option (Fin 2) :=
  if Select.Opens ρ v 0 cel then some 0 else if Select.Opens ρ v 1 cel then some 1 else none

/-- **A lock hides.** If the check value and the value of the polynomial are both 0, the lock is 0 under all keys.
Otherwise it is uniform on its `2m` places over the keys: at most two rows have `Ext_j(δ) = 0`, and the powers of `2m`
distinct points form an invertible matrix. -/
def Hides : Prop := ∀ m : ℕ, m ≤ 2 ^ 32 → ∀ (δ : F) (f : Fp),
  (δ = 0 → f = 0 → ∀ Δ : Fin (2 * m + 2) → F, gather m (fun j => Δ j * element δ f j) = 0) ∧
  (δ ≠ 0 ∨ f ≠ 0 → (unif (Fin (2 * m + 2) → F)).map (fun Δ => gather m fun j => Δ j * element δ f j) =
    unif (Fin (2 * m) → F))
/-- **The polynomial tests membership.** For points below 120, `F_l` vanishes at a point just when the point is in its set. -/
def Vanishes : Prop := ∀ (J : List ℕ) (x : ℕ), (∀ j ∈ J, j < 120) → x < 120 → ((lockPoly J).eval (x : Fp) = 0 ↔ x ∈ J)
/-- **At most one lock opens.** At both rows the point of lock `l` lies in its set just when the outcome is `l`, and each
set has seven points at most, all below 120. -/
def OneOpens : Prop := ∀ ρ ∈ [Row.small, Row.large], ∀ (v : Fp) (cel : ℕ), cel < 120 → ∀ l,
  (arg cel l ∈ set ρ v l ↔ outcome ρ v cel = some l) ∧ (set ρ v l).length ≤ 7 ∧ ∀ j ∈ set ρ v l, j < 120
/-- **The check of round 2.** With `φ = Δ v - u`, where `u` is the true sum of round 2, the check value is
`δ' = Δ (v - v') + (δ₂ - u)`. So a false `v'` gives a uniform `δ'` over `Δ`, which is 0 with probability `P^-3`. -/
def Check : Prop := ∀ (v v' : Fp) (δ₂ u : F), v ≠ v' →
  (unif F).map (fun Δ => (algebraMap Fp F v * Δ - u) + δ₂ - algebraMap Fp F v' * Δ) = unif F

/-! ## What a party holds and sends in one attempt -/
/-- Shares for one attempt: of the test row's key `Δ` and of `Δ v`; of the mask `φ`; and for each lock `l` and row `j`,
of its key `Δ_{l,j}` and of the key times each of the row's nine masks. Shares add. -/
abbrev Shares (m : ℕ) := (F × F) × F × (Fin 2 → Fin (2 * m + 2) → F × (Fin 9 → F))
/-- The secret keys of one attempt: `Δ`, `φ` and the keys of the lock rows. -/
abbrev Keys (m : ℕ) := F × F × (Fin 2 → Fin (2 * m + 2) → F)
/-- The nine masks of row `j` of lock `l`, in order: `Ext_j(φ)`, `Ext_j(Δ)` and the powers 1 to 7 of the lock's point. -/
def masks {m : ℕ} (K : Keys m) (cel : ℕ) (l : Fin 2) (j : ℕ) : Fin 9 → Fp :=
  Fin.cons (extend K.2.1 (point j)) (Fin.cons (extend K.1 (point j)) fun e : Fin 7 => (arg cel l : Fp) ^ (e.val + 1))
/-- The sum of all parties' shares, for the true `v`, the cell `cel` of `r` and the keys `K`. -/
def total {m : ℕ} (v : Fp) (cel : ℕ) (K : Keys m) : Shares m :=
  ((K.1, algebraMap Fp F v * K.1), K.2.1,
    fun l j => (K.2.2 l j, fun k => algebraMap Fp F (masks K cel l j k) * K.2.2 l j))
/-- The second message: the share of the test row's check value, less the share of `φ`. -/
def Shares.second {m : ℕ} (S : Shares m) : F := S.1.2 - S.2.1
/-- The claim of row `j` of lock `l`, for the returned `v'` and `δ₂`. Its error on the true masks is `y_{l,j}`. -/
def claim (ρ : Row) (v' : Fp) (δ₂ : F) (l : Fin 2) (j : ℕ) : Claim (Fin 9) :=
  ⟨Fin.cons 1 (Fin.cons (-algebraMap Fp F v') fun e : Fin 7 =>
      Y * algebraMap Fp F ((lockPoly (set ρ v' l)).coeff (e.val + 1))),
    -(algebraMap Fp F (extend δ₂ (point j)) + Y * algebraMap Fp F ((lockPoly (set ρ v' l)).coeff 0))⟩
/-- Lock `l` of a party, less its seed: the public map of its check shares of the lock's rows. -/
def Shares.lock {m : ℕ} (S : Shares m) (ρ : Row) (v' : Fp) (δ₂ : F) (l : Fin 2) : Fin (2 * m) → F :=
  gather m fun j => (claim ρ v' δ₂ l j).check (S.2.2 l j)

/-- **The messages sum as intended.** Both are additive in the shares. On the total, the second message is `Δ v - φ`, and
lock `l` is the lock of the elements `y_{l,j}` at the check value `δ' = φ + δ₂ - v' Δ`, for a set of seven points at most. -/
def Sums : Prop := ∀ (m : ℕ) (ρ : Row) (v' : Fp) (δ₂ : F) (l : Fin 2),
  (∀ S S' : Shares m, (S + S').second = S.second + S'.second ∧
    (S + S').lock ρ v' δ₂ l = S.lock ρ v' δ₂ l + S'.lock ρ v' δ₂ l) ∧
  ∀ (v : Fp) (cel : ℕ) (K : Keys m), (set ρ v' l).length ≤ 7 →
    (total v cel K).second = algebraMap Fp F v * K.1 - K.2.1 ∧
    (total v cel K).lock ρ v' δ₂ l = gather m fun j =>
      K.2.2 l j * element (K.2.1 + δ₂ - algebraMap Fp F v' * K.1) ((lockPoly (set ρ v' l)).eval (arg cel l : Fp)) j

/-! ## The game -/
/-- The calls on one attempt. `second` names the true `v`, the cell of `r` and the corrupt shares; `third` names the
returned `v'` and `δ₂` and the share `z` of the response that `i₀` holds; `hide` asks `G` at a seed. -/
inductive Call (m : ℕ)
  | second (v : Fp) (cel : Fin 120) (corrupt : Shares m)
  | third (v' : Fp) (δ₂ : F) (z : Vec 5 Fq)
  | hide (ks : F × F)
/-- A call out of turn gets `none`. `hide` gets the stream at the honest seed and `none` at any other seed. -/
abbrev Call.Reply {m : ℕ} : Call m → Type
  | .second .. => Option F
  | .third .. => Option ((Fin 2 → Fin (2 * m) → F) × Vec 5 Fq)
  | .hide _ => Option (Vec 5 Fq)
def Call.isHide {m : ℕ} : Call m → Bool | .hide _ => true | _ => false

/-- A seed and the stream of `G` at it, which is drawn when it is first read. -/
structure Seed where (ks : F × F) (g : Option (Vec 5 Fq))
/-- The seed, drawn at the first call on the attempt. -/
def Seed.get : Option Seed → PMF Seed | some s => .pure s | none => (unif (F × F)).map fun ks => ⟨ks, none⟩
/-- Reads the stream at the seed. -/
def Seed.read (s : Seed) : PMF (Vec 5 Fq × Seed) :=
  s.g.elim ((unif _).map fun g => (g, ⟨s.ks, some g⟩)) fun g => .pure (g, s)
/-- The phases of an attempt: before round 2, after it, and after round 3. -/
inductive Phase (α : Type) | start | sent (a : α) | done

variable (ρ : Row) {m : ℕ} (p : Fin m)
/-- The honest party at place `p`, once its seed is drawn. After round 2 it keeps its shares. -/
def realAt : (x : Call m) → Seed → Phase (Shares m) → PMF (x.Reply × (Option Seed × Phase (Shares m)))
  | .second v cel C, s, .start => (unif (Keys m)).map fun K =>
      (some (total v cel K - C).second, (some s, .sent (total v cel K - C)))
  | .third v' δ₂ z, s, .sent S => s.read.map fun r =>
      (some (fun l => S.lock ρ v' δ₂ l + place p s.ks, z + r.1), (some r.2, .done))
  | .hide k, s, φ => if k = s.ks then s.read.map fun r => (some r.1, (some r.2, φ)) else .pure (none, (some s, φ))
  | .second .., s, φ => .pure (none, (some s, φ))
  | .third .., s, φ => .pure (none, (some s, φ))
/-- The real game for one attempt. -/
def real (x : Call m) (σ : Option Seed × Phase (Shares m)) : PMF (x.Reply × (Option Seed × Phase (Shares m))) :=
  (Seed.get σ.1).bind fun s => realAt ρ p x s σ.2

/-- The simulator's third message. It sees the corrupt shares and the returns. It gets the outcome and the share `z` of
`i₀` only on a clean reply to an attempt that passed. Then it draws a seed, shows it through the lock of the outcome, and
sets `G` at the seed so that the response opens to `z`. Otherwise both locks and the response are uniform. -/
def simThird (C : Shares m) (v' : Fp) (δ₂ : F) :
    Option (Fin 2 × Vec 5 Fq) → PMF (((Fin 2 → Fin (2 * m) → F) × Vec 5 Fq) × Option Seed)
  | some (l, z) => do
      let ks ← unif (F × F); let R ← unif (Vec 5 Fq); let W ← unif (Fin (2 * m) → F)
      pure ((fun l' => if l' = l then place p ks - C.lock ρ v' δ₂ l else W, R), some ⟨ks, some (R - z)⟩)
  | none => do
      let W ← unif (Fin 2 → Fin (2 * m) → F); let R ← unif (Vec 5 Fq)
      pure ((W, R), none)
/-- The simulator behind the ideal call. After round 2 it holds `v`, the cell, the corrupt shares and a uniform `u` that
stands for the true sum of round 2; after round 3 the seed, if one opened. A reply is *clean* if `v' = v` and `δ₂ = u`. -/
def ideal : (x : Call m) → Phase (Fp × Fin 120 × Shares m × F) ⊕ Option Seed →
    PMF (x.Reply × (Phase (Fp × Fin 120 × Shares m × F) ⊕ Option Seed))
  | .second v cel C, .inl .start => (unif F).map fun u => (some (u - C.second), .inl (.sent (v, cel, C, u)))
  | .third v' δ₂ z, .inl (.sent (v, cel, C, u)) =>
      (simThird ρ p C v' δ₂ (if v' = v ∧ δ₂ = u then (outcome ρ v cel).map (·, z) else none)).map
        fun r => (some r.1, .inr r.2)
  | .hide k, .inr (some s) => .pure (if k = s.ks then s.g else none, .inr (some s))
  | .second .., σ => .pure (none, σ)
  | .third .., σ => .pure (none, σ)
  | .hide _, σ => .pure (none, σ)

/-- `n` attempts side by side, whose calls the environment interleaves at will. -/
def attempts {σ : Type} (n : ℕ) (start : σ) (h : (x : Call m) → σ → PMF (x.Reply × σ)) :
    Env (Fin n × Call m) fun x => x.2.Reply where
  σ := Fin n → σ
  start := .pure fun _ => start
  answer x s := (h x.2 (s x.1)).map fun r => (r.1, update s x.1 r.2)

/-- **Conditional release with locks.** For up to `2^32` parties and `n` attempts, and an environment that calls `hide` `q`
times, no environment tells the real game from the ideal one but with advantage `n P^-3 + q P^-6`. The first term pays
for a false reply whose check value is 0, and the second for a call of `G` at an honest seed that has not shown. -/
def Release : Prop := ∀ ρ ∈ [Row.small, Row.large], ∀ (m : ℕ) (p : Fin m), m ≤ 2 ^ 32 → ∀ (n q : ℕ)
  (A : Prog (Fin n × Call m) (fun x => x.2.Reply) Prop), A.Calls (fun x => x.2.isHide) q →
  |(attempts n (none, .start) (real ρ p)).Pr A - (attempts n (.inl .start) (ideal ρ p)).Pr A| ≤
    n / (P : ℝ) ^ 3 + q / (P : ℝ) ^ 6
/-- **In numbers.** At `2^60` attempts and `2^180` calls of `G` the bound is below `1.22 · 2^-72`, about `2^-71.7`. The
term for the seeds alone is about `2^-83.4`. The other term is a statistical floor of `2^-131.7` for each attempt, which no
work of the environment raises. -/
def Figure : Prop := ∀ n q : ℕ, n ≤ 2 ^ 60 → q ≤ 2 ^ 180 → n / (P : ℝ) ^ 3 + q / (P : ℝ) ^ 6 ≤ 1.22 / 2 ^ 72
end Moulin.Locks

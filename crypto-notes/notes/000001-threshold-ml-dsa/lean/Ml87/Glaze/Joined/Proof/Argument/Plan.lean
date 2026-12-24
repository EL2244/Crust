import Ml87.Glaze.Common.Tools.Law
import Ml87.Glaze.Joined.Statement.Extract
-- A copy of `Glaze.Joined.Proof.Argument.Plan` at the constants of ML-DSA-87.
/-! # The parts of the proof of lemma A3 -/
noncomputable section
namespace Glaze.Game.Joined.Argument
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α : Type} {κ : Kind}

/-- The oracles that give challenges and are never written. -/
def IsChallenge : Ora₃ Γ → Prop | .degree .. | .mix .. | .points .. | .finish .. => True | _ => False
/-- Answers all other reads and all writes from the table, and passes reads of challenges on. -/
def booking : (y : Ora₃ Γ ⊕ Σ z : Ora₃ Γ, z.Ans) → Table₃ Γ → Code₃ Γ (Two Ora₃.Ans (fun _ => Unit) y × Table₃ Γ)
  | .inl z, s => if IsChallenge z then (·, s) <$> ora₃ z else (s z).elim ((fun v => (v, update s z (some v))) <$> sample z.law) fun v => pure (v, s)
  | .inr z, s => pure ((), update s z.1 (some z.2))
def book (p : Pen Γ α) (s : Table₃ Γ) : Code₃ Γ (α × Table₃ Γ) := p.serve booking s
/-- The chance of an event on the result and the last state, for a world with reads `read` and uses `run`. -/
def chance {σ : Type} (C : Finset (Party Γ.ρ)) (cap : ℕ) (read : (z : Ora₃ Γ) → σ → Code₃ Γ (z.Ans × σ))
    (run : Noted Γ → (x : Use Γ) → σ → Code₃ Γ (x.Ans × σ)) (s : σ) (D : Prog (Ora₃ Γ ⊕ Use Γ) (Uses Γ) Prop) (E : Prop → σ → Prop) : ℝ :=
  (Env.random Ora₃.law).Pr ((fun r => E r.1 r.2.2) <$> D.serve (serving C cap read run) ({}, s))

/-- A pool keeps the length of its blocks. -/
theorem size_after {n : Noted Γ} {C cap x} (a : n.Allows C cap x) {id K} (h : n.size id = some K) : (n.after x).size id = some K := by
  have keep {id' K'} (k : ∀ K'' ∈ n.size id', K'' = K') : update n.size id' (some K') id = some K := by
    by_cases e : id = id'
    · subst e; rw [update_self, k K h]
    · rw [update_of_ne e, h]
  cases x
  exacts [keep a.2.2.2.2.2.1, keep a.2.2.2, h, h, h, h]

/-! ## World two: simulated openings, true checks, and the board as a ghost -/
structure Ghost (Γ : Setting) where
  (faked : Sid × Party Γ.ρ → Option (Faked × ((Fin 128 → ℤ) × Four) × Sheet) := fun _ => none) (found : Node Γ → Option (Option Sheet) := fun _ => none)
  (board : Board Γ := {})
  /-- The board would have answered in another way. -/
  (differs : Prop := False)
abbrev Two' (Γ : Setting) := Table₃ Γ × Ghost Γ
def readTwo (z : Ora₃ Γ) (s : Two' Γ) : Code₃ Γ (z.Ans × Two' Γ) := (fun r => (r.1, r.2, s.2)) <$> book (reading (ora₃ z)) s.1
/-- The node under which an honest party proves, and what it finds when it tests its witness. -/
def nodeOf (m : Faked) (id : Sid) (i : Party Γ.ρ) (n : ℕ) : Node Γ := (id, i, n / m.K, m.listed.1.getD (n / m.K) 0)
def able (m : Faked) (y : Sheet) (c : FullClaim Γ) (r : ℤ) : Option (Leaf × (Spot .block → Score)) := if c.n / m.K < m.listed.1.length then anyOf (Able Γ y c r) else none
/-- The values that were first read behind each node. -/
def finds (f : Node Γ → Option (Option Sheet)) (id : Sid) (l : Party Γ.ρ) (x : Listed) (y : ℕ → Option Sheet) (r : Node Γ) : Option (Option Sheet) :=
  if r.1 = id ∧ r.2.1 = l ∧ x.nodes[r.2.2.1]? = some r.2.2.2 then (f r).or (some (y r.2.2.1)) else f r
def runTwo (C : Finset (Party Γ.ρ)) (n : Noted Γ) : (x : Use Γ) → Two' Γ → Code₃ Γ (x.Ans × Two' Γ) :=
  let post (c) (x : Post Γ) (z : Board Γ) : Code₃ Γ (x.Ans × Board Γ) := sample (board realTest (· ∈ C) c x z)
  fun
  | .commit id i K B k e, (s, g) => do
    let (x, z) ← post (some i) (.commit id B k.1 k.2 e) g.board
    let (m, s) ← book (fakePool id i K x) s
    pure (x, s, { g with faked := update g.faked (id, i) (some (m, k, sheetOf k e)), board := z })
  | .accept id l K x, (s, g) => do
    let y ← s.extract id l K x; let (_, z) ← post none (.bind id l x y.1 y.2) g.board
    pure ((), s, { g with found := finds g.found id l x y.1, board := (← post none (.accept id l x) z).2 })
  | .prove id i c r, (s, g) => (g.faked (id, i)).elim (pure (none, s, g)) fun (m, _, y) =>
    let node := nodeOf m id i c.n
    (able m y c r).elim (pure (none, s, { g with differs := g.differs ∨ ∃ x y', g.board.bound node = some (some (some i, y')) ∧ y'.Proves x c r })) fun (x, _) => do
      let g := { g with differs := g.differs ∨ g.board.bound node ≠ some (some (some i, y)) }
      (← sample (realTest x.entry.a)).elim (pure (none, s, g)) fun τ => (fun o =>
        (o.1.map (τ, ·), o.2, { g with board := { g.board with proved := update g.board.proved (node, c.shown) (some r) } })) <$> book (m.prove id i c.shown τ) s
  | .verify r c o, (s, g) => do
    let (ok, s) ← book (reading (o.check r ((n.size r.1).getD 0) c.shown)) s
    if ok then
      let (_, z) ← post none (.prove r c (radiusFor (g.found r).join c) none) g.board
      let (held, z) ← post none (.verify r c) z
      pure (true, s, { g with board := z, differs := g.differs ∨ ¬ held })
    else pure (false, s, g)
  | .proveKey id i c, (s, g) => (g.faked (id, i)).elim (pure (none, s, g)) fun (m, k, _) => do
    let (ok, z) ← post (some i) (.proveKey (id, i, m.listed.2) c) g.board
    let (π, s) ← if c.Holds k then book (some <$> m.key.prove (id, i, 0) c) s else pure (none, s)
    pure (π, s, { g with board := z, differs := g.differs ∨ ¬ (ok ↔ c.Holds k) })
  | .verifyKey r c π, (s, g) => do
    let (ok, s) ← book (reading (π.checkKey r c)) s
    if ok then
      let (_, z) ← post none (.proveKey r c) g.board
      let (held, z) ← post none (.verifyKey r c) z
      pure (true, s, { g with board := z, differs := g.differs ∨ ¬ held })
    else pure (false, s, g)

/-! ## The hops -/
/-- A claim for all environments within the counts, where `Q` counts all calls. -/
def ForAll (claim : ∀ (Γ : Setting) (_ : Finset (Party Γ.ρ)) (_cap _Q : ℕ) (_ : Prog (Ora₃ Γ ⊕ Use Γ) (Uses Γ) Prop), Prop) : Prop :=
  ∀ Γ C cap q m D, Γ.OnLines → Law.Calls Sum.isLeft D q → Law.Calls Sum.isRight D m → claim Γ C cap (argumentCalls q m cap) D
variable (C : Finset (Party Γ.ρ)) (cap : ℕ) (D : Prog (Ora₃ Γ ⊕ Use Γ) (Uses Γ) Prop)
def zero : ℝ := chance C cap (fun z s => (·, s) <$> ora₃ z) arguing (fun _ => none) D fun a _ => a
def two (E : Prop → Two' Γ → Prop) : ℝ := chance C cap readTwo (runTwo C) (fun _ => none, {}) D E
def three : ℝ := (Env.random (R := Nothing) fun e => e.elim).Pr (Prod.fst <$> D.serve
  (serving C cap (fun z s => (fun r => (r.1, r.2, s.2)) <$> s.1.pen (reading (ora₃ z))) (boarding C)) ({}, {}, {}))
/-- **Part A.** Closed leaves, salts and the inputs of trials stay hidden, and openings are simulated. -/
def Hides : Prop := ForAll fun _ C cap Q D => zero C cap D ≤ two C cap D (fun a _ => a) + Q / 2 ^ 197 + Q / 2 ^ 1000
/-- **Part C.** The board answers as the ghost does. -/
def Boards : Prop := ForAll fun _ C cap _ D => two C cap D (fun a s => a ∧ ¬ s.2.differs) ≤ three C cap D
/-- **Part D.** The board rarely differs. -/
def Agrees : Prop := ForAll fun _ C cap Q D => two C cap D (fun _ s => s.2.differs) ≤ Q / 2 ^ (192.7 : ℝ) + 2 * Q ^ 2 / 2 ^ 384

/-! ## Facts of algebra -/
/-- The points of the coset are distinct, and none is among `1, …, 56`. -/
def Coset : Prop := Injective pointAt ∧ ∀ p, ∀ t < 56, pointAt p ≠ ((t + 1 : ℕ) : Score)
/-- The values `a` fit a polynomial of degree `d₀` on the positions `G`. -/
def Fits (κ : Kind) (G : Finset (Fin 16384)) (a : Fin 16384 → Score) : Prop := ∃ f : Score[X], f.degree < κ.span ∧ ∀ p ∈ G, f.eval (pointAt p) = a p
/-- The challenge of the degree test hides a line that fits no polynomial. -/
def HidesLine (A : Finset (Fin 16384)) (x : Fin 16384 → Cellar κ) (γ : Fin 17 → Lines κ) : Prop :=
  ∃ G ⊆ A, #G = κ.span + 1 ∧ (∃ k r, ¬ Fits κ G fun p => (x p).1 k r) ∧ ∀ j, Fits κ G fun p => (x p).2 j + ∑ k, ∑ r, γ j k r * (x p).1 k r
/-- **The degree test.** -/
def DegreeTest : Prop := ∀ (κ : Kind) A (x : Fin 16384 → Cellar κ), mean (Common.unif _) (fun γ => ind (HidesLine A x γ)) ≤ 2⁻¹ ^ 202 ∧
  ∀ γ, ¬ HidesLine A x γ → ∀ G ⊆ A, (∀ j, Fits κ G fun p => (x p).2 j + ∑ k, ∑ r, γ j k r * (x p).1 k r) → ∀ k r, Fits κ G fun p => (x p).1 k r
/-- The gap of the identity of repetition `j` as a polynomial, for the columns `col`. -/
def gap (Γ : Setting) (s : κ.Says) (col : Cols κ) (γ : Mix κ) (j : Fin 5) (q : Fin 58 → Score) : Score[X] :=
  whole (mixed Γ s γ) q - maskOf X (fun g => poly (col g)) j - spread (mixed Γ s γ) basis fun r => poly (col (rowCol r)) + added s r
/-- The values of the columns at a point are those that the verifier solves. -/
def Fixed (Γ : Setting) (s : κ.Says) (γ : Fin 5 → Mix κ) (q : Quotients) (e : Score) (v : Fin κ.cols → Score) : Prop := ∃ u, v = solved Γ s γ q e u
/-- **The combinations.** For a witness that breaks a law, all five gaps can vanish only with chance `P⁻⁵`. -/
def Mixes : Prop := ∀ (Γ : Setting) (κ : Kind) (s : κ.Says) col, ¬ Solves Γ s (held col + offset s) →
  mean (Common.unif (Fin 5 → Mix κ)) (fun γ => ind (∀ j, ∃ q, gap Γ s col (γ j) j q = 0)) ≤ 2⁻¹ ^ 219
/-- **The points.** Solved values that are true turn each gap into zero at the point, and the work with five points rarely misses a gap. -/
def Points : Prop := ∀ (Γ : Setting) (κ : Kind) (t : Start Γ κ) col (γ : Fin 5 → Mix κ) (q : Quotients),
  (∀ e, Fixed Γ t.said γ q e (fun g => (poly (col g)).eval e) → ∀ j, (gap Γ t.said col (γ j) j (q j)).eval e = 0) ∧
  ((∃ j, gap Γ t.said col (γ j) j (q j) ≠ 0) → ∀ n, mean (Ora₃.points κ t q n).law (fun e =>
    ind (e.1 = 0 ∧ ∀ i j, (gap Γ t.said col (γ j) j (q j)).eval (e.2 i) = 0)) ≤ .ofReal (2 ^ (-198.4 : ℝ)))
/-- The positions at which the verifier's values of the lines can be those of the polynomials `R`. -/
def agreeing (R : Fin κ.layers → Fin 22 → Score[X]) (e : Fin 5 → Score) (v : Values κ) : Finset (Fin 16384) :=
  {p | ∀ i k, (lineOf k (v.1 i) (v.2 i k)).eval (pointAt p) = ∑ r, e i ^ r.val * (R k r).eval (pointAt p)}
/-- The columns that the lines `R` hold. -/
def colsOf (R : Fin κ.layers → Fin 22 → Score[X]) : Cols κ := fun g r => (R (Fin.ofNat _ (g / κ.width)) r).eval ((g.val % κ.width + 1 : ℕ) : Score)
/-- **The positions.** The verifier's lines meet the sent combinations. False values agree with the true lines at `d₀` positions at most, and the work with 21 positions rarely falls into such a set or onto a given set. -/
def Places : Prop := ∀ κ : Kind,
  (∀ γ t e (v : Values κ) p top (R : Fin κ.layers → Fin 22 → Score[X]), Injective e → (∀ i, e i ≠ 0) →
    (∀ k r, (leafValues γ t e v p top).1 k r = (R k r).eval (pointAt p)) → p ∈ agreeing R e v) ∧
  (∀ (R : Fin κ.layers → Fin 22 → Score[X]) e v, (∀ k r, (R k r).degree < κ.span) → κ.span ≤ #(agreeing R e v) → ∀ i g, v.1 i g = (poly (colsOf R g)).eval (e i)) ∧
  ∀ (Γ : Setting) (t : Start Γ κ) q n v n',
    (∀ G : Finset (Fin 16384), #G < κ.span → mean (Ora₃.finish κ t q n v n').law (fun w => ind (w.1 = 0 ∧ w.2 ⊆ G)) ≤ .ofReal (2 ^ (-192.9 : ℝ))) ∧
    ∀ G, mean (Ora₃.finish κ t q n v n').law (fun w => ind (w.2 = G)) ≤ 2⁻¹ ^ 228

/-! ## One proof -/
/-- The masks that the test leaves, and the secrets of a block given its tree and test. -/
def remask (z : Sealed κ) (γ : Fin 17 → Lines κ) (t : Degree κ) : Sealed κ := { z with mask := fun j => coeffs _ (poly (t j) - ∑ k, ∑ r, γ j k r • z.line k r) }
def sealedBy (g : (z : Ora₃ Γ) → z.Ans) (P : (Spot κ → Score) → Prop) (b : Name Γ) (f : Front κ) : PMF (Sealed κ) :=
  (sealing P).map fun z => remask z (g (.degree κ b f.tree.top)) f.test
/-- The simulated proof without its writes. -/
def bare (f : Front κ) (b : Name Γ) (s : κ.Says) : Code₃ Γ (Proof κ) := do
  let t : Start Γ κ := ⟨b, f.tree.top, f.test, s⟩
  let γ ← ora₃ (.mix κ t); let q ← sample (Common.unif Quotients)
  let (n, e) ← grind (fun n => ora₃ (.points κ t q n)) (2 ^ 24) 0
  let u ← sample (Common.unif (Values κ)); let v : Values κ := (fun i => solved Γ s γ q (e i) (u.1 i), u.2)
  let (n', places) ← grind (fun n' => ora₃ (.finish κ t q n v n')) (2 ^ 24) 0
  let tops ← sample (Common.unif (Fin 16384 → Fin κ.layers → Fin 17 → Score))
  pure ⟨t.root, t.test, q, n, v, n', fun p => if p ∈ places then some (tops p, f.tree.path 14 p) else none⟩
/-- **The secrets of a block.** Each matrix can be held, the matrix may be drawn first, the test is uniform and may be drawn before the secrets, and a leaf is closed before any proof. -/
def Seals : Prop := ∀ (κ : Kind) (P : (Spot κ → Score) → Prop), (∃ w, P w) →
  sealing P = (given (Common.unif _) P).bind (fun w => sealing (· = w)) ∧ (∀ z ∈ (sealing P).support, Fair P z.col) ∧ ∀ γ,
    (sealing P).map (fun z => (z, z.test γ)) = (Common.unif (Degree κ)).bind (fun t => (sealing P).map fun z => (remask z γ t, t)) ∧
    ∀ t p v, mean (sealing P) (fun z => ind ((remask z γ t).at p = v)) ≤ 2⁻¹ ^ 700
/-- **Zero knowledge of one proof, with the blind column.** Fix the oracles, a tree, its test and a matrix that meets the laws. The honest proof has the distribution of the simulated one. Given it, the
opened leaves hold what the verifier forms, and each other leaf takes a given value with a small chance. -/
def Blind : Prop := ∀ (Γ : Setting) (κ : Kind) (g : (z : Ora₃ Γ) → z.Ans) (b : Name Γ) (f : Front κ) (s : κ.Says) w, (∀ z, g z ∈ z.law.support) → Solves Γ s (w + offset s) →
  ∃ post : Proof κ → PMF (Sealed κ),
    ((sealedBy g (· = w) b f).bind fun z => (fixed g (z.prove f b s)).map (·, z)) = ((fixed g (bare f b s)).bind fun π => (post π).map (π, ·)) ∧
    ∀ π ∈ (fixed g (bare f b s)).support, (∀ z ∈ (post π).support, ∀ p y, π.shown p = some y →
        z.at p = leafValues (g (.degree κ b f.tree.top)) f.test (g (.points κ ⟨b, f.tree.top, f.test, s⟩ π.q π.n)).2 π.v p y.1) ∧
      ∀ p, π.shown p = none → ∀ v, mean (post π) (fun z => ind (z.at p = v)) ≤ 2⁻¹ ^ 700

theorem parts_add : (1 : ℝ) / 2 ^ 197 + 1 / 2 ^ (192.7 : ℝ) ≤ 1 / 2 ^ (192.6 : ℝ) := by
  have e : (2 : ℝ) ^ (192.6 : ℝ) = 2 ^ (192.7 : ℝ) / 2 ^ (0.1 : ℝ) := by rw [← Real.rpow_sub two_pos]; norm_num
  have h : (1.07 : ℝ) ≤ 2 ^ (0.1 : ℝ) := by
    have : ((1.07 : ℝ) ^ (10 : ℕ)) ^ (0.1 : ℝ) ≤ 2 ^ (0.1 : ℝ) := Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((10 : ℕ) : ℝ) * 0.1 = 1 by norm_num, Real.rpow_one] at this
  have l : (2 : ℝ) ^ (192.7 : ℝ) ≤ 2 ^ 193 := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have p : (0 : ℝ) < 2 ^ (192.7 : ℝ) := by positivity
  rw [e, one_div_div, le_div_iff₀ p, add_mul, one_div_mul_cancel p.ne']
  have : 1 / 2 ^ 197 * (2 : ℝ) ^ (192.7 : ℝ) ≤ 1 / 16 := by
    refine (mul_le_mul_of_nonneg_left l (by positivity)).trans (le_of_eq ?_); norm_num
  linarith
theorem lemmaA3_of (hA : Hides) (hC : Boards) (hD : Agrees) : LemmaA3 := by
  intro Γ C cap q m D row hq hm
  have a := hA Γ C cap q m D row hq hm
  have c := hC Γ C cap q m D row hq hm
  have d := hD Γ C cap q m D row hq hm
  have s : two C cap D (fun a _ => a) ≤ two C cap D (fun a s => a ∧ ¬ s.2.differs) + two C cap D fun _ s => s.2.differs :=
    Env.pr_le_add_of_imp _ _ fun r _ h => by tauto
  have r := mul_le_mul_of_nonneg_left parts_add (Nat.cast_nonneg (α := ℝ) (argumentCalls q m cap))
  simp only [mul_add, mul_one_div] at r
  show zero C cap D ≤ three C cap D + argumentLoss _
  unfold argumentLoss
  linarith

end Glaze.Game.Joined.Argument

import Common.Ladder.Proof.Stock
import Common.Ladder.Statement.StockRules
import Common.Hops.Proof.On
import Common.Hops.Proof.Table
import Common.Hops.Proof.BoxRedraw
import Common.Hops.Proof.BoxEnd
import Common.Hops.Proof.PassTop
/-! # Games around the stock signer at fixed oracles

At fixed functions `H` and `S` in place of the oracles, each game of the proof is given by how it reads the hash and by the
value of its signing loop. `value` runs a forger against such a description. -/
noncomputable section
namespace Common.Ladder.Rules
open Classical Function Sim Hop
open scoped ENNReal
variable {Z Z' α β σ τ : Type} {V : Z → Type} {V' : Z' → Type}

/-! ## Means at fixed oracles -/
/-- The mean of `φ` over the results of `p` on the oracles `g`. -/
def fx (g : (z : Z') → V' z) (p : Prog Z' V' α) (φ : α → ℝ≥0∞) : ℝ≥0∞ := mean (fixed g p) φ
variable {g : (z : Z') → V' z}
theorem fx_ret (a : α) (φ) : fx g (.ret a) φ = φ a := mean_pure _ _
theorem fx_pure (a : α) (φ) : fx g (pure a) φ = φ a := mean_pure _ _
theorem fx_draw (p : PMF β) (k : β → Prog Z' V' α) (φ) : fx g (.draw p k) φ = mean p fun b => fx g (k b) φ := mean_bind _ _ _
theorem fx_ask (z : Z') (k : V' z → Prog Z' V' α) (φ) : fx g (.ask z k) φ = fx g (k (g z)) φ := rfl
theorem fx_bind (p : Prog Z' V' β) (f : β → Prog Z' V' α) (φ) : fx g (p >>= f) φ = fx g p fun b => fx g (f b) φ := by
  rw [fx, fixed_bind]; exact mean_bind _ _ _
theorem fx_bind' (p : Prog Z' V' β) (f : β → Prog Z' V' α) (φ) : fx g (p.bind f) φ = fx g p fun b => fx g (f b) φ :=
  fx_bind p f φ
theorem fx_map (f : β → α) (p : Prog Z' V' β) (φ) : fx g (f <$> p) φ = fx g p fun b => φ (f b) := by
  rw [fx, fixed_map]; exact mean_map _ _ _
theorem fx_sample (p : PMF α) (φ) : fx g (sample p) φ = mean p φ := by
  rw [sample, fx_draw]; simp only [fx_ret]
theorem fx_call (z : Z') (φ) : fx g (call z) φ = φ (g z) := fx_ret (g := g) _ _
theorem fx_true (p : Prog Z' V' Bool) : fixed g p true = fx g p indB := (avg_true _).symm
theorem fx_mono (p : Prog Z' V' α) {φ φ' : α → ℝ≥0∞} (h : ∀ a, φ a ≤ φ' a) : fx g p φ ≤ fx g p φ' := mean_mono _ fun a _ => h a
theorem indB_decide (p : Prop) [Decidable p] : indB (decide p) = ind p := by
  by_cases h : p <;> simp [indB, ind, h]
theorem fixed_via {Z'' : Type} {V'' : Z'' → Type} (e : Z'' → Z') (m : (z : Z'') → V' (e z) → V'' z) (p : Prog Z'' V'' α) :
    fixed g (p.via fun z => m z <$> call (e z)) = fixed (fun z => m z (g (e z))) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask z k ih => exact ih _

/-! ## The oracles of the world, and other names for them -/
abbrev WR (V : Z → Type) := Two (fun _ : Bytes => Out) V
def νW (ν : (z : Z) → PMF (V z)) : (x : Bytes ⊕ Z) → PMF (WR V x) | .inl _ => unif Out | .inr z => ν z
instance [∀ z, Countable (V z)] (x : Bytes ⊕ Z) : Countable (WR V x) := by cases x <;> infer_instance
/-- The chance of a program on the world's oracles. -/
def ch (ν : (z : Z) → PMF (V z)) (p : Prog (Bytes ⊕ Z) (WR V) Bool) : ℝ≥0∞ := lazy (νW ν) p (fun _ => none) true
theorem ch_ne_top (ν : (z : Z) → PMF (V z)) (p) : ch ν p ≠ ⊤ := PMF.apply_ne_top _ _
theorem ch_le [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' p'' : Prog (Bytes ⊕ Z) (WR V) Bool} {d : ℝ≥0∞}
    (h : ∀ g, fx g p indB ≤ fx g p' indB + fx g p'' indB + d) : ch ν p ≤ ch ν p' + ch ν p'' + d := by
  have := lazy_le (νW ν) p p' p'' 1 d fun g => by simpa only [one_mul, fx_true] using h g
  rwa [one_mul] at this
theorem ch_le' [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog (Bytes ⊕ Z) (WR V) Bool} {d : ℝ≥0∞}
    (h : ∀ g, fx g p indB ≤ fx g p' indB + d) : ch ν p ≤ ch ν p' + d := by
  have := ch_le ν (p'' := pure false) (p := p) (p' := p') (d := d) fun g => by
    rw [fx_pure]; simpa [indB] using h g
  simpa [ch, lazy_pure] using this
theorem pr_eq_ch (ν : (z : Z) → PMF (V z)) (p : Prog (Bytes ⊕ Z) (WR V) Prop) :
    (World.romWith ν).env.Pr p = (ch ν ((fun v => decide v) <$> p)).toReal := by
  have e : (World.romWith ν).env = Env.random (νW ν) := by
    rfl
  have : ∀ (q : Prog (Bytes ⊕ Z) (WR V) Prop) T, lazy (νW ν) ((fun v => decide v) <$> q) T = (lazy (νW ν) q T).map fun v => decide v :=
    fun q T => by rw [map_eq_bind, lazy_bind, lazy_eq_map, PMF.map_comp]; rfl
  rw [ch, this]
  refine congrArg ENNReal.toReal (Eq.trans (congrArg (fun E : Env (Bytes ⊕ Z) (WR V) => E.law p True) e) ?_)
  rw [law_random, ← mean_ind_true, ← avg_true, avg_eq_mean, mean_map]
  simp only [indB_decide]
/-- A program on other names of the oracles, read on the world's. -/
def pull {Z₁ : Type} {V₁ : Z₁ → Type} (e : Z₁ → Bytes ⊕ Z) (m : (z : Z₁) → WR V (e z) → V₁ z) (p : Prog Z₁ V₁ α) :
    Prog (Bytes ⊕ Z) (WR V) α := p.via fun z => m z <$> call (e z)
theorem ch_pull (ν : (z : Z) → PMF (V z)) {Z₁ : Type} {V₁ : Z₁ → Type} {ν₁ : (z : Z₁) → PMF (V₁ z)} {e : Z₁ → Bytes ⊕ Z}
    {m : (z : Z₁) → WR V (e z) → V₁ z} (he : Injective e) (hm : ∀ z, (νW ν (e z)).map (m z) = ν₁ z) (p : Prog Z₁ V₁ Bool) :
    lazy ν₁ p (fun _ => none) true = ch ν (pull e m p) := by
  rw [ch, pull, Moment.tables.1 _ _ _ _ _ ν₁ (νW ν) e m p he hm]
theorem fx_pull {Z₁ : Type} {V₁ : Z₁ → Type} (e : Z₁ → Bytes ⊕ Z) (m : (z : Z₁) → WR V (e z) → V₁ z) (p : Prog Z₁ V₁ α)
    (g : (x : Bytes ⊕ Z) → WR V x) (φ) : fx g (pull e m p) φ = fx (fun z => m z (g (e z))) p φ := by
  rw [fx, pull, fixed_via]; rfl

/-! ## Keys, points and verdicts -/
abbrev Key := (Rho × Mat) × Pair
abbrev Pub := (Rho × Mat) × Vec 6 Fq
def pub (k : Key) : Pub := (k.1, image k.1.2 k.2)
def pkOf (p : Pub) : PK := .of p.1 p.2
def keys (μ : PMF (Rho × Mat)) (χ : PMF Pair) : PMF Key := do pure (← μ, ← χ)
theorem mean_keys (μ χ) (φ : Key → ℝ≥0∞) : mean (keys μ χ) φ = mean μ fun a => mean χ fun s => φ (a, s) := by
  simp only [keys, mean_bind', mean_pure']
/-- The point of the attempt with the nonce `y`. -/
def pt (A : Mat) (mu : Bytes) (y : Vec 5 Fq) : Bytes := mu ++ w1Encode (highBits (A.app y))
def pts (A : Mat) (mu : Bytes) : PMF (List Bytes × Vec 5 Fq) := (fun y => ([pt A mu y], y)) <$> nonce
/-- The signature of the attempt, if it passes. -/
def result (k : Key) (o o' : Out) (y : Vec 5 Fq) : Option Sig :=
  if Passes k.1.2 (image k.1.2 k.2) o' (y + scale (sampleInBall o') (modq k.2.1)) then
    some (sigOf k.1.2 (image k.1.2 k.2) o o' (y + scale (sampleInBall o') (modq k.2.1))) else none
def fresh (strong : Bool) (f : Bytes × Sig) (l : Log) : Prop := if strong then (f.1, some f.2) ∉ l else f.1 ∉ l.map Prod.fst
def digestF (h : Bytes → Out) (k : PK) (m : Bytes) : Bytes := take 64 (h (take 64 (h k.encode) ++ m))
theorem digestF_length (h k m) : (digestF h k m).length = 64 := take_length _ (by omega)
/-- A forger whose output is a message with a value of type `γ`. -/
abbrev Asker (V : Z → Type) (γ : Type) := Pub → Prog (Ask Z) (Reply V) (Bytes × γ)
/-- A verifier that reads the hash at two points after `μ`, with a rule on fresh outputs. -/
structure Test (γ : Type) where
  (one : γ → Bytes → Bytes) (two : PK → γ → Bytes → Out → Bytes) (ok : PK → γ → Out → Out → Prop)
  (fresh : Bytes × γ → Log → Prop)
def Test.run {Q : Type} {R : Q → Type} (test : Test α) (hash : Bytes → Prog Q R Out) (k : PK) (f : Bytes × α) : Prog Q R Prop :=
  digest hash k f.1 >>= fun mu => hash (test.one f.2 mu) >>= fun o => hash (test.two k f.2 mu o) >>= fun o' =>
    pure (test.ok k f.2 o o')
def Test.val (test : Test α) (h : Bytes → Out) (k : PK) (f : Bytes × α) : Prop :=
  let o := h (test.one f.2 (digestF h k f.1)); test.ok k f.2 o (h (test.two k f.2 (digestF h k f.1) o))
/-- The stock verifier. -/
def stock (strong : Bool) : Test Sig := ⟨fun s _ => s.ct, fun k s mu o => mu ++ w1Encode (w1At k s o), fun _ s _ o' =>
  (size (centred s.z) < 524288 - 196 ∧ s.ct = take 48 o') ∧ weight s.h ≤ 55, fresh strong⟩
/-- A valid and fresh forgery under a regular matrix. -/
def wins (test : Test α) (h : Bytes → Out) (p : Pub) (f : Bytes × α) (l : Log) : Prop :=
  test.val h (pkOf p) f ∧ test.fresh f l ∧ Regularity.fine p.1.2 ≤ 1
def verdict {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (test : Test α) (p : Pub) (f : Bytes × α) (l : Log) :
    Prog Q R Bool := (fun v => decide (v ∧ test.fresh f l ∧ Regularity.fine p.1.2 ≤ 1)) <$> test.run hash (pkOf p) f
/-- The room for one more attempt: fewer than `m` so far, and no likely point. -/
abbrev Room (m c : ℕ) (A : Mat) (mu : Bytes) : Prop := Rule.Room m (1 / 2 ^ 6142) c (pts A mu)

/-! ## Games at fixed oracles -/
/-- How a game reads the hash, and the value of its signing loop. -/
structure Sem (σ : Type) where
  rd : σ → Bytes → Out
  loop : Bytes → σ → (Option Sig → σ → ℝ≥0∞) → ℝ≥0∞
variable (G : Sem σ) (S : (z : Z) → V z) (k : PK)
def value (fin : α → σ → Log → ℝ≥0∞) : Prog (Ask Z) (Reply V) α → σ → Log → ℝ≥0∞
  | .ret a, s, l => fin a s l
  | .draw p f, s, l => mean p fun b => value fin (f b) s l
  | .ask (.inl (.inl y)) f, s, l => value fin (f (G.rd s y)) s l
  | .ask (.inl (.inr z)) f, s, l => value fin (f (S z)) s l
  | .ask (.inr m) f, s, l => G.loop (digestF (G.rd s) k m) s fun r s' => value fin (f r) s' ((m, r) :: l)
/-- A host whose answers have these values gives this value. -/
theorem bridge {Ω : Type} (h : (x : Ask Z) → Ω → Prog Z' V' (Reply V x × Ω)) (e : σ → Log → Ω)
    (h1 : ∀ y s l F, fx g (h (.inl (.inl y)) (e s l)) F = F (G.rd s y, e s l))
    (h2 : ∀ z s l F, fx g (h (.inl (.inr z)) (e s l)) F = F (S z, e s l))
    (h3 : ∀ m s l F, fx g (h (.inr m) (e s l)) F = G.loop (digestF (G.rd s) k m) s fun r s' => F (r, e s' ((m, r) :: l)))
    (Φ : α × Ω → ℝ≥0∞) (p : Prog (Ask Z) (Reply V) α) (s l) :
    fx g (p.serve h (e s l)) Φ = value G S k (fun a s l => Φ (a, e s l)) p s l := by
  induction p generalizing s l with
  | ret a => exact fx_ret _ _
  | draw p f ih => rw [Prog.serve, fx_draw, value]; simp only [ih]
  | ask x f ih =>
    rw [Prog.serve, fx_bind']
    obtain (y | z) | m := x
    · rw [h1, value]; exact ih _ _ _
    · rw [h2, value]; exact ih _ _ _
    · rw [h3, value]; simp only [ih]
variable {G S k} {G' : Sem τ}
/-- A simulation, with a budget of signing requests. -/
theorem value_le {fin : α → σ → Log → ℝ≥0∞} {fin' : α → τ → Log → ℝ≥0∞} (Rel : ℕ → Log → σ → τ → Prop)
    (rd : ∀ n l s t, Rel n l s t → G.rd s = G'.rd t) (last : ∀ n l s t a, Rel n l s t → fin a s l ≤ fin' a t l)
    (loop : ∀ n l s t m φ φ', Rel (n + 1) l s t → (∀ r s' t', Rel n ((m, r) :: l) s' t' → φ r s' ≤ φ' r t') →
      G.loop (digestF (G'.rd t) k m) s φ ≤ G'.loop (digestF (G'.rd t) k m) t φ')
    (p : Prog (Ask Z) (Reply V) α) {n l s t} (hp : Law.Calls (!Sum.isLeft ·) p n) (r : Rel n l s t) :
    value G S k fin p s l ≤ value G' S k fin' p t l := by
  induction p generalizing n l s t with
  | ret a => exact last _ _ _ _ _ r
  | draw p f ih => exact mean_mono _ fun b hb => ih b (hp b hb) r
  | ask x f ih =>
    obtain (y | z) | m := x
    · rw [value, value, rd _ _ _ _ r]; exact ih _ (hp.2 _) r
    · exact ih _ (hp.2 _) r
    · obtain _ | n := n
      · exact absurd hp.1 (by simp)
      · rw [value, value, rd _ _ _ _ r]; exact loop _ _ _ _ _ _ _ r fun r s' t' e => ih r (hp.2 r) e
theorem value_add {fin fin' : α → σ → Log → ℝ≥0∞}
    (loop : ∀ mu s φ φ', G.loop mu s (fun r s => φ r s + φ' r s) = G.loop mu s φ + G.loop mu s φ')
    (p : Prog (Ask Z) (Reply V) α) (s l) :
    value G S k (fun a s l => fin a s l + fin' a s l) p s l = value G S k fin p s l + value G S k fin' p s l := by
  induction p generalizing s l with
  | ret a => rfl
  | draw p f ih => simp only [value, ih, mean_add]
  | ask x f ih =>
    obtain (y | z) | m := x
    · exact ih _ _ _
    · exact ih _ _ _
    · simp only [value, ih, loop]

/-! ## Code that reads the hash -/
section Reads
variable {Q Ω : Type} {R : Q → Type} {hash : Bytes → Prog Q R Out} {h : (x : Q) → Ω → Prog Z' V' (R x × Ω)} {s : Ω}
  {rd : Bytes → Out} (hr : ∀ x F, fx g ((hash x).serve h s) F = F (rd x, s))
theorem serve_seq (p : Prog Q R α) (f : α → Prog Q R β) :
    (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2 := Law.serve_bind p f s
include hr
theorem served_digest (k m F) : fx g ((digest hash k m).serve h s) F = F (digestF rd k m, s) := by
  simp only [digest_eq, serve_seq, fx_bind, hr]; exact fx_ret _ _
theorem served_verdict (test : Test α) (p f l F) :
    fx g ((verdict hash test p f l).serve h s) F = F (decide (wins test rd p f l), s) := by
  simp only [verdict, map_eq_bind, Test.run, serve_seq, fx_bind, served_digest hr, hr]
  exact (fx_ret _ _).trans ((fx_ret _ F).trans (congrArg (fun b => F (b, s)) (decide_eq_decide.2 Iff.rfl)))
end Reads
section Direct
variable {hash : Bytes → Prog Z' V' Out} {rd : Bytes → Out} (hr : ∀ x F, fx g (hash x) F = F (rd x))
include hr
theorem fx_digest (k m F) : fx g (digest hash k m) F = F (digestF rd k m) := by
  simp only [digest_eq, fx_bind, hr, fx_pure, digestF]
theorem fx_run (test : Test α) (k f F) : fx g (test.run hash k f) F = F (test.val rd k f) := by
  simp only [Test.run, fx_bind, fx_digest hr, hr, fx_pure, Test.val]
theorem fx_verdict (test : Test α) (p f l F) : fx g (verdict hash test p f l) F = F (decide (wins test rd p f l)) := by
  rw [verdict, fx_map, fx_run hr]; exact congrArg F (decide_eq_decide.2 Iff.rfl)
end Direct
end Common.Ladder.Rules

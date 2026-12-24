import Block.Lists.Statement
import Common.Hops.Proof.On
import Common.Tools.Law
import Moulin.Proof.Chain.OneBase
/-! # The toss over any side below it, with a mark for a vow that a held list named -/
noncomputable section
namespace BlockLists
open Common Moulin Classical Function BlockSigner
open IdealSigner (Oracle Output Fresh)
open Common.Hop (val val_ret val_draw val_ask play fixed_bind fixed_map fixed_pure)
open scoped ENNReal

section Values
variable {Q α σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
  {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
theorem val_dead (Dead : σ → Prop) (stay : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2) (lost : ∀ a s, Dead s → fin a s = 0)
    (p : Prog Q R α) : ∀ s, Dead s → val h fin p s = 0 := by
  induction p with
  | ret a => exact fun s d => (val_ret ..).trans (lost a s d)
  | draw q k ih => exact fun s d => (val_draw ..).trans (le_antisymm (mean_le _ fun b _ => (ih b s d).le) zero_le)
  | ask x k ih => exact fun s d => (val_ask ..).trans (le_antisymm (mean_le _ fun r hr => (ih r.1 r.2 (stay x s d r hr)).le) zero_le)
/-- A simulation with a count of marked calls to come, an error, and states on the left that cannot win. -/
theorem val_count {c : Q → Bool} (Rel : ℕ → σ → τ → ℝ≥0∞ → Prop) (Dead : σ → Prop) (one : ∀ a s, fin a s ≤ 1)
    (stay : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2) (lost : ∀ a s, Dead s → fin a s = 0)
    (last : ∀ a k s t e, Rel k s t e → fin a s ≤ fin' a t + e)
    (step : ∀ x k s t e (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), (∀ r, F r ≤ 1) → (∀ r s, Dead s → F (r, s) = 0) →
      Rel (k + (c x).toNat) s t e → (∀ r s' t' e', Rel k s' t' e' → F (r, s') ≤ F' (r, t') + e') → mean (h x s) F ≤ mean (h' x t) F' + e)
    (p : Prog Q R α) : ∀ k s t e, Law.Calls c p k → Rel k s t e → val h fin p s ≤ val h' fin' p t + e := by
  induction p with
  | ret a => intro k s t e _ r; rw [val_ret, val_ret]; exact last a k s t e r
  | draw q f ih =>
    intro k s t e hc r
    rw [val_draw, val_draw, Hop.avg_eq_mean, Hop.avg_eq_mean, ← mean_add_const]; exact mean_mono _ fun b hb => ih b k s t e (hc b hb) r
  | ask x f ih =>
    intro k s t e hc r
    rw [val_ask, val_ask]
    exact step x (k - (c x).toNat) s t e _ _ (fun r => mean_le_one _ fun _ => one _ _) (fun r s d => val_dead Dead stay lost _ s d)
      (by rwa [Nat.sub_add_cancel hc.1]) fun r s' t' e' i => ih r _ s' t' e' (hc.2 r) i
theorem calls_none (p : Prog Q R α) : Law.Calls (fun _ => false) p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem fixed_serve {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (k : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixed g (p.serve k s) = lawWith (fun x s => fixed g (k x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg q.bind (funext fun b => ih b s)
  | ask x f ih => exact (fixed_bind ..).trans (congrArg _ (funext fun r : R x × σ => ih r.1 r.2))
end Values

/-! ## The toss on distributions -/
/-- The new vow is a string that a held list names at this index. -/
def Bad : (x : Call) → x.Reply → Toss → Prop
  | .vow sid _ j, some c, τ => ∃ i, ∃ L ∈ τ.held sid i, (L j).map Prod.fst = some c
  | _, _, _ => False
variable (D : KeySet) (C : Caps) {σ τ Z Z' : Type} {V : Z → Type} {V' : Z' → Type}
def marked (below : (y : Ask) → σ → Prog Z V (y.Reply × σ)) (x : Call) (z : (Toss × σ) × Prop) : Prog Z V (x.Reply × (Toss × σ) × Prop) :=
  (fun r => (r.1, r.2, z.2 ∨ Bad x r.1 z.1.1)) <$> stacked D C below x z.1
abbrev Back (σ : Type) := (y : Ask) → σ → PMF (y.Reply × σ)
def top (b : Back σ) (x : Call) (z : (Toss × σ) × Prop) : PMF (x.Reply × (Toss × σ) × Prop) :=
  (lawWith b (toss D C x z.1.1) z.1.2).map fun r => (r.1.1, (r.1.2, r.2), z.2 ∨ Bad x r.1.1 z.1.1)
theorem fixed_marked (g : (z : Z) → V z) (below : (y : Ask) → σ → Prog Z V (y.Reply × σ)) (x z) :
    fixed g (marked D C below x z) = top D C (fun y s => fixed g (below y s)) x z := by
  rw [marked, stacked, fixed_map, fixed_map, fixed_serve, PMF.map_comp]; rfl
theorem top_stays (b : Back σ) (x z) (d : z.2) : ∀ r ∈ (top D C b x z).support, r.2.2 := fun r hr => by
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact .inl d
/-- Without the mark. -/
theorem val_plain (g : (z : Z) → V z) (below : (y : Ask) → σ → Prog Z V (y.Reply × σ)) (fin : Output → Toss × σ → ℝ≥0∞)
    (p : Prog Call Call.Reply Output) (u : Toss × σ) : val (fun x u => fixed g (stacked D C below x u)) fin p u =
      val (top D C fun y s => fixed g (below y s)) (fun o z => fin o z.1) p (u, False) := by
  have := lawWith_abs (h := top D C fun y s => fixed g (below y s)) (h' := fun x u => fixed g (stacked D C below x u)) Prod.fst
    (fun x z => by rw [← fixed_marked, marked, fixed_map, PMF.map_comp]; exact PMF.map_id _) p (u, False)
  rw [val, val, ← this]; exact mean_map ..
/-- A second host below the first. -/
theorem val_nest (g : (z : Z') → V' z) (below : (y : Ask) → σ → Prog Z V (y.Reply × σ)) (K : (z : Z) → τ → Prog Z' V' (V z × τ))
    (fin : Output → (Toss × σ × τ) × Prop → ℝ≥0∞) (p : Prog Call Call.Reply Output) (u s m t) :
    val (fun x z => fixed g (Law.nest (marked D C below) K x z)) (fun o z => fin o ((z.1.1.1, z.1.1.2, z.2), z.1.2)) p (((u, s), m), t) =
      val (top D C fun y s => fixed g (Law.nest below K y s)) fin p ((u, s, t), m) := by
  have := lawWith_abs (h := fun x z => fixed g (Law.nest (marked D C below) K x z)) (h' := top D C fun y s => fixed g (Law.nest below K y s))
    (fun z => ((z.1.1.1, z.1.1.2, z.2), z.1.2)) (fun x z => by
      rw [← fixed_marked, marked, stacked, Law.nest, marked, stacked, serve_map, serve_map, serve_serve_pair]
      simp only [fixed_map, PMF.map_comp]; rfl) p (((u, s), m), t)
  rw [val, val, ← this, Hop.avg_eq_mean, Hop.avg_eq_mean, mean_map]

theorem nest_marked (g : (z : Z') → V' z) (below : (y : Ask) → σ → Prog Z V (y.Reply × σ)) (K : (z : Z) → τ → Prog Z' V' (V z × τ)) (x u s m t Ψ) :
    mean (fixed g (Law.nest (marked D C below) K x (((u, s), m), t))) Ψ =
      mean (top D C (fun y s => fixed g (Law.nest below K y s)) x ((u, s, t), m)) fun r => Ψ (r.1, ((r.2.1.1, r.2.1.2.1), r.2.2), r.2.1.2.2) := by
  rw [← fixed_marked, marked, stacked, Law.nest, marked, stacked, serve_map, serve_map, serve_serve_pair]
  simp only [fixed_map, mean_map]; rfl

section Cases
variable {D C} (b : Back σ) (τ : Toss) (s : σ) (m : Prop)
theorem top_G (x F) : mean (top D C b (.G x) ((τ, s), m)) F = mean (b (.G x) s) fun r => F (r.1, (τ, r.2), m) := by
  simp only [top, toss, mean_map, mean_lawWith_map, lawWith_call, Bad, or_false]
theorem top_vow (sid k j F) : mean (top D C b (.vow sid k j) ((τ, s), m)) F = if τ.Vows sid j D k then
    mean (unif Dig) fun c => F (some c, (τ.vow sid j k c, s), m ∨ Bad (.vow sid k j) (some c) τ) else F (none, (τ, s), m) := by
  simp only [top, toss]; split_ifs
  · simp only [mean_map, mean_lawWith_map, lawWith_sample]
  · simp only [mean_map, lawWith_pure, mean_pure, Bad, or_false]
/-- The mean over a piece that shows. -/
def shows (τ : Toss) (sid : ℕ) (j : Party) (F : Option Piece × (Toss × σ) × Prop → ℝ≥0∞) : ℝ≥0∞ := mean (unif Piece) fun x =>
  mean (b (.close (τ.kind sid) ((τ.reveal sid j x).closing sid j)) s) fun r => F (some x, (τ.reveal sid j x, r.2), m)
theorem top_hold (sid j L F) : mean (top D C b (.hold sid j L) ((τ, s), m)) F =
    if τ.Holds sid j L C then shows b s m (τ.hold sid j L) sid j F else F (none, (τ, s), m) := by
  simp only [top, toss]; split_ifs
  · simp only [mean_map, showing, mean_lawWith_sample_seq, mean_lawWith_call_seq, lawWith_pure, mean_pure, Bad, or_false]; rfl
  · simp only [mean_map, lawWith_pure, mean_pure, Bad, or_false]
theorem top_fall (sid j F) : mean (top D C b (.fall sid j) ((τ, s), m)) F =
    if τ.Hides sid j then shows b s m τ sid j F else F (none, (τ, s), m) := by
  simp only [top, toss]; split_ifs
  · simp only [mean_map, showing, mean_lawWith_sample_seq, mean_lawWith_call_seq, lawWith_pure, mean_pure, Bad, or_false]; rfl
  · simp only [mean_map, lawWith_pure, mean_pure, Bad, or_false]
theorem top_block (sid j file a F) : mean (top D C b (.block sid j file a) ((τ, s), m)) F = (τ.ready sid j).elim (F (none, (τ, s), m)) fun t =>
    mean (b (.make (τ.kind sid) (sid, t) file a) s) fun r => F (r.1, ({ τ with used := insert sid τ.used }, r.2), m) := by
  simp only [top, toss]; cases τ.ready sid j
  · simp only [Option.elim, mean_map, lawWith_pure, mean_pure, Bad, or_false]
  · simp only [Option.elim, mean_map, mean_lawWith_map, lawWith_call, Bad, or_false]
/-- The toss after a call of the signer. -/
def noted (τ : Toss) : (x : BlockSigner.Call) → x.Reply → Toss
  | .publish, r => { τ with kept := τ.kept ∨ ∃ y ∈ r, Kept y.1 y.2 }
  | _, _ => τ
def Passed (x : BlockSigner.Call) : Prop := (∀ no, x ≠ .coin no) ∧ ∀ no f a, x ≠ .block no f a
theorem top_sign {x} (hx : Passed x) (F) :
    mean (top D C b (.sign x) ((τ, s), m)) F = mean (b (.sign x) s) fun r => F (r.1, (noted τ x r.1, r.2), m) := by
  cases x
  case coin => exact (hx.1 _ rfl).elim
  case block => exact (hx.2 _ _ _ rfl).elim
  all_goals simp only [top, toss, mean_map, mean_lawWith_map, lawWith_call, Bad, or_false, noted]
theorem top_refused {x} (hx : ¬ Passed x) : ∃ r, ∀ {σ : Type} (b : Back σ) τ s m F, mean (top D C b (.sign x) ((τ, s), m)) F = F (r, (τ, s), m) := by
  cases x
  case coin => exact ⟨none, fun b τ s m F => by simp only [top, toss, mean_map, lawWith_pure, mean_pure, Bad, or_false]⟩
  case block => exact ⟨none, fun b τ s m F => by simp only [top, toss, mean_map, lawWith_pure, mean_pure, Bad, or_false]⟩
  all_goals exact (hx ⟨nofun, nofun⟩).elim
end Cases

/-! ## The games between -/
variable (F : Form) (R : Rule)
def peek (W : Written) (x : Cell) : Hashes Signs := (W x).elim (call (Sum.inr x)) pure
/-- Each input that is not yet written gets a new value, or the value of the oracle. -/
def fill (new : Bool) : List Cell → Written → Hashes Written
  | [], W => pure W
  | x :: l, W => if W x = none then (if new then sample (unif Signs) else call (Sum.inr x)) >>= fun p => fill new l (update W x (some p))
    else fill new l W
def mid (new : Bool) : (y : Ask) → Whole × Written → Hashes (y.Reply × Whole × Written)
  | .sign x, (u, W) => (fun r => (r.1, r.2, W)) <$> signer D R C x u
  | .G x, (u, W) => (·, u, W) <$> peek W x
  | .close _ l, (u, W) => ((), u, ·) <$> fill new l W
  | .make k x file a, (u, W) => do
    let p ← peek W x
    (fun r => (r.1, r.2, W)) <$> signer D R C (.block (nameOf k x) file a) (u.1, { u.2.1 with coins := [(nameOf k x, p)] }, u.2.2)
def closed (u : Whole) : State := match F with | .signing => u.2.1 | .late => { u.2.1 with log := u.2.2.released }
def judged (new : Fresh) (o : Output) (u : Whole) : Prog Oracle Oracle.Answer Bool := wins (call <| Oracle.hash ·) new o (closed F u)
def lift {β : Type} (p : Prog Oracle Oracle.Answer β) : Hashes β := p.via fun z => call (Sum.inl z)
def midLast (new : Fresh) (o : Output) (z : (Toss × Whole × Written) × Prop) : Hashes Bool :=
  (· && decide (¬ z.2)) <$> lift (judged F new o z.1.2.1)
abbrev both : (z : Oracle ⊕ Cell) → PMF (Two Oracle.Answer (fun _ => Signs) z) := laws Oracle.law fun _ => unif Signs
def midStart : Hashes (Unit × (Toss × Whole × Written) × Prop) :=
  (fun s => ((), (Toss.empty, (s, State.empty, Book.empty), fun _ => none), False)) <$> sample Stock.key
/-- The game that loses after a marked vow, and writes at each closing. -/
def midGame (w : Bool) (new : Fresh) : Game Unit Call.Reply Output := Game.on both midStart (marked D C (mid D C R w)) (midLast F new)
instance (z : Oracle) : Countable z.Answer := by cases z <;> infer_instance
instance (z : Oracle ⊕ Cell) : Countable (Two Oracle.Answer (fun _ => Signs) z) := by cases z <;> infer_instance
/-- The signer's step on a fixed table. -/
def sig (h : (z : Oracle) → z.Answer) (x : BlockSigner.Call) (u : Whole) : PMF (x.Reply × Whole) :=
  (fixed h (answer D R C u.1 x u.2.1)).map fun y => (y.1, u.1, y.2, u.2.2.note y.2.log.head? x y.1)
theorem fixed_lift {β : Type} (g : (z : Oracle ⊕ Cell) → Two Oracle.Answer (fun _ => Signs) z) (p : Prog Oracle Oracle.Answer β) :
    fixed g (lift p) = fixed (fun z => g (.inl z)) p := Moulin.Proof.OneKey.fixed_via' g _ (fun _ => rfl) p
theorem fixed_signer (g : (z : Oracle ⊕ Cell) → Two Oracle.Answer (fun _ => Signs) z) (x u) :
    fixed g (signer D R C x u) = sig D C R (fun z => g (.inl z)) x u := (fixed_lift g _).trans (fixed_map ..)
/-- The charge for 128 guesses of 64 bytes. -/
def ε : ℝ≥0∞ := 128 / 2 ^ 512
theorem card_piece : (Fintype.card Piece : ℝ≥0∞) = 2 ^ 512 := by rw [ZMod.card]; unfold pieces; push_cast; rfl
theorem bad_rare (τ : Toss) (sid k j) : mean (unif Dig) (fun c => ind (Bad (.vow sid k j) (some c) τ)) ≤ ε := by
  let f (i : Party) : Dig := (((τ.held sid i).bind (· j)).map Prod.fst).getD 0
  refine (mean_ind_mono _ (E' := fun c => c ∈ Set.range f) fun c _ ⟨i, L, hL, e⟩ => ⟨i, ?_⟩).trans
    ((mean_unif_set _ 128 ?_).trans_eq (by rw [card_Dig, ε]; rfl))
  · rw [← Set.image_univ]; exact (Set.encard_image_le ..).trans (by simp)
  · simp only [f, Option.mem_def.1 hL, Option.bind_some, e, Option.getD_some]
end BlockLists

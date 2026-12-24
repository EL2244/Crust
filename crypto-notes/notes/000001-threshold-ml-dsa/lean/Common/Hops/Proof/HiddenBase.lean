import Common.Hops.Statement.Boxes
import Common.OracleGames.Proof.ReprogramWhole
/-! # Hidden names: means of runs on drawn tables, and the host of Hide -/
noncomputable section
namespace Common.Hop.Key
open Classical Function
open scoped ENNReal
variable {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type}

theorem avg_bind' (p : PMF β) (f : β → PMF α) (φ : α → ℝ≥0∞) : avg (p.bind f) φ = avg p fun b => avg (f b) φ :=
  avg_bind p f φ
theorem avg_comm (p : PMF α) (p' : PMF β) (F : α → β → ℝ≥0∞) :
    avg p (fun a => avg p' fun b => F a b) = avg p' fun b => avg p fun a => F a b := by
  unfold avg
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => by ring
theorem avg_const (p : PMF α) (c : ℝ≥0∞) : avg p (fun _ => c) = c := by
  unfold avg; rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
theorem avg_mono (p : PMF α) {F F' : α → ℝ≥0∞} (h : ∀ a, F a ≤ F' a) : avg p F ≤ avg p F' :=
  ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl (h a)
theorem avg_add (p : PMF α) (F F' : α → ℝ≥0∞) : avg p (fun a => F a + F' a) = avg p F + avg p F' := by
  unfold avg; simp only [mul_add]; exact ENNReal.tsum_add
theorem avg_map (p : PMF α) (f : α → β) (φ : β → ℝ≥0∞) : avg (p.map f) φ = avg p fun a => φ (f a) := by
  rw [PMF.map, avg_bind']; exact congrArg _ (funext fun a => avg_pure _ _)
theorem avg_ind (p : PMF Bool) : avg p indB = p true := by
  unfold avg; rw [tsum_bool]; simp [indB]
/-- One value of a uniform function may be drawn again. -/
theorem avg_redraw {H N : Type} [Fintype H] [Fintype N] [Nonempty N] (h : H) (F : (H → N) → ℝ≥0∞) :
    avg (unif (H → N)) F = avg (unif N) fun n => avg (unif (H → N)) fun f => F (update f h n) := by
  have e := congrArg (avg · F) (Reprogram.unif_update (Y := N) h PMF.pure)
  simp only [avg_bind', avg_pure] at e
  exact e.symm

variable (μ : (z : Z) → PMF (V z))
/-- The mean of fin at the end of p under a host, from the table T. -/
def lv (h : (x : Q) → σ → Prog Z V (R x × σ)) (fin : α → σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) (T : Tab V) : ℝ≥0∞ :=
  avg (lazy μ (p.serve h s) T) fun r => fin r.1 r.2
/-- The mean of F over one read of the cell c. -/
def cell (c : Z) (T : Tab V) (F : V c → Tab V → ℝ≥0∞) : ℝ≥0∞ :=
  (T c).elim (avg (μ c) fun v => F v (update T c (some v))) fun v => F v T
variable {μ} {h : (x : Q) → σ → Prog Z V (R x × σ)} {fin : α → σ → ℝ≥0∞} {s : σ} {T : Tab V}
theorem lv_ret (a : α) : lv μ h fin (.ret a) s T = fin a s := avg_pure _ _
theorem lv_draw (p : PMF β) (k : β → Prog Q R α) : lv μ h fin (.draw p k) s T = avg p fun b => lv μ h fin (k b) s T :=
  avg_bind' _ _ _
theorem lv_now {x : Q} (k : R x → Prog Q R α) {r : R x × σ} (e : h x s = .ret r) :
    lv μ h fin (.ask x k) s T = lv μ h fin (k r.1) r.2 T := by
  unfold lv; rw [Prog.serve, e]; rfl
theorem lv_coin {x : Q} (k : R x → Prog Q R α) {p : PMF β} {g : β → R x × σ} (e : h x s = .draw p fun b => .ret (g b)) :
    lv μ h fin (.ask x k) s T = avg p fun b => lv μ h fin (k (g b).1) (g b).2 T := by
  unfold lv; rw [Prog.serve, e]; exact avg_bind' _ _ _
theorem lv_cell {x : Q} (k : R x → Prog Q R α) {c : Z} {g : V c → R x × σ} (e : h x s = .ask c fun y => .ret (g y)) :
    lv μ h fin (.ask x k) s T = cell μ c T fun y T => lv μ h fin (k (g y).1) (g y).2 T := by
  unfold lv cell; rw [Prog.serve, e]
  cases hc : T c with
  | some v => exact congrArg (avg · _) (lazy_ask_some _ hc)
  | none => exact (congrArg (avg · _) (lazy_ask_none _ hc)).trans (avg_bind' _ _ _)
theorem lv_le_one (p : Prog Q R α) (u : ∀ a s, fin a s ≤ 1) : lv μ h fin p s T ≤ 1 :=
  (avg_mono _ fun _ => u _ _).trans_eq (avg_const _ _)
theorem avg_cell (p : PMF β) (c : Z) (F : β → V c → Tab V → ℝ≥0∞) :
    avg p (fun b => cell μ c T (F b)) = cell μ c T fun y T => avg p fun b => F b y T := by
  unfold cell
  cases T c with
  | some v => rfl
  | none => exact avg_comm _ _ _
theorem lazy_end (p : Prog Q R α) (out : α → σ → Bool) :
    lazy μ (p.serve h s >>= fun r => pure (out r.1 r.2)) T true = lv μ h (fun a s => indB (out a s)) p s T := by
  rw [← map_eq_bind, lazy_map, ← avg_ind, avg_map]; rfl

/-! ## The host -/
open Keyed
variable {N H X : Type} {Y : X → Type} (may : H → X → Prop)
abbrev Code (N H : Type) (Y : X → Type) := Prog (Cell N H X) (Cell.Ans Y)
/-- Reads the private cell of a handle, or the oracle. -/
def rd (n : N) (x : X) (s : σ) : Option H → Code N H Y (Y x × σ)
  | some h => .ask (.own h x) fun y => .ret (y, s)
  | none => .ask (.base n x) fun y => .ret (y, s)
def shownAt (l : List (H × N)) (n : N) (x : X) : Option H := (l.find? fun p => p.2 = n ∧ may p.1 x).map (·.1)
/-- A handle that is not shown has the name n and may read x. -/
def Waits (s : (H → N) × List (H × N)) (n : N) (x : X) : Prop := ∃ h, h ∉ s.2.map (·.1) ∧ s.1 h = n ∧ may h x
def reader (b : Bool) (s : (H → N) × List (H × N)) (n : N) (x : X) : Option H :=
  (shownAt may s.2 n x).or (if u : b ∧ Waits may s n x then some u.2.choose else none)
def send : (c : Keyed.Call N may) → (H → N) × List (H × N) → Code N H Y (c.Reply Y may × (H → N) × List (H × N))
  | .ask n x, s => rd n x s (reader may false s n x)
  | .eval h x _, s => .ask (.own h x) fun y => .ret (y, s)
  | .show h, s => .ret (match s.2.find? (·.1 = h) with
    | some p => (p.2, s)
    | none => (s.1 h, s.1, s.2 ++ [(h, s.1 h)]))
abbrev At (N : Type) (Y : X → Type) : N × X → Type := fun p => Y p.2
variable [Fintype N] [Nonempty N] [Fintype H] (ν : (x : X) → PMF (Y x))
def host : Hide.Host (Keyed.Call.Reply (N := N) Y may) (At N Y) (Cell.Ans (N := N) (H := H) Y) where
  σ := (H → N) × List (H × N)
  ν := Cell.law ν
  start := .draw (unif (H → N)) fun f => .ret (f, [])
  send := send may
  read b s p := Prod.fst <$> rd p.1 p.2 () (reader may b s p.1 p.2)
  hit s p := .ret (decide (Waits may s p.1 p.2))
theorem host_ok : (host (N := N) may ν).Ok := by
  refine ⟨fun b s p => ?_, fun _ _ => trivial, fun g s p e => ?_⟩
  · show NoDraw (Prod.fst <$> rd p.1 p.2 () (reader may b s p.1 p.2))
    cases reader may b s p.1 p.2 <;> exact fun _ => trivial
  · have u : ¬ Waits may s p.1 p.2 := fun u => by
      have := congrArg (· true) e
      simp [host, fixed, u] at this
    show fixed g (Prod.fst <$> rd p.1 p.2 () (reader may true s p.1 p.2)) =
      fixed g (Prod.fst <$> rd p.1 p.2 () (reader may false s p.1 p.2))
    simp only [reader, u, and_false]
/-- The host's answers in world b. -/
def world (b : Bool) : (c : Hide.Call (Keyed.Call N may) (N × X)) → (H → N) × List (H × N) →
    Code N H Y (c.Reply (Keyed.Call.Reply Y may) (At N Y) × (H → N) × List (H × N))
  | .send c, s => send may c s
  | .ask p, s | .look p, s => rd p.1 p.2 s (reader may b s p.1 p.2)
theorem answer_eq (b : Bool) : (host (N := N) may ν).answer b = world may b := by
  have (s : (H → N) × List (H × N)) (p : N × X) : (·, s) <$> Prod.fst <$> (rd p.1 p.2 () (reader may b s p.1 p.2) : Code N H Y _) =
      rd p.1 p.2 s (reader may b s p.1 p.2) := by cases reader may b s p.1 p.2 <;> rfl
  funext c s
  rcases c with c | p | p
  exacts [rfl, this s p, this s p]
theorem chance_eq (b : Bool) (D : Hide.Player (Keyed.Call.Reply (N := N) Y may) (At N Y) α)
    (out : α → (H → N) × List (H × N) → Bool) :
    Hide.chance (host may ν) b D (fun a s => .ret (out a s)) = (avg (unif (H → N)) fun f =>
      lv (Cell.law ν) (world may b) (fun a s => indB (out a s)) D (f, []) fun _ => none).toReal := by
  unfold Hide.chance
  rw [answer_eq]
  congr 1
  refine (PMF.bind_apply ..).trans (tsum_congr fun f => congrArg _ ?_)
  exact lazy_end D out
end Common.Hop.Key

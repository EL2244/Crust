import Ogive.Proof.Three.CoreLe
import Ogive.Proof.Three.BaseReads
/-! # The last game and the core under the vault, on a table for the shared cells -/
noncomputable section
namespace Ogive.Three.Proof.CoreTie
open Classical Common Common.Hop Three.Front
open Function hiding eval
variable {Γ : Setting} {α β' : Type}

/-- The cells that stand for draws of the core. -/
def Drawn : Cell Γ → Prop | .coins₀ .. | .noise₀ .. | .coins .. | .shf .. | .noise _ | .num .. => True | _ => False
abbrev Lazy (Γ : Setting) := Tab (Cell.Ans (Γ := Γ))
variable (g : Table Γ) (A : Mat) (w : Written Γ) (T : Lazy Γ)
def lz (p : L Γ α) (T : Lazy Γ) : PMF (α × Lazy Γ) := lazyT (Cell.law true) (p.via (fixOff Drawn g)) T
def lsem (p : C Γ α) (w : Written Γ) (T : Lazy Γ) : PMF ((α × Written Γ) × Lazy Γ) := lz g (p.serve (serveSec .split A) w) T
/-- What honest code reads. -/
def view : (z : Ora .three Γ) → z.Ans := seen .late 0 g w
/-- The point is no draw of a hidden group. -/
def Quiet : Ora .three Γ → Prop | .inr (.inl (.stream _ _ G (.nonce ..))) | .inr (.inl (.stream _ _ G (.noise ..))) => Γ.u ∈ G | _ => True
/-- Honest code reads the point as a public call does. -/
def Overt : Ora .three Γ → Prop | .inr (.inl (.stream _ _ G _)) | .inr (.inr (.pool G _)) => Γ.u ∈ G | _ => True

theorem lz_pure (a : α) : lz g (pure a) T = .pure (a, T) := rfl
theorem lz_bind (p : L Γ α) (f : α → L Γ β') : lz g (p >>= f) T = (lz g p T).bind fun y => lz g (f y.1) y.2 := by
  rw [lz, Common.via_bind, lazyT_bind]; rfl
theorem lz_map (f : α → β') (p : L Γ α) : lz g (f <$> p) T = (lz g p T).map fun y => (f y.1, y.2) := lz_bind g T p _
theorem lz_off {p : L Γ α} (h : Only (¬ Drawn ·) p) : lz g p T = .pure (eval g p, T) := by
  rw [lz, lazyT_off h.within, fixed_eval g h.noDraw, PMF.pure_map]
theorem lz_cell {z : Cell Γ} (h : Drawn z) : lz g (cell z) T = lazyT (Cell.law true) (call z) T := by
  rw [lz, cell, Common.via_call, fixOff_on h]
theorem lz_old {z : Cell Γ} (h : Drawn z) {y} (e : T z = some y) : lz g (cell z) T = .pure (y, T) := by rw [lz_cell g T h, lazyT_call_some e]
theorem lz_each {n : ℕ} (f : Fin n → L Γ α) : lz g (each n f) T = lazyT (Cell.law true) (each n fun i => (f i).via (fixOff Drawn g)) T := by
  rw [lz, Common.via_each]
theorem only_pub (z : Ora .three Γ) : Only (¬ Drawn ·) (pub w z) := by
  rcases z with y | x | x
  exacts [only_call id, only_elim (only_call id) fun _ _ => trivial, only_call id]
theorem look_overt (m : Mode) {z : Ora .three Γ} (h : Overt z) : look m A w z = pub w z := by
  rcases z with y | x | x
  · rfl
  · cases x <;> first | exact if_pos h | rfl
  · cases x <;> first | exact if_pos h | rfl
theorem not_overt {z : Ora .three Γ} (h : ¬ Overt z) : (∃ k pid G x, z = pt (.stream k pid G x) ∧ Γ.u ∉ G) ∨ ∃ G pid, z = ky (.pool G pid) ∧ Γ.u ∉ G := by
  rcases z with y | x | x
  · exact (h trivial).elim
  · cases x <;> first | exact (h trivial).elim | exact .inl ⟨_, _, _, _, rfl, h⟩
  · cases x <;> first | exact (h trivial).elim | exact .inr ⟨_, _, rfl, h⟩
theorem look_stream (m : Mode) {k pid G x} (h : Γ.u ∉ G) : look m A w (pt (.stream k pid G x)) = hidden A pid G m x := if_neg h
theorem look_pool (m : Mode) {pid G} (h : Γ.u ∉ G) : look m A w (ky (.pool G pid)) = (pure 0 : L Γ Key) := if_neg h
theorem only_late (z : Ora .three Γ) : Only (¬ Drawn ·) (look .late A w z) := by
  by_cases h : Overt z
  · rw [look_overt A w _ h]; exact only_pub w z
  · rcases not_overt h with ⟨k, pid, G, x, rfl, n⟩ | ⟨G, pid, rfl, n⟩
    · rw [look_stream A w _ n]; cases x <;> exact only_call (z := Cell.str _ _ _) id
    · rw [look_pool A w _ n]; trivial
theorem look_quiet {z : Ora .three Γ} (q : Quiet z) : look .split A w z = look .late 0 w z := by
  by_cases h : Overt z
  · rw [look_overt A w _ h, look_overt 0 w _ h]
  · rcases not_overt h with ⟨k, pid, G, x, rfl, n⟩ | ⟨G, pid, rfl, n⟩
    · rw [look_stream A w _ n, look_stream 0 w _ n]; cases x <;> first | rfl | exact (n q).elim
    · rw [look_pool A w _ n, look_pool 0 w _ n]
theorem view_overt {z : Ora .three Γ} (h : Overt z) : seenPub g w z = view g w z := congrArg (eval g) (look_overt 0 w _ h).symm
theorem eval_overt {p : Three.Code Γ α} (h : Only Overt p) : eval (seenPub g w) p = eval (view g w) p := h.eval_congr fun _ => view_overt g w
theorem lz_low {p : Three.Code Γ α} (h : Only Quiet p) : lz g (low .split A w p) T = .pure (eval (view g w) p, T) := by
  rw [low, h.within.via_congr fun _ => look_quiet A w, lz_off g T (only_via h fun z _ => only_late 0 w z), eval_via]; rfl

theorem lsem_pure (a : α) : lsem g A (pure a) w T = .pure ((a, w), T) := rfl
theorem lsem_bind (p : C Γ α) (f : α → C Γ β') : lsem g A (p >>= f) w T = (lsem g A p w T).bind fun y => lsem g A (f y.1.1) y.1.2 y.2 := by
  rw [lsem, Common.serve_seq, lz_bind]; rfl
theorem lsem_map (f : α → β') (p : C Γ α) : lsem g A (f <$> p) w T = (lsem g A p w T).map fun y => ((f y.1.1, y.1.2), y.2) := lsem_bind g A w T p _
theorem lsem_sample (p : PMF α) : lsem g A (sample p) w T = p.map fun a => ((a, w), T) := rfl
theorem lsem_sec (c : Sec Γ) : lsem g A (sec c) w T = lz g (serveSec .split A c w) T := by rw [lsem, sec, Common.serve_call]
theorem serve_via {Z : Type} {V : Z → Type} (r : (z : Z) → C Γ (V z)) (r' : (z : Z) → L Γ (V z)) (m : Mode)
    (h : ∀ z, (r z).serve (serveSec m A) w = (·, w) <$> r' z) (p : Prog Z V α) : (p.via r).serve (serveSec m A) w = (·, w) <$> p.via r' := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih =>
    show (r z >>= fun y => (k y).via r).serve _ w = (·, w) <$> (r' z >>= fun y => (k y).via r')
    rw [Common.serve_seq, h, bind_map_left, _root_.map_bind]; exact congrArg _ (funext ih)
theorem lsem_run {p : Three.Code Γ α} (h : Only Quiet p) : lsem g A (run p) w T = .pure ((eval (view g w) p, w), T) := by
  rw [lsem, run, serve_via A w _ (look .split A w) _ fun z => Common.serve_call .., lz_map, ← low, lz_low g A w T h, PMF.pure_map]
theorem lsem_open {p : Three.Code Γ α} (h : NoDraw p) : lsem g A (open' p) w T = .pure ((eval (seenPub g w) p, w), T) := by
  rw [lsem, open', serve_via A w _ (pub w) _ fun z => Common.serve_call .., lz_map, lz_off g T (only_via (only_of_noDraw h fun _ => trivial) fun z _ => only_pub w z),
    eval_via, PMF.pure_map]; rfl
theorem lsem_overt {p : Three.Code Γ α} (h : Only Overt p) : lsem g A (open' p) w T = .pure ((eval (view g w) p, w), T) := by
  rw [lsem_open g A w T h.noDraw, eval_overt g w h]
theorem lsem_cell (z : Cell Γ) : lsem g A (sec (.cell z)) w T = (lz g (cell z) T).map fun y => ((y.1, w), y.2) := by rw [lsem_sec]; exact lz_map ..
theorem lsem_write (l : Entries Γ) : lsem g A (sec (.write l)) w T = .pure (((), put w l), T) := by rw [lsem_sec]; rfl
theorem lsem_note (d : Hash) : lsem g A (sec (.note d)) w T = .pure (((), w), T) := by rw [lsem_sec]; rfl
/-- Programs that write nothing. -/
theorem lsem_each {n : ℕ} (f : Fin n → C Γ α) (f' : Fin n → L Γ α) (h : ∀ i, (f i).serve (serveSec .split A) w = (·, w) <$> f' i) :
    (each n f).serve (serveSec .split A) w = (·, w) <$> each n f' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [each, Common.serve_seq, h, bind_map_left, ih (fun i => f i.succ) (fun i => f' i.succ) fun i => h i.succ, _root_.map_bind]; rfl
theorem lsem_each_pure {n : ℕ} {f : Fin n → C Γ α} {a : Fin n → α} (h : ∀ i, lsem g A (f i) w T = .pure ((a i, w), T)) :
    lsem g A (each n f) w T = .pure ((a, w), T) := by
  induction n with
  | zero => rw [show a = Fin.elim0 from funext fun i => i.elim0]; rfl
  | succ n ih =>
    rw [each, lsem_bind, h, PMF.pure_bind, lsem_bind, ih fun i => h i.succ, PMF.pure_bind, lsem_pure]
    exact congrArg (fun a => PMF.pure ((a, w), T)) (Fin.cons_self_tail a)

/-! ## The vault on the core -/
def gF : (z : Front.Cell Γ) → z.Ans
  | .side z => g (.ora (.inr z)) | .str pid G x => g (.str pid G x) | .toss pid => g (.toss pid) | .fail A pid G toss j => g (.fail A (pid, G, toss, j))
def gB (y : Bytes) : Out := g (.ora (.inl y))
abbrev CoreState (Γ : Setting) := Core.State (model Γ)
variable (x : Pair) (σ : CoreState Γ)
def hostR : (c : Core.Call (model Γ) ⊕ Front.Cell Γ) → CoreState Γ → PMF (Two Core.Call.Reply Front.Cell.Ans c × CoreState Γ)
  | .inl c, σ => fixed (gB g) (Core.answer (sampled Γ) A x c σ) | .inr z, σ => .pure (gF g z, σ)
def rsem (p : Front.Code Γ α) (σ : CoreState Γ) : PMF (α × CoreState Γ) := lawWith (hostR g A x) p σ
theorem rsem_pure (a : α) : rsem g A x (pure a) σ = .pure (a, σ) := rfl
theorem rsem_bind (p : Front.Code Γ α) (f : α → Front.Code Γ β') : rsem g A x (p >>= f) σ = (rsem g A x p σ).bind fun y => rsem g A x (f y.1) y.2 := lawWith_seq ..
theorem rsem_map (f : α → β') (p : Front.Code Γ α) : rsem g A x (f <$> p) σ = (rsem g A x p σ).map fun y => (f y.1, y.2) := rsem_bind g A x σ p _
theorem rsem_sample (p : PMF α) : rsem g A x (sample p) σ = p.map (·, σ) := rfl
theorem rsem_core (c : Core.Call (model Γ)) : rsem g A x (core c) σ = fixed (gB g) (Core.answer (sampled Γ) A x c σ) := lawWith_call ..
theorem rsem_cell (z : Front.Cell Γ) : rsem g A x (Front.cell z) σ = .pure (gF g z, σ) := lawWith_call ..
theorem rsem_via {Z : Type} {V : Z → Type} {r : (z : Z) → Front.Code Γ (V z)} {v : (z : Z) → V z} (h : ∀ z, rsem g A x (r z) σ = .pure (v z, σ))
    {p : Prog Z V α} (nd : NoDraw p) : rsem g A x (p.via r) σ = .pure (eval v p, σ) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact nd.elim
  | ask z k ih => show rsem g A x (r z >>= fun y => (k y).via r) σ = _; rw [rsem_bind, h, PMF.pure_bind]; exact ih _ (nd _)
theorem rsem_pub1 (z : Ora .three Γ) : rsem g A x (Front.pub w z) σ = .pure (seenPub g w z, σ) := by
  rcases z with y | z | z
  · exact (rsem_core ..).trans rfl
  · simp only [Front.pub, seenPub, pub]; cases w z; exacts [rsem_cell .., rfl]
  · exact rsem_cell ..
theorem rsem_look (z : Ora .three Γ) : rsem g A x (Front.look w z) σ = .pure (view g w z, σ) := by
  by_cases h : Overt z
  · rw [← view_overt g w h, ← rsem_pub1 g A w x σ]
    congr 1
    rcases z with y | z | z
    · rfl
    · cases z <;> first | exact if_pos h | rfl
    · cases z <;> first | exact if_pos h | rfl
  · rcases not_overt h with ⟨k, pid, G, z, rfl, n⟩ | ⟨G, pid, rfl, n⟩
    · refine ((congrArg (rsem g A x · σ) (if_neg n)).trans (rsem_cell ..)).trans ?_
      rw [view, seen, look_stream 0 w _ n]; cases z <;> rfl
    · exact (congrArg (rsem g A x · σ) (if_neg n)).trans (by rw [view, seen, look_pool 0 w _ n]; rfl)
theorem rsem_run {p : Three.Code Γ α} (h : NoDraw p) : rsem g A x (Front.run w p) σ = .pure (eval (view g w) p, σ) := rsem_via g A x σ (rsem_look g A w x σ) h
theorem rsem_pub {p : Three.Code Γ α} (h : NoDraw p) : rsem g A x (p.via (Front.pub w)) σ = .pure (eval (seenPub g w) p, σ) :=
  rsem_via g A x σ (rsem_pub1 g A w x σ) h
theorem rsem_each_pure {n : ℕ} {f : Fin n → Front.Code Γ α} {a : Fin n → α} (h : ∀ i, rsem g A x (f i) σ = .pure (a i, σ)) :
    rsem g A x (each n f) σ = .pure (a, σ) := by
  induction n with
  | zero => rw [show a = Fin.elim0 from funext fun i => i.elim0]; rfl
  | succ n ih =>
    rw [each, rsem_bind, h, PMF.pure_bind, rsem_bind, ih fun i => h i.succ, PMF.pure_bind, rsem_pure]
    exact congrArg (fun a => PMF.pure (a, σ)) (Fin.cons_self_tail a)
end Ogive.Three.Proof.CoreTie

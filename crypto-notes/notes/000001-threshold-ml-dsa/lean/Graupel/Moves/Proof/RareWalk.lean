import Graupel.Moves.Proof.RareTurn
/-! # Whole runs of the stores on hidden keys, at fixed tables -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare
open Classical Finset Common Common.Hop
open Function hiding eval
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {α σ τ G : Type} (F : Prims E L kem.CT)

/-! ## The stores with their ledger -/
abbrev St (L : Line) (kem : Kem) := Vault L kem × List (Mark L kem.CT)
abbrev Host (L : Line) (kem : Kem) (σ : Type) := (x : Door L kem) → σ → Prog (Spot L kem.CT) Spot.Ans (x.Reply × σ)
abbrev Fn (L : Line) (kem : Kem) (σ : Type) := (x : Door L kem) → σ → x.Reply × σ
/-- The host of the game on hidden keys. -/
def booked : Host L kem (St L kem) := fun x s => (fun r => (r.1, r.2, ledger F s.2 s.1 r.2 x r.1)) <$> stores F (tabled call) x s.1
/-- The new marks of a call on the tables g, newest first, and the whole step. -/
def added (g : Table L kem) (x : Door L kem) (s : St L kem) : List (Mark L kem.CT) :=
  noted F s.1 (turn F g .own x s.1).2 x (turn F g .own x s.1).1 ++ (news F g .own x s.1).map .event ++ warned s.2 s.1 x
def step (g : Table L kem) : Fn L kem (St L kem) := fun x s => ((turn F g .own x s.1).1, (turn F g .own x s.1).2, added F g x s ++ s.2)
theorem ev_booked (g) : ev g (booked F) = step F g := by
  funext x s
  simp only [ev, booked, eval_map, ← own_means, eval_stores, step, added, ledger, turn_log]
  simp
theorem noDraw_booked (x s) : NoDraw (booked F x s) := noDraw_map _ (noDraw_stores F .own x s.1)
/-- The same host with a further state, which u forms from the call, the reply and the states before and after it. -/
def tracked (u : G → St L kem → (x : Door L kem) → x.Reply → St L kem → G) : Host L kem (St L kem × G) :=
  fun x t => (fun r => (r.1, r.2, u t.2 t.1 x r.1 r.2)) <$> booked F x t.1
def track (u : G → St L kem → (x : Door L kem) → x.Reply → St L kem → G) (g : Table L kem) : Fn L kem (St L kem × G) :=
  fun x t => ((step F g x t.1).1, (step F g x t.1).2, u t.2 t.1 x (step F g x t.1).1 (step F g x t.1).2)
theorem ev_tracked (u : G → _) (g) : ev g (tracked F u) = track F u g := by
  funext x t; simp only [ev, tracked, eval_map, track, ← ev_booked]
theorem noDraw_tracked (u : G → _) (x t) : NoDraw (tracked F u x t) := noDraw_map _ (noDraw_booked F x t.1)
theorem walk_track (u : G → _) (g φ) (p : Prog (Door L kem) Door.Reply α) (t) :
    walk (step F g) φ p t.1 = walk (track F u g) (fun t => φ t.1) p t := walk_abs Prod.fst (fun _ _ => rfl) p t
theorem ever_append {CT : Type} {n l : List (Mark L CT)} {P} : Ever (n ++ l) P ↔ Ever l P ∨ ∃ a e b, n = a ++ e :: b ∧ P (b ++ l) e := by
  induction n with
  | nil => simp
  | cons e n ih =>
    rw [List.cons_append, ever_cons, ih]
    refine ⟨fun o => o.elim (fun p => .inr ⟨[], e, n, rfl, p⟩) (.imp id fun ⟨a, e', b, z, p⟩ => ⟨e :: a, e', b, z ▸ rfl, p⟩), ?_⟩
    rintro (o | ⟨_ | ⟨_, a⟩, e', b, z, p⟩)
    · exact .inr (.inl o)
    · cases z; exact .inl p
    · cases z; exact .inr (.inr ⟨a, e', b, rfl, p⟩)

/-! ## The start -/
/-- The ML-KEM keys, and the places of the keys that are drawn at the start. -/
abbrev Pairs (L : Line) (kem : Kem) := L.Place → Party → kem.EK × kem.DK
abbrev Early (L : Line) := Seat L ⊕ Party × Party
variable (L kem) in
def pairsLaw : PMF (Pairs L kem) := each (L.last + 1) fun _ => each 128 fun _ => kem.keygen
def publics (κ : Pairs L kem) (s : Seat L) : kem.EK := (κ s.1 s.2).1
def ringOf (κ : Pairs L kem) (f : Early L → Key) (s : Seat L) : Ring kem := ⟨(κ s.1 s.2).2, f (.inl s),
  fun j => if s.1 = 0 then f (.inr (min s.2 j, max s.2 j)) else f (.inl s), fun _ _ => none, fun _ _ => 0⟩
def start (κ : Pairs L kem) (f : Early L → Key) : Vault L kem := .first (publics κ) (ringOf κ f)
theorem lazy_each {Z β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {n} (p : Fin n → Prog Z V β) (q : Fin n → PMF β)
    (h : ∀ i (γ : Type) (k : β → Prog Z V γ) T, lazy ν (p i >>= k) T = (q i).bind fun b => lazy ν (k b) T) (γ : Type) (k : _ → Prog Z V γ) (T) :
    lazy ν (each n p >>= k) T = (each n q).bind fun b => lazy ν (k b) T := by
  induction n with
  | zero => exact (PMF.pure_bind _ fun b => lazy ν (k b) T).symm
  | succ n ih =>
    simp only [each, LawfulMonad.bind_assoc, pure_bind, h, ih _ _ fun i => h i.succ]
    simp [Bind.bind, Pure.pure]
/-- The start draws the ML-KEM keys and then all other keys. -/
theorem mean_rings {Z β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (k : _ → Prog Z V β) (T φ) :
    mean (lazy ν (closed (rings L kem) >>= k) T) φ = mean (pairsLaw L kem) fun κ => mean (unif (Early L → Key)) fun f =>
      mean (lazy ν (k (publics κ, ringOf κ f)) T) φ := by
  simp only [closed, rings, Common.via_bind, via_each, Common.via_sample, Common.via_pure, LawfulMonad.bind_assoc, pure_bind]
  rw [lazy_each ν _ (fun _ => each 128 fun _ => kem.keygen) fun _ => lazy_each ν _ _ fun _ _ _ _ => rfl, mean_bind]
  refine congrArg _ (funext fun κ => ?_)
  rw [← mean_unif_congr (Equiv.sumArrowEquivProdArrow (Seat L) (Party × Party) Key).symm, mean_unif_prod]
  exact (mean_bind ..).trans (congrArg _ (funext fun a => mean_bind ..))
theorem hidden_eq (P : List (Mark L kem.CT) → Prop) (B) : ENNReal.ofReal ((hidden F fun _ l => P l).chance B) =
    mean (pairsLaw L kem) fun κ => mean (unif (Early L → Key)) fun f =>
      run Spot.law (booked F) (B (publics κ)) (start κ f, []) fun s => ind (P s.2) := by
  rw [hidden, chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← avg_true, play, bind_map_left, Hop.avg_eq_mean, mean_rings]
  refine congrArg _ (funext fun κ => congrArg _ (funext fun f => ?_))
  rw [bind_pure_comp, lazy_map, mean_map]
  exact congrArg _ (funext fun r => by simp [indB, ind])

/-! ## Callers that keep the order and the counts -/
/-- The corrupted machines, whether a machine has called or keys were picked, and the calls that are left: of the PRF, all
others, capsules, and capsules for each machine. -/
structure Room (L : Line) where (C : List (Seat L)) (b : Bool) (q m n : ℕ) (cap : Seat L → ℕ)
def Room.Lets (ρ : Room L) (x : Door L kem) : Prop :=
  (match x with | .key s .. | .fall s _ => s ∉ ρ.C | .pick _ => ¬ ρ.b | _ => True) ∧ x.asks.toNat ≤ ρ.q ∧ (!x.asks).toNat ≤ ρ.m ∧
    x.sends.toNat ≤ ρ.n ∧ ∀ s, (x.toward s).toNat ≤ ρ.cap s
def Room.next (ρ : Room L) (x : Door L kem) : Room L :=
  ⟨match x with | .fall s _ => s :: ρ.C | _ => ρ.C, match x with | .key .. | .pick _ => true | _ => ρ.b, ρ.q - x.asks.toNat,
    ρ.m - (!x.asks).toNat, ρ.n - x.sends.toNat, fun s => ρ.cap s - (x.toward s).toNat⟩
def Tame : Room L → Prog (Door L kem) Door.Reply α → Prop
  | _, .ret _ => True
  | ρ, .draw q k => ∀ y ∈ q.support, Tame ρ (k y)
  | ρ, .ask x k => ρ.Lets x ∧ ∀ y, Tame (ρ.next x) (k y)
variable (L) in
def Room.first (q m : ℕ) (n : L.Place → ℕ) : Room L := ⟨[], false, q, m, 256 * ∑ r, n r, fun s => if s.2.val < L.n s.1 then n s.1 else 0⟩
theorem tame_of {p : Prog (Door L kem) Door.Reply α} {ρ : Room L} (o : Orderly ρ.C ρ.b p) (a : Law.Calls Door.asks p ρ.q)
    (b : Law.Calls (!Door.asks ·) p ρ.m) (c : Law.Calls Door.sends p ρ.n) (d : ∀ s, Law.Calls (Door.toward s) p (ρ.cap s)) : Tame ρ p := by
  induction p generalizing ρ with
  | ret => trivial
  | draw q k ih => exact fun y m => ih y (o y) (a y m) (b y m) (c y m) fun s => d s y m
  | ask x k ih =>
    refine ⟨⟨?_, a.1, b.1, c.1, fun s => (d s).1⟩, fun y => ih y ?_ (a.2 y) (b.2 y) (c.2 y) fun s => (d s).2 y⟩ <;> cases x <;>
      first | trivial | exact o.1 | exact o.2 y | exact o y
theorem tame_first {B : (Seat L → kem.EK) → Prog (Door L kem) Door.Reply α} {q m n} (o : ∀ i, Orderly [] false (B i)) (c : Counted B q m n) (i) :
    Tame (.first L q m n) (B i) := tame_of (o i) (c i).1 (c i).2.1 (c i).2.2.1 (c i).2.2.2
variable {f : Fn L kem σ} {f' : Fn L kem τ} {φ : σ → ℝ≥0∞} {φ' : τ → ℝ≥0∞} {ρ : Room L} {s : σ} {t : τ} {p : Prog (Door L kem) Door.Reply α}
variable (α f f' φ φ') in
/-- From these states on, the left run is worth no more than the right run, whatever both callers do. -/
def Over (ρ : Room L) (s : σ) (t : τ) : Prop :=
  ∀ p p' : Prog (Door L kem) Door.Reply α, Tame ρ p → Tame ρ p' → walk f φ p s ≤ walk f' φ' p' t
/-- **Two runs side by side.** Each step gives one reply and keeps the relation, or ends the comparison. -/
theorem walk_sim (Rel : Room L → σ → τ → Prop) (last : ∀ ρ s t, Rel ρ s t → φ s ≤ φ' t)
    (next : ∀ ρ x s t, ρ.Lets x → Rel ρ s t → ((f x s).1 = (f' x t).1 ∧ Rel (ρ.next x) (f x s).2 (f' x t).2) ∨
      Over α f f' φ φ' (ρ.next x) (f x s).2 (f' x t).2) (a : Tame ρ p) (r : Rel ρ s t) : walk f φ p s ≤ walk f' φ' p t := by
  induction p generalizing ρ s t with
  | ret => exact last ρ s t r
  | draw q k ih => exact mean_mono _ fun y m => ih y (a y m) r
  | ask x k ih =>
    rcases next ρ x s t a.1 r with ⟨e, r⟩ | o
    · exact (ih _ (a.2 _) r).trans_eq (by simp only [walk, e])
    · exact o _ _ (a.2 _) (a.2 _)
/-- One run with an invariant. -/
theorem walk_inv {ψ : σ → ℝ≥0∞} (I : Room L → σ → Prop) (last : ∀ ρ s, I ρ s → φ s ≤ ψ s)
    (next : ∀ ρ x s, ρ.Lets x → I ρ s → I (ρ.next x) (f x s).2) (a : Tame ρ p) (i : I ρ s) : walk f φ p s ≤ walk f ψ p s :=
  walk_sim (fun ρ s t => s = t ∧ I ρ s) (fun ρ s _ r => r.1 ▸ last ρ s r.2)
    (fun ρ x s _ o r => .inl (r.1 ▸ ⟨rfl, rfl, next ρ x s o r.2⟩)) a ⟨rfl, i⟩
theorem walk_bound {c : ℝ≥0∞} (I : Room L → σ → Prop) (last : ∀ ρ s, I ρ s → φ s ≤ c)
    (next : ∀ ρ x s, ρ.Lets x → I ρ s → I (ρ.next x) (f x s).2) (a : Tame ρ p) (i : I ρ s) : walk f φ p s ≤ c :=
  (walk_inv I last next a i).trans (walk_const ..).le
/-- The left run can no longer gain. -/
theorem Over.dead (D : Room L → σ → Prop) (last : ∀ ρ s, D ρ s → φ s = 0) (next : ∀ ρ x s, ρ.Lets x → D ρ s → D (ρ.next x) (f x s).2)
    (d : D ρ s) : Over α f f' φ φ' ρ s t := fun _ _ a _ => (walk_bound D (fun ρ s i => (last ρ s i).le) next a d).trans zero_le
/-- The right run holds all that the left run can gain. -/
theorem Over.won {c : ℝ≥0∞} (top : ∀ s, φ s ≤ c) (W : τ → Prop) (last : ∀ t, W t → c ≤ φ' t) (next : ∀ x t, W t → W (f' x t).2)
    (w : W t) : Over α f f' φ φ' ρ s t := fun p p' _ _ => (walk_le c top p s).trans (le_walk W next last p' t w)
end Graupel.Reshare.Moves.Rare

import StagedHelpers.Proof.Honest.Eval
import StagedHelpers.Proof.Identity.Basics
/-! # Written players against the honest parties

The controls run short written players against the parties of the game on messages, with some rules of use dropped. Neither side draws, so each result of a run is its
value on some fixed functions in place of the random ones, and each such value occurs. This file reads each move on fixed functions. -/
noncomputable section
namespace StagedHelpers.Witness
open Classical Finset Function Common Common.Hop Nunatak StagedHelpers.Honest
open Nunatak.Protocol (Party Role Roles ModPair lackedBy lacking roleOf xi xi')
variable {L : Lock} {α β : Type}

/-- All rules but those in the list. -/
def without (l : List Rule) : Rule → Prop := fun r => r ∉ l
/-- A player that stops at the first refusal. -/
abbrev Play (L : Lock) := OptionT (Player L)
/-- The law of a run, where the player names zero for the two pieces of the key that its helper holds. -/
def outcome (Γ : Setting) (keep : Rule → Prop) (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (p : Key → Play L α) : PMF (Option α × Book L × Log) :=
  (Env.random Table.law).law (run Γ keep H a s (fun pk => pure (0, pk)) fun pk => (p pk).run)

/-! ## The moves -/
def tell (x : Move L) : Play L x.Reply := OptionT.lift (move x)
def hash (z : Hash L) : Play L z.Val := tell (.hash z)
def deal (b : ℕ) : Play L (Rows L) := OptionT.mk (move (.deal b))
def deliver (e : Fin 2) (b : ℕ) : Play L (Rows L × Outputs × (Ix → Word) × (ℕ → Word)) := OptionT.mk (move (.deliver e b))
def accept (j b : ℕ) (list : Ix → High) (v : Fin 2 → Word) : Play L Unit :=
  OptionT.mk ((fun p : Prop => if p then some () else none) <$> move (.accept j b list v))
def start (j : ℕ) (t : Item) (msg : Bytes) : Play L (Piece → L.F) := OptionT.mk (move (.start j t msg))
def fix (j : ℕ) (t : Item) (told : Piece → L.F) : Play L ModPair := OptionT.mk (move (.fix j t told))
def spend (j : ℕ) (t : Item) : Play L (Vec 5 Fq × (Piece → Word) × (Piece → L.F)) := OptionT.mk (move (.spend j t))
/-- A release that answers. -/
def release (j : ℕ) (t : Item) (v : ModPair) : Play L (Piece → L.F × L.F) :=
  OptionT.mk (Option.join <$> (move (.release j t v) : Player L (Option (Option (Piece → L.F × L.F)))))
/-- The high bits that a signer forms from the entry `w` of its list and the seeds `R`. -/
def unmask (t : Item) (w : High) (R : Piece → L.F) : Play L High := do
  let η₀ ← hash (.eta t 0 (R 0)); let η₁ ← hash (.eta t 1 (R 1)); let η₂ ← hash (.eta t 2 (R 2))
  pure (w - (η₀ + η₁ + η₂ : High))

/-! ## No draws -/
/-- The program draws nothing. -/
class Sure {Q : Type} {R : Q → Type} (p : Prog Q R α) : Prop where out : NoDraw p
section Sure
variable {Q ι : Type} {R : Q → Type}
instance (a : α) : Sure (pure a : Prog Q R α) := ⟨trivial⟩
instance (x : Q) : Sure (call x : Prog Q R (R x)) := ⟨noDraw_call x⟩
instance (x : Move L) : Sure (α := no_index x.Reply) (move x) := ⟨noDraw_call x⟩
instance (x : Table L) : Sure (α := no_index x.Val) (ask x) := ⟨noDraw_call x⟩
instance (p : Prog Q R α) (f : α → Prog Q R β) [h : Sure p] [h' : ∀ a, Sure (f a)] : Sure (p >>= f) := ⟨noDraw_bind h.out fun a => (h' a).out⟩
instance (p : Prog Q R α) (f : α → β) [h : Sure p] : Sure (f <$> p) := ⟨noDraw_map f h.out⟩
instance (c : Prop) [Decidable c] (p p' : Prog Q R α) [h : Sure p] [h' : Sure p'] : Sure (if c then p else p') := ⟨noDraw_ite h.out h'.out⟩
instance (n : ℕ) (f : Fin n → Prog Q R α) [h : ∀ i, Sure (f i)] : Sure (each n f) := ⟨noDraw_each fun i => (h i).out⟩
instance (l : List ι) (f : ι → Prog Q R α) [h : ∀ i, Sure (f i)] : Sure (l.mapM f) := ⟨noDraw_mapM fun i => (h i).out⟩
instance (a : α) : Sure (pure a : OptionT (Prog Q R) α).run := ⟨trivial⟩
instance (p : Prog Q R (Option α)) [h : Sure p] : Sure (OptionT.mk p).run := h
instance (p : Prog Q R α) [h : Sure p] : Sure (OptionT.lift p).run := ⟨noDraw_bind h.out fun _ => trivial⟩
instance (p : OptionT (Prog Q R) α) (f : α → OptionT (Prog Q R) β) [h : Sure p.run] [h' : ∀ a, Sure (f a).run] : Sure (p >>= f).run :=
  ⟨noDraw_optionBind h.out fun a => (h' a).out⟩
instance (l : List ι) (f : ι → OptionT (Prog Q R) α) [h : ∀ i, Sure (f i).run] : Sure (l.mapM f).run := ⟨noDraw_optionMapM fun i => (h i).out⟩
instance (x : Move L) : Sure (α := no_index (Option x.Reply)) (OptionT.run (α := no_index x.Reply) (tell x)) := by unfold tell; infer_instance
instance (z : Hash L) : Sure (α := no_index (Option z.Val)) (OptionT.run (α := no_index z.Val) (hash z)) := by unfold hash; infer_instance
instance (b) : Sure (deal (L := L) b).run := ⟨noDraw_call _⟩
instance (e b) : Sure (deliver (L := L) e b).run := ⟨noDraw_call _⟩
instance (j b list v) : Sure (accept (L := L) j b list v).run := ⟨noDraw_map _ (noDraw_call _)⟩
instance (j t msg) : Sure (start (L := L) j t msg).run := ⟨noDraw_call _⟩
instance (j t told) : Sure (fix (L := L) j t told).run := ⟨noDraw_call _⟩
instance (j t) : Sure (spend (L := L) j t).run := ⟨noDraw_call _⟩
instance (j t v) : Sure (release (L := L) j t v).run := ⟨noDraw_map _ (noDraw_call _)⟩
instance (t w) (R : Piece → L.F) : Sure (unmask t w R).run := by unfold unmask; infer_instance
variable (Γ : Setting) (B : Book L)
instance (b) : Sure (seedsOf Γ ask B b) := by unfold seedsOf; dsimp only; infer_instance
instance {M : Type} [Zero M] (I) (f : Piece → Code L M) [∀ K, Sure (f K)] : Sure (onPieces I f) := by unfold onPieces; infer_instance
instance (I ν) : Sure (pointsOf Γ ask B I ν) := by unfold pointsOf; dsimp only; infer_instance
instance (I σ t j) : Sure (padShare (L := L) ask I σ t j) := by unfold padShare; infer_instance
instance (I g t) : Sure (partsOf Γ ask B I g t) := by
  unfold partsOf
  cases (B.pool t.1).form <;> dsimp only <;> infer_instance
instance {M : Type} (n) (z : M) (f : Ix → Code L M) [∀ K, Sure (f K)] : Sure (below n z f) := by unfold below; infer_instance
instance (H : Bytes → Out) (A s J X P mu) : Sure (settle (Q := Q) (R := R) (fun x => pure (H x)) A s J X P mu) := ⟨trivial⟩
instance (H a s t msg log) : Sure (gives Γ H a s B t msg log) := by unfold gives; dsimp only; infer_instance
theorem noDraw_parties (keep H pk a s piece) (x : Move L) (st : Book L × Log) : NoDraw (parties Γ keep H pk (real Γ H a s piece) x st) := by
  obtain ⟨B, log⟩ := st
  refine (?_ : Sure _).out
  cases x <;> simp only [parties, real, Source.hold] <;> try infer_instance
  rename_i j t told
  refine ⟨noDraw_ite (noDraw_bind Sure.out fun _ => noDraw_bind Sure.out fun _ => noDraw_bind Sure.out fun _ => noDraw_map _ ?_) trivial⟩
  refine noDraw_bind Sure.out fun _ => noDraw_bind Sure.out fun _ => ?_
  split <;> exact Sure.out
end Sure

/-! ## Runs on fixed functions -/
/-- The data of a run, with fixed functions `g` in place of the random ones. -/
structure Scene (L : Lock) where
  (Γ : Setting) (keep : Rule → Prop) (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (g : (z : Table L) → z.Val)
/-- The named batches. -/
abbrev Shelf (L : Lock) := List (ℕ × Batch L)
def batchAt (l : Shelf L) (b : ℕ) : Batch L := Book.batch { batches := l } b
def nonceAt (l : Shelf L) (t : Item) : Item := (batchAt l t.1).rq.plan.nonce t.1 t.2
theorem batch_eq (B : Book L) (b : ℕ) : B.batch b = batchAt B.batches b := rfl
theorem pool_eq (B : Book L) (b : ℕ) : B.pool b = (batchAt B.batches b).rq.pool := rfl
theorem plan_eq (B : Book L) (b : ℕ) : B.plan b = (batchAt B.batches b).rq.plan := rfl
theorem nonce_eq (B : Book L) (t : Item) : B.nonce t = nonceAt B.batches t := rfl
@[simp] theorem batchAt_cons (b : ℕ) (x : Batch L) (l : Shelf L) : batchAt ((b, x) :: l) b = x := by simp [batchAt, Book.batch]
theorem batchAt_ne {b b' : ℕ} (h : b' ≠ b) (x : Batch L) (l : Shelf L) : batchAt ((b, x) :: l) b' = batchAt l b' := by
  simp [batchAt, Book.batch, List.lookup_cons, beq_false_of_ne h]
namespace Scene
variable (c : Scene L)
def pk : Key := (c.a, image c.a.2 c.s)
def piece : Party → Vec 5 Fq := update 0 c.Γ.corrupt (modq c.s.1 - ∑ p ∈ univ.erase c.Γ.corrupt, (0 : Party → Vec 5 Fq) p)
def step (x : Move L) (st : Book L × Log) : x.Reply × Book L × Log := eval c.g (parties c.Γ c.keep c.H c.pk (real c.Γ c.H c.a c.s c.piece) x st)
/-- The result and the last state of a player. -/
def play (p : Play L α) (st : Book L × Log) : Option α × Book L × Log := go c.step p.run st
/-- The challenge on a message and high bits. -/
def chal (msg : Bytes) (w : High) : Chal := cOf c.H (muOf c.H c.pk msg) w
def seeds (l : Shelf L) (b : ℕ) : Seeds L := (eval c.g (seedsOf c.Γ ask { batches := l } b)).1
def short (l : Shelf L) (b : ℕ) : Piece → Short := (eval c.g (seedsOf c.Γ ask { batches := l } b)).2
def points (l : Shelf L) (ν : Item) : Piece → NoncePiece := eval c.g (pointsOf c.Γ ask { batches := l } univ ν)
def parts (l : Shelf L) (t : Item) : Parts := eval c.g (partsOf c.Γ ask { batches := l } univ gOf t)
def outputs (l : Shelf L) (b : ℕ) : Outputs :=
  (fun n => if n.val < (batchAt l b).rq.plan.fresh then gOf (c.points l (b, n)) else 0,
   fun t => if t.val < (batchAt l b).rq.plan.attempts.length then (c.parts l (b, t)).masked c.a.2 else 0)
def rows (l : Shelf L) (b : ℕ) (r : Role) : Rows L := rowsOf c.pk (batchAt l b).rq (c.seeds l b) (fun K => c.piece ((batchAt l b).rq.pool.roles (lacking K)))
  (fun t => if t.val < (batchAt l b).rq.plan.attempts.length then c.parts l (b, t) else {}) r
/-- `ψ_j` on attempt `t` under the challenge `ch`. -/
def share (l : Shelf L) (j : ℕ) (t : Item) (ch : Chal) : Vec 5 Fq := response (c.seeds l t.1) j (c.seeds l (nonceAt l t).1) (nonceAt l t).2 ch
/-- `V_j`, from the subkeys. -/
def pads (l : Shelf L) (j : ℕ) (t : Item) : Vec 6 Fq := ∑ K, c.g (.hash (.sub t K j ((c.seeds l t.1 K j).sub t.2)))
/-- The reply of step 2. -/
def second (l : Shelf L) (j : ℕ) (t : Item) (ch : Chal) : ModPair := match (batchAt l t.1).rq.pool.form with
  | .late => (0, 2 • c.a.2.app (c.share l j t ch) + c.pads l j t)
  | .bare => (0, (c.seeds l t.1).share j (·.low t.2) + 16 • c.a.2.app (scale ch ((c.seeds l t.1).share j (·.s))))
  | .seeds => 0
  | .early => (c.share l j t ch, 0)
/-- The reply of step 3. -/
def third (l : Shelf L) (j : ℕ) (t : Item) (ch : Chal) : Vec 5 Fq × (Piece → Word) × (Piece → L.F) := let form := (batchAt l t.1).rq.pool.form
  (c.share l j t ch, fun K => if form = .late then (c.seeds l t.1 K j).sub t.2 else 0, fun K => if form = .seeds then (c.seeds l t.1 K j).rv t.2 else 0)
/-- The reply of step 4 on the values `v`, for the record `r`. -/
def fourth (l : Shelf L) (j : ℕ) (t : Item) (r : Record L) (v : ModPair) : Piece → L.F × L.F := fun K =>
  locked (c.seeds l t.1) j (c.seeds l (nonceAt l t).1) t.2 (nonceAt l t).2 K
    (tagShare (c.seeds l t.1) j t.2 r.c K - toldShare (c.seeds l t.1) j v r.told (c.g (.hash (.view t r.msg r.told v))) K)

theorem eval_run (p : Key → Play L α) :
    eval c.g (run c.Γ c.keep c.H c.a c.s (fun pk => pure (0, pk)) fun pk => (p pk).run) = c.play (p c.pk) ({}, []) := by
  simp only [run, via_pure, pure_bind, eval_serve]
  rfl
end Scene
section Outcome
variable {Γ : Setting} {keep : Rule → Prop} {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {p : Key → Play L α}
/-- Each result of a run is the result on some fixed functions. -/
theorem of_mem_outcome [h : ∀ pk, Sure (p pk).run] {y} (hy : y ∈ (outcome Γ keep H a s p).support) :
    ∃ g, y = Scene.play ⟨Γ, keep, H, a, s, g⟩ (p (a, image a.2 s)) ({}, []) := by
  obtain ⟨g, rfl⟩ := exists_eval _ (by
    simp only [run, via_pure, pure_bind]
    exact noDraw_serve (h _).out (noDraw_parties _ _ _ _ _ _ _) _) hy
  exact ⟨g, Scene.eval_run ⟨Γ, keep, H, a, s, g⟩ p⟩
theorem mem_law (g : (z : Table L) → z.Val) (z : Table L) : g z ∈ z.law.support := by
  rcases z with (_ | _ | _ | _ | _ | _) | _ | _ <;> exact PMF.mem_support_uniformOfFintype _
/-- The result on any fixed functions occurs. -/
theorem mem_outcome (g) : Scene.play ⟨Γ, keep, H, a, s, g⟩ (p (a, image a.2 s)) ({}, []) ∈ (outcome Γ keep H a s p).support :=
  Scene.eval_run ⟨Γ, keep, H, a, s, g⟩ p ▸ eval_mem _ g (mem_law g) _
end Outcome

namespace Scene
variable (c : Scene L) (B : Book L) (log : Log)
theorem eval_ask (z : Table L) : eval c.g (ask z) = c.g z := rfl
theorem eval_seeds (b) : eval c.g (seedsOf c.Γ ask B b) = (c.seeds B.batches b, c.short B.batches b) := rfl
theorem eval_points (ν) : eval c.g (pointsOf c.Γ ask B univ ν) = c.points B.batches ν := rfl
theorem eval_parts (t) : eval c.g (partsOf c.Γ ask B univ gOf t) = c.parts B.batches t := rfl
theorem eval_padShare (I : Finset Piece) (σ : Seeds L) (t j) :
    eval c.g (padShare ask I σ t j) = ∑ K ∈ I, (c.g (.hash (.sub t K j ((σ K j).sub t.2))) : Vec 6 Fq) := by
  simp only [padShare, onPieces, eval_map, eval_each, eval_ite, eval_pure]
  exact (sum_ite_mem ..).trans (by rw [univ_inter]; rfl)
theorem eval_outputs (b) : eval c.g ((real c.Γ c.H c.a c.s c.piece).outputs B b log) = (c.outputs B.batches b, log) := by
  simp only [real, below, eval_bind, eval_each, eval_ite, eval_map, eval_pure, eval_points, eval_parts]
  rfl
theorem eval_rows (b r) : eval c.g ((real c.Γ c.H c.a c.s c.piece).rows B b r log) = (c.rows B.batches b r, log) := by
  simp only [real, below, eval_bind, eval_each, eval_ite, eval_map, eval_pure, eval_seeds, eval_parts]
  rfl
theorem seeds_eq (l : Shelf L) (b K j) : c.seeds l b K j = let x := batchAt l b
    if h : K = c.Γ.hidden x.rq.pool ∧ j ∈ x.rq.pool.signers ∧ j ∉ c.Γ.bad then (c.g (.hidden b x.rq.pool.signers)).1 ⟨j, h.2.1⟩ else x.streams K j := rfl
theorem short_eq (l : Shelf L) (b) : c.short l b = let x := batchAt l b
    update x.short (c.Γ.hidden x.rq.pool) (c.g (.hidden b x.rq.pool.signers)).2 := rfl
theorem points_eq (l : Shelf L) (ν K) : c.points l ν K = let S := (batchAt l ν.1).rq.pool.signers; let σ := c.seeds l ν.1
    point (σ.total S K (·.xi ν.2)) (c.g (.hash (.digit ν K (σ.total S K (·.ru ν.2))))) := by
  simp only [points, pointsOf, onPieces, eval_bind, eval_each, mem_univ, if_true, eval_map]
  rfl
theorem parts_eq (l : Shelf L) (t) : c.parts l t = let S := (batchAt l t.1).rq.pool.signers; let σ := c.seeds l t.1; let X := c.points l (nonceAt l t)
    ⟨X, gOf X, fun K => (c.g (.hash (.mask t K (σ.total S K (·.rm t.2)))), c.short l t.1 K t.2), fun K => c.g (.hash (.eta t K (σ.total S K (·.reta t.2)))),
      fun K => match (batchAt l t.1).rq.pool.form with
      | .late => ∑ j ∈ S, (c.g (.hash (.sub t K j ((σ K j).sub t.2))) : Vec 6 Fq)
      | .bare => σ.total S K (·.low t.2)
      | .seeds => c.g (.hash (.pad t K (σ.total S K (·.rv t.2))))
      | .early => c.g (.hash (.pad t K (σ.total S K (·.reta t.2))))⟩ := by
  simp only [parts, partsOf, onPieces, eval_bind, eval_each, mem_univ, if_true, eval_pure, eval_points, eval_seeds, pool_eq, nonce_eq]
  congr 1
  funext K
  split <;> simp only [*, eval_map, eval_mapM, eval_padShare, sum_singleton, eval_pure, sum_map_toList] <;> rfl
end Scene

end StagedHelpers.Witness

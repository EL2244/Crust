import Graupel.Flat.Proof.Locks.UnlockCount
/-! # Flat Graupel: shut attempts take uniform masks, by hybrids over their count -/
noncomputable section
namespace Graupel.Flat.Signer.Locks.Hybrid
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps Cover)
open Graupel.Proof.Hops.Keygen (leaves_mono leaves_fmap)
open scoped ENNReal

section Side
variable {Q Z β τ : Type} {R : Q → Type} {V : Z → Type}
theorem fixed_left (g : (z : Z ⊕ Empty) → Two V Nothing z) (p : Prog Z V β) :
    fixed g (p.via fun z => call (Sum.inl z)) = fixed (fun z => g (.inl z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
/-- An empty family of oracles may be dropped. -/
theorem lazy_left [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (e) {p : Prog (Z ⊕ Empty) (Two V Nothing) Bool}
    {p' : Prog Z V Bool} (h : ∀ g, fixed g p true = fixed (fun z => g (.inl z)) p' true) :
    lazy (laws ν e) p (fun _ => none) true = lazy ν p' (fun _ => none) true := by
  have : ∀ z, Countable (Two V Nothing z) := fun | .inl z => inferInstanceAs (Countable (V z)) | .inr e => e.elim
  rw [← Moment.tables.1 _ _ _ _ (Two V Nothing) ν (laws ν e) Sum.inl (fun _ => id) p' Sum.inl_injective fun _ => PMF.map_id _]
  exact lazy_same _ fun g => (h g).trans (congrArg (· true) (fixed_left g p').symm)
theorem fixed_kept (g : (z : Z ⊕ Empty) → Two V Nothing z) (h : (x : Q) → τ → Prog Empty Nothing (R x × τ)) (p : Prog Z V β)
    (u : τ) : fixed g ((p.via fun z => call (Sum.inr z)).serve (under V h) u) = (fixed (fun z => g (.inl z)) p).map (·, u) := by
  rw [Graupel.Proof.Sign.Boxed.serve_kept (r' := fun z => call (Sum.inl z)) (fun _ => rfl), fixed_map, fixed_left]
end Side

variable {C : Caps} (k : Holder)
theorem counted_cases (x t set n) : (∀ mask mask', (counted C k call mask).serve C k.pk x (t, set, n) =
    (counted C k call mask').serve C k.pk x (t, set, n)) ∨
    ∃ y μ d, x = .use (.close y) ∧ t.stage y.τ = .told μ d ∧ ¬ Released y d := by
  rcases x with z | x | x | ⟨τ, msg, W⟩ | ⟨τ, m⟩ | x
  iterate 5 exact .inl fun _ _ => by simp only [Code.serve, counted, late]
  by_cases h : ∃ μ d, t.stage x.τ = .told μ d
  swap; · exact .inl fun _ _ => by rw [serve_idle _ _ h, serve_idle _ _ h]
  obtain ⟨μ, d, h⟩ := h
  by_cases r : Released x d
  · exact .inl fun mask mask' => by
      simp only [serve_close _ _ h, counted, late]; rw [unlocked_free _ _ _ _ r (mask' n)]
  · exact .inr ⟨x, μ, d, rfl, h, r⟩
theorem counted_congr {mask mask' : ℕ → PMF (Masks C.bits)} {n} (e : mask n = mask' n) (x t set) :
    (counted C k call mask).serve C k.pk x (t, set, n) = (counted C k call mask').serve C k.pk x (t, set, n) := by
  obtain h | ⟨y, μ, d, rfl, h, -⟩ := counted_cases (C := C) k x t set n
  · exact h ..
  · simp only [serve_close _ _ h, counted, late, e]
variable (C) in
/-- Masks on a key of their own. -/
def ownMasks (M : ZMatrix) : PMF (Masks C.bits) := unlockKeys.bind (unlockMasks C.bits M)
/-- Uniform masks before number i, the law m at number i, and masks on keys after it. -/
def upTo (M : ZMatrix) (i : ℕ) (m : PMF (Masks C.bits)) (n : ℕ) : PMF (Masks C.bits) :=
  if n < i then unif _ else if n = i then m else ownMasks C M
variable (g : (z : Inner) → z.Ans) (B : Given → Prog (Call Inner (Fin 8)) InReply Output)
/-- The value of a run at a fixed table. -/
def value (mask : ℕ → PMF (Masks C.bits)) : ℝ≥0∞ :=
  val (fun x s => fixed g ((counted C k call mask).serve C k.pk x s))
    (fun o s => fixed g (forges k.pk (read call s.2.1) s.1.freed o) true) (B k.toGiven) (.start, fun _ => none, 0)
theorem value_once (i : ℕ) (m : PMF (Masks C.bits)) :
    avg m (fun b => value k g B (upTo k.zMatrix i (pure b))) = value k g B (upTo k.zMatrix i m) := by
  refine val_once (h := fun b x s => fixed g ((counted C k call (upTo k.zMatrix i (pure b))).serve C k.pk x s)) m
    (fun s => i < s.2.2) ?_ ?_ _ _
  · rintro b x ⟨t, set, n⟩ (j : i < n)
    refine ⟨congrArg _ (counted_congr k ?_ ..), support_leaves g (leaves_mono (counted_next k call _ x t set n) fun _ h => j.trans_le h.1)⟩
    simp only [upTo, if_neg j.ne']
  · rintro x ⟨t, set, n⟩ (j : ¬ i < n)
    by_cases e : n < i
    · exact .inl fun b => congrArg _ (counted_congr k (by simp only [upTo, if_pos e]) ..)
    obtain rfl : n = i := by omega
    obtain h | ⟨y, μ, d, rfl, h, r⟩ := counted_cases (C := C) k x t set n
    · exact .inl fun b => congrArg _ (h ..)
    simp only [serve_close _ _ h, counted, late, upTo, if_neg e, if_neg r, if_true]
    refine .inr ⟨?_, fun b => support_leaves g (leaves_fmap (leaves_fmap ?_))⟩
    · simp only [fixed_map, unlocked_bind _ m y d g r, PMF.map_bind]
    · rw [unlocked_state]; exact leaves_map _ fun _ => Nat.lt_succ_self n
/-- The run of the game with these masks. -/
def run (masks : Holder → ℕ → PMF (Masks C.bits)) : Prog Inner Inner.Ans Bool :=
  play ((fun k => (k.toGiven, k, Tries.start, fun _ => none, 0)) <$> sample holders)
    (hosting C (fun k => counted C k call (masks k)) (·.pk)) (fun o s => (counted C s.1 call (masks s.1)).forges s.1.pk o s.2) B
theorem run_value (masks : Holder → ℕ → PMF (Masks C.bits)) :
    fixed g (run B masks) true = avg holders fun k => value k g B (masks k) := by
  rw [run, Lock.fixed_play, fixed_map, fixed_drawn, Lock.avg_push]
  refine congrArg _ (funext fun k => Lock.val_proj (fun s => (k, s)) (fun o s => ?_) (fun x s => ?_) _ _)
  · simp only [Code.forges, counted, late]
  · exact fixed_map ..
/-- The law of the masks that the problem gives. -/
def given (real : Bool) (M : ZMatrix) : PMF (Masks C.bits) := if real then ownMasks C M else unif _
theorem holder_matrix {M k} (h : k ∈ (holder M).support) : k.zMatrix = M := by
  simp only [holder, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
  obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := h
  rfl
variable (C) in
/-- The solver's route to its private oracles. -/
abbrev side (z : Inner) : Prog (Unit ⊕ Inner) (Two (fun _ => ZMatrix × Masks C.bits) Inner.Ans) z.Ans := call (Sum.inr z)
section Solver
variable {τ : Type} (g : (z : Inner ⊕ Empty) → Two Inner.Ans Nothing z)
  (h : Unit → τ → Prog Empty Nothing ((ZMatrix × Masks C.bits) × τ)) (i : ℕ) (b : Masks C.bits) (u : τ)
theorem solver_step (x s) : fixed g (((unlocking C k (side C) i b).serve C k.pk x s).serve (under Inner.Ans h) u) =
    (fixed (fun z => g (.inl z)) ((counted C k call (upTo k.zMatrix i (pure b))).serve C k.pk x s)).map (·, u) := by
  rw [show unlocking C k (side C) i b = _ from (routed_counted k (side C) (upTo k.zMatrix i (pure b))).symm, serve_routed]
  exact fixed_kept ..
theorem solver_last (set l o) : fixed g ((forges k.pk (read (side C) set) l o).serve (under Inner.Ans h) u >>= fun r =>
    second (pure r.1)) = fixed (fun z => g (.inl z)) (forges k.pk (read call set) l o) := by
  rw [show read (side C) set = fun y => (read call set y).via (side C) from funext fun y => (read_via ..).symm, ← forges_via,
    fixed_bind, fixed_kept, PMF.bind_map]
  exact PMF.bind_pure _
end Solver
theorem solver_eq [NeZero C.tries] (real : Bool) : (unlockProblem C.bits real).chance ((toUnlock C).run B) =
    (avg (unif (Fin C.tries)) fun i => lazy Inner.dist (run B fun k => upTo k.zMatrix i (given (C := C) real k.zMatrix))
      (fun _ => none) true).toReal := by
  unfold unlockProblem oracleGame
  rw [comp_on, chance_on]
  refine congrArg _ ((lazy_left Inner.dist _ (p' := .draw (unif (Fin C.tries)) fun i =>
    run B fun k => upTo k.zMatrix i (given (C := C) real k.zMatrix)) fun g => ?_).trans (bind_true ..))
  let masks (M uk) : PMF (Masks C.bits) := if real then unlockMasks C.bits M uk else unif _
  let start (uk : UnlockKey) (k : Holder) (i : Fin C.tries) (b : Masks C.bits) :=
    (k.toGiven, ((k, i, b), (Tries.start : Tries PlainBlock Try), (fun _ => none : Cover), 0), uk, 0)
  have spread (F) : avg (unlockKeys.bind fun uk => (unif ZMatrix).bind fun M => (masks M uk).bind fun b =>
      (holder M).bind fun k => (unif (Fin C.tries)).map fun i => start uk k i b) F = avg unlockKeys fun uk =>
      avg (unif ZMatrix) fun M => avg (masks M uk) fun b => avg (holder M) fun k => avg (unif (Fin C.tries)) fun i =>
      F (start uk k i b) := by simp only [Lock.avg_then, Lock.avg_push]
  refine (Lock.fixed_play ..).trans ((congrArg (avg · _) ?_).trans ((spread _).trans ?_))
  · exact congrArg _ (funext fun uk => (PMF.bind_bind ..).trans (congrArg _ (funext fun M => PMF.bind_map ..)))
  refine Eq.trans (b := avg unlockKeys fun uk => avg (unif ZMatrix) fun M => avg (masks M uk) fun b => avg (holder M) fun k =>
    avg (unif (Fin C.tries)) fun i => value k (fun z => g (.inl z)) B (upTo k.zMatrix i (pure b)))
    (congrArg _ (funext fun uk => congrArg _ (funext fun M => congrArg _ (funext fun b => congrArg _ (funext fun k =>
    congrArg _ (funext fun i => ?_)))))) ?_
  · refine Lock.val_proj (fun s => (((k, i, b), s), uk, 0)) (fun o s => congrArg (· true) (solver_last ..)) (fun x s => ?_) _ _
    refine (fixed_map ..).trans ((congrArg _ ((congrArg _ (Graupel.Proof.Sign.Boxed.serve_map ..)).trans ((fixed_map ..).trans
      (congrArg _ (solver_step ..))))).trans ?_)
    rw [PMF.map_comp, PMF.map_comp]; rfl
  refine Eq.trans ?_ ((bind_true ..).trans (congrArg _ (funext fun i => run_value ..))).symm
  rw [Lock.avg_comm, Lock.avg_comm (unif (Fin C.tries)), holders, Lock.avg_then]
  refine congrArg _ (funext fun M => ?_)
  rw [← Lock.avg_then, Lock.avg_comm]
  refine Lock.avg_congr fun k hk => (Lock.avg_comm ..).trans (congrArg _ (funext fun i => ?_))
  rw [← value_once, holder_matrix hk]
  cases real
  · exact congrArg (avg · _) (PMF.bind_const ..)
  · rfl
variable (C) in
/-- The chance in the hybrid with uniform masks before number i. -/
def hybridAt (i : ℕ) : ℝ :=
  (lazy Inner.dist (run B fun k n => if n < i then unif _ else ownMasks C k.zMatrix) (fun _ => none) true).toReal
theorem solver_sum [NeZero C.tries] (real : Bool) : (unlockProblem C.bits real).chance ((toUnlock C).run B) =
    (∑ i ∈ Finset.range C.tries, hybridAt C B (i + (!real).toNat)) / C.tries := by
  have e (i : ℕ) (M) : upTo M i (given (C := C) real M) = fun n => if n < i + (!real).toNat then unif _ else ownMasks C M := by
    funext n
    cases real <;> simp only [upTo, given, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false, Bool.false_eq_true,
      if_true, if_false] <;> split_ifs <;> first | omega | with_reducible rfl
  rw [solver_eq, avg, tsum_fintype, ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ← Fin.sum_univ_eq_sum_range (fun i => hybridAt C B (i + (!real).toNat)), Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [e, hybridAt, ENNReal.toReal_mul, unif, PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  rw [div_eq_inv_mul]
end Graupel.Flat.Signer.Locks.Hybrid

namespace Graupel.Flat.Signer
open Common Common.Hop Locks.Hybrid
theorem unlock : Unlock := fun C _ B _ => by
  have first : hybridAt C B 0 = (lateGame C .ideal).chance B :=
    (chance_on ..).symm.trans (counted_drop _ (fun k => ownMasks C k.zMatrix) (fun _ n _ => if_neg n.not_lt_zero) B)
  have last : hybridAt C B C.tries = (lateGame C .hidden).chance B :=
    (chance_on ..).symm.trans (counted_drop _ (fun _ => unif _) (fun _ _ h => if_pos h) B)
  have a : (unlockProblem C.bits true).chance (fun _ => (toUnlock C).run B ()) = _ := solver_sum B true
  have b : (unlockProblem C.bits false).chance (fun _ => (toUnlock C).run B ()) = _ := solver_sum B false
  have pos : (0 : ℝ) < C.tries := Nat.cast_pos.2 (NeZero.pos _)
  have sum := Finset.sum_range_sub' (hybridAt C B) C.tries
  rw [advantage, a, b, ← first, ← last, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos pos, mul_div_cancel₀ _ pos.ne']
  simp only [Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false, add_zero, sum]
  linarith [le_abs_self (hybridAt C B 0 - hybridAt C B C.tries)]
end Graupel.Flat.Signer

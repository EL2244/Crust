import Graupel.Flat.Tamper.Proof.Locks
/-! # Flat Graupel after a change: shut attempts take uniform masks, by hybrids over their count -/
noncomputable section
namespace Graupel.Flat.Tamper
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps Cover)
open Graupel.Proof.Hops.Keygen (leaves_mono leaves_fmap)
open Graupel.Tamper (Named any lastL upto upto_avg val_early fixed_lost)
open Graupel.IdealKeygen (hostD box_late)
open Graupel.Flat.Signer hiding drawn Named Rows Blocks Last Keyed Fresh Locks Unlock False Early Rejects Ending Few
open Graupel.Flat.Signer.Locks Graupel.Flat.Signer.Locks.Hybrid
open Locking (law take tried_eq draw_drop)
open scoped ENNReal
namespace Unlocking

/-- At a fixed table, the run is the mean value of the rest after the change. -/
theorem val_drawn {Q α D Z σ β : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z) {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {l : α → σ → Prog Z V Bool} {o no} {μ : D → σ → PMF β} {put : D → β → σ → σ} {a : (x : Q) → R x} {s : σ}
    (ora : ∀ x, o x → fixed g (h x s) = .pure (a x, s)) (rest : ∀ x, ¬ o x → a x = no x) (p) :
    val (fun x s => fixed g (hostD h o no μ put x s)) (fun b s => fixed g (lastL l b s) true) p (none, s) =
      upto a (fun d q => avg (μ d s) fun b => val (fun x s => fixed g (h x s)) (fun b s => fixed g (l b s) true) q (put d b s)) p := by
  let M := Proof.Up.Fix.on (I := Empty ⊕ Unit) g (pure (.inr (), s)) h l
  refine Eq.trans (congrArg₂ (val · · p (none, s)) (funext₂ fun x s => ?_) (funext₂ fun a s => ?_))
    ((val_early M o no (fun d s => (μ d s).map fun b => (true, put d b s)) ora rest p).trans
      (congrArg (upto a · p) (funext₂ fun d q => Lock.avg_push ..)))
  · rcases x with x | d <;> simp only [hostD] <;> split_ifs
    exacts [fixed_map .., rfl, rfl, (fixed_map ..).trans ((congrArg _ (fixed_drawn ..)).trans (by rw [PMF.map_comp]; rfl))]
  · obtain ⟨_ | _ | _, s⟩ := s
    · exact PMF.pure_apply_of_ne _ _ nofun
    · exact fixed_lost ..
    · exact congrArg (fixed g · true) (id_map _)

variable {C : Caps} (k : Holder) (g : (z : Inner) → z.Ans) (B : Below)
/-- The replies before the change. -/
def heard : (x : Signer.Call Inner (Fin 8)) → InReply x | .ora z => g z | x => any x
theorem heard_rest (x) (h : ¬ x.isOra) : heard g x = any x := by cases x <;> first | rfl | exact (h rfl).elim
theorem fixed_reading (z) : fixed g (reading call z fun _ => none) = .pure (g z) := by rcases z with (_ | _) | _ <;> rfl
/-- The value of a run at a fixed table, with the masks that the moved holder takes. -/
def worth (masks : Holder → ℕ → PMF (Masks C.bits)) : ℝ≥0∞ :=
  upto (heard g) (fun d q => avg (d.move k) fun k' => value k' g (fun _ => q) (masks k')) (B k.toGiven)
theorem worth_once (real : Bool) (i : ℕ) :
    avg (given (C := C) real k.zMatrix) (fun b => worth k g B fun k' => upTo k'.zMatrix i (pure b)) =
      worth (C := C) k g B fun k' => upTo k'.zMatrix i (given real k'.zMatrix) := by
  refine (upto_avg ..).trans (congrArg (upto _ · _) (funext₂ fun d q => (Lock.avg_comm ..).trans ?_))
  rw [Turn.move, Lock.avg_push, Lock.avg_push]
  exact congrArg _ (funext fun _ => value_once ..)
/-- The run of the game with these masks. -/
def run (masks : Holder → ℕ → PMF (Masks C.bits)) : Prog Inner Inner.Ans Bool :=
  play ((fun y => (y.1, none, y.2)) <$> (fun k => (k.toGiven, k, Tries.start, fun _ => none, 0)) <$> sample Signer.holders)
    (hostD (Signer.hosting C (fun k => Hybrid.counted C k call (masks k)) (·.pk)) Signer.Call.isOra any law take)
    (lastL fun o s => (Hybrid.counted C s.1 call (masks s.1)).forges s.1.pk o s.2) B
theorem run_value (masks : Holder → ℕ → PMF (Masks C.bits)) :
    fixed g (run B masks) true = avg Signer.holders fun k => worth k g B masks := by
  rw [run, Lock.fixed_play, fixed_map, fixed_map, fixed_drawn, Lock.avg_push, Lock.avg_push]
  refine congrArg _ (funext fun k => (val_drawn g (a := heard g) (fun x hx => ?_) (heard_rest g) _).trans
    (congrArg (upto _ · _) (funext₂ fun d q => congrArg _ (funext fun k' =>
      Lock.val_proj (fun s => (k', s)) (fun o s => ?_) (fun x s => fixed_map ..) _ _))))
  · rcases x with z | _ | _ <;> try cases hx
    simp only [Signer.hosting, serve_ora, Hybrid.counted, late, fixed_map, fixed_reading, PMF.pure_map]; rfl
  · simp only [Code.forges, Hybrid.counted, late]
theorem solver_eq [NeZero C.tries] (real : Bool) : (unlockProblem C.bits real).chance ((toUnlock C).run B) =
    (avg (unif (Fin C.tries)) fun i => lazy Inner.dist (run B fun k => upTo k.zMatrix i (given (C := C) real k.zMatrix))
      (fun _ => none) true).toReal := by
  unfold unlockProblem oracleGame
  refine (box_late (Signer.toUnlock C) (fun (d : Turn) s => d.move s.1.1) fun _ b s => ((b, s.1.2), s.2)).trans ((chance_on ..).trans ?_)
  refine congrArg _ ((lazy_left Inner.dist _ (p' := .draw (unif (Fin C.tries)) fun i =>
    run B fun k => upTo k.zMatrix i (given (C := C) real k.zMatrix)) fun g => ?_).trans (bind_true ..))
  let masks (M uk) : PMF (Masks C.bits) := if real then unlockMasks C.bits M uk else unif _
  let start (uk : UnlockKey) (k : Holder) (i : Fin C.tries) (b : Masks C.bits) :=
    (k.toGiven, ((k, i, b), (Tries.start : Tries PlainBlock Try), (fun _ => none : Cover), 0), uk, 0)
  have spread (F) : avg (unlockKeys.bind fun uk => (unif ZMatrix).bind fun M => (masks M uk).bind fun b =>
      (holder M).bind fun k => (unif (Fin C.tries)).map fun i => start uk k i b) F = avg unlockKeys fun uk =>
      avg (unif ZMatrix) fun M => avg (masks M uk) fun b => avg (holder M) fun k => avg (unif (Fin C.tries)) fun i =>
      F (start uk k i b) := by simp only [Lock.avg_then, Lock.avg_push]
  refine (Lock.fixed_play ..).trans ((congrArg (avg · _) (fixed_map ..)).trans ((Lock.avg_push ..).trans
    ((congrArg (avg · _) ?_).trans ((spread _).trans ?_))))
  · exact congrArg _ (funext fun uk => (PMF.bind_bind ..).trans (congrArg _ (funext fun M => PMF.bind_map ..)))
  have step (k' : Holder) (i : Fin C.tries) (b uk x s) : fixed g (Law.nest (Signer.toUnlock C).host (under Inner.Ans fun x (s : UnlockKey × ℕ) =>
      if s.2 = 0 then pure (Classical.arbitrary _, s) else (·, s.1, s.2 - 1) <$> sample ((unif ZMatrix).bind fun M =>
        (if real then unlockMasks C.bits M s.1 else unif _).map (M, ·))) x (((k', i, b), s), uk, 0)) =
      (fixed (fun z => g (.inl z)) ((Hybrid.counted C k' call (upTo k'.zMatrix i (pure b))).serve C k'.pk x s)).map
        fun r => (r.1, ((k', i, b), r.2), uk, 0) := by
    refine (fixed_map ..).trans ((congrArg _ ((congrArg _ (Graupel.Proof.Sign.Boxed.serve_map ..)).trans ((fixed_map ..).trans
      (congrArg _ (solver_step ..))))).trans ?_)
    rw [PMF.map_comp, PMF.map_comp]; rfl
  refine Eq.trans (b := avg unlockKeys fun uk => avg (unif ZMatrix) fun M => avg (masks M uk) fun b => avg (holder M) fun k =>
    avg (unif (Fin C.tries)) fun i => worth k (fun z => g (.inl z)) B fun k' => upTo k'.zMatrix i (pure b))
    (congrArg _ (funext fun uk => congrArg _ (funext fun M => congrArg _ (funext fun b => congrArg _ (funext fun k =>
    congrArg _ (funext fun i => ?_)))))) ?_
  · refine (val_drawn g (a := heard fun z => g (.inl z)) (fun x hx => (step ..).trans ?_) (heard_rest _) _).trans
      (congrArg (upto _ · _) (funext₂ fun d q => congrArg _ (funext fun k' => Lock.val_proj (fun s => (((k', i, b), s), uk, 0))
        (fun o s => congrArg (· true) (solver_last ..)) (step k' i b uk) _ _)))
    rcases x with z | _ | _ <;> try cases hx
    simp only [serve_ora, Hybrid.counted, late, fixed_map, fixed_reading, PMF.pure_map]; rfl
  refine Eq.trans ?_ ((bind_true ..).trans (congrArg _ (funext fun i => run_value ..))).symm
  rw [Lock.avg_comm, Lock.avg_comm (unif (Fin C.tries)), Signer.holders, Lock.avg_then]
  refine congrArg _ (funext fun M => ?_)
  rw [← Lock.avg_then, Lock.avg_comm]
  refine Lock.avg_congr fun k hk => (Lock.avg_comm ..).trans (congrArg _ (funext fun i => ?_))
  rw [← worth_once, holder_matrix hk]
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
    cases real <;> simp only [upTo, Hybrid.given, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false, Bool.false_eq_true,
      if_true, if_false] <;> split_ifs <;> first | omega | with_reducible rfl
  rw [solver_eq, avg, tsum_fintype, ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ← Fin.sum_univ_eq_sum_range (fun i => hybridAt C B (i + (!real).toNat)), Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [e, hybridAt, ENNReal.toReal_mul, unif, PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  rw [div_eq_inv_mul]
/-- The count may be dropped where all numbers below the cap take one law of masks. -/
theorem counted_drop (masks : Holder → ℕ → PMF (Masks C.bits)) (shut : Holder → PMF (Masks C.bits))
    (e : ∀ k n, n < C.tries → masks k n = shut k) : (lazy Inner.dist (run B masks) (fun _ => none) true).toReal =
    (tried C (fun k => late C k call (Signer.drawn k call) (fun set => repicked k (read call set)) (unlocked C k.zMatrix (shut k)))
      (fun _ => none, ())).chance B := by
  rw [tried_eq, run, ← chance_on]
  refine draw_drop (ν := Inner.dist) (μ' := law) (put' := take) (fun s : Holder × Tries PlainBlock Try × Cover × ℕ => (s.1, s.2.1, s.2.2.1, ()))
    (fun s => Tight C s.2.1 s.2.2.2) (fun g => ?_) (fun g => ?_) (fun g x s j => ⟨?_, ?_⟩) (fun g o s _ => ?_)
    (fun _ _ j => ⟨rfl, fun _ => j⟩) B
  · simp only [fixed_map, PMF.map_comp]; rfl
  · exact support_leaves g fun _ => ⟨by simp [Tries.start, count_start live_new], Nat.zero_le _⟩
  · obtain ⟨k, t, set, n⟩ := s
    rw [← fixed_map]
    refine congrArg _ ?_
    rcases x with z | x | x | ⟨τ, msg, W⟩ | ⟨τ, m⟩ | x
    · simp only [Signer.hosting, serve_ora, Hybrid.counted, late, Functor.map_map]
    · simp only [Signer.hosting, serve_more, Hybrid.counted, late, fresh, Functor.map_map]
      split <;> rfl
    · by_cases h : ∃ b, Room C t x b
      · obtain ⟨b, h⟩ := h; simp only [Signer.hosting, serve_fix _ _ h, Functor.map_map]; rfl
      · simp only [Signer.hosting, serve_full _ _ h]; rfl
    · by_cases h : ∃ d, t.stage τ = .fixed d
      · obtain ⟨d, h⟩ := h; simp only [Signer.hosting, serve_opens _ _ h, Hybrid.counted, late, Functor.map_map, _root_.map_bind]
      · simp only [Signer.hosting, serve_unfixed _ _ h]; rfl
    · by_cases h : ∃ μ d, t.stage τ = .opened μ d ∧ m.Formed
      · obtain ⟨μ, d, h, f⟩ := h; simp only [Signer.hosting, serve_tell _ _ h f, Functor.map_map]; rfl
      · simp only [Signer.hosting, serve_untold _ _ h]; rfl
    · by_cases h : ∃ μ d, t.stage x.τ = .told μ d
      · obtain ⟨μ, d, h⟩ := h
        simp only [Signer.hosting, serve_close _ _ h, Hybrid.counted, late, e k n (tight_room j h), Functor.map_map]
        rw [unlocked_state, Functor.map_map]
      · simp only [Signer.hosting, serve_idle _ _ h]; rfl
  · exact support_leaves g (leaves_fmap (leaves_mono (counted_next s.1 call (masks s.1) x s.2.1 s.2.2.1 s.2.2.2) fun _ h => h.2 j))
  · simp only [Code.forges, Hybrid.counted, late]
end Unlocking
theorem unlock_holds : Unlock := fun C _ B _ => by
  have first : Unlocking.hybridAt C B 0 = (lateGame C .ideal).chance B :=
    Unlocking.counted_drop B _ (fun k => ownMasks C k.zMatrix) fun _ n _ => if_neg n.not_lt_zero
  have last : Unlocking.hybridAt C B C.tries = (lateGame C .hidden).chance B :=
    Unlocking.counted_drop B _ (fun _ => unif _) fun _ _ h => if_pos h
  have a : (unlockProblem C.bits true).chance (fun _ => (toUnlock C).run B ()) = _ := Unlocking.solver_sum B true
  have b : (unlockProblem C.bits false).chance (fun _ => (toUnlock C).run B ()) = _ := Unlocking.solver_sum B false
  have pos : (0 : ℝ) < C.tries := Nat.cast_pos.2 (NeZero.pos _)
  have sum := Finset.sum_range_sub' (Unlocking.hybridAt C B) C.tries
  rw [advantage, a, b, ← first, ← last, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos pos, mul_div_cancel₀ _ pos.ne']
  simp only [Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false, add_zero, sum]
  linarith [le_abs_self (Unlocking.hybridAt C B 0 - Unlocking.hybridAt C B C.tries)]
end Graupel.Flat.Tamper

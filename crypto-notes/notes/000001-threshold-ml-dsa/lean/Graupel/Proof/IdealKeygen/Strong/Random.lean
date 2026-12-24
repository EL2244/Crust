import Graupel.Proof.IdealKeygen.Strong.Main
import Graupel.Statement.IdealKeygen.Strong.Random
open Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # Graupel after the ideal key generation: the strong form by points with random functions, proved -/
noncomputable section
namespace Graupel.IdealKeygen.Strong.Functions
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Game Gains Sends)
open Graupel.Out
open Graupel.Proof.Text (serve_kept lazy_of_fixed)
open Graupel.Release.Marks (Mark beyondGoal)
open Graupel.Tamper (mm mb bm)
open Graupel.Tamper.Strong.Front (Fits success_eq opening_at)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α β : Type}

theorem served (p : Prog Oracle Oracle.Ans β) (U) :
    (p.via fun z => call (R := Two PrfCall.Ans Oracle.Ans) (Sum.inr z)).serve functions U = (·, U) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
/-- Random functions as oracles, or drawn at first use and kept. -/
theorem chance_eq (P : Prog (PrfCall ⊕ Oracle) (Two PrfCall.Ans Oracle.Ans) Bool) :
    (prf F false).chance (fun _ => aside Oracle.dist P) =
      (lazy Oracle.dist (Prod.fst <$> P.serve functions fun _ => none) (fun _ => none) true).toReal := by
  let swap : (y : PrfCall ⊕ Oracle) → Prog Cell Cell.Ans (Two PrfCall.Ans Oracle.Ans y) := fun
    | .inl c => id <$> call (R := Cell.Ans) (Sum.inr c) | .inr z => id <$> call (R := Cell.Ans) (Sum.inl z)
  have e : P.serve functions (fun _ => none) = (P.via swap).serve (keeps fun c : PrfCall => c.2.dist) fun _ => none := by
    rw [Common.serve_via]
    refine congrArg (P.serve · _) (funext fun y => funext fun U => ?_)
    rcases y with c | z
    · exact (bind_pure _).symm
    · rfl
  refine (chance_on ..).trans (congrArg (fun p : PMF Bool => (p true).toReal) ?_)
  rw [e]
  rw [Hop.play, Text.pure_then, serve_kept (r := call) fun _ => rfl, Common.via_self, Text.map_then, bind_pure, lazy_side]
  erw [lazy_side]
  refine Eq.trans (Eq.symm (Moment.tables.1 _ _ _ (Two PrfCall.Ans Oracle.Ans) Cell.Ans _ Cell.dist Sum.swap
    (fun | .inl _ => id | .inr _ => id) _ Sum.swap_leftInverse.injective (by rintro (c | z) <;> exact PMF.map_id _))) ?_
  congr 1
  · funext y; cases y <;> rfl
  · refine congrArg P.via (funext fun y => ?_); cases y <;> rfl
/-- The reduction to the PRF, with any last step. -/
def shape (l : Forgery types → Keys × Conf F T N × Unit → List Graupel.Release.Entry →
    Prog (PrfCall ⊕ Oracle) (Two PrfCall.Ans Oracle.Ans) Bool) := let P := Graupel.toPrf F T N .opened C
  let L := Tamper.late (Graupel.Release.recorded (Tamper.keeping F T N C P.ν (fun z => call (Sum.inr z)) () P.host P.last) []
      (fun x s r l => Tamper.Release.entries F T N Tamper.Release.Opens s.1 s.2.1 x r.1 ++ l) l) Move.isOracle (Tamper.refusal F T N) false
    fun (d : Tamper.Change) s => pure (decide (Tamper.Short (d.moved s.1.1)), (s.1.1, d.config F T N C s.1.1 s.1.2.1, ()), s.2)
  drawn L (onBelow Move.isOracle) (refusal F T N) (fun i => (fun y => (hide y.1, (), y.2)) <$> L.first i) fun (c : Choice) _ s =>
    (fun κ => (bodies κ, s.1, (κ, fillConfig F T N (bodies κ) s.2.1.2.1, s.2.1.2.2), s.2.2)) <$> sample (c.draw s.2.1.1)
theorem host_shape (l x s) : (shape F T N C l).host x s = (toPrf F T N C).host x s := by
  obtain ⟨_ | _, _ | _, _⟩ := s <;> rcases x with ((_ | _ | _ | _) | d) | c <;> rfl
/-- The run with random functions is the run of the reduction to the PRF. -/
theorem success_random (l) (win : List Mark → Goal (scheme F T N) α) (B : Given E → Prog (Call F T N) (Reply F T N) α) :
    (randomly F T N C).success C win B = (prf F false).chance fun _ => aside Oracle.dist ((shape F T N C l).first () >>= fun y =>
      (B y.1).serve (shape F T N C l).host y.2 >>= fun r => r.2.2.1.elim (pure false) fun b => (fun y => if b then y else false) <$>
        (fun v : Prop => decide v) <$> (win (Tamper.Strong.blank r.2.2.2.2) r.1 r.2.2.2.1.2.1).via fun z => call (Sum.inr z)) := by
  let G := randomly F T N C
  let last (r : α × G.σ) : Prog Oracle Oracle.Ans Bool := r.2.1.2.1.elim (pure false) fun b => (fun y => if b then y else false) <$>
    (fun v : Prop => decide v) <$> win (Tamper.Strong.blank r.2.1.2.2.2) r.1 r.2.1.2.2.1.2.1
  have first (U) : ((shape F T N C l).first ()).serve functions U =
      (fun y => (((G.start y).1, (G.start y).2.1), U)) <$> Tamper.opening F T N C := by
    refine (congrArg (Prog.serve functions · U) (show _ = (fun y => ((G.start y).1, (G.start y).2.1)) <$>
      (Tamper.opening F T N C).via fun z => call (Sum.inr z) from (mm ..).trans ((mm ..).trans ((mm ..).trans (mm ..))))).trans ?_
    exact (Common.serve_map ..).trans ((congrArg _ (served ..)).trans (mm ..))
  have same (g) (r : α × G.σ) : fixed g (Tamper.Strong.Front.verdict G win r) true = fixed g (last r) true := by
    obtain ⟨a, ⟨u, _ | _ | _, s⟩, U⟩ := r
    all_goals simp [Tamper.Strong.Front.verdict, last, G, randomly]
    exact (PMF.pure_apply_of_ne _ _ (by decide)).symm
  rw [chance_eq, success_eq]
  have e : Prod.fst <$> Prog.serve functions ((shape F T N C l).first () >>= fun y => (B y.1).serve (shape F T N C l).host y.2 >>= fun r =>
      r.2.2.1.elim (pure false) fun b => (fun y => if b then y else false) <$> (fun v : Prop => decide v) <$>
        (win (Tamper.Strong.blank r.2.2.2.2) r.1 r.2.2.2.1.2.1).via fun z => call (Sum.inr z)) (fun _ => none) =
      Tamper.Strong.Front.whole C G B fun _ => last := by
    refine (congrArg _ ((Law.serve_bind ((shape F T N C l).first ()) _ _).trans (congrArg (Prog.bind · _) (first _)))).trans ?_
    refine (congrArg _ (bm ..)).trans ((mb ..).trans ((congrArg (· >>= _) (opening_at C)).trans ((LawfulMonad.bind_assoc ..).trans ?_)))
    refine bind_congr fun ρ => bind_congr fun d => ?_
    refine (congrArg _ ((Law.serve_bind ((B (G.start d).1).serve (shape F T N C l).host (G.start d).2.1) _ _).trans
      (congrArg (Prog.bind · _) (Common.serve_serve_pair ..)))).trans ((congrArg _ (bm ..)).trans ((mb ..).trans ?_))
    refine (congrArg (fun H => Prog.bind (Prog.serve H (B (G.start d).1) (G.start d).2) _) (show _ = G.answer from funext₂ fun x u =>
      congrArg (fun p => _ <$> Prog.serve functions p u.2) (host_shape F T N C l x u.1))).trans ?_
    refine congrArg (Prog.bind (Tamper.Strong.Front.played G B d)) (funext fun r => ?_)
    obtain ⟨a, ⟨u, _ | b, s⟩, U⟩ := r
    · rfl
    · exact (congrArg _ ((Common.serve_map ..).trans (congrArg _ ((Common.serve_map ..).trans (congrArg _ (served ..)))))).trans
        ((mm ..).trans ((mm ..).trans ((mm ..).trans (mm (fun y => if b then y else false) (fun v : Prop => decide v) _).symm)))
  rw [e]
  have le {l l'} (h : ∀ g r, fixed g (l r) true ≤ fixed g (l' r) true) : lazy Oracle.dist (Tamper.Strong.Front.whole C G B fun _ => l) (fun _ => none) true ≤
      lazy Oracle.dist (Tamper.Strong.Front.whole C G B fun _ => l') (fun _ => none) true := lazy_of_fixed _ fun g => by
    rw [Tamper.Strong.Front.fixed_whole, Tamper.Strong.Front.fixed_whole]
    exact avg_le_avg fun _ _ => avg_le_avg fun _ _ => avg_le_avg fun r _ => h g r
  exact congrArg _ (le_antisymm (le fun g r => (same g r).le) (le fun g r => (same g r).ge))
theorem answer_oracle (z s) : (randomly F T N C).answer (.inl (.inl (.oracle z))) s = (·, s) <$> call z := by
  obtain ⟨⟨_ | _, _ | _, _⟩, _⟩ := s <;> rfl
theorem leaves_ite' {Q : Type} {R : Q → Type} {P : β → Prop} {c : Prop} [Decidable c] {p q : Prog Q R β} (a : Leaves P p)
    (b : Leaves P q) : Leaves P (if c then p else q) := by split_ifs <;> assumption
theorem fits : Fits (randomly F T N C) (Strong.hash F T N) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun y s => by obtain ⟨⟨_ | _, _ | _, _⟩, _⟩ := s <;> rfl, fun g pk x s h r hr => ?_⟩
  have through {β' : Type} {P : β' → Prop} (p : Prog (PrfCall ⊕ Oracle) (Two PrfCall.Ans Oracle.Ans) β') (hp : Leaves P p) (U) :
      Leaves (fun r => P r.1) (p.serve functions U) := by
    induction p generalizing U with
    | ret a => exact hp
    | draw q k ih => exact fun b => ih b (hp b) U
    | ask y k ih => exact leaves_bind (leaves_true _) fun r _ => ih r.1 (hp r.1) r.2
  have host : Leaves (fun r => Tamper.Strong.Front.Kept pk r.2.2.2.1.2.1) ((toPrf F T N C).host x s.1) := by
    obtain ⟨⟨u, b, ⟨κ, w, _⟩, l⟩, U⟩ := s
    rcases x with (x | d) | c
    · refine leaves_ite' (Text.leaves_then (P := fun r : _ × (Tamper.Strong.toPrf F T N C).σ => Tamper.Strong.Front.Kept pk r.2.2.1.2.1)
        (leaves_ite' ?_ h) fun _ => id) h
      refine Text.leaves_then (P := fun r : _ × (Keys × Conf F T N × Unit) × List _ => Tamper.Strong.Front.Kept pk r.2.1.2.1)
        (Text.leaves_then (P := fun r : _ × Keys × Conf F T N × Unit => Tamper.Strong.Front.Kept pk r.2.2.1)
          (Text.leaves_then (P := fun r : _ × Conf F T N × Unit => Tamper.Strong.Front.Kept pk r.2.1) ?_ fun _ => id) fun _ => id)
        fun _ => id
      rcases x with z | ⟨i, k, x⟩ | i | ⟨_, x⟩
      · exact fun _ => h
      · dsimp only [Graupel.toPrf]
        rw [hosting_step]; split_ifs
        · refine leaves_map _ fun y => ⟨h.1, rfl, fun _ _ _ _ _ m => ?_⟩
          rcases List.mem_cons.1 m with e | m
          exacts [by cases e; rfl, h.2.2 _ _ _ _ _ m]
        · exact h
      · exact h
      · exact x.elim
    · exact leaves_ite' (Text.leaves_then (P := fun r : _ × (Tamper.Strong.toPrf F T N C).σ => Tamper.Strong.Front.Kept pk r.2.2.1.2.1)
        (leaves_ite' h ⟨h.1, rfl, h.2.2⟩) fun _ => id) h
    · cases u
      exacts [h, fun _ => ⟨h.1, rfl, h.2.2⟩]
  exact leaves_fixed g (P := fun r : _ × (randomly F T N C).σ => Tamper.Strong.Front.Kept pk ((randomly F T N C).config r.2))
    (Text.leaves_then (through _ host s.2) fun _ => id) r hr
end Graupel.IdealKeygen.Strong.Functions
namespace Graupel.IdealKeygen.Strong
open Common Common.Threshold Functions Graupel.Proof.Commit Graupel.Proof.Two Graupel.Proof.Two.Whole
open Common (Game Gains Sends)
set_option exponentiation.threshold 600 in
theorem random : Random := fun E F T N C ε A qH M n tn most few pos right b => by
  intro S B
  have one := single F T N
  have sends : Sends (isOracle F T N) A M := fun x => (b x).2.1
  have gains := Tamper.Strong.Front.counted_sorted n one sends fun x => (b x).1
  have first : (randomly F T N C).success C (Graupel.Release.Marks.beyondGoal F T N) B ≤
      collision F ((toCollision F T N C).run B ()) + 1 / 2 ^ 257 + Game.chance (ideal F T N C false) B := by
    have e : _ = (prf F false).chance fun _ => (toPrf F T N C).run B () := success_random F T N C
      (fun f s l => (Graupel.Release.Marks.toPrf F T N C).last f (s.2, Tamper.Strong.blank l)) _ B
    have random := Top.prf_false F T N C B
    have hash := Top.hashes F T N C B
    have coins := Top.coins_le F T N C B
    have last := Top.checked_le F T N C B
    generalize (1 / 2 ^ 257 : ℝ) = u at coins ⊢
    linarith
  have main := le_gained hops F T N C B tn most few pos right gains ((Proof.Commit.parted _ _ _ _ _).1 _ _ gains)
    (Tamper.Strong.Front.sends_sorted n one sends)
    (fun _ _ _ _ _ => by simp only [Gains.counted]; refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> positivity)
    (fun k m => ⟨le_rfl, by
      have := pairs_nonneg (k * (qH + 11 * n) + m); push_cast at this; simp only [Gains.counted]; push_cast; positivity⟩)
    (Tamper.Strong.Front.packed_light n _) (hops.sounds E F T N C n A) first
  obtain ⟨-, r, l, s, c, -⟩ := signs F T N C B
  exact ⟨Tamper.Strong.Front.asks_course C n _ _, (Tamper.Strong.Front.split_le C n (Functions.fits F T N C) A fun x => (b x).2.2).trans
    (add_le_add_right (OneMore.classical_fold (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _))
      ENNReal.toReal_nonneg most pos r l s c (Graupel.Release.Marks.counted_beside _ M) main) _)⟩
end Graupel.IdealKeygen.Strong

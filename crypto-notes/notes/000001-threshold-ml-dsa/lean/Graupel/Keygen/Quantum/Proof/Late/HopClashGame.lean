import Graupel.Keygen.Quantum.Proof.Late.HopPlan
import Graupel.Keygen.Links.Proof.Opens
/-! # The game that lists the points of corrupt openings, and its ties at fixed tables -/
noncomputable section
namespace Graupel.Keygen.Quantum.Late.Clash
open Classical Finset Function Common Common.Threshold Whole Links
open Common.Channels (win)
open Links.Counts (serve_below below_atop)
open scoped ENNReal

section
variable {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type}
theorem lazy_decide (ν : (z : Z) → PMF (V z)) (p : Prog Z V Prop) :
    (lazy ν ((decide ·) <$> p) (fun _ => none) true).toReal = (Env.random ν).Pr p := by
  rw [← Env.law_random, Env.law_map, PMF.map_apply, tsum_eq_single True fun P hP => by simpa using fun h => absurd (eq_true h) hP]
  simp [Env.Pr]
theorem serve_each {h : (x : Q) → σ → Prog Z V (R x × σ)} {s : σ} {n : ℕ} {f : Fin n → Prog Q R α} {f' : Fin n → Prog Z V α}
    (e : ∀ i, (f i).serve h s = (·, s) <$> f' i) : (each n f).serve h s = (·, s) <$> each n f' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [each_succ, each_succ, serve_seq, e, bind_map_left, _root_.map_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [serve_seq, ih fun i => e i.succ, bind_map_left, _root_.map_bind]; rfl
/-- The program with its calls answered by g. -/
def fix (g : (z : Z) → V z) (p : Prog Z V α) : Prog Z V α := p.via fun z => pure (g z)
theorem fixed_fix (g : (z : Z) → V z) (p : Prog Z V α) : fixed g (fix g p) = fixed g p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask x k ih => exact ih _
theorem fix_reads (g : (z : Z) → V z) (l : List Z) : fix g (Hop.reads l) = pure (l.map fun z => ⟨z, g z⟩) := by
  induction l with
  | nil => rfl
  | cons z l ih => exact (via_map ..).trans (congrArg (_ <$> ·) ih)
end

variable {Λ : Tools} (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)
abbrev Spot := Digest × Party × Digest
def points (s : Digest) : Part → List Spot
  | .openings r => (C.filter (·.val < N)).toList.map fun j => (s, j, r j)
  | _ => []
/-- The points that a move lists. -/
def listed : Links.Call Λ T N F ⊕ Names → (Party → Seat Λ) → List Spot
  | .inl (.inr (.inr (.inr (i, .reply p ..)))), s => points N C (Λ.sid (s i).hist.1) (p.cut N)
  | _, _ => []
variable (Λ) in
abbrev Stage (β : Type) := ((Bool × Floor Λ T N F) × β) × Ring Λ
def host (x : Links.Call Λ T N F ⊕ Names) (u : Stage Λ T N F (List Spot)) :
    Base Λ (Tamper.Named (Links.Call.Ans Λ T N F) Names x × Stage Λ T N F (List Spot)) :=
  (fun r => (r.1.1, (r.1.2, listed T N C F x u.1.1.2.1 ++ u.1.2), r.2)) <$> (upper Λ T N C loads F x u.1.1).serve (below Λ N C) u.2
def last {β : Type} (f : Forgery types) (u : Stage Λ T N F β) : Base Λ Prop :=
  Prod.fst <$> (closing Λ T N F f u.1.1.2).serve (below Λ N C) u.2
variable (Λ) in
def start (β : Type) : Stage Λ T N F (List β) := (((false, Seat.blank, firstConfig T N C F, []), []), .init Λ)
variable (Λ) in
def law : (z : Links.Public ⊕ Λ.Secret Λ.Name Λ.Hist) → PMF (Two Links.Public.Ans (Tools.Secret.Ans Λ) z)
  | .inl z => z.dist | .inr z => Tools.Secret.dist Λ z
variable (Λ) in
abbrev Player := Unit → Prog (Links.Call Λ T N F ⊕ Names) (Tamper.Named (Links.Call.Ans Λ T N F) Names) (Forgery types)
variable (Λ) in
def game : Game Unit (Tamper.Named (Links.Call.Ans Λ T N F) Names) (Forgery types) :=
  .on (law Λ) (pure ((), start Λ T N C F Spot)) (host T N C loads F) fun f u => (decide ·) <$> last T N C F f u
variable {T N C loads F} (A : Player Λ T N F)
theorem game_chance : (game Λ T N C loads F).chance A = (wire Λ T N C loads F).chance N C A := by
  have e : opened (loads := loads) (C := C) A =
      (A ()).serve (host T N C loads F) (start Λ T N C F Spot) >>= fun r => last T N C F r.1 r.2 := by
    refine (below_atop (loads := loads) (C := C) A).symm.trans ?_
    have := serve_abs (fun u : Stage Λ T N F (List Spot) => (u.1.1, u.2)) (h := host T N C loads F)
      (h' := fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (upper Λ T N C loads F x u.1).serve (below Λ N C) u.2)
      (fun x u => by rw [host, Functor.map_map]) (A ()) (start Λ T N C F Spot)
    unfold atop
    erw [serve_seq, serve_serve_pair, ← this]
    rw [_root_.map_bind, bind_map_left, bind_map_left]
    rfl
  refine ((Hop.fixes _ _ _ _ _ _ _ _ _ _ _ A).2.1).trans (.trans ?_ (congrArg (Env.random (law Λ)).Pr e.symm))
  rw [← lazy_decide, _root_.map_bind]; rfl

/-! ## The watched game -/
variable (T N C loads F) in
def reading (x : Links.Call Λ T N F ⊕ Names) (u : Stage Λ T N F Log) :
    Base Λ (Tamper.Named (Links.Call.Ans Λ T N F) Names x × Stage Λ T N F Log) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (logging T N C loads F x u.1).serve (below Λ N C) u.2
variable (C loads) in
def seen : Base Λ Prop := (A ()).serve (reading T N C loads F) (start Λ T N C F _) >>= fun r =>
  (· ∧ ¬ Late.Clash r.2.1.2) <$> last T N C F r.1 r.2
theorem win_seen : (win (store Λ N C) (watched (C := C) (loads := loads) A) (.init Λ, fun _ => none)).toReal =
    (Env.random (law Λ)).Pr (seen C loads A) := by
  have e : Prod.fst <$> (watched (C := C) (loads := loads) A).serve (below Λ N C) (.init Λ) = seen C loads A := by
    unfold watched
    erw [serve_seq, serve_serve_pair]
    rw [_root_.map_bind, bind_map_left, seen]
    refine congrArg _ (funext fun r => ?_)
    rw [serve_map, last, Functor.map_map, Functor.map_map]
  rw [← e, Env.pr_eq_mean]
  refine congrArg _ (.symm ?_)
  refine (mean_pure _ _).trans ((mean_lawWith_map ..).trans (mean_lawWith_serve ..))
variable (g : (z : Links.Public ⊕ Λ.Secret Λ.Name Λ.Hist) → Two Links.Public.Ans (Tools.Secret.Ans Λ) z)
/-- The log of a list of points under the tables g. -/
def logOf (l : List Spot) : Log := l.map fun x => (x, (g (.inl (.inr x))).1)
theorem fix_watch (s : Digest) (p : Part) (w : Ring Λ) :
    fix g ((watch N C s p).serve (below Λ N C) w) = pure (logOf g (points N C s p), w) := by
  cases p with
  | openings r =>
    have e : (among (fun j => j ∈ C ∧ j.val < N) fun j => prim (.G (s, j, r j))).serve (below Λ N C) w =
        (·, w) <$> among (fun j => j ∈ C ∧ j.val < N) fun j => Ring.hash (s, j, r j) :=
      serve_each fun j => by split_ifs <;> rfl
    have e' : fix g (among (fun j => j ∈ C ∧ j.val < N) fun j => Ring.hash (s, j, r j)) =
        pure fun j => if j ∈ C ∧ j.val < N then g (.inl (.inr (s, j, r j))) else 0 := by
      rw [among, fix, via_each, ← each_pure]
      exact congrArg (each 128) (funext fun j => by split_ifs <;> rfl)
    rw [fix] at e'
    rw [watch, serve_map, e, Functor.map_map, fix, via_map, e', map_pure, points, logOf, List.map_map]
    refine congrArg (fun l => pure (l, w)) (List.map_congr_left fun j hj => ?_)
    dsimp only; rw [if_pos (mem_filter.1 (mem_toList.1 hj))]; rfl
  | _ => rfl
def lift (u : Stage Λ T N F (List Spot)) : Stage Λ T N F Log := ((u.1.1, logOf g u.1.2), u.2)
theorem fix_host (x) (u : Stage Λ T N F (List Spot)) :
    (fun r => (r.1, lift g r.2)) <$> fix g (host T N C loads F x u) = fix g (reading T N C loads F x (lift g u)) := by
  have plain (e : listed T N C F x u.1.1.2.1 = [])
      (e' : logging T N C loads F x (lift g u).1 = (fun r => (r.1, r.2, logOf g u.1.2)) <$> upper Λ T N C loads F x u.1.1) :
      (fun r => (r.1, lift g r.2)) <$> fix g (host T N C loads F x u) = fix g (reading T N C loads F x (lift g u)) := by
    rw [host, reading, e, e', serve_map, fix, fix, via_map, via_map, via_map, Functor.map_map, Functor.map_map]; rfl
  rcases x with (x | z | x | ⟨i, _ | ⟨p, sealed, tags⟩⟩) | σ
  iterate 4 exact plain rfl rfl
  swap; · exact plain rfl rfl
  have e := fix_watch (N := N) (C := C) g (Λ.sid (u.1.1.2.1 i).hist.1) (p.cut N) u.2
  rw [fix] at e
  rw [host, reading, logging, serve_seq, fix, fix, via_map, via_map, via_bind]
  erw [e]
  rw [pure_bind, serve_map, via_map, Functor.map_map, Functor.map_map]
  refine congrArg (· <$> _) (funext fun r => ?_)
  simp only [lift, logOf, listed, List.map_append]
theorem fix_seen : fix g (seen C loads A) = fix g ((A ()).serve (host T N C loads F) (start Λ T N C F Spot)) >>= fun r =>
    (· ∧ ¬ Late.Clash (logOf g r.2.1.2)) <$> fix g (last T N C F r.1 r.2) := by
  have := serve_abs (lift g) (h := fun x u => fix g (host T N C loads F x u)) (h' := fun x u => fix g (reading T N C loads F x u))
    (fix_host g) (A ()) (start Λ T N C F Spot)
  rw [seen, fix, via_bind, via_serve, fix, via_serve]
  erw [← this]
  rw [bind_map_left]
  exact congrArg _ (funext fun r => via_map ..)
end Graupel.Keygen.Quantum.Late.Clash

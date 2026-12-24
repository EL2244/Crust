import Common.Hops.Proof.Table
import Graupel.Moves.Quantum.Proof.WalkRead
/-! # The world with points, on fixed tables -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Walk
open Classical Finset Common Common.Hop Adaptive.Tables
open Function hiding eval
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {Z τ α : Type} {R : Z → Type} {n : L.Place → ℕ} (F : Prims E L kem.CT)

/-! ## Code with no draw -/
theorem noDraw_reading {m : Means L kem R} (a : ∀ k x, NoDraw (m.pub k x)) (b : ∀ v h k x, NoDraw (m.secret v h k x)) (v k x r) :
    NoDraw (reading m v k x r) := by cases r; exacts [a .., b ..]
theorem noDraw_store (i x g) : NoDraw (store F i x g) := by
  rcases x with _ | _ | _ | _ | _ | ⟨_ | _, _⟩ | ⟨_ | _, _, _⟩ | _ <;> simp only [store]
  case link => cases g.sent _ _; exacts [trivial, fun _ _ _ => trivial]
  case keep => exact noDraw_bind (noDraw_each fun j => by split; exacts [trivial, noDraw_call _]) fun _ => noDraw_map _ (noDraw_call _)
  case send => split <;> exact fun _ _ => trivial
  case draw => split <;> exact fun _ => trivial
  all_goals exact fun _ => trivial
/-- The means draw nothing. -/
structure Dry (m : Means L kem R) : Prop where
  (log : Unlogged m) (pub : ∀ k x, NoDraw (m.pub k x)) (secret : ∀ v h k x, NoDraw (m.secret v h k x)) (unwrap : ∀ v s c, NoDraw (m.unwrap v s c))
theorem Dry.supply {m : Means L kem R} (a : Dry m) (s ek y v) : NoDraw (supply m s ek y v) := by
  rcases y with _ | _ | _
  exacts [(supply_eq _ _ _ _ _ _ a.log).symm ▸ noDraw_map _ (noDraw_reading a.pub a.secret ..), trivial, noDraw_map _ (a.unwrap ..)]
theorem Dry.stores {m : Means L kem R} (a : Dry m) (x v) : NoDraw (stores F m x v) := by
  rcases x with _ | _ | _ | _ | _
  exacts [noDraw_map _ (noDraw_serve (noDraw_store ..) (a.supply _ _) _), noDraw_map _ (noDraw_reading a.pub a.secret ..), trivial, trivial, trivial]
theorem noDraw_dite {c : Prop} [Decidable c] {p : c → Prog Z R α} {p' : ¬ c → Prog Z R α} (a : ∀ h, NoDraw (p h)) (b : ∀ h, NoDraw (p' h)) :
    NoDraw (dite c p p') := by split; exacts [a _, b _]
theorem noDraw_foldlM {β γ : Type} {f : β → γ → Prog Z R β} (a : ∀ b c, NoDraw (f b c)) (l : List γ) (b) : NoDraw (l.foldlM f b) := by
  induction l generalizing b with
  | nil => trivial
  | cons c l ih => exact noDraw_bind (a b c) ih
theorem noDraw_tabled {read : (z : Spot L kem.CT) → Prog Z R z.Ans} (a : ∀ z, NoDraw (read z)) (v h k x) : NoDraw ((tabled read).secret v h k x) :=
  (tabled_secret read v h k x).symm ▸ noDraw_map _ (a _)
theorem dry_coined (i) (c : Slot L n → Key) (t : Shell kem n) (now) : Dry (coined i call (fun e => pure (c e)) t now) := by
  have up (v h k x) : NoDraw ((upTo (L := L) (kem := kem) (Shut i) call).secret v h k x) := by
    simp only [upTo]; split; exacts [noDraw_tabled noDraw_call .., noDraw_call _]
  refine ⟨unlogged_coined _ _ _ _ _, fun _ _ => noDraw_call _, fun v h k x => ?_, fun _ _ _ => trivial⟩
  simp only [coined]; split
  · cases x <;> try exact up ..
    cases now; swap; · trivial
    dsimp only [Option.map, Option.getD]; cases Option.bind _ _; exacts [up .., trivial]
  · exact up ..
theorem noDraw_booked {h : Host L kem R (Shell kem n)} (a : ∀ x t, NoDraw (h x t)) (x s) : NoDraw (booked F h x s) := by
  cases x <;> exact noDraw_map _ (a ..)
theorem noDraw_slotted (i) (c : Slot L n → Key) (x t) : NoDraw (slotted F i call (fun e => pure (c e)) x t) := by
  have d := dry_coined (kem := kem) i c
  unfold slotted; split
  · exact noDraw_reading (d _ _).pub (d _ _).secret .. |> noDraw_map _
  · exact noDraw_dite (fun _ => noDraw_map _ ((d _ _).stores ..)) fun _ => noDraw_map _ ((d _ _).stores ..)
  · exact noDraw_bind (noDraw_foldlM (fun _ _ => by split <;> trivial) ..) fun _ => noDraw_map _ ((d _ _).stores ..)
  · exact noDraw_map _ ((d _ _).stores ..)
variable {σ : Seeded kem}
theorem noDraw_plain (pub) (t : Shell kem n) (k x) : NoDraw (Steady.plain (σ := σ) pub t k x) := by
  unfold Steady.plain; cases Option.map _ _; exacts [noDraw_map _ (noDraw_call _), noDraw_call _]
theorem dry_shelled (pub) (t : Shell kem n) : Dry (shelled (σ := σ) pub t) := by
  have pb (k x) : NoDraw ((shelled (σ := σ) pub t).pub k x) := by cases x <;> first | exact noDraw_call _ | exact noDraw_plain ..
  have up (v h k x) : NoDraw ((tabled (spot (σ := σ) (n := n))).secret v h k x) := noDraw_tabled (fun _ => by exact noDraw_call _) ..
  refine ⟨unlogged_shelled _ _, pb, fun v h k x => ?_, fun _ _ _ => trivial⟩
  simp only [shelled]; split
  · cases x <;> try exact up ..
    dsimp only; cases Option.bind _ _; exacts [up .., trivial]
  · exact pb k x
theorem noDraw_shells (pub back x) (t : Shell kem n) : NoDraw (shells (σ := σ) pub back F x t) := by
  have nm (t : Shell kem n) (e p x) : NoDraw (named (σ := σ) pub back t e p x) := by
    unfold named; split; exacts [noDraw_map _ (noDraw_call _), noDraw_map _ (noDraw_map _ (noDraw_call _))]
  unfold shells; split
  · exact noDraw_reading (dry_shelled _ _).pub (dry_shelled _ _).secret .. |> noDraw_map _
  · refine noDraw_map _ (noDraw_serve (noDraw_store ..) (fun y u => ?_) _)
    unfold needs; split
    · split; exacts [noDraw_map _ (nm ..), noDraw_map _ (noDraw_plain ..)]
    · exact noDraw_bind (noDraw_call _) fun | .inl _ => noDraw_map _ (nm ..) | .inr _ => noDraw_map _ (noDraw_plain ..)
    · exact noDraw_dite (fun _ => trivial) fun _ => noDraw_map _ ((dry_shelled _ _).supply ..)
    · trivial
    · exact noDraw_map _ ((dry_shelled _ _).supply ..)
  · exact noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_foldlM (fun _ _ => by
      split; exacts [noDraw_map _ (noDraw_call _), trivial]) ..) fun _ => noDraw_map _ ((dry_shelled _ _).stores ..)
  · exact noDraw_map _ ((dry_shelled _ _).stores ..)
theorem law_eval (g : (z : Z) → R z) {p : Prog Z R α} (a : NoDraw p) : lawWith (Env.fixed g).answer p () = .pure (eval g p, ()) := by
  induction p with
  | ret => rfl
  | draw => exact a.elim
  | ask z k ih => exact (PMF.pure_bind ..).trans (ih _ (a _))

/-! ## The tables and the answers of the box -/
/-- The points of the box's table, and all tables of this world. -/
abbrev Pt (kem : Kem) := (Fin 1 → Key) × Twin kem
abbrev Both (L : Line) (kem : Kem) : Spot L kem.CT ⊕ Pt kem → Type := Two Spot.Ans fun _ => Key
/-- The public table on capsules lies in the box. -/
def moved : (y : Spot L kem.CT) → Σ w : Spot L kem.CT ⊕ Pt kem, Both L kem w → y.Ans
  | .own (.inl (.inl k, .pair a b d lo hi)) => ⟨.inr (fun _ => k, a, b, d, lo, hi), id⟩
  | y => ⟨.inl y, id⟩
theorem moved_cases (y : Spot L kem.CT) : moved y = ⟨.inl y, id⟩ ∨ ∃ k a b d lo hi, y = .own (.inl (.inl k, .pair a b d lo hi)) := by
  unfold moved; split; exacts [.inr ⟨_, _, _, _, _, _, rfl⟩, .inl rfl]
variable (G : (w : Spot L kem.CT ⊕ Pt kem) → Both L kem w) (σ) (z : (box L σ n).Coins)
def pull (y : Spot L kem.CT) : y.Ans := (moved y).2 (G (moved y).1)
def ans : (c : (box L σ n).Call (Spot L kem.CT)) → Answers σ n c
  | .hash p x => if (start z).Allows p x then some (G (.inr ((start z).point p x))) else none
  | .open b c => (Box.pickOne fun e => e.1 = b ∧ (shown σ z).2 e = c).elim (.inr (kem.decaps (σ.gen (z.1 b)).2 c)) .inl
  | .sender e => z.2 e | .receiver b => z.1 b | .other y => G (.inl y)
theorem fixed_pull (q : Prog (Spot L kem.CT) Spot.Ans α) : fixed G (q.via fun y => (moved y).2 <$> call (moved y).1) = fixed (pull G) q := by
  induction q with
  | ret => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask y k ih => exact ih _
theorem fixed_box (q : Prog ((box L σ n).Call (Spot L kem.CT)) (Answers σ n) α) (seen) :
    (fixed G (q.serve (Adaptive.Tables.plain Box.State.point Spot.Ans) { start z with seen })).map Prod.fst = fixed (ans σ G z) q := by
  induction q generalizing seen with
  | ret a => exact PMF.pure_map ..
  | draw p k ih => exact (PMF.map_bind ..).trans (congrArg p.bind (funext fun b => ih b seen))
  | ask c k ih =>
    rcases c with ⟨p, x⟩ | ⟨b, c⟩ | e | b | y
    · simp only [Prog.serve, fixed, Box.host, ans]
      by_cases o : (start z).Allows p x
      · rw [if_pos o, if_pos (by exact o)]; exact ih _ seen
      · rw [if_neg o, if_neg (by exact o)]; exact ih _ seen
    · simp only [Prog.serve, fixed, Box.host, ans]
      cases Box.pickOne fun e : Slot L n => e.1 = b ∧ (shown σ z).2 e = c <;> exact ih _ seen
    all_goals exact ih _ _
/-- The chance of a win on fixed tables. -/
def walked (g : (z : Z) → R z) (h : Host L kem R (St kem n)) (p : Prog (Hatch L kem) Hatch.Reply Bool) (s : St kem n) (β : Bool) : ℝ≥0∞ :=
  mean (lawWith (Env.fixed g).answer (p.serve h s) ()) fun r => ind (Won F β r.1.1 r.1.2.2)
theorem walked_eq (g : (z : Z) → R z) (h : Host L kem R (St kem n)) (p s β) :
    walked F g h p s β = mean (fixed g (p.serve h s)) fun r => ind (Won F β r.1 r.2.2) := by rw [fixed_eq_lawWith, mean_map]; rfl
theorem run_eq (ν : (z : Z) → PMF (R z)) (h : Host L kem R τ) (p : Prog (Hatch L kem) Hatch.Reply α) (s φ) :
    run ν h p s φ = mean (lazy ν (p.serve h s) fun _ => none) fun r => ind (φ r.1 r.2) := by rw [lazy_ro, mean_map]; rfl
variable (g : Seat L → Ring kem) (B : Opener' L kem)
/-- Both chances as means over one family of tables. -/
theorem both_fixed (i β back) : ∃ (p : Prog _ (Both L kem) (Bool × St kem n)) (p' : Prog _ (Both L kem) (Bool × St kem n × (box L σ n).State)) (φ : _ → ℝ≥0∞) (φ' : _ → ℝ≥0∞),
    let ν := laws Spot.law fun _ : Pt kem => unif Key
    onCoins F σ z g i β B = mean (lazy ν p fun _ => none) φ ∧ onBox F σ z g Box.State.point back B = mean (lazy ν p' fun _ => none) φ' ∧ ∀ G,
    mean (fixed G p) φ = walked F (pull G) (booked F (slotted F i call fun e => pure (z.2 e))) (B (shown σ z).1) (fresh (keyed σ z g)) β ∧
    mean (fixed G p') φ' = walked F (ans σ G z) (booked F (shells (shown σ z) back F)) (B (shown σ z).1) (fresh (.first (shown σ z).1 g)) true := by
  refine ⟨Prog.via (fun y => (moved y).2 <$> call (moved y).1) _, _, _, _, (run_eq ..).trans (congrArg (mean · _)
    (Moment.tables.1 _ _ _ _ _ _ _ (fun y => (moved y).1) (fun y => (moved y).2) _ (fun y y' e => ?_) fun y => ?_).symm), run_eq .., fun G => ⟨?_, ?_⟩⟩
  · rcases moved_cases y with u | ⟨_, _, _, _, _, _, rfl⟩ <;> rcases moved_cases y' with u' | ⟨_, _, _, _, _, _, rfl⟩
    · simp only [u, u'] at e; exact Sum.inl.inj e
    · simp only [u] at e; cases e
    · simp only [u'] at e; cases e
    · simp only [moved, Sum.inr.injEq, Prod.mk.injEq] at e
      obtain ⟨e, rfl, rfl, rfl, rfl, rfl⟩ := e; rw [congrFun e 0]
  · rcases moved_cases y with u | ⟨_, _, _, _, _, _, rfl⟩
    exacts [by rw [u]; exact PMF.map_id _, PMF.map_id _]
  · rw [walked_eq, fixed_pull]
  · rw [walked_eq, ← fixed_box σ G z _ ∅, serve_serve_pair, fixed_map, mean_map, mean_map]; rfl
end Graupel.Reshare.Moves.Steady.Walk

import Graupel.Proof.Top.OutHash
import Graupel.Turns.Whole.Proof.Pass.Plan
import Graupel.Turns.Whole.Proof.Split
/-! # Graupel with tokens, the count at a pass: the real game as a run that keeps the record -/
noncomputable section
namespace Graupel.Turns.Whole.Pass
open Classical Function Common Common.Threshold Common.Hop Graupel.Proof.Hops.Tool
open Graupel.Proof.Text (via_twice map_twice map_then then_map then_assoc lazy_of_fixed leaves_then)
open Graupel.Out (serve_onto)
open scoped ENNReal
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)

section
variable (ora : (z : Oracle) → (Party → State E) → σ → Prog Q R (z.Ans × σ))
  (act : ℕ → Input → State E → (Party → State E) → σ → Prog Q R ((Output × State E) × σ))
/-- A move changes no state of a corrupt party. -/
theorem hosting_keeps (x g u) : Leaves (fun y => ∀ j, g.log.Corrupt j → y.2.1.state j = g.state j) (hosting F Z ora act x (g, u)) := by
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact leaves_map _ fun _ _ _ => rfl
  · rw [hosting_step]
    split_ifs with a
    exacts [leaves_map _ fun y j c => update_of_ne (fun e : j = i => a.1 (e ▸ c)) .., fun _ _ => rfl]
  · exact fun _ _ => rfl
  · exact x.elim
/-- A move changes no secrets if the steps keep them. -/
theorem hosting_secrets (own : ∀ r x s t u, Leaves (·.1.2.secrets = s.secrets) (act r x s t u)) (x g u) :
    Leaves (fun y => ∀ j, (y.2.1.state j : State E).secrets = (g.state j : State E).secrets) (hosting F Z ora act x (g, u)) := by
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact leaves_map _ fun _ _ => rfl
  · rw [hosting_step]
    split_ifs with a
    swap; · exact fun _ => rfl
    refine leaves_then (P := fun y => y.1.2.secrets = (g.state i : State E).secrets) ?_ fun y e j => ?_
    · cases input Z (g.state i : State E).secrets x
      exacts [rfl, own ..]
    · by_cases u : j = i
      · subst u; exact (congrArg State.secrets (dif_pos rfl)).trans e
      · exact congrArg State.secrets (update_of_ne u ..)
  · exact fun _ => rfl
  · exact x.elim
/-- The game's answers, with the record. -/
def keeping (x : Move (scheme F Z)) (s : (Conf F Z × σ) × List Entry) : Prog Q R (x.Reply × (Conf F Z × σ) × List Entry) :=
  (fun y => (y.1, y.2, entries F Z s.1.1 x y.1 ++ s.2)) <$> hosting F Z ora act x s.1
variable (dealer : (z : Graupel.Oracle) → Prog Q R z.Ans)
/-- The run up to the last step. -/
def kept (u : σ) (A : Adversary F Z α) : Prog Q R (α × (Conf F Z × σ) × List Entry) :=
  opening F Z C dealer >>= fun y => (A y.1).serve (keeping F Z ora act) ((y.2, u), [])
theorem play_kept (u : σ) (last : α → (Conf F Z × σ) × List Entry → Prog Q R β) (A) :
    Hop.play ((fun y => (y.1, (y.2, u), [])) <$> opening F Z C dealer) (keeping F Z ora act) last A =
      kept F Z C ora act dealer u A >>= fun y => last y.1 y.2 := by simp only [Hop.play, kept, map_then, then_assoc]
theorem kept_via (f : (x : Q) → Prog Q' R' (R x)) (u : σ) (A : Adversary F Z α) : (kept F Z C ora act dealer u A).via f =
    kept F Z C (fun z s u => (ora z s u).via f) (fun r x s t u => (act r x s t u).via f) (fun z => (dealer z).via f) u A := by
  simp only [kept, Hop.via_bind, Hop.via_serve, opening_via, keeping, Hop.via_map, hosting_via]
  rfl
/-- With the record dropped, the run is the run with no record. -/
theorem kept_drop (u : σ) (A : Adversary F Z α) : (fun y => (y.1, y.2.1)) <$> kept F Z C ora act dealer u A =
    opening F Z C dealer >>= fun y => (A y.1).serve (hosting F Z ora act) (y.2, u) := by
  simp only [kept, then_map]
  exact congrArg _ (funext fun y => serve_onto Prod.fst (fun x s => (map_twice ..).trans (id_map _)) ..)
end
/-- The verdict of a goal that reads the record. -/
def judge (win : Aim F Z α) (ora : (z : Oracle) → Prog Q R z.Ans) (a : α) (s : (Conf F Z × σ) × List Entry) : Prog Q R Bool :=
  (fun b : Prop => decide b) <$> (win s.2 a s.1.1).via ora
theorem judge_via (win : Aim F Z α) (ora : (z : Oracle) → Prog Q R z.Ans) (f : (x : Q) → Prog Q' R' (R x)) (a)
    (s : (Conf F Z × σ) × List Entry) : (judge F Z win ora a s).via f = judge F Z win (fun z => (ora z).via f) a s := by
  simp only [judge, Hop.via_map, via_twice]

/-- The run of the real game up to its last step, with the record. -/
def arrived (A : Adversary F Z α) : Prog Oracle Oracle.Ans (α × (Conf F Z × Unit) × List Entry) :=
  kept F Z C (fun z _ u => (·, u) <$> call z) (stepping Z fun p => primitives F p.keys) (fun z => call (Sum.inl z)) () A
theorem arrived_reached (A : Adversary F Z α) : (fun y => (y.1, y.2.1)) <$> arrived F Z C A = reached F Z C A := kept_drop ..
/-- At a fixed table the run of Pass.play is this run. -/
theorem fixed_play (g) (A : Adversary F Z α) (φ : _ → ℝ≥0∞) :
    avg (fixed g (play F Z C A)) φ = avg (fixed g (arrived F Z C A)) fun y => φ (y.1, y.2.1.1, y.2.2) := by
  have e : play F Z C A = opening F Z C (fun z => call (Sum.inl z)) >>= fun y => (A y.1).serve (answer F Z) (y.2, []) := by
    simp only [play, opening, scheme, map_then]
  rw [e, arrived, kept, fixed_bind, fixed_bind, Hyb.avg_bind', Hyb.avg_bind']
  refine congrArg _ (funext fun y => ?_)
  rw [Out.avg_serve, Out.avg_serve]
  have step (x) (s : Conf F Z × List Entry) (G : _ → ℝ≥0∞) : avg (fixed g (keeping F Z (fun z _ u => (·, u) <$> call z)
      (stepping Z fun p => primitives F p.keys) x ((s.1, ()), s.2))) G =
      avg (fixed g (answer F Z x s)) fun r => G (r.1, (r.2.1, ()), r.2.2) := by
    rw [keeping, answer, fixed_map, fixed_map, answer_eq, avg_map, avg_map, avg_map]; rfl
  refine le_antisymm (val_le_rel (fun s t => t = ((s.1, ()), s.2)) ?_ ?_ _ _ _ rfl)
    (val_le_rel (fun t s => t = ((s.1, ()), s.2)) ?_ ?_ _ _ _ rfl)
  · rintro a s _ rfl; exact le_rfl
  · rintro x s _ G G' rfl le; rw [step]; exact avg_le_avg fun r _ => le _ _ _ rfl
  · rintro a _ s rfl; exact le_rfl
  · rintro x _ s G G' rfl le; rw [step]; exact avg_le_avg fun r _ => le _ _ _ rfl
/-- The chance in the game with the record is the chance of the run. -/
theorem chance_arrived (win : Aim F Z α) (A : Adversary F Z α) : chance F Z win C A =
    (lazy Oracle.dist (arrived F Z C A >>= fun r => judge F Z win call r.1 r.2) (fun _ => none) true).toReal := by
  have one (p : PMF Prop) : p True = p.map (fun b => decide b) true :=
    ((PMF.map_apply ..).trans ((tsum_eq_single True fun b ne =>
      if_neg fun e => ne (eq_true (of_decide_eq_true e.symm))).trans (if_pos (by simp)))).symm
  have same (g) : fixed g ((fun b => decide b) <$> (play F Z C A >>= fun r => win r.2.2 r.1 r.2.1)) true =
      fixed g (arrived F Z C A >>= fun r => judge F Z win call r.1 r.2) true := by
    rw [then_map, fixed_bind, fixed_bind, bind_true, bind_true, fixed_play]
    simp only [judge, via_self]
  refine congrArg ENNReal.toReal ?_
  rw [Out.law_random, one, ← lazy_map]
  exact le_antisymm (lazy_of_fixed _ fun g => (same g).le) (lazy_of_fixed _ fun g => (same g).ge)
/-- A goal that does not read the record has the chance that it has in the game with no record. -/
theorem chance_plain (win : Goal (scheme F Z) α) (A : Adversary F Z α) :
    chance F Z (fun _ => win) C A = Whole.chance F Z win C A := by
  rw [chance_arrived, chance_reached, ← arrived_reached, map_then]
  simp only [judge, via_self]
theorem split_holds : Split := fun _ F Z C A _ _ => by
  beta_reduce
  rw [← chance_plain, chance_arrived, chance_arrived, chance_arrived, add_comm,
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Oracle.dist _ _ _ 1 0 fun g => ?_).trans_eq (by rw [one_mul, add_zero])
  simp only [fixed_bind, bind_true, one_mul, add_zero, ← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  simp only [judge, via_self]
  rw [fixed_decide, fixed_decide, fixed_decide]
  simp only [clean, seq_eq_bind_map, map_then, fixed_bind, fixed_map, Hyb.avg_bind', avg_map]
  rw [← avg_const (fixed g (goal F Z r.2.2 r.1 r.2.1.1)) (avg (fixed g (barred F Z r.1 r.2.1.1)) _), ← Hyb.avg_add]
  refine avg_le_avg fun a _ => ?_
  rw [← Hyb.avg_add, ← avg_const (fixed g (barred F Z r.1 r.2.1.1)) (indB _)]
  refine avg_le_avg fun b _ => ?_
  by_cases h : a <;> by_cases hb : b <;> simp [indB, h, hb]
end Graupel.Turns.Whole.Pass

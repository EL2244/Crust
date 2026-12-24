import Gyre.Async.Quantum.Proof.Hashed.EagerOwn
import Gyre.Async.Quantum.Proof.Hashed.Steps
open Gyre.Async.Coupling Gyre.Async.Game Common Common.Coin
noncomputable section
namespace Gyre.Async.Hashed.Ahead
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Base.Cover Classical
open Common (mean ind mean_congr mean_const mean_comm)
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]

theorem worth_over {Q α σ σ' : Type} {R : Q → Type} (k : (x : Q) → σ → R x × σ) (k' : (x : Q) → σ' → R x × σ') (f : σ' → σ)
    (e : ∀ x z, k x (f z) = ((k' x z).1, f (k' x z).2)) (g : α → σ → ℝ≥0∞) (a : Coin.Prog Q R α) :
    ∀ z, worth k g a (f z) = worth k' (fun r z => g r (f z)) a z := by
  induction a with
  | ret a => exact fun _ => rfl
  | coin n a ih => exact fun z => mean_congr _ fun i _ => ih i z
  | ask x a ih =>
    intro z
    simp only [worth, e]
    exact ih _ _
theorem mean_last {A B C D : Type} (a : PMF A) (b : PMF B) (c : PMF C) (d : PMF D) (f : A → B → C → D → ℝ≥0∞) :
    (mean a fun w => mean b fun x => mean c fun y => mean d fun z => f w x y z) =
      mean b fun x => mean c fun y => mean d fun z => mean a fun w => f w x y z :=
  (mean_comm _ _ _).trans (mean_congr _ fun _ _ => (mean_comm _ _ _).trans (mean_congr _ fun _ _ => mean_comm _ _ _))
section Plain
omit [Fintype L]
variable (p : Game.Setup L) (u : Public) (H : Bytes → Common.Out) (h h' : In (V L) → Ans L) (τ τ' : Place (V L) → V L)
  (ς : SaltName (V L) → ℕ) (π : PadName L → V L) (m : Rec L)
attribute [local irreducible] Base.Plain own Setup.circuit Setup.kept mine Setup.before in
theorem plain_before (x s pub st) : Base.Plain (before p u H h τ τ' π m x s pub st) := by
  unfold before
  split
  · refine plain_foldlM (fun m ⟨j, k⟩ => ?_) _ _
    dsimp only
    split
    · exact (plain_call _).bind fun _ => plain_pure _
    · exact plain_pure _
  · exact Coupling.plain_before ..
attribute [local irreducible] Base.Plain steps move play before own in
theorem plain_ahead (a way) : Base.Plain (ahead p u H h h' τ τ' ς π m a way) := by
  have opt (o : Option (Game.Sim (Rec L))) (k : ∀ z ∈ o, Base.Plain z) : Base.Plain (o.getD (pure m)) := by
    cases o
    · exact plain_pure _
    · exact k _ rfl
  unfold ahead
  split
  · exact plain_pure _
  split
  · refine plain_foldlM (fun m r => ?_) _ _
    split
    · exact (plain_steps₃ ..).bind fun _ => plain_pure _
    · exact plain_pure _
  all_goals first
    | refine opt _ fun z hz => ?_
      simp only [Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hz
      obtain ⟨x, -, pub, -, rfl⟩ := hz
      exact plain_before ..
    | exact plain_pure _
theorem plain_answer (x : Call (V L)) : Base.Plain (answer p u H h h' τ τ' ς π x m) := by
  rcases x with _ | _ | _ | _
  · exact plain_pure _
  · exact plain_pure _
  · exact (plain_call _).map _
  · exact (plain_ahead ..).bind fun _ => plain_pure _
end Plain
variable (E : Coupling.Env L) (𝒜 : Adv L) {test : Test}
theorem real_eq (ht : Allowed test) (I : Idx L) (T : Finset (In (V L))) :
    prob (realRest L E.p I.H (I.S, T, I.R, I.P) 𝒜 test E.u) (fun _ => none) =
      avg I T fun w => worth (realK E w) (fun f z => ind (realPay E w test f z.1)) (𝒜 E.u) (.init, []) := by
  rw [avg, mean_last, realRest]
  simp only [prob_unif]
  refine (mean_comm _ _ _).trans (mean_congr _ fun f _ => ?_)
  refine (mean_const _ _).symm.trans (mean_congr _ fun f' _ => (mean_const _ _).symm.trans (mean_congr _ fun g _ => ?_))
  rw [mean_omega]
  refine mean_congr _ fun x _ => (mean_const _ _).symm.trans (mean_congr _ fun y _ => (mean_const _ _).symm.trans
    (mean_congr _ fun v _ => mean_congr _ fun r _ => mean_congr _ fun w _ => (prob_serve _ _ _ _ _).trans ?_))
  refine (mean_const _ _).symm.trans (mean_congr _ fun z _ => (mean_const _ _).symm.trans (mean_congr _ fun t _ =>
    (mean_const _ _).symm.trans (mean_congr _ fun b _ => (mean_const _ _).symm.trans (mean_congr _ fun o _ => ?_))))
  let ω : Wide I T := (((x, y, z, v, r, w), t, b, o), f, f', g)
  refine Eq.trans ?_ (worth_over (reply E.p E.u I.H ω.h ω.1.τ ω.1.ς ω.1.π) (realK E ω) Prod.fst (fun _ _ => rfl)
    (fun f σ => ind (realPay E ω test f σ)) _ (.init, []))
  refine congrArg (fun g => worth _ g (𝒜 E.u) State.init) (funext₂ fun f σ => ?_)
  obtain ⟨c, hc⟩ := (Eager.valOn_test (H := I.H) ht f (keysIn E.p E.u (game E.p E.u I.H ω.h ω.1.τ ω.1.π) σ)).1
  rw [realPay, Passes, show test (fun x => pure (ω.1.H x)) _ f = _ from hc]
  exact (congrArg (prob · _) hc).trans (prob_pure c _)

abbrev Six (L : Type) := (Place (V L) → V L) × (Place (V L) → V L) × (In (V L) → Ans L) × (In (V L) → Ans L) ×
  (SaltName (V L) → Fin (2 ^ 256)) × (PadName L → V L)
def simFor (H : Bytes → Common.Out) (z : Six L) : Game.Sim Forgery := Prod.fst <$> (𝒜 E.u).serve
  (answer E.p E.u H z.2.2.1 z.2.2.2.1 z.1 z.2.1 (fun x => (z.2.2.2.2.1 x).val) z.2.2.2.2.2) rec0
inductive Cell (L : Type)
  | τ (x : Place (V L)) | τ' (x : Place (V L)) | h (x : In (V L)) | h' (x : In (V L)) | ς (x : SaltName (V L)) | π (x : PadName L)
abbrev Cell.Val : Cell L → Type
  | .τ _ | .τ' _ | .π _ => V L | .h _ | .h' _ => Ans L | .ς _ => Fin (2 ^ 256)
theorem sim_range (H : Bytes → Common.Out) {σ : Type} (k : (x : Ask) → σ → Coin.P (x.Reply × σ)) (s : σ) :
    (Set.range fun z => (simFor E 𝒜 H z).serve k s).Finite := by
  have _ (i : Cell L) : Finite i.Val := by cases i <;> infer_instance
  let run (t : (i : Cell L) → i.Val) := ((𝒜 E.u).serve (answer E.p E.u H (fun x => t (.h x)) (fun x => t (.h' x))
    (fun x => t (.τ x)) (fun x => t (.τ' x)) (fun x => (t (.ς x)).val) fun x => t (.π x)) rec0).serve k s
  have fin : (Set.range run).Finite := finite_range fun t₀ => Cover.twice_loc k (fun x m s => Own.answer_loc E.p E.u
    (fun _ => read_near t₀ _) (fun _ => read_near t₀ _) (fun _ => read_near t₀ _) (fun _ => read_near t₀ _)
    (fun x => (read_near t₀ (.ς x)).comp Fin.val) (fun _ => read_near t₀ _) k x m s) _ _ _
  refine (fin.image fun q => q >>= fun r => (pure (r.1.1, r.2) : Coin.P (Forgery × σ))).subset ?_
  rintro _ ⟨z, rfl⟩
  exact ⟨_, ⟨fun | .τ x => z.1 x | .τ' x => z.2.1 x | .h x => z.2.2.1 x | .h' x => z.2.2.2.1 x | .ς x => z.2.2.2.2.1 x
                 | .π x => z.2.2.2.2.2 x, rfl⟩, (serve_bind k _ (fun r : Forgery × Rec L => pure r.1) s).symm⟩
theorem sim_eq (H : Bytes → Common.Out) (S : Inputs L) : sim E.p H S 𝒜 E.u = Coin.unif _ >>= fun x => Coin.unif _ >>= fun y =>
    Coin.unif _ >>= fun f => Coin.unif _ >>= fun f' => Coin.unif _ >>= fun r => Coin.unif _ >>= fun w => simFor E 𝒜 H (inField sidOf (table S.1 x),
      inField sidOf (table S.1 y), table S.2.1 f, table S.2.1 f', table S.2.2.1 r, table S.2.2.2 w) := rfl
theorem sim_mean (H : Bytes → Common.Out) (ht : Allowed test) : ∃ I₀ : Idx L, ∀ (I : Idx L) T, I.H = H →
    Under I₀ I → prob (worldRest E.u (sim E.p H (I.S, T, I.R, I.P) 𝒜 E.u) test) (fun x => some (H x)) =
      avg I T fun w => worth (simK E w) (fun f g => ind (simPay E w test f g.2)) (𝒜 E.u) (rec0, ist0) := by
  obtain ⟨T₀, K₀, C₀, k⟩ := Coupling.eager E.u H (simFor E 𝒜 H) ht fun k s => sim_range E 𝒜 H k s
  refine ⟨⟨∅, ∅, ∅, ∅, ∅, T₀, K₀, C₀, H⟩, fun I T hH ⟨_, _, _, _, hT, hK, hC⟩ => ?_⟩
  subst hH
  rw [avg, mean_last, sim_eq]
  simp only [worldRest_unif]
  refine (mean_last _ _ _ _ _).trans ((mean_last _ _ _ _ _).trans ?_)
  refine mean_congr _ fun f _ => mean_congr _ fun f' _ => (mean_const _ _).symm.trans (mean_congr _ fun g _ => ?_)
  rw [mean_omega]
  refine mean_congr _ fun x _ => mean_congr _ fun y _ => (mean_const _ _).symm.trans (mean_congr _ fun v _ =>
    mean_congr _ fun r _ => mean_congr _ fun w _ => (k I.T I.K I.C hT hK hC _).trans
      ((mean_const _ _).symm.trans (mean_congr _ fun z _ => ?_)))
  unfold Eager.avg
  refine mean_congr _ fun t _ => mean_congr _ fun b _ => mean_congr _ fun o _ => ?_
  refine (worth_serve _ _ _ (fun x m => plain_answer E.p E.u _ _ _ _ _ _ _ m x)
    (fake (I := I) (T := T) (((x, y, z, v, r, w), t, b, o), f, f', g)) _ _ _).trans ?_
  unfold simK
  rw [plain_eq]
  rfl
end Gyre.Async.Hashed.Ahead

namespace Gyre.Async.Hashed
open Gyre.Async.Arith
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]
theorem eager : Eager L := fun E H 𝒜 _ ht =>
  ⟨fun I T e => e ▸ Ahead.real_eq E 𝒜 ht I T, Ahead.sim_mean E 𝒜 H ht⟩
end Gyre.Async.Hashed

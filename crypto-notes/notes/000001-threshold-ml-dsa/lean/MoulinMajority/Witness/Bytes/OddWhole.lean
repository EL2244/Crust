import MoulinMajority.Witness.Bytes.OddTied
import MoulinMajority.Witness.Bytes.Rare
open Common.Hop
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals
open Common (Layer Game Nothing)
open Common.Hop (raise)
open Moulin.Proof.Box (Ora X)
open Common.Hop (fixed_bind fixed_pure fixed_map)

theorem od_logged {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (watch : Z → Bool) (F : Bool × Seen V → Bool)
    (hF : ∀ c l z, F (c, ⟨z, g z⟩ :: l) = F (c, l)) (p : Prog Z V Bool) (l : Seen V) :
    fixed g (F <$> p.serve (logger watch) l) = (fixed g p).map fun c => F (c, l) := by
  induction p generalizing l with
  | ret c => exact (PMF.pure_map (fun c => F (c, l)) c).symm
  | draw q k ih =>
    show q.bind (fun b => fixed g (F <$> (k b).serve (logger watch) l)) = (q.bind fun b => fixed g (k b)).map _
    rw [PMF.map_bind]
    exact congrArg q.bind (funext fun b => ih b l)
  | ask z k ih =>
    show fixed g (F <$> (k (g z)).serve (logger watch) (if watch z then ⟨z, g z⟩ :: l else l)) = (fixed g (k (g z))).map _
    rw [ih]
    congr 1
    funext c
    split_ifs <;> simp only [hF]

theorem od_fixed_right {Q Z Z₀ β : Type} {R : Q → Type} {V : Z → Type} {V₀ : Z₀ → Type}
    (g : (y : Q ⊕ Z₀ ⊕ Z) → Two R (Two V₀ V) y) (p : Prog (Q ⊕ Z) (Two R V) β) :
    fixed g (right p) = fixed (fun | .inl x => g (.inl x) | .inr z => g (.inr (.inr z)) : (y : Q ⊕ Z) → Two R V y) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask y k ih => rcases y with x | z <;> exact ih _

def odOra : (z : Ora) → z.Ans | .h _ => fun _ => 0 | z => tab₀ z
def odFun : (f : Fun) → f.Ans | .hash _ => fun _ => 0 | .g .. => fun _ => 0 | .prf .. => fun _ => 0
def odWt : (z : (whole odK 0).Z) → (whole odK 0).V z
  | .inl e => e.elim
  | .inr (.inl (.inl e)) => e.elim
  | .inr (.inl (.inr (.inl e))) => e.elim
  | .inr (.inl (.inr (.inr o))) => odOra o
  | .inr (.inr (.inl f)) => odFun f
  | .inr (.inr (.inr e)) => e.elim

theorem od_tame (z : (game odK 0).Z) : ¬ Odd odK 0 z (odWt (.inr z)) := by
  rcases z with ((e | e | o) | f | e)
  · exact e.elim
  · exact e.elim
  · cases o
    · exact short_zero
    all_goals exact id
  · cases f
    · exact id
    all_goals exact spent_zero
  · exact e.elim

abbrev odΓ := (approvalLayer odK fun o : End G₁ => tested o.1).comp (game odK 0)

abbrev odE (b : Bool) : End G₁ := (far, none, b)

theorem od_gamma (b : Bool) (g : (y : Empty ⊕ odΓ.Z) → Two Nothing odΓ.V y) :
    fixed g (odΓ.last (odE b) (held₀, odAt [])) = PMF.pure false := by
  show fixed g (right ((game odK 0).last (odOut b) (odAt []))) = _
  refine (od_fixed_right g _).trans ?_
  refine (Split.game_fixed odK _ (lost 0) _ _).trans ?_
  refine (congrArg (PMF.map _) (od_lost _ 0 (odOut b) rfl rfl rfl)).trans ?_
  rw [PMF.pure_map]
  congr 1
  simp [Split.Loose, ByteMove.Matches, ByteMove.Unequal, odAt, st₀]

def odGt : (y : Empty ⊕ odΓ.Z) → Two Nothing odΓ.V y := fun | .inl e => e.elim | .inr z => odWt z
theorem od_raise {β : Type} (p : Prog (Empty ⊕ odΓ.Z) (Two Nothing odΓ.V) β) : fixed odWt (raise p) = fixed odGt p :=
  Linking.Mch.fixed_via _ _ _ (fun y => by rcases y with e | z; exact e.elim; rfl) p

theorem od_hub : CoordinatorOdd := by
  refine ⟨G₁, odK, odWt, odE true, ((held₀, odAt []), []), ByteMove.Wit.plain_ok, rfl, ?_, ?_⟩
  all_goals
    unfold Says
    refine (congrArg (fixed odWt) ((tools.plays.1 _ _ _).1 _)).trans ?_
    refine (od_logged odWt _ _ ?_ _ _).trans ?_
    · intro c l z
      rcases z with e | z
      · exact e.elim
      · have := od_tame z
        refine decide_eq_decide.2 ⟨fun h => h.imp_right fun ⟨a, ha, hm⟩ => ?_,
          fun h => h.imp_right fun ⟨a, ha, hm⟩ => ⟨a, List.mem_cons_of_mem _ ha, hm⟩⟩
        rcases List.mem_cons.1 ha with rfl | ha
        · exact (this hm).elim
        · exact ⟨a, ha, hm⟩
    refine (congrArg (PMF.map _) ((od_raise _).trans ((fixed_map ..).trans
      (congrArg (PMF.map _) (od_gamma _ odGt))))).trans ?_
    rw [PMF.pure_map, PMF.pure_map]
    simp

theorem od_log : LogOdd := by
  refine ⟨G₁, odK, odWt, odE false, ((held₀, odAt []), [⟨.inr (.inl (.inr (.inr (Ora.h [])))), fun _ => 255⟩]),
    ByteMove.Wit.plain_ok, rfl, ?_, ?_⟩
  all_goals
    unfold Says
    refine (congrArg (fixed odWt) ((tools.plays.1 _ _ _).1 _)).trans ?_
    refine (od_logged odWt _ _ ?_ _ _).trans ?_
    · intro c l z
      rcases z with e | z
      · exact e.elim
      · have := od_tame z
        refine decide_eq_decide.2 ⟨fun h => h.imp_right fun ⟨a, ha, hm⟩ => ?_,
          fun h => h.imp_right fun ⟨a, ha, hm⟩ => ⟨a, List.mem_cons_of_mem _ ha, hm⟩⟩
        rcases List.mem_cons.1 ha with rfl | ha
        · exact (this hm).elim
        · exact ⟨a, ha, hm⟩
    refine (congrArg (PMF.map _) ((od_raise _).trans ((fixed_map ..).trans
      (congrArg (PMF.map _) (od_gamma _ odGt))))).trans ?_
    rw [PMF.pure_map, PMF.pure_map]
  · simp [Odd, Rare, short_high]
  · simp
end MoulinMajority.OnBytes.Witness

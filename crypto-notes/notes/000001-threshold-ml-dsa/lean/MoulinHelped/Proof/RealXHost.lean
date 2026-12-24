import MoulinHelped.Model.Bytes.Further
noncomputable section
namespace MoulinHelped.ByteMove
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped
open Moulin.Engine (nth)
open Common (Layer Game Nothing)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type}

def Tie (s y : Bytes) : Prop :=
  s = label "tie" ∧ ∃ x : Dig × Omega × Fin 21, y = encode [List.ofFn x.1, pack [(false, 12)] (MoulinMajority.ofP (nth x.2.1)), le 2 x.2.2]

section
variable (k : Kit G) (last : α → State G → X Bool)
def oraPt (z : Ora) : (onBytes k last).Z := .inl (.inr (.inr z))
def funPt (f : Fun) : (onBytes k last).Z := .inr (.inl f)
abbrev HP (β : Type) := Prog (Empty ⊕ (onBytes k last).Z) (Two Nothing (onBytes k last).V) β
def gProg (s y : Bytes) : HP k last Stream :=
  .ask (.inr (funPt k last (.g s y))) fun z =>
    if h : Tie s y then
      let x := h.2.choose; .ask (.inr (oraPt k last (.tie x.1 x.2.1))) fun g => .ret fun n => if n.val < 1280 then nth (g x.2.2) n else z n
    else .ret z
def gPts (s y : Bytes) : List (onBytes k last).Z :=
  funPt k last (.g s y) :: if h : Tie s y then [oraPt k last (.tie h.2.choose.1 h.2.choose.2.1)] else []
end

theorem host_ora (k : Kit G) (last : α → State G → X Bool) (z : Ora) (s : (onBytes k last).σ) :
    (onBytes k last).host (.ora z) s = (·, s) <$> (.ask (.inr (oraPt k last z)) .ret : HP k last z.Ans) := rfl
theorem host_fun (k : Kit G) (last : α → State G → X Bool) (f : Fun) (hf : ∀ s y, f ≠ .g s y) (s : (onBytes k last).σ) :
    (onBytes k last).host (.fn f) s = (·, s) <$> (.ask (.inr (funPt k last f)) .ret : HP k last f.Ans) := by
  cases f with
  | g a b => exact absurd rfl (hf a b)
  | hash y => rfl
  | prf a b y => rfl
theorem host_g (k : Kit G) (last : α → State G → X Bool) (a y : Bytes) (s : (onBytes k last).σ) :
    (onBytes k last).host (.fn (.g a y)) s = (·, s) <$> gProg k last a y := by
  show Prog.ask _ _ = Prog.ask _ _
  congr 1
  funext z
  by_cases h : Tie a y
  · have h' := h
    unfold Tie at h'
    simp only [dif_pos h', dif_pos h]
    rfl
  · have h' := h
    unfold Tie at h'
    simp only [dif_neg h', dif_neg h]
    rfl

theorem host : OraclesForwarded := by
  intro G k α last x hx
  cases x with
  | ora z =>
    exact ⟨[oraPt k last z], .ask (.inr (oraPt k last z)) .ret, by simp, fun _ => trivial, ⟨by simp, fun _ => trivial⟩,
      ⟨by simp, fun _ => trivial⟩, host_ora k last z⟩
  | fn f =>
    cases f with
    | g a y =>
      refine ⟨gPts k last a y, gProg k last a y, ?_, fun z => ?_, ⟨by simp, fun z => ?_⟩, ⟨?_, fun z => ?_⟩,
        host_g k last a y⟩
      · unfold gPts
        split <;> simp only [List.length_cons, List.length_nil] <;> omega
      · dsimp only [gProg]
        split
        · exact fun _ => trivial
        · trivial
      · dsimp only [gProg]
        split
        · exact ⟨by simp, fun _ => trivial⟩
        · trivial
      · have m : funPt k last (.g a y) ∈ gPts k last a y := List.mem_cons_self ..
        simp only [Sum.elim_inr, m, not_true_eq_false, decide_false, Bool.toNat_false, le_refl]
      · dsimp only [gProg]
        split
        · rename_i h
          have m : oraPt k last (.tie h.2.choose.1 h.2.choose.2.1) ∈ gPts k last a y := by
            unfold gPts
            rw [dif_pos h]
            exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
          exact ⟨by simp only [Sum.elim_inr, m, not_true_eq_false, decide_false, Bool.toNat_false, Nat.zero_le], fun _ => trivial⟩
        · trivial
    | hash y =>
      exact ⟨[funPt k last (.hash y)], .ask (.inr (funPt k last (.hash y))) .ret, by simp, fun _ => trivial,
        ⟨by simp, fun _ => trivial⟩, ⟨by simp, fun _ => trivial⟩, host_fun k last _ (by simp)⟩
    | prf a b y =>
      exact ⟨[funPt k last (.prf a b y)], .ask (.inr (funPt k last (.prf a b y))) .ret, by simp, fun _ => trivial,
        ⟨by simp, fun _ => trivial⟩, ⟨by simp, fun _ => trivial⟩, host_fun k last _ (by simp)⟩
  | _ => simp [isOra] at hx
end MoulinHelped.ByteMove

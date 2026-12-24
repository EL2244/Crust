import Sylvanite.Proof.Math.Cost.Law
/-! Ticks do not change what an adversary does. -/
namespace Sylvanite.Cost
open Final Model _root_.Sylvanite.Comp
variable {G σ α : Type} {RG : G → Type}

/-- The adversary without its ticks. -/
def erase (A : timed.Adv G RG α) : Comp (Bytes ⊕ G) (SumR (fun _ => Block) RG) α :=
  A.subst fun
    | .inl (.inl _) => .pure ()
    | .inl (.inr b) => ask (Q := Bytes ⊕ G) (R := SumR (fun _ => Block) RG) (.inl b)
    | .inr g => ask (Q := Bytes ⊕ G) (R := SumR (fun _ => Block) RG) (.inr g)

/-- A game without ticks. -/
def eraseP (c : timed.Prog α) : Comp Bytes (fun _ => Block) α :=
  c.subst fun
    | .inl _ => .pure ()
    | .inr b => ask b

theorem timed_run (c : timed.Prog α) : timed.run c = out (unif _) (eraseP c) [] := by
  rw [Model.run, out, eraseP, run_subst]
  change (PMF.map _ (PMF.pure _)).bind _ = _
  erw [PMF.pure_map, PMF.pure_bind]
  refine run_fst_eq (fun s L => s.2 = L) ?_ c rfl
  rintro (n | b) ⟨u, L⟩ _ rfl
  · change Lift _ _ (PMF.map _ (PMF.pure _)) (PMF.pure _)
    erw [PMF.pure_map]; exact .pure ⟨rfl, rfl⟩
  · have e := run_ask (ro (unif fun _ : Bytes => Block)) b (show Table from L)
    refine .map_left ?_
    erw [e]; exact .refl _ fun _ _ => ⟨rfl, rfl⟩

theorem eraseP_hon (c : Comp Bytes (fun _ => Block) α) : eraseP (hon c) = c := by
  rw [eraseP, hon, subst_subst]; exact subst_ask_id c

theorem erase_cost {A : timed.Adv G RG α} {a n : ℕ} {w : G → ℕ}
    (h : A.Cost (Sum.elim (Sum.elim (fun _ => 0) fun _ => a) w) n) :
    (erase A).Cost (Sum.elim (fun _ => a) w) n :=
  Cost.subst (by rintro ((_ | _) | _); exacts [.pure _ _, Cost.ask _, Cost.ask _]) h

theorem erase_hashes {A : timed.Adv G RG α} {n : ℕ} (h : Hashes A n) :
    (erase A).Cost (Sum.elim (fun _ => 1) fun _ => 0) n := erase_cost h

theorem erase_calls {A : timed.Adv G RG α} {w n} (h : Calls A w n) :
    (erase A).Cost (Sum.elim (fun _ => 0) w) n :=
  erase_cost (h.mono_weight (by rintro ((_ | _) | _) <;> exact le_rfl))

end Sylvanite.Cost

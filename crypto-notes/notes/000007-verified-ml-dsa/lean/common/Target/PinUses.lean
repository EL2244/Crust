import Target.Counted
import Target.IdealA
import Quant.Count.Test
/-! The count of uses of the table is exact for classical algorithms. -/
namespace MlDsa.Target.Pin
open Skel Skel.Q Skel.Dist Classical Quant
open Problems (Y Sb Sol bytesOf sysH)
open Cnt (Key Str)
variable {α : Type}

theorem reads_all {X : Type} (R : Reg X Y) (cs : List Key) (f : List Str → α) :
    Uses cs.length fun sb => (.ret (f (cs.map sb)) : QP R X Y α) := by
  have go : ∀ (cs : List Key) (F : Sb → α), (∀ sb sb', (∀ c ∈ cs, sb c = sb' c) → F sb = F sb') →
      Uses cs.length fun sb => (.ret (F sb) : QP R X Y α) := fun cs => by
    induction cs with
    | nil => exact fun F h => (funext fun sb => congrArg QP.ret (h sb (fun _ _ => 0) nofun)) ▸ Uses.ret (F fun _ _ => 0)
    | cons c cs ih =>
      refine fun F h => .read c fun s => ih (fun sb => F (setAt sb c s)) fun sb sb' e => h _ _ fun d hd => ?_
      unfold setAt
      split
      · rfl
      · next n => exact e d ((List.mem_cons.1 hd).resolve_left n)
  exact go cs _ fun sb sb' e => congrArg f (List.map_congr_left e)

theorem pos_supp {β : Type} {d : Dist β} {f : β → Rat} (h : 0 < d.E f) : ∃ b, d.Supp b ∧ 0 < f b :=
  byContradiction fun n => Rat.not_le.2 h (E_le_const d Rat.le_refl fun b hb => Rat.not_lt.1 fun z => n ⟨b, hb, z⟩)
/-- The chance of g, where all classical queries get the answer 0. -/
noncomputable def odds (T : QP still Bytes Y α) (h : Bytes → Y) (v : still.V) (g : α → Bool) : Rat :=
  ((@QP.born _ _ _ _ _ _ (fun _ _ => propDecidable _) h T v).run (fun (_ : Unit) _ => .pure (fun _ => 0, ())) ()).E fun r => ind (g r.1)
theorem odds_nonneg (T : QP still Bytes Y α) (h v g) : 0 ≤ odds T h v g := E_nonneg _ fun _ => ind_nonneg _
/-- An outcome that is possible under sb stays possible under each table that agrees with sb on some k keys. -/
theorem certificate {k : Nat} {F : Sb → QP still Bytes Y α} (u : Uses k F) (g : α → Bool) : ∀ h v sb, 0 < odds (F sb) h v g →
    ∃ l : List Key, l.length ≤ k ∧ ∀ sb', (∀ c ∈ l, sb' c = sb c) → 0 < odds (F sb') h v g := by
  induction u with
  | ret x => exact fun _ _ _ p => ⟨[], Nat.zero_le _, fun _ _ => p⟩
  | ask x _ ih =>
    intro h v sb p
    simp only [odds, QP.born, Prog.run, E_bind, E_pure] at p ⊢
    exact ih _ h v sb p
  | coin d _ ih =>
    intro h v sb p
    simp only [odds, QP.born, Prog.run, E_bind] at p ⊢
    obtain ⟨b, hb, q⟩ := pos_supp p
    obtain ⟨l, a, z⟩ := ih b hb h v sb q
    exact ⟨l, a, fun sb' e => Cnt.E_pos hb (fun _ => odds_nonneg ..) (z sb' e)⟩
  | meas I _ ih =>
    intro h v sb p
    simp only [odds, QP.born, Prog.run, E_bind] at p ⊢
    obtain ⟨b, hb, q⟩ := pos_supp p
    obtain ⟨l, a, z⟩ := ih b h _ sb q
    exact ⟨l, a, fun sb' e => Cnt.E_pos hb (fun _ => odds_nonneg ..) (z sb' e)⟩
  | qry u _ ih => exact fun h v sb p => ih h _ sb p
  | @read k c F _ ih =>
    intro h v sb p
    have e : ∀ sb' : Sb, sb' c = sb c → setAt sb' c (sb c) = sb' := fun sb' z => funext fun d => by
      unfold setAt; split
      · next y => rw [y, z]
      · rfl
    obtain ⟨l, a, z⟩ := ih (sb c) h v sb (by dsimp only; rw [e sb rfl]; exact p)
    refine ⟨c :: l, Nat.succ_le_succ a, fun sb' y => ?_⟩
    have := z sb' fun d hd => y d (List.mem_cons_of_mem _ hd)
    dsimp only at this
    rwa [e sb' (y c List.mem_cons_self)] at this
  | @call k at' σ f _ _ ih =>
    intro h v sb p
    have e : ∀ sb : Sb, (fun b : still.B => σ (sb (at' b)) b) = id := fun _ => rfl
    simp only [e, odds, QP.born, Prog.run, E_bind] at p ⊢
    obtain ⟨b, hb, q⟩ := pos_supp p
    obtain ⟨l, a, z⟩ := ih h _ sb q
    exact ⟨l, Nat.le_succ_of_le a, fun sb' e => Cnt.E_pos hb (fun _ => odds_nonneg ..) (z sb' e)⟩
  | same _ le e ih =>
    intro h v sb p
    obtain ⟨l, a, z⟩ := ih h v sb (by unfold odds at p ⊢; rwa [← (e sb).1])
    exact ⟨l, Nat.le_trans a le, fun sb' y => by have := z sb' y; unfold odds at this ⊢; rwa [(e sb').1]⟩
theorem needs_all {k : Nat} {cs : List Key} (n : cs.Nodup) (f : List Str → α)
    (one : ∀ a b, a.length = b.length → f a = f b → a = b) (u : Uses k fun sb => (.ret (f (cs.map sb)) : QP still Bytes Y α)) :
    cs.length ≤ k := by
  obtain ⟨l, a, z⟩ := certificate u (fun x => x = f (cs.map fun _ _ => 0)) (fun _ _ => 0) still.v0 (fun _ _ => 0)
    (by simp [odds, QP.born, Prog.run]; decide)
  refine Nat.le_trans (n.length_le_of_subset fun c hc => byContradiction fun m => ?_) a
  have y := z (setAt (fun _ _ => 0) c fun _ => 1) fun d hd => setAt_ne _ _ fun e => m (e ▸ hd)
  simp only [odds, QP.born, Prog.run, E_pure] at y
  have w := one _ _ (by simp) (of_decide_eq_true (p := f (cs.map (setAt (fun _ _ => 0) c fun _ => 1)) = f (cs.map fun _ _ => 0))
    (Bool.of_not_eq_false fun e => by rw [e] at y; exact absurd y (by decide +kernel)))
  have := congrFun (List.map_inj_left.1 w c hc) 0
  rw [setAt_self] at this
  exact absurd this (by decide)
theorem bytes_inj : ∀ a b : List Str, a.length = b.length → a.flatMap bytesOf = b.flatMap bytesOf → a = b
  | [], [], _, _ => rfl
  | x :: a, y :: b, l, e => by
    rw [List.flatMap_cons, List.flatMap_cons] at e
    have z := List.append_inj e (by simp [bytesOf])
    rw [bytes_inj a b (Nat.succ.inj l) z.2, show x = y from funext fun i =>
      Fin.ext (List.map_inj_left.1 z.1 i (List.mem_finRange i))]
theorem exact (cs : List Key) (n : cs.Nodup) (k : Nat) :
    Uses k (fun sb => (.ret ⟨(cs.map sb).flatMap bytesOf, fun _ _ => 0, fun _ => 0, fun _ => 0⟩ : QP still Bytes Y Sol)) ↔ cs.length ≤ k :=
  ⟨needs_all n (fun a => ⟨a.flatMap bytesOf, fun _ _ => 0, fun _ => 0, fun _ => 0⟩) fun a b l e => bytes_inj a b l (congrArg Sol.μ e),
    fun l => .same (reads_all still cs fun a => ⟨a.flatMap bytesOf, fun _ _ => 0, fun _ => 0, fun _ => 0⟩) l fun _ => ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ b => b⟩⟩
theorem blind {B : QRed} (h : ReadsQ 0 B) (sb sb' M t) (g : Sol → Rat) :
    ((B.den.solve sb M t).out sysH).E g = ((B.den.solve sb' M t).out sysH).E g := by
  have e : ∀ sb, ((B.den.solve sb M t).out sysH).E g = _ := fun sb => by
    simp only [QRed.den, Prog.out, sysH, E_map, E_bind, E_pure, Prog.E_run_map]
    exact (Prog.E_run_via _ _ _ _ _ fun r => g r.1).trans (Prog.E_run_bind ..)
  rw [e, e]
  exact E_congr _ fun r => Test.none_same (h M t) rfl sb sb' ..
end MlDsa.Target.Pin

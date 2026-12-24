import Model.PM.Stmt
/-! Fresh values at new points are answers of H. -/
namespace E2E.PM
open MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2
open Lighter (CallS AnsS Vq Got Ph PS Pos Played ysLaw plant takeAll)
open Lighter.Layer (hashAll stock)
namespace Swap
attribute [local irreducible] unifT unif unifP Lighter.Layer.pointsAt Lighter.Layer.select tab

def Sub (τ tb : Table Bytes Y) : Prop := ∀ x, look tb x = none → look τ x = none
theorem sub_cons {τ tb} (h : Sub τ tb) (x : Bytes) (y : Y) : Sub ((x, y) :: τ) ((x, y) :: tb) := fun z hz => by
  simp only [look] at hz ⊢
  split at hz
  · cases hz
  · next e => rw [if_neg e]; exact h z hz
theorem sub_more {τ tb} (h : Sub τ tb) (l : List Bytes) (ys : List Y) : Sub τ (plant l ys tb) := fun z hz => h z (by
  cases e : look tb z with
  | none => rfl
  | some v => rw [Lighter.Layer.SimA.plant_some l ys tb e] at hz; cases hz)
theorem sub_plant : ∀ (l : List Bytes) (ys : List Y) {τ tb}, Sub τ tb → Sub (plant l ys τ) (plant l ys tb)
  | [], _, _, _, h => by simp only [plant]; exact h
  | _ :: _, [], _, _, h => by simp only [plant]; exact h
  | x :: l, y :: ys, τ, tb, h => by
    rw [plant, plant]
    refine sub_plant l ys ?_
    by_cases a : look tb x = none
    · rw [if_pos a, if_pos (h x a)]; exact sub_cons h x y
    · rw [if_neg a]
      split
      · intro z hz
        simp only [look]
        rw [if_neg fun e : x = z => a (e ▸ hz)]; exact h z hz
      · exact h
theorem read_eq {pts : List Bytes} (hn : pts.Nodup) (h32 : pts.length = 32) {τ : Table Bytes Y} (h : ∀ x ∈ pts, look τ x = none)
    (G : List Y × Table Bytes Y → Rat) : ((hashAll pts).run (lazy (univ Y)) τ).E G = ysLaw.E fun ys => G (ys, plant pts ys τ) := by
  refine (Lighter.Layer.Pl.hash_eq pts 32 τ (fun u t => G (u, t)) (by omega)).trans (E_congr_supp fun ys hy => ?_)
  rw [Lighter.Layer.Pl.vals_take pts ys τ hn h, h32, ← iid_length _ _ hy, List.take_length]
variable {sb : Lighter.Ball} {M : Mat}
theorem pts_ok (hA : KL.Apart M) (μ w d) : (KL.pointsAt M μ w d).Nodup ∧ (KL.pointsAt M μ w d).length = 32 := by
  unfold Lighter.Layer.pointsAt; exact Lighter.Layer.Sp.points_ok LF.KL_fit LF.KL_full LF.KL_ok hA μ _
theorem play_le (hA : KL.Apart M) (μ : Y) : ∀ (l : List (Pos × Got)) (live : Bool) (j : Nat) (tb τ : Table Bytes Y), Sub τ tb →
    ∀ (G : (Played × List Plant) × Unit → Rat) (G' : (Played × List Plant) × Table Bytes Y → Rat),
    (∀ r u τ', Sub τ' r.1.tbl → G (r, u) ≤ G' (r, τ')) →
    ((playM srcC sb M μ live j l tb).run (U.fresh ysLaw []) ()).E G ≤ ((playM srcH sb M μ live j l tb).run (lazy (univ Y)) τ).E G'
  | [], _, _, tb, τ, h, G, G', hG => by simp only [playM, run, E_pure]; exact hG _ _ _ h
  | (p, g) :: l, live, j, tb, τ, h, G, G', hG => by
    simp only [playM, run, E_bind]
    refine E_mono _ fun d => ?_
    obtain ⟨hn, h32⟩ := pts_ok hA μ (fun i => g.w i + p.2.2 i) d
    generalize KL.pointsAt M μ (fun i => g.w i + p.2.2 i) d = pts at hn h32
    cases e : pts.any fun x => (look tb x).isSome with
    | true => simp only [if_true, E_run_fail]; exact Rat.le_refl
    | false =>
      have nw : ∀ x ∈ pts, look τ x = none := fun x hx => h x (by
        have := List.any_eq_false.1 e x hx
        cases c : look tb x with
        | none => rfl
        | some _ => rw [c] at this; simp at this)
      simp only [Bool.false_eq_true, if_false, E_run_bind, run, E_bind, E_run_map]
      by_cases a : (live && g.o.isSome) = true
      · simp only [a, if_true, run, E_pure]
        exact E_mono _ fun v => play_le hA μ l _ _ _ _ (sub_more h _ _) _ _ fun r u τ' s => hG _ _ _ s
      · simp only [a, Bool.false_eq_true, if_false]
        cases live
        · simp only [Bool.false_eq_true, if_false, srcC, srcK, srcH, run, E_bind, E_pure, read_eq hn h32 nw]
          exact E_mono _ fun ys => E_mono _ fun v => E_mono _ fun v' =>
            play_le hA μ l _ _ _ _ (sub_plant _ _ h) _ _ fun r u τ' s => hG _ _ _ s
        · simp only [if_true, srcC, srcK, srcH, run, U.fresh, E_bind, E_map, E_pure, read_eq hn h32 nw]
          exact E_mono _ fun ys => play_le hA μ l _ _ _ _ (sub_plant _ _ h) _ _ fun r u τ' s => hG _ _ _ s
def Rel (s : SM × Unit) (s' : SM × Table Bytes Y) : Prop := s'.1 = s.1 ∧ Sub s'.2 s.1.1.low.tbl
theorem step_le (hA : KL.Apart M) (ka : Lighter.Ans) (D : Lighter.Laws) (s : SM × Unit) (s' : SM × Table Bytes Y) (q : CallS) (h : Rel s s')
    (f : AnsS × SM × Unit → Rat) (f' : AnsS × SM × Table Bytes Y → Rat) (hf : ∀ a t t', Rel t t' → f (a, t) ≤ f' (a, t')) :
    (wrap (srv srcC sb M true ka D) (U.fresh ysLaw []) s q).E f ≤ (wrap (srv srcH sb M true ka D) (lazy (univ Y)) s' q).E f' := by
  obtain ⟨_, ⟨⟩⟩ := s
  obtain ⟨s, τ⟩ := s'
  obtain ⟨rfl, h⟩ := h
  dsimp only at h
  rw [wrap, wrap, E_map, E_map]
  cases q with
  | base c =>
    cases c with
    | hash x =>
      simp only [srv]
      cases e : look s.1.low.tbl x with
      | some v => simp only [run, E_pure]; exact hf _ _ _ ⟨rfl, h⟩
      | none =>
        simp only [E_run_map, srcC, srcK, srcH, askH, run, E_bind, E_pure, E_lazy_none (h x e)]
        unfold unifT
        exact E_mono _ fun y => hf _ _ _ ⟨rfl, sub_cons h x y⟩
    | key => simp only [srv, run, E_pure]; split <;> exact hf _ _ _ ⟨rfl, h⟩
    | convert V =>
      simp only [srv]; split
      · simp only [run, E_bind, E_pure]; exact E_mono _ fun _ => hf _ _ _ ⟨rfl, h⟩
      · simp only [run, E_pure]; exact hf _ _ _ ⟨rfl, h⟩
    | sample row n xa vd =>
      simp only [srv]; split
      · split
        · simp only [run, E_bind]
          refine E_mono _ fun b => ?_
          split
          · simp only [E_run_fail]; exact Rat.le_refl
          · simp only [E_run_map, srcC, srcH, run, U.fresh, E_bind, E_pure]; exact hf _ _ _ ⟨rfl, h⟩
        · simp only [run, E_pure]; exact hf _ _ _ ⟨rfl, h⟩
      · simp only [run, E_pure]; exact hf _ _ _ ⟨rfl, h⟩
    | _ => simp only [srv, Lighter.Layer.inner, run, E_bind, E_pure]; exact hf _ _ _ ⟨rfl, h⟩
  | phase μ l =>
    simp only [srv]; split
    · split
      · simp only [E_run_map]
        exact play_le hA μ _ _ _ _ _ h _ _ fun r u τ' z => hf _ _ _ ⟨rfl, z⟩
      · simp only [run, E_pure]; exact hf _ _ _ ⟨rfl, h⟩
    · simp only [run, E_pure]; exact hf _ _ _ ⟨rfl, h⟩
  | test p => simp only [srv, Lighter.Layer.inner, run, E_bind, E_pure]; split <;> exact hf _ _ _ ⟨rfl, h⟩
  | release p => simp only [srv, Lighter.Layer.inner, run, E_bind, E_pure]; split <;> exact hf _ _ _ ⟨rfl, h⟩
end Swap
theorem stSwap : StSwap := fun H E ρ sd m t hA α T g g0 => by
  unfold valC valH srvT
  refine Rat.le_trans (le_of_eq' (E_run_via _ _ T sM0 () fun r => g r.1)) (Rat.le_trans ?_ (le_of_eq' (E_run_via _ _ T sM0 [] fun r => g r.1).symm))
  exact run_sim Swap.Rel (fun s s' q h f f' hf _ => Swap.step_le hA _ _ s s' q h f f' hf) T _ _ ⟨rfl, fun _ _ => rfl⟩ _ _
    (fun _ _ _ _ => Rat.le_refl) fun _ => g0 _

end E2E.PM

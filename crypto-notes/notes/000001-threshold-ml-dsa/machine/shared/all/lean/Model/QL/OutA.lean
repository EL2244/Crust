import Model.QL.Defs
import Model.PF.Ko
import Model.PF.FilterB
/-! Tables: fresh values at the points of a phase. -/
namespace E2E.QM.Out
open MM Fields Classical Skel Skel.Q Skel.Dist Skel.Prog E2E.PF2
open Lighter (CallS AnsS StS Vq)
open Lighter.Layer (hashAll)

abbrev Tb := Table Bytes Y
noncomputable def stL (A : Mat) : Step (Tb × Tb) (Bytes ⊕ RQ) (Y ⊕ Y) := wrap ((reOf A).stop (univ Y)) (lazy (univ Y))
noncomputable def stR (sb : Lighter.Ball) (A : Mat) (k : Lighter.Key) : Step (Tb × StS) (Bytes ⊕ CallS) (Y ⊕ AnsS) := wrap own (KL.stepS sb A k)
def gv (τ : Tb) (x : Bytes) : Y := (look τ x).getD fun _ => 0
theorem gv_some {τ : Tb} {x : Bytes} (h : (look τ x).isSome) : look τ x = some (gv τ x) := by
  unfold gv; cases e : look τ x with
  | none => rw [e] at h; cases h
  | some y => rfl
variable {A : Mat} {sb : Lighter.Ball} {k : Lighter.Key}
theorem stL_some {ov : Tb} {x : Bytes} {y : Y} (h : look ov x = some y) (τ : Tb) (g) : (stL A (ov, τ) (.inl x)).E g = g (.inl y, (ov, τ)) := by
  unfold stL wrap Re.stop Pubs.askH; simp only [h, run, E_map, E_pure]
theorem stL_none {ov : Tb} {x : Bytes} (h : look ov x = none) (τ : Tb) (g) :
    (stL A (ov, τ) (.inl x)).E g = (lazy (univ Y) τ x).E fun r => g (.inl r.1, (ov, r.2)) := by
  unfold stL wrap Re.stop Pubs.askH; simp only [h, run, E_map, E_bind, E_pure]
theorem stL_draw (ov τ : Tb) (q : RQ) (g) : (stL A (ov, τ) (.inr q)).E g = (unif (univ Y)).E fun d =>
    if (KL.pointsAt A q.1 q.2 d).any fun x => (look ov x).isSome then 0 else
      ((pickProg (fun _ => false) (KL.pointsAt A q.1 q.2 d)).run (lazy (univ Y)) []).E fun r => g (.inr d, (r.2 ++ ov, τ)) := by
  unfold stL wrap Re.stop
  simp only [reOf, run, E_map, E_bind]
  refine E_congr _ fun d => ?_
  by_cases h : ((KL.pointsAt A q.1 q.2 d).any fun x => (look ov x).isSome) = true
  · simp only [h, if_true, E_run_fail]
  · simp only [h, if_false, run, E_bind, E_pure, Bool.false_eq_true]
theorem stR_own (τ : Tb) (σ : StS) (x : Bytes) (g) : (stR sb A k (τ, σ) (.inl x)).E g = (lazy (univ Y) τ x).E fun r => g (.inl r.1, (r.2, σ)) := by
  unfold stR wrap own; simp only [run, E_map, E_bind, E_pure]
theorem stR_ask (τ : Tb) (σ : StS) (q : CallS) (g) : (stR sb A k (τ, σ) (.inr q)).E g = (KL.stepS sb A k σ q).E fun r => g (.inr r.1, (τ, r.2)) := by
  unfold stR wrap own; simp only [run, E_map, E_bind, E_pure]

/-- The table τ' comes from τ by values at the points l. -/
structure Up (l : List Bytes) (τ τ' : Tb) : Prop where
  has : ∀ x ∈ l, (look τ' x).isSome
  oth : ∀ x, x ∉ l → look τ' x = look τ x
  ext : ∀ x y, look τ x = some y → look τ' x = some y
  keys : ∀ e ∈ τ', e ∈ τ ∨ e.1 ∈ l
theorem Up.nil (τ : Tb) : Up [] τ τ := ⟨fun _ h => (nomatch h), fun _ _ => rfl, fun _ _ h => h, fun _ h => .inl h⟩
theorem Up.trans {l l' : List Bytes} {a b c : Tb} (h : Up l a b) (h' : Up l' b c) : Up (l ++ l') a c :=
  ⟨fun x hx => (List.mem_append.1 hx).elim (fun m => by rw [h'.ext _ _ (gv_some (h.has x m))]; rfl) (h'.has x),
   fun x hx => (h'.oth x fun m => hx (List.mem_append_right _ m)).trans (h.oth x fun m => hx (List.mem_append_left _ m)),
   fun x y e => h'.ext _ _ (h.ext _ _ e),
   fun e he => (h'.keys e he).elim (fun m => (h.keys e m).imp id (List.mem_append_left _)) fun m => .inr (List.mem_append_right _ m)⟩
theorem lazy_up {τ : Tb} {x : Bytes} {u : Y × Tb} (h : (lazy (univ Y) τ x).Supp u) : look u.2 x = some u.1 ∧ Up [x] τ u.2 := by
  cases e : look τ x with
  | some v =>
    simp only [lazy, e] at h; rw [supp_pure h]
    exact ⟨e, fun z hz => by rw [List.mem_singleton.1 hz, e]; rfl, fun _ _ => rfl, fun _ _ h => h, fun _ h => .inl h⟩
  | none =>
    simp only [lazy, e] at h
    obtain ⟨y, _, rfl⟩ := supp_map h
    have a : look ((x, y) :: τ) x = some y := by simp only [look, if_true]
    have b : ∀ z, z ≠ x → look ((x, y) :: τ) z = look τ z := fun z hz => by simp only [look]; rw [if_neg fun c => hz c.symm]
    refine ⟨a, fun z hz => by rw [List.mem_singleton.1 hz, a]; rfl, fun z hz => b z fun c => hz (List.mem_singleton.2 c), fun z v hz => ?_, fun c hc => ?_⟩
    · rw [b z fun c => by rw [c, e] at hz; cases hz]; exact hz
    · rcases List.mem_cons.1 hc with rfl | m
      · exact .inr (List.mem_singleton.2 rfl)
      · exact .inl m
theorem hash_on (l : List Bytes) (τ : Tb) (G G' : List Y × Tb → Rat) (h : ∀ r, r.1 = l.map (gv r.2) → Up l τ r.2 → G r ≤ G' r) :
    ((hashAll l).run (lazy (univ Y)) τ).E G ≤ ((hashAll l).run (lazy (univ Y)) τ).E G' := by
  induction l generalizing τ G G' with
  | nil => simp only [hashAll, run, E_pure]; exact h _ rfl (Up.nil τ)
  | cons x l ih =>
    simp only [hashAll, run, E_bind, E_run_map]
    refine E_mono_supp fun u hu => ih u.2 _ _ fun r e hr => h _ ?_ ((lazy_up hu).2.trans hr)
    have a : gv r.2 x = u.1 := by unfold gv; rw [hr.ext _ _ (lazy_up hu).1]; rfl
    simp only [List.map_cons, a, ← e]
theorem tab_law (l : List Bytes) (loc ov : Tb) (h : ∀ x ∈ l, look ov x = none) (G : Tb → Rat) :
    ((pickProg (fun _ => false) l).run (lazy (univ Y)) loc).E (fun r => G (r.2 ++ ov)) =
      ((hashAll l).run (lazy (univ Y)) (loc ++ ov)).E fun r => G r.2 := by
  induction l generalizing loc with
  | nil => simp only [hashAll, pickProg, run, E_pure]
  | cons x l ih =>
    have ih' := fun loc => ih loc fun z hz => h z (List.mem_cons_of_mem _ hz)
    simp only [hashAll, pickProg, run, E_bind, E_run_map, Bool.false_eq_true, if_false]
    have a := look_append loc ov x
    rw [h x List.mem_cons_self] at a
    cases e : look loc x with
    | some y => rw [e] at a; rw [E_lazy_some e, E_lazy_some (y := y) a]; exact ih' loc
    | none => rw [e] at a; rw [E_lazy_none e, E_lazy_none a]; exact E_congr _ fun y => ih' ((x, y) :: loc)
theorem fail_bind {Q B α β : Type} (f : α → Prog Q B β) : (Prog.fail : Prog Q B α).bind f = Prog.fail :=
  congrArg (Prog.coin _) (funext fun b => b.elim)
theorem upR_bind {α β : Type} (T : Prog Bytes Y α) (f : α → Prog Bytes Y β) : upR (T.bind f) = (upR T).bind fun a => upR (f a) := by
  induction T with
  | ret x => rfl
  | ask x c ih =>
    simp only [upR, Prog.bind]
    refine congrArg _ (funext fun a => ?_)
    cases a with
    | inl y => exact ih y
    | inr _ => exact (fail_bind _).symm
  | coin d c ih => simp only [upR, Prog.bind]; exact congrArg _ (funext ih)
theorem run_upR (l : List Bytes) (ov τ : Tb) (h : ∀ x ∈ l, (look ov x).isSome) (g) :
    ((upR (hashAll l)).run (stL A) (ov, τ)).E g = g (l.map (gv ov), (ov, τ)) := by
  induction l generalizing g with
  | nil => simp only [hashAll, upR, run, E_pure, List.map_nil]
  | cons x l ih =>
    simp only [hashAll, upR, run, E_bind, stL_some (gv_some (h x List.mem_cons_self)), Prog.map, upR_bind, E_run_bind]
    rw [ih fun z hz => h z (List.mem_cons_of_mem _ hz)]
    simp only [upR, run, E_pure, List.map_cons]
theorem choose_le (μ : Y) (ws : List Vq) (ov τ : Tb) (f) (f0 : ∀ r, 0 ≤ f r) :
    ((chooseR sb A μ ws).run (stL A) (ov, τ)).E f ≤ ((KL.choose sb A μ ws).run (lazy (univ Y)) ov).E fun r => f (r.1, (r.2, τ)) := by
  induction ws generalizing ov f with
  | nil => simp only [chooseR, Lighter.Layer.choose, run, E_pure]; exact Rat.le_refl
  | cons w l ih =>
    have e : KL.choose sb A μ (w :: l) = .coin (unif (univ Y)) fun d => (hashAll (KL.pointsAt A μ w d)).bind fun ys =>
      (KL.choose sb A μ l).map ((d, if (KL.pointsAt A μ w d).Nodup then KL.select sb ys else none) :: ·) := rfl
    rw [e]
    simp only [chooseR, run, E_bind, stL_draw, E_run_bind, E_run_map]
    refine E_mono _ fun d => ?_
    generalize KL.pointsAt A μ w d = pts
    split
    · exact E_nonneg _ fun _ => E_nonneg _ fun _ => f0 _
    · rename_i c
      have n : ∀ x ∈ pts, look ov x = none := fun x hx => by
        cases e : look ov x with
        | none => rfl
        | some y => exact absurd (List.any_eq_true.2 ⟨x, hx, by rw [e]; rfl⟩) c
      refine Rat.le_trans (le_of_eq' (tab_law pts [] ov n fun tb => ((upR (hashAll pts)).run (stL A) (tb, τ)).E fun r =>
        ((chooseR sb A μ l).run (stL A) r.2).E fun u => f ((d, if pts.Nodup then KL.select sb r.1 else none) :: u.1, u.2))) ?_
      refine hash_on pts ov _ _ fun r e hr => ?_
      rw [run_upR pts r.2 τ hr.has, ← e]
      exact ih r.2 _ fun _ => f0 _
noncomputable def ptsOf (A : Mat) (μ : Y) (ws : List Vq) (ds : List Y) : List Bytes := (ws.zip ds).flatMap fun p => KL.pointsAt A μ p.1 p.2
theorem choose_on (μ : Y) (ws : List Vq) (τ : Tb) (G G') (h : ∀ r, Up (ptsOf A μ ws (r.1.map (·.1))) τ r.2 → G r ≤ G' r) :
    ((KL.choose sb A μ ws).run (lazy (univ Y)) τ).E G ≤ ((KL.choose sb A μ ws).run (lazy (univ Y)) τ).E G' := by
  induction ws generalizing τ G G' with
  | nil => simp only [Lighter.Layer.choose, run, E_pure]; exact h _ (Up.nil τ)
  | cons w l ih =>
    have e : KL.choose sb A μ (w :: l) = .coin (unif (univ Y)) fun d => (hashAll (KL.pointsAt A μ w d)).bind fun ys =>
      (KL.choose sb A μ l).map ((d, if (KL.pointsAt A μ w d).Nodup then KL.select sb ys else none) :: ·) := rfl
    rw [e]
    simp only [run, E_bind, E_run_bind, E_run_map]
    exact E_mono _ fun d => hash_on _ τ _ _ fun r _ hr => ih r.2 _ _ fun u hu => h _ (hr.trans hu)
theorem readF_run (l : List Bytes) (τ : Tb) (σ : StS) (h : ∀ x ∈ l, (look σ.low.tbl x).isSome) (g) :
    ((readF l).run (stR sb A k) (τ, σ)).E g = g (l.map fun x => (x, gv σ.low.tbl x), (τ, σ)) := by
  induction l generalizing g with
  | nil => simp only [readF, run, E_pure, List.map_nil]
  | cons x l ih =>
    simp only [readF, askF, run, E_bind, stR_ask, Lighter.Layer.stepS, Lighter.Layer.step, E_map,
      E_lazy_some (gv_some (h x List.mem_cons_self)), E_run_map]
    exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) _
theorem look_read (l : List Bytes) (v : Bytes → Y) (o : Tb) (z : Bytes) :
    look ((l.map fun x => (x, v x)) ++ o) z = if z ∈ l then some (v z) else look o z := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.cons_append, look, ih, List.mem_cons]
    by_cases e : x = z
    · subst e; simp
    · simp only [e, if_false, show ¬ z = x from fun c => e c.symm, false_or]
end E2E.QM.Out

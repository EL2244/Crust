import Model.QM.HideDef
import Model.PF2.Pool
namespace Skel.Q.Pl
open Skel Skel.Dist Skel.Prog Classical
set_option linter.unusedSectionVars false
variable {I K X Y : Type} [DecidableEq I] [DecidableEq K] [DecidableEq X] (P : Pool I K X) (uY : List Y)
abbrev St (I K X Y : Type) := Pool.St I K X Y

noncomputable def valsD (s : St I K X Y) (i : I) : Dist (List Y) :=
  match look s.vals i with | some l => .pure l | none => iid (unif uY) (P.len i)
noncomputable def keyD (s : St I K X Y) (i : I) : Dist K := match look s.opened i with | some k => .pure k | none => P.law
noncomputable def law (s : St I K X Y) (i : I) : Dist (K × List Y) := (keyD P s i).bind fun k => (valsD P uY s i).map fun l => (k, l)
noncomputable def D (s : St I K X Y) : Dist (I → K × List Y) := prodF (law P uY s) (fun _ => (P.k0, [])) P.ix
noncomputable def setV (s : St I K X Y) (i : I) (l : List Y) : St I K X Y :=
  match look s.vals i with | some _ => s | none => { s with vals := (i, l) :: s.vals }
noncomputable def setK (s : St I K X Y) (i : I) (k : K) (l : List Y) : St I K X Y :=
  match look s.opened i with | some _ => s | none => { s with ov := (P.pts i k).zip l ++ s.ov, opened := (i, k) :: s.opened }
def ent (u : I → K × List Y) (i : I) : Table X Y := (P.pts i (u i).1).zip (u i).2
noncomputable def W (s : St I K X Y) (u : I → K × List Y) : Table X Y :=
  (P.ix.filter fun i => decide (look s.opened i = none)).flatMap (ent P u)
noncomputable def sI (s : St I K X Y) (q : PQ I K) : Dist (PA K Y × St I K X Y) :=
  if q.at ∉ P.ix then .zero else match q with
    | .encResp i => (valsD P uY s i).map fun l => (.vals l, setV s i l)
    | .opn i => (valsD P uY s i).bind fun l => (keyD P s i).map fun k => (.key k l, setK P (setV s i l) i k l)
    | .test i x => .pure (.bit (decide (look s.opened i = some x)), s)
noncomputable def sR (s : St I K X Y) (u : I → K × List Y) (q : PQ I K) : Dist (PA K Y × St I K X Y) :=
  if q.at ∉ P.ix then .zero else match q with
    | .encResp i => .pure (.vals (u i).2, setV s i (u i).2)
    | .opn i => .pure (.key (u i).1 (u i).2, setK P (setV s i (u i).2) i (u i).1 (u i).2)
    | .test i x => .pure (.bit (decide (x = (u i).1)), s)
def cost : PQ I K → Nat | .test .. => 1 | _ => 0
noncomputable def hider : Hider X Y (PQ I K) (PA K Y) (St I K X Y) (I → K × List Y) :=
  ⟨fun _ => True, D P uY, W P, (·.ov), sI P uY, sR P, cost⟩

theorem setV_opened (s : St I K X Y) (i : I) (l : List Y) : (setV s i l).opened = s.opened := by unfold setV; split <;> rfl
theorem setV_ov (s : St I K X Y) (i : I) (l : List Y) : (setV s i l).ov = s.ov := by unfold setV; split <;> rfl
theorem setK_vals (s : St I K X Y) (i : I) (k : K) (l : List Y) : (setK P s i k l).vals = s.vals := by unfold setK; split <;> rfl
theorem look_cons_ne {A B : Type} [DecidableEq A] {a a' : A} (b : B) (t : Table A B) (h : a' ≠ a) : look ((a, b) :: t) a' = look t a' := by
  simp only [look]; rw [if_neg fun e => h e.symm]
theorem look_cons_self {A B : Type} [DecidableEq A] (a : A) (b : B) (t : Table A B) : look ((a, b) :: t) a = some b := by simp only [look, if_true]
theorem setV_look (s : St I K X Y) {i j : I} (l : List Y) (h : j ≠ i) : look (setV s i l).vals j = look s.vals j := by
  unfold setV; split
  · rfl
  · exact look_cons_ne _ _ h
theorem setK_look (s : St I K X Y) {i j : I} (k : K) (l : List Y) (h : j ≠ i) : look (setK P s i k l).opened j = look s.opened j := by
  unfold setK; split
  · rfl
  · exact look_cons_ne _ _ h
theorem setV_self {s : St I K X Y} {i : I} {l : List Y} (h : (valsD P uY s i).Supp l) : valsD P uY (setV s i l) i = .pure l := by
  unfold valsD at h
  cases e : look s.vals i with
  | some l' => rw [e] at h; have := supp_pure h; subst this; simp only [valsD, setV, e]
  | none => simp only [valsD, setV, e, look_cons_self]
theorem setK_self {s s' : St I K X Y} {i : I} {k : K} (l : List Y) (h : (keyD P s i).Supp k) (e' : s'.opened = s.opened) :
    keyD P (setK P s' i k l) i = .pure k := by
  unfold keyD at h
  cases e : look s.opened i with
  | some l' => rw [e] at h; have := supp_pure h; subst this; simp only [keyD, setK, e', e]
  | none => simp only [keyD, setK, e', e, look_cons_self]

/-- The mean over all other indices. -/
noncomputable def rest (s : St I K X Y) (i : I) (G : (I → K × List Y) → Rat) (x : K × List Y) : Rat :=
  (prodF (setAt (law P uY s) i (Dist.pure (P.k0, []))) (fun _ => (P.k0, [])) P.ix).E fun e => G (setAt e i x)
variable {P uY}
theorem D_at (hn : P.ix.Nodup) {i : I} (hi : i ∈ P.ix) {s s' : St I K X Y} (h : ∀ j, j ≠ i → law P uY s' j = law P uY s j)
    (G : (I → K × List Y) → Rat) : (D P uY s').E G = (keyD P s' i).E fun k => (valsD P uY s' i).E fun l => rest P uY s i G (k, l) := by
  have e : setAt (law P uY s') i (Dist.pure (P.k0, [])) = setAt (law P uY s) i (Dist.pure (P.k0, [])) := funext fun j => by
    by_cases c : j = i
    · subst c; rw [setAt_self, setAt_self]
    · rw [setAt_ne _ _ c, setAt_ne _ _ c, h j c]
  unfold D
  rw [prodF_extract _ _ hn hi (P.k0, []) G, e]
  simp only [law, E_bind, E_map, rest]
theorem rest_self (s : St I K X Y) (i : I) (G : K × List Y → (I → K × List Y) → Rat) (x : K × List Y) :
    rest P uY s i (fun u => G (u i) u) x = rest P uY s i (G x) x := by
  unfold rest; simp only [setAt_self]
theorem key_le (hn : P.ix.Nodup) {i : I} (hi : i ∈ P.ix) {s : St I K X Y} (c : look s.opened i = none) {f : K → Rat} (hf : ∀ k, 0 ≤ f k) :
    (D P uY s).E (fun u => f (u i).1) ≤ P.law.E f := by
  rw [D_at hn hi (s := s) (fun _ _ => rfl)]
  simp only [keyD, c]
  refine E_mono _ fun k => E_le_const _ (hf k) fun l _ => ?_
  rw [rest_self s i (fun x _ => f x.1)]
  exact E_le_const _ (hf k) fun _ _ => Rat.le_refl

theorem le_add0 {a b : Rat} (h : 0 ≤ b) : a ≤ a + b := by grind
theorem ok {ε ε' m : Rat} (G : P.Good ε ε' m) (x0 : X) : (hider P uY).Ok ε ε' where
  e0 := Rat.le_trans (lsum_nonneg fun _ _ => E_nonneg _ fun _ => ind_nonneg _) (G.hit x0)
  e1 := Rat.le_trans (E_nonneg _ fun _ => ind_nonneg _) (G.one P.k0)
  keep := fun _ _ _ _ _ => trivial
  hit := fun s x _ => by
    refine Rat.le_trans (E_le_lsum_of_cover _ P.ix (h := fun i u => if look s.opened i = none then ind (decide (x ∈ P.pts i (u i).1)) else 0)
      fun u _ => ?_) (Rat.le_trans (lsum_le fun i hi => ?_) (G.hit x))
    · have nn : ∀ i ∈ P.ix, 0 ≤ (if look s.opened i = none then ind (decide (x ∈ P.pts i (u i).1)) else 0) := fun i _ => by
        split
        · exact ind_nonneg _
        · exact Rat.le_refl
      cases e : look (W P s u) x with
      | none =>
        show ind (look (W P s u) x).isSome ≤ _
        rw [e, Option.isSome_none, ind_false]; exact lsum_nonneg nn
      | some y =>
        obtain ⟨z, hz, rfl⟩ := look_ne_none (τ := W P s u) (x := x) (by rw [e]; simp)
        obtain ⟨i, hi, hz⟩ := List.mem_flatMap.1 hz
        obtain ⟨hi, c⟩ := List.mem_filter.1 hi
        refine Rat.le_trans (ind_le_one _) (Rat.le_trans (le_of_eq' ?_) (le_lsum_of_mem nn hi))
        rw [if_pos (of_decide_eq_true c), decide_eq_true (List.of_mem_zip (a := z.1) (b := z.2) hz).1]; rfl
    · by_cases c : look s.opened i = none
      · simp only [c, if_true]
        exact key_le G.nodup hi c (f := fun k => ind (decide (x ∈ P.pts i k))) fun _ => ind_nonneg _
      · simp only [c, if_false, E_zero]
        exact E_nonneg _ fun _ => ind_nonneg _
  step := fun s q F c _ hF => by
    have c0 : 0 ≤ c := Rat.le_trans (hF (.bit true) s fun _ => (P.k0, [])).1 (hF _ _ _).2
    have e1 : 0 ≤ ε' := Rat.le_trans (E_nonneg _ fun _ => ind_nonneg _) (G.one P.k0)
    show (D P uY s).E (fun u => (sR P s u q).E fun r => F r.1 r.2 u) ≤
      (sI P uY s q).E (fun r => (D P uY r.2).E (F r.1 r.2)) + cost q * ε' * c
    unfold sR sI
    by_cases hi : q.at ∈ P.ix
    case neg =>
      simp only [hi, not_false_eq_true, if_true, E_zero_dist, E_zero, Rat.zero_add]
      exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg e1) c0
    simp only [hi, not_true_eq_false, if_false]
    cases q with
    | encResp i =>
      replace hi : i ∈ P.ix := hi
      refine Rat.le_trans ?_ (le_add0 (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg e1) c0))
      simp only [E_pure, E_map]
      rw [D_at G.nodup hi (s := s) (fun _ _ => rfl), E_comm]
      refine le_of_eq' (E_congr_supp fun l hl => ?_)
      rw [D_at G.nodup hi (s := s) (s' := setV s i l) (fun j hj => by simp only [law, keyD, valsD, setV_opened, setV_look s l hj])]
      have a : valsD P uY (setV s i l) i = .pure l := setV_self P uY hl
      have b : keyD P (setV s i l) i = keyD P s i := by simp only [keyD, setV_opened]
      show _ = (keyD P (setV s i l) i).E fun k => (valsD P uY (setV s i l) i).E _
      rw [a, b]
      simp only [E_pure]
      exact E_congr _ fun k => rest_self s i (fun x u => F (.vals x.2) (setV s i x.2) u) (k, l)
    | opn i =>
      replace hi : i ∈ P.ix := hi
      refine Rat.le_trans ?_ (le_add0 (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg e1) c0))
      simp only [E_pure, E_map, E_bind]
      rw [D_at G.nodup hi (s := s) (fun _ _ => rfl), E_comm]
      refine le_of_eq' (E_congr_supp fun l hl => E_congr_supp fun k hk => ?_)
      rw [D_at G.nodup hi (s := s) (s' := setK P (setV s i l) i k l) (fun j hj => by
        simp only [law, keyD, valsD, setK_vals, setK_look P _ k l hj, setV_opened, setV_look s l hj])]
      have a : valsD P uY (setK P (setV s i l) i k l) i = .pure l := by
        have := setV_self P uY hl
        unfold valsD at this ⊢
        rw [setK_vals]; exact this
      have b : keyD P (setK P (setV s i l) i k l) i = .pure k := setK_self P l hk (setV_opened ..)
      show _ = (keyD P (setK P (setV s i l) i k l) i).E fun k' => (valsD P uY (setK P (setV s i l) i k l) i).E _
      rw [a, b]
      simp only [E_pure]
      exact rest_self s i (fun x u => F (.key x.1 x.2) (setK P (setV s i x.2) i x.1 x.2) u) (k, l)
    | test i x =>
      simp only [E_pure, cost]
      have hi' : i ∈ P.ix := hi
      cases e : look s.opened i with
      | some k =>
        have : (D P uY s).E (fun u => F (.bit (decide (x = (u i).1))) s u) = (D P uY s).E (F (.bit (decide (some k = some x))) s) := by
          refine E_congr_supp fun u hu => ?_
          obtain ⟨k', h1, h2⟩ := supp_bind (prodF_supp hu i hi')
          obtain ⟨l, _, h3⟩ := supp_map h2
          simp only [keyD, e] at h1
          have := supp_pure h1
          subst this
          have d : decide (x = (u i).1) = decide (some k' = some x) := by
            rw [h3]; exact decide_eq_decide.2 ⟨fun a => by rw [a], fun a => (Option.some.inj a).symm⟩
          rw [d]
        rw [this]
        have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := 1)) e1) c0
        grind
      | none =>
        have a : (D P uY s).E (fun u => F (.bit (decide (x = (u i).1))) s u) ≤
            (D P uY s).E (fun u => F (.bit false) s u + ind (decide (x = (u i).1)) * c) := E_mono _ fun u => by
          have h1 := hF (.bit true) s u
          have h2 := hF (.bit false) s u
          cases decide (x = (u i).1)
          · simp only [ind_false]; grind
          · simp only [ind_true]; grind
        rw [E_add, E_mul_right] at a
        have b := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans
          (key_le (uY := uY) G.nodup hi' e (f := fun k => ind (decide (x = k))) fun _ => ind_nonneg _) (G.one x)) c0
        have d : decide ((none : Option K) = some x) = false := by simp
        rw [d]
        have o : ((1 : Nat) : Rat) = 1 := rfl
        rw [o, Rat.one_mul]
        exact Rat.le_trans a (Rat.add_le_add_left.2 b)

end Skel.Q.Pl

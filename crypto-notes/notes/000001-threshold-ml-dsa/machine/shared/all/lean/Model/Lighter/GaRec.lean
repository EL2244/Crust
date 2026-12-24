import Model.Lighter.GaMass
/-! All coins of a presignature are drawn at Sample. -/
namespace Lighter
open Skel Sig E2E Classical Skel.Dist Skel.Prog
open Sig.Assemble (coef toq)
namespace GaRec

theorem ksim_run {Q A α σ σ' : Type} {st : Step σ Q A} {st' : Step σ' Q A} (cmp : σ → Dist σ')
    (h : ∀ s q (G : A × σ' → Rat), (st s q).E (fun r => (cmp r.2).E fun s' => G (r.1, s')) = (cmp s).E fun s' => (st' s' q).E G)
    (T : Prog Q A α) (s : σ) (G : α × σ' → Rat) :
    (T.run st s).E (fun r => (cmp r.2).E fun s' => G (r.1, s')) = (cmp s).E fun s' => (T.run st' s').E G := by
  induction T generalizing s with
  | ret x => simp only [run, E_pure]
  | ask q k ih =>
    simp only [run, E_bind]
    rw [← h s q fun r => ((k r.1).run st' r.2).E G]
    exact E_congr _ fun r => ih r.1 r.2
  | coin d k ih =>
    simp only [run, E_bind]
    rw [E_comm]
    exact E_congr _ fun b => ih b s

section
variable {J Ev : Type} [DecidableEq J]
theorem prodF_append (k : J → Dist Ev) (e₀ : J → Ev) (u v : List J) (G : (J → Ev) → Rat) :
    (prodF k e₀ (u ++ v)).E G = (prodF k e₀ v).E fun e => (prodF k e u).E G := by
  induction u generalizing G with
  | nil => simp only [List.nil_append, prodF, E_pure]
  | cons j u ih =>
    simp only [List.cons_append, prodF, E_bind, E_map]
    rw [E_comm (prodF k e₀ v)]
    exact E_congr _ fun x => ih _
theorem prodF_out {k : J → Dist Ev} {e₀ : J → Ev} {u : List J} {e : J → Ev} (h : (prodF k e₀ u).Supp e) (j : J) (hj : j ∉ u) :
    e j = e₀ j := by
  induction u generalizing e with
  | nil => rw [supp_pure h]
  | cons i u ih =>
    obtain ⟨x, _, h⟩ := supp_bind h
    obtain ⟨e', he', rfl⟩ := supp_map h
    have hne : j ≠ i := fun a => hj (by rw [a]; exact List.mem_cons_self)
    rw [setAt_ne _ _ hne]
    exact ih he' fun a => hj (List.mem_cons_of_mem _ a)
end

def glue {Ev : Type} (n : Nat) (b : Nat → Ev) (e : Nat × Nat → Ev) : Nat × Nat → Ev := fun j => if j.1 = n then b j.2 else e j
theorem glue_set {Ev : Type} (n a : Nat) (b : Nat → Ev) (e : Nat × Nat → Ev) (x : Ev) :
    setAt (glue n b e) (n, a) x = glue n (setAt b a x) e := by
  funext j
  obtain ⟨i, c⟩ := j
  unfold setAt glue
  by_cases h1 : i = n <;> by_cases h2 : c = a <;> simp [h1, h2]
theorem prodF_block {Ev : Type} (k : Nat × Nat → Dist Ev) (d : Ev) (n : Nat) (e : Nat × Nat → Ev) (he : ∀ a, e (n, a) = d)
    (l : List Nat) (G : (Nat × Nat → Ev) → Rat) :
    (prodF k e (l.map fun a => (n, a))).E G = (prodF (fun a => k (n, a)) (fun _ => d) l).E fun b => G (glue n b e) := by
  induction l generalizing G with
  | nil =>
    simp only [List.map_nil, prodF, E_pure]
    congr 1
    funext j
    obtain ⟨i, c⟩ := j
    unfold glue
    by_cases h : i = n
    · subst h; simp [he]
    · simp [h]
  | cons a l ih =>
    simp only [List.map_cons, prodF, E_bind, E_map]
    refine E_congr _ fun x => ?_
    rw [ih]
    exact E_congr _ fun b => by rw [glue_set]

def idx : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => ((List.range 32).map fun a => (n, a)) ++ idx n
theorem mem_idx (n : Nat) (j : Nat × Nat) : j ∈ idx n ↔ j.1 < n ∧ j.2 < 32 := by
  obtain ⟨i, a⟩ := j
  induction n with
  | zero => simp [idx]
  | succ n ih =>
    simp only [idx, List.mem_append, List.mem_map, List.mem_range, ih, Prod.mk.injEq]
    constructor
    · rintro (⟨c, hc, rfl, rfl⟩ | h)
      · omega
      · omega
    · intro h
      by_cases e : i = n
      · exact .inl ⟨a, h.2, e.symm, rfl⟩
      · exact .inr (by omega)
theorem idx_nodup (n : Nat) : (idx n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    unfold idx
    refine List.nodup_append.2 ⟨?_, ih, ?_⟩
    · exact List.Pairwise.map _ (fun a b h e => h (Prod.mk.inj e).2) List.nodup_range
    · intro x hx y hy e
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
      subst e
      have := ((mem_idx n _).1 hy).1
      exact Nat.lt_irrefl _ this

variable (K : Layer) (sb : Ball) (A : Mat) (s : Nat → Int)
noncomputable def recs (nb : Nat) (pre : Nat × Nat → Pre) : Dist (Nat × Nat → Rec) :=
  prodF (fun j => K.recOf sb A s (pre j)) (fun _ => .done) (idx nb)
noncomputable def cmp (σ : Flat Pre) : Dist (Flat Rec) := (recs K sb A s σ.nb σ.pre).map fun e => ⟨σ.tbl, σ.used, σ.stage, σ.nb, e⟩
noncomputable def rest (nb : Nat) (pre : Nat × Nat → Pre) (j : Nat × Nat) : Dist (Nat × Nat → Rec) :=
  prodF (setAt (fun j => K.recOf sb A s (pre j)) j (.pure .done)) (fun _ => .done) (idx nb)
theorem E_cmp (σ : Flat Pre) (G : Flat Rec → Rat) :
    (cmp K sb A s σ).E G = (recs K sb A s σ.nb σ.pre).E fun e => G ⟨σ.tbl, σ.used, σ.stage, σ.nb, e⟩ := E_map _ _ _
theorem cmp_mass (σ : Flat Pre) : (cmp K sb A s σ).mass = 1 := by
  unfold mass
  rw [E_cmp]
  exact prodF_mass _ (fun _ => K.recOf_mass sb A s _) _
theorem recs_at {nb : Nat} (pre : Nat × Nat → Pre) {j : Nat × Nat} (hj : j ∈ idx nb) (G : (Nat × Nat → Rec) → Rat) :
    (recs K sb A s nb pre).E G = (K.recOf sb A s (pre j)).E fun x => (rest K sb A s nb pre j).E fun e => G (setAt e j x) :=
  prodF_extract _ _ (idx_nodup nb) hj _ G
theorem recs_set {nb : Nat} (pre : Nat × Nat → Pre) {j : Nat × Nat} (hj : j ∈ idx nb) (p : Pre) (G : (Nat × Nat → Rec) → Rat) :
    (recs K sb A s nb (setAt pre j p)).E G = (K.recOf sb A s p).E fun x => (rest K sb A s nb pre j).E fun e => G (setAt e j x) := by
  rw [recs_at K sb A s _ hj, setAt_self]
  have : rest K sb A s nb (setAt pre j p) j = rest K sb A s nb pre j := by
    unfold rest
    congr 1
    funext i
    by_cases h : i = j
    · subst h; simp only [setAt_self]
    · simp only [setAt_ne _ _ h]
  rw [this]
theorem recs_add (nb : Nat) (pre : Nat × Nat → Pre) (b : Nat → Pre) (G : (Nat × Nat → Rec) → Rat) :
    (recs K sb A s (nb + 1) (glue nb b pre)).E G = (recs K sb A s nb pre).E fun e =>
      (prodF (fun a => K.recOf sb A s (b a)) (fun _ => .done) (List.range 32)).E fun c => G (glue nb c e) := by
  unfold recs
  rw [idx, prodF_append]
  rw [prodF_congr (k' := fun j => K.recOf sb A s (pre j)) _ (fun j hj => by
    have : j.1 ≠ nb := Nat.ne_of_lt ((mem_idx nb j).1 hj).1
    simp only [glue, this, if_false]; exact Eqv.refl _)]
  refine E_congr_supp fun e he => ?_
  rw [prodF_block _ .done nb e fun a => prodF_out he _ fun h => Nat.lt_irrefl _ ((mem_idx nb _).1 h).1]
  simp only [glue, if_true]

theorem E_smp (R : Row) (f xa void) (G : (Nat → Rec) → Rat) : ((K.realLaws sb A s).smp R f xa void).E G = R.blockLaw.E fun x =>
    (prodF (fun a => K.recOf sb A s (if void a then .done else .fresh R f (R.nonce x a) (xa a))) (fun _ => .done) (List.range 32)).E G :=
  E_bind _ _ _
attribute [local irreducible] Row.blockLaw prodF Row.trial Row.rounded ysLaw masked recs rest lazy
variable (sd tt : Nat → Nat)
def Goal (σ : Flat Pre) (q : Call) (G : Ans × Flat Rec → Rat) : Prop :=
  (K.stepL sb A s true sd tt σ q).E (fun r => (cmp K sb A s r.2).E fun s' => G (r.1, s'))
    = (cmp K sb A s σ).E fun s' => (K.stepR sb A sd tt (K.realLaws sb A s) s' q).E G

theorem g_hash (σ x G) : Goal K sb A s sd tt σ (.hash x) G := by
  simp only [Goal, Layer.stepL, Layer.stepR, E_map, E_cmp]
  exact E_comm _ _ _
theorem g_key (σ G) : Goal K sb A s sd tt σ .key G := by
  simp only [Goal, Layer.stepL, Layer.stepR, E_cmp]
  by_cases h : σ.stage = 0
  · simp only [h, if_true, E_map]
    exact E_comm _ _ _
  · simp only [h, if_false, E_pure]
theorem g_conv (σ V G) : Goal K sb A s sd tt σ (.convert V) G := by
  simp only [Goal, Layer.stepL, Layer.stepR, E_cmp]
  by_cases h : σ.stage = 1
  · simp only [h, if_true, E_map]
    exact E_comm _ _ _
  · simp only [h, if_false, E_pure]
theorem g_smp (σ row f xa void G) : Goal K sb A s sd tt σ (.sample row f xa void) G := by
  simp only [Goal, Layer.stepL, Layer.stepR, E_cmp]
  cases K.rows[row]? with
  | none => simp only [E_pure]
  | some R =>
    by_cases h : 1 ≤ f ∧ f ≤ 63
    · simp only [if_pos h, E_map, E_smp]
      rw [E_comm (recs K sb A s σ.nb σ.pre)]
      exact E_congr _ fun x => recs_add K sb A s σ.nb σ.pre (fun a => if void a then .done else .fresh R f (R.nonce x a) (xa a))
        fun e => G (.yes, ⟨σ.tbl, σ.used, σ.stage, σ.nb + 1, e⟩)
    · simp only [if_neg h, E_pure]

theorem get_out {P : Type} (σ : Flat P) (d : P) {i a : Nat} (h : ¬ (i < σ.nb ∧ a < 32)) : σ.get d i a = d := if_neg h
theorem get_in {P : Type} (σ : Flat P) (d : P) {i a : Nat} (h : i < σ.nb ∧ a < 32) : σ.get d i a = σ.pre (i, a) := if_pos h
theorem get_set (τ u st nb) (e : Nat × Nat → Rec) {i a : Nat} (h : i < nb ∧ a < 32) (x : Rec) :
    (Flat.mk τ u st nb (setAt e (i, a) x)).get .done i a = x := by
  rw [get_in _ _ h]; exact setAt_self _ _ _
theorem get_none (τ u st nb) (e : Nat × Nat → Rec) {i a : Nat} (h : ¬ (i < nb ∧ a < 32)) :
    (Flat.mk τ u st nb e).get .done i a = .done := get_out _ _ h

theorem trial_swap (R : Row) (t1 t2 t3 t4 : Int) (G : Nat × Nat → Rat) :
    (R.trial t1 t2).E (fun r => G r.1) = (R.trial t3 t4).E fun r => G r.1 := by
  rw [R.trial_fst, R.trial_fst]

theorem g_rel (σ i a G) : Goal K sb A s sd tt σ (.release i a) G := by
  simp only [Goal, Layer.stepL, Layer.stepR, E_cmp]
  by_cases h : i < σ.nb ∧ a < 32
  · have hj : (i, a) ∈ idx σ.nb := (mem_idx _ _).2 h
    rw [get_in _ _ h, recs_at K sb A s σ.pre hj]
    cases hp : σ.pre (i, a) with
    | tested y sel c j =>
      simp only [Layer.recOf, E_pure, get_set _ _ _ _ _ h]
      by_cases hs : sel = some c
      · simp only [hs, if_true, Flat.put, setAt_setAt]
        rw [recs_set K sb A s σ.pre hj]
        simp only [Layer.recOf, E_pure]
      · simp only [hs, if_false]
        rw [recs_at K sb A s σ.pre hj, hp]
        simp only [Layer.recOf, E_pure, hs, if_false]
    | _ =>
      simp only [E_pure]
      rw [recs_at K sb A s σ.pre hj, hp]
      simp only [Layer.recOf, E_pure, E_bind, E_map, get_set _ _ _ _ _ h]
  · simp only [get_out _ _ h, get_none _ _ _ _ _ h, E_pure]

theorem g_test (σ i a c G) : Goal K sb A s sd tt σ (.test i a c) G := by
  simp only [Goal, Layer.stepL, Layer.stepR, E_cmp]
  by_cases h : i < σ.nb ∧ a < 32
  · have hj : (i, a) ∈ idx σ.nb := (mem_idx _ _).2 h
    rw [get_in _ _ h, recs_at K sb A s σ.pre hj]
    cases hp : σ.pre (i, a) with
    | opened R x y sel =>
      simp only [Layer.recOf, E_pure, E_map, get_set _ _ _ _ _ h]
      by_cases hg : K.Good c
      · simp only [hg, if_true, E_map, Flat.put, setAt_setAt, recs_set K sb A s σ.pre hj, Layer.recOf, E_pure]
        by_cases hs : sel = some c
        · subst hs
          simp only [if_true, Option.getD_some, reduceCtorEq, if_false]
        · simp only [hs, if_false]
          exact trial_swap R _ _ _ _ fun v => (rest K sb A s σ.nb σ.pre (i, a)).E fun e =>
            G (.scalars v.1 v.2, ⟨σ.tbl, σ.used, σ.stage, σ.nb, setAt e (i, a) (.tested sel c none)⟩)
      · simp only [hg, if_false, E_pure]
        rw [recs_at K sb A s σ.pre hj, hp]
        simp only [Layer.recOf, E_map]
    | _ =>
      simp only [E_pure]
      rw [recs_at K sb A s σ.pre hj, hp]
      simp only [Layer.recOf, E_pure, E_bind, E_map, get_set _ _ _ _ _ h]
  · simp only [get_out _ _ h, get_none _ _ _ _ _ h, E_pure]

theorem sel_pair {pts : List Bytes} {ys : List Y} {c : Two} (h : K.selOf sb pts ys = some c) : K.pairOf sb ys = c := by
  unfold Layer.selOf at h
  split at h
  · unfold Layer.pairOf; rw [K.select_take sb h]; rfl
  · cases h

theorem open_one (R : Row) (x y : Nat → Int) (pts : List Bytes) (ys : List Y) (Γ : Rec → Rat) :
    (K.recOf sb A s (.opened R x y (K.selOf sb pts ys))).E Γ =
      (R.trial (R.expo s x (K.pairOf sb ys).1) (R.expo s x (K.pairOf sb ys).2)).E fun r =>
        Γ (.opened (K.selOf sb pts ys) r.1 (if K.selOf sb pts ys = none then none else K.outOf s y (K.pairOf sb ys) r.2)) := by
  simp only [Layer.recOf, E_map]
  cases hs : K.selOf sb pts ys with
  | none =>
    simp only [if_true]
    exact trial_swap R _ _ _ _ fun v => Γ (.opened none v none)
  | some c => rw [sel_pair K sb hs]; rfl

theorem g_opn (σ i a μ wa G) : Goal K sb A s sd tt σ (.opn i a μ wa) G := by
  simp only [Goal, Layer.stepL, Layer.stepR, E_cmp]
  by_cases h : i < σ.nb ∧ a < 32
  · have hj : (i, a) ∈ idx σ.nb := (mem_idx _ _).2 h
    rw [get_in _ _ h, recs_at K sb A s σ.pre hj]
    cases hp : σ.pre (i, a) with
    | fresh R f x xa =>
      simp only [if_true, E_bind]
      rw [Layer.recOf]
      simp only [E_bind, E_map, get_set _ _ _ _ _ h]
      rw [E_comm ysLaw]
      refine E_congr _ fun y => ?_
      by_cases hb : ((K.points A μ fun i => K.abar A y i + wa i).any fun x => (look σ.tbl x).isSome) = true
      · simp only [hb, if_true, E_zero_dist, E_zero]
      · simp only [hb, if_false, E_map, E_pure, Flat.put, setAt_setAt, recs_set K sb A s σ.pre hj, Bool.false_eq_true]
        exact E_congr _ fun ys => open_one K sb A s R x y _ ys _
    | _ =>
      simp only [E_pure]
      rw [recs_at K sb A s σ.pre hj, hp]
      simp only [Layer.recOf, E_pure, E_bind, E_map, get_set _ _ _ _ _ h]
  · simp only [get_out _ _ h, get_none _ _ _ _ _ h, E_pure]

theorem g_all (σ q G) : Goal K sb A s sd tt σ q G := by
  cases q with
  | hash x => exact g_hash ..
  | key => exact g_key ..
  | convert V => exact g_conv ..
  | sample row f xa void => exact g_smp ..
  | opn i a μ wa => exact g_opn ..
  | test i a c => exact g_test ..
  | release i a => exact g_rel ..
end GaRec

namespace Layer
variable {K : Layer} {sb : Ball} {A : Mat} {s : Nat → Int}
theorem hop_rec (sd tt : Nat → Nat) (ζ : Int) (T : Prog Call Ans Sol) :
    K.winL sb A s true sd tt ζ T = K.winR sb A s sd tt (K.realLaws sb A s) ζ T := by
  have h := GaRec.ksim_run (GaRec.cmp K sb A s) (GaRec.g_all K sb A s sd tt) T (.init .done)
    fun r => K.fin sb A ζ (K.abar A s) r.1 r.2.tbl r.2.used
  unfold winL winR winOf
  have e1 : ∀ r : Sol × Flat Pre, (GaRec.cmp K sb A s r.2).E (fun s' => K.fin sb A ζ (K.abar A s) r.1 s'.tbl s'.used)
      = K.fin sb A ζ (K.abar A s) r.1 r.2.tbl r.2.used := fun r => by
    have m := GaRec.cmp_mass K sb A s r.2
    unfold mass at m
    rw [GaRec.E_cmp] at m ⊢
    show (GaRec.recs K sb A s r.2.nb r.2.pre).E (fun _ => K.fin sb A ζ (K.abar A s) r.1 r.2.tbl r.2.used) = _
    rw [E_const]
    unfold mass
    rw [m, Rat.one_mul]
  rw [← E_congr _ e1]
  refine h.trans ?_
  rw [GaRec.E_cmp]
  exact E_pure _ _
end Layer
end Lighter

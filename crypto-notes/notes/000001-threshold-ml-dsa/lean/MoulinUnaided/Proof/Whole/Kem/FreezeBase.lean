import Moulin.Proof.Gauss.Core.GuardRedraw
import Moulin.Proof.Layer.Prim.Law
import MoulinUnaided.Proof.Whole.Kem.Plan
open Common Common.ExpandA Shared.Gauss
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.KemCode
open Classical Function
open scoped ENNReal
open Common (Two laws lazy aside avg Tab)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (tab val_ret val_pure val_draw val_ask val_bind val_map avg_map avg_comm avg_const avg_bind' avg_update)
variable {Z Y Q' β ω : Type} {V : Z → Type} {W : Y → Type} {R' : Q' → Type}

def Site.str (x : B 33 ⊕ B 1600) : Bytes := x.elim List.ofFn List.ofFn
theorem Site.str_inj : Injective Site.str := by
  rintro (x | x) (y | y) h <;> simp only [Site.str, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg _ (List.ofFn_injective h)
  · have := congrArg List.length h; rw [List.length_ofFn, List.length_ofFn] at this; omega
  · have := congrArg List.length h; rw [List.length_ofFn, List.length_ofFn] at this; omega
  · exact congrArg _ (List.ofFn_injective h)
def site : Hash → Option Site
  | .inl y => if h : ∃ x, Site.str x = y then some (.inl h.choose) else none
  | .inr p => some (.inr p)
theorem site_str (x : B 33 ⊕ B 1600) : site (.inl (Site.str x)) = some (.inl x) := by
  have h : ∃ x', Site.str x' = Site.str x := ⟨x, rfl⟩
  simp only [site, dif_pos h]; exact congrArg _ (congrArg _ (Site.str_inj h.choose_spec))
theorem site_none {y : Bytes} (h : site (.inl y) = none) (x : B 33 ⊕ B 1600) : Site.str x ≠ y := by
  rintro rfl; rw [site_str] at h; cases h
theorem part_str (t : Table) (x : B 33 ⊕ B 1600) : t.part (.inl (Site.str x)) = some (t.1 x) := by
  have h : ∃ x', Sum.elim List.ofFn List.ofFn x' = Site.str x := ⟨x, rfl⟩
  rw [Table.part, dif_pos h, Site.str_inj h.choose_spec]
theorem part_spot (t : Table) (p : Spot) : t.part (.inr p) = some (t.2 p) := rfl
theorem part_none (t : Table) {y : Bytes} (h : site (.inl y) = none) : t.part (.inl y) = none := by
  have h' : ¬ ∃ x, Sum.elim List.ofFn List.ofFn x = y := fun ⟨x, e⟩ => site_none h x e
  rw [Table.part, dif_neg h']

abbrev Cel (Z Y : Type) := (Hash ⊕ Z) ⊕ Y
abbrev CV (V : Z → Type) (W : Y → Type) := Two (Two Ans V) W
def fillIn (T : Tab (CV V W)) (t : Table) : Tab (CV V W)
  | .inl (.inl z) => (T (.inl (.inl z))).or (t.part z)
  | c => T c
def Bare (T : Tab (CV V W)) : Prop := ∀ z, (site z).isSome → T (.inl (.inl z)) = none
theorem bare_none : Bare (V := V) (W := W) fun _ => none := fun _ _ => rfl

theorem part_some (t : Table) {z : Hash} (h : (site z).isSome) : (t.part z).isSome := by
  rcases z with y | p
  · by_cases e : ∃ x, Site.str x = y
    · obtain ⟨x, rfl⟩ := e; rw [part_str]; rfl
    · dsimp only [site] at h; rw [dif_neg e] at h; cases h
  · rfl
theorem part_of_none (t : Table) {z : Hash} (h : site z = none) : t.part z = none := by
  rcases z with y | p
  · exact part_none t h
  · cases h
variable (ν : (z : Z) → PMF (V z)) (μ : (y : Y) → PMF (W y))
abbrev lawsC : (c : Cel Z Y) → PMF (CV V W c) := laws (laws law ν) μ
theorem fillIn_update {d : DecidableEq (Cel Z Y)} (T : Tab (CV V W)) (t : Table) (c : Cel Z Y) (hc : ∀ z, c = .inl (.inl z) → site z = none)
    (v : CV V W c) : fillIn (@update _ _ d T c (some v)) t = @update _ _ d (fillIn T t) c (some v) := by
  funext c'
  by_cases e : c' = c
  · subst e
    rcases c' with (z | z) | y
    · simp only [fillIn, update_self, Option.some_or]
    · rfl
    · rfl
  · rcases c' with (z | z) | y
    · simp only [fillIn, update_of_ne e]
    · simp only [fillIn, update_of_ne e]
    · simp only [fillIn, update_of_ne e]
theorem bare_update {d : DecidableEq (Cel Z Y)} {T : Tab (CV V W)} (hT : Bare T) (c : Cel Z Y) (hc : ∀ z, c = .inl (.inl z) → site z = none)
    (v : CV V W c) : Bare (@update _ _ d T c (some v)) := fun z hz => by
  by_cases e : (Sum.inl (Sum.inl z) : Cel Z Y) = c
  · rw [hc z e.symm] at hz; cases hz
  · rw [update_of_ne e]; exact hT z hz
theorem fixed_eq (h : (x : Q') → ω → PMF (R' x × ω)) (fin : β → ω → ℝ≥0∞) (t : Table) (p : Mid R' V W β) :
    ∀ s T, Bare T → val (Tool.Hyb.both h (lawsC ν μ)) (fun a u => fin a u.1) p (s, fillIn T t) =
      val (Tool.Hyb.both h (lawsC ν μ)) (fun a u => fin a u.1) (p.via (fixMid t.part)) (s, T) := by
  induction p with
  | ret a => intro s T _; simp only [Prog.via, val_ret]
  | draw q k ih => intro s T hT; simp only [val_draw, Prog.via]; exact congrArg _ (funext fun b => ih b s T hT)
  | ask c k ih =>
    intro s T hT
    rcases c with y | ((z | z) | y)
    · show _ = val _ _ (.ask (.inl y) fun r => (k r).via (fixMid t.part)) _
      simp only [val_ask, Tool.Hyb.both, avg_map]
      exact congrArg _ (funext fun r => ih r.1 r.2 T hT)
    · cases hz : site z with
      | some s₀ =>
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (part_some t (by rw [hz]; rfl))
        have e : fillIn T t (.inl (.inl z)) = some v := by simp only [fillIn, hT z (by rw [hz]; rfl), hv, Option.none_or]
        show _ = val _ _ (((t.part z).elim (call (Sum.inr (Sum.inl (Sum.inl z)))) pure).bind fun r => (k r).via (fixMid t.part)) _
        rw [hv]
        simp only [val_ask, Tool.Hyb.both, tab, e, Option.elim, avg_map, avg_pure]
        exact ih v s T hT
      | none =>
        have hp := part_of_none t hz
        have e : fillIn T t (.inl (.inl z)) = T (.inl (.inl z)) := by simp only [fillIn, hp, Option.or_none]
        have nz : ∀ z', (Sum.inl (Sum.inl z) : Cel Z Y) = .inl (.inl z') → site z' = none := fun z' e => by cases e; exact hz
        show _ = val _ _ (((t.part z).elim (call (Sum.inr (Sum.inl (Sum.inl z)))) pure).bind fun r => (k r).via (fixMid t.part)) _
        rw [hp]
        show _ = val _ _ (.ask (.inr (.inl (.inl z))) fun r => (k r).via (fixMid t.part)) _
        simp only [val_ask, Tool.Hyb.both, avg_map, tab, e]
        cases hT' : T (.inl (.inl z)) with
        | some v => simp only [Option.elim, avg_pure]; exact ih v s T hT
        | none =>
          simp only [Option.elim, avg_map]
          refine congrArg _ (funext fun v => ?_)
          convert ih v s _ (bare_update hT _ nz v) using 3
          exact (fillIn_update T t _ nz v).symm
    · have nz : ∀ z', (Sum.inl (Sum.inr z) : Cel Z Y) = .inl (.inl z') → site z' = none := fun z' e => by cases e
      show _ = val _ _ (.ask (.inr (.inl (.inr z))) fun r => (k r).via (fixMid t.part)) _
      simp only [val_ask, Tool.Hyb.both, avg_map, tab]
      show avg (Option.elim (T (.inl (.inr z))) _ _) _ = avg (Option.elim (T (.inl (.inr z))) _ _) _
      cases hT' : T (.inl (.inr z)) with
      | some v => simp only [Option.elim, avg_pure]; exact ih v s T hT
      | none =>
        simp only [Option.elim, avg_map]
        refine congrArg _ (funext fun v => ?_)
        convert ih v s _ (bare_update hT _ nz v) using 3
        exact (fillIn_update T t _ nz v).symm
    · have nz : ∀ z', (Sum.inr y : Cel Z Y) = .inl (.inl z') → site z' = none := fun z' e => by cases e
      show _ = val _ _ (.ask (.inr (.inr y)) fun r => (k r).via (fixMid t.part)) _
      simp only [val_ask, Tool.Hyb.both, avg_map, tab]
      show avg (Option.elim (T (.inr y)) _ _) _ = avg (Option.elim (T (.inr y)) _ _) _
      cases hT' : T (.inr y) with
      | some v => simp only [Option.elim, avg_pure]; exact ih v s T hT
      | none =>
        simp only [Option.elim, avg_map]
        refine congrArg _ (funext fun v => ?_)
        convert ih v s _ (bare_update hT _ nz v) using 3
        exact (fillIn_update T t _ nz v).symm

def Table.setStr (t : Table) (x : B 33 ⊕ B 1600) (v : Out) : Table := (update t.1 x v, t.2)
def Table.setSpot (t : Table) (p : Spot) (v : ExpandA.Stream) : Table := (t.1, update t.2 p v)
theorem fillIn_str {d : DecidableEq (Cel Z Y)} {T : Tab (CV V W)} (x : B 33 ⊕ B 1600)
    (hT : T (.inl (.inl (.inl (Site.str x)))) = none) (t : Table) (v : Out) :
    fillIn (@update _ _ d T (.inl (.inl (.inl (Site.str x)))) (some v)) t = fillIn T (t.setStr x v) := by
  funext c
  rcases c with ((y | p) | z) | y
  · by_cases e : y = Site.str x
    · subst e; simp only [fillIn, update_self, Option.some_or, hT, Option.none_or, part_str, Table.setStr]
    · have e' : (Sum.inl (Sum.inl (Sum.inl y)) : Cel Z Y) ≠ .inl (.inl (.inl (Site.str x))) := fun h => e (by cases h; rfl)
      have q : (t.setStr x v).part (.inl y) = t.part (.inl y) := by
        by_cases s : ∃ x', Site.str x' = y
        · obtain ⟨x', rfl⟩ := s
          rw [part_str, part_str]
          exact congrArg some (update_of_ne (fun h : x' = x => e (by rw [h])) _ _)
        · rw [part_none t (by dsimp only [site]; rw [dif_neg s]), part_none _ (by dsimp only [site]; rw [dif_neg s])]
      simp only [fillIn, update_of_ne e', q]
  · have e' : (Sum.inl (Sum.inl (Sum.inr p)) : Cel Z Y) ≠ .inl (.inl (.inl (Site.str x))) := fun h => by cases h
    simp only [fillIn, update_of_ne e', part_spot, Table.setStr]
  · have e' : (Sum.inl (Sum.inr z) : Cel Z Y) ≠ .inl (.inl (.inl (Site.str x))) := fun h => by cases h
    simp only [fillIn, update_of_ne e']
  · have e' : (Sum.inr y : Cel Z Y) ≠ .inl (.inl (.inl (Site.str x))) := fun h => by cases h
    simp only [fillIn, update_of_ne e']
theorem fillIn_spot {d : DecidableEq (Cel Z Y)} {T : Tab (CV V W)} (p : Spot) (hT : T (.inl (.inl (.inr p))) = none) (t : Table)
    (v : ExpandA.Stream) : fillIn (@update _ _ d T (.inl (.inl (.inr p))) (some v)) t = fillIn T (t.setSpot p v) := by
  funext c
  rcases c with ((y | q) | z) | y
  · have e' : (Sum.inl (Sum.inl (Sum.inl y)) : Cel Z Y) ≠ .inl (.inl (.inr p)) := fun h => by cases h
    have q : (t.setSpot p v).part (.inl y) = t.part (.inl y) := by
      by_cases s : ∃ x', Site.str x' = y
      · obtain ⟨x', rfl⟩ := s; rw [part_str, part_str]; rfl
      · rw [part_none t (by dsimp only [site]; rw [dif_neg s]), part_none _ (by dsimp only [site]; rw [dif_neg s])]
    simp only [fillIn, update_of_ne e', q]
  · by_cases e : q = p
    · subst e; simp only [fillIn, update_self, Option.some_or, hT, Option.none_or, part_spot, Table.setSpot]
    · have e' : (Sum.inl (Sum.inl (Sum.inr q)) : Cel Z Y) ≠ .inl (.inl (.inr p)) := fun h => e (by cases h; rfl)
      simp only [fillIn, update_of_ne e', part_spot, Table.setSpot, update_of_ne e]
  · have e' : (Sum.inl (Sum.inr z) : Cel Z Y) ≠ .inl (.inl (.inr p)) := fun h => by cases h
    simp only [fillIn, update_of_ne e']
  · have e' : (Sum.inr y : Cel Z Y) ≠ .inl (.inl (.inr p)) := fun h => by cases h
    simp only [fillIn, update_of_ne e']
theorem avg_table (G : Table → ℝ≥0∞) : avg (unif Table) G =
    avg (unif (B 33 ⊕ B 1600 → Out)) fun f => avg (unif (Spot → ExpandA.Stream)) fun g => G (f, g) :=
  Core.Mix.avg_pair G
theorem redraw_str (x : B 33 ⊕ B 1600) (G : Table → ℝ≥0∞) :
    avg (unif Out) (fun v => avg (unif Table) fun t => G (t.setStr x v)) = avg (unif Table) G := by
  simp only [avg_table, Table.setStr]
  exact avg_update x fun f => avg (unif (Spot → ExpandA.Stream)) fun g => G (f, g)
theorem redraw_spot (p : Spot) (G : Table → ℝ≥0∞) :
    avg (unif ExpandA.Stream) (fun v => avg (unif Table) fun t => G (t.setSpot p v)) = avg (unif Table) G := by
  simp only [avg_table, Table.setSpot]
  rw [avg_comm (unif ExpandA.Stream)]
  exact congrArg _ (funext fun f => avg_update p fun g => G (f, g))
theorem unfix (h : (x : Q') → ω → PMF (R' x × ω)) (fin : β → ω → ℝ≥0∞) (p : Mid R' V W β) :
    ∀ s T, val (Tool.Hyb.both h (lawsC ν μ)) (fun a u => fin a u.1) p (s, T) =
      avg (unif Table) fun t => val (Tool.Hyb.both h (lawsC ν μ)) (fun a u => fin a u.1) p (s, fillIn T t) := by
  induction p with
  | ret a => intro s T; simp only [val_ret, avg_const]
  | draw q k ih =>
    intro s T; simp only [val_draw]; rw [avg_comm (unif Table)]; exact congrArg _ (funext fun b => ih b s T)
  | ask c k ih =>
    intro s T
    rcases c with y | (((y | p) | z) | y)
    · simp only [val_ask, Tool.Hyb.both, avg_map]; rw [avg_comm (unif Table)]
      exact congrArg _ (funext fun r => ih r.1 r.2 T)
    · by_cases sx : ∃ x, Site.str x = y
      · obtain ⟨x, rfl⟩ := sx
        simp only [val_ask, Tool.Hyb.both, avg_map, tab]
        cases hT : T (.inl (.inl (.inl (Site.str x)))) with
        | some v =>
          have e (t : Table) : fillIn T t (.inl (.inl (.inl (Site.str x)))) = some v := by simp only [fillIn, hT, Option.some_or]
          simp only [e, Option.elim, avg_pure]; exact ih v s T
        | none =>
          have e (t : Table) : fillIn T t (.inl (.inl (.inl (Site.str x)))) = some (t.1 x) := by
            simp only [fillIn, hT, Option.none_or, part_str]
          simp only [e, Option.elim, avg_pure, avg_map]
          rw [← redraw_str x]
          refine congrArg _ (funext fun v => ?_)
          rw [ih v s]
          refine congrArg _ (funext fun t => ?_)
          rw [fillIn_str x hT, show (t.setStr x v).1 x = v from update_self ..]
      · have hz : site (.inl y) = none := by dsimp only [site]; rw [dif_neg sx]
        have nz : ∀ z', (Sum.inl (Sum.inl (Sum.inl y)) : Cel Z Y) = .inl (.inl z') → site z' = none := fun z' e => by cases e; exact hz
        have e (t : Table) : fillIn T t (.inl (.inl (.inl y))) = T (.inl (.inl (.inl y))) := by
          simp only [fillIn, part_none t hz, Option.or_none]
        simp only [val_ask, Tool.Hyb.both, avg_map, tab, e]
        cases hT : T (.inl (.inl (.inl y))) with
        | some v => simp only [Option.elim, avg_pure]; exact ih v s T
        | none =>
          simp only [Option.elim, avg_map]
          rw [avg_comm]
          refine congrArg _ (funext fun v => ?_)
          rw [ih]
          refine congrArg _ (funext fun t => ?_)
          rw [fillIn_update T t _ nz v]
    · simp only [val_ask, Tool.Hyb.both, avg_map, tab]
      cases hT : T (.inl (.inl (.inr p))) with
      | some v =>
        have e (t : Table) : fillIn T t (.inl (.inl (.inr p))) = some v := by simp only [fillIn, hT, Option.some_or]
        simp only [e, Option.elim, avg_pure]; exact ih v s T
      | none =>
        have e (t : Table) : fillIn T t (.inl (.inl (.inr p))) = some (t.2 p) := by
          simp only [fillIn, hT, Option.none_or, part_spot]
        simp only [e, Option.elim, avg_pure, avg_map]
        rw [← redraw_spot p]
        refine congrArg _ (funext fun v => ?_)
        rw [ih v s]
        refine congrArg _ (funext fun t => ?_)
        rw [fillIn_spot p hT, show (t.setSpot p v).2 p = v from update_self ..]
    · have nz : ∀ z', (Sum.inl (Sum.inr z) : Cel Z Y) = .inl (.inl z') → site z' = none := fun z' e => by cases e
      have e (t : Table) : fillIn T t (.inl (.inr z)) = T (.inl (.inr z)) := rfl
      simp only [val_ask, Tool.Hyb.both, avg_map, tab, e]
      cases hT : T (.inl (.inr z)) with
      | some v => simp only [Option.elim, avg_pure]; exact ih v s T
      | none =>
        simp only [Option.elim, avg_map]
        rw [avg_comm]
        refine congrArg _ (funext fun v => ?_)
        rw [ih]
        refine congrArg _ (funext fun t => ?_)
        rw [fillIn_update T t _ nz v]
    · have nz : ∀ z', (Sum.inr y : Cel Z Y) = .inl (.inl z') → site z' = none := fun z' e => by cases e
      have e (t : Table) : fillIn T t (.inr y) = T (.inr y) := rfl
      simp only [val_ask, Tool.Hyb.both, avg_map, tab, e]
      cases hT : T (.inr y) with
      | some v => simp only [Option.elim, avg_pure]; exact ih v s T
      | none =>
        simp only [Option.elim, avg_map]
        rw [avg_comm]
        refine congrArg _ (funext fun v => ?_)
        rw [ih]
        refine congrArg _ (funext fun t => ?_)
        rw [fillIn_update T t _ nz v]
theorem frozen : Frozen := fun _ _ _ _ _ _ _ _ ν μ h fin p s => by
  simp only [Tool.Hyb.val_aside]
  exact (unfix ν μ h fin p s _).trans (congrArg _ (funext fun t => fixed_eq ν μ h fin t p s _ bare_none))
end MoulinUnaided.Whole.Pairwise.KemCode

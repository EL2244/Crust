import Common.Tools.Mean
import MoulinHelped.Adaptive.Proof.WrapPair
/-! # Lists of streams for pads, drawn again -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {P P' : Transcript G → Prop} {l l₀ : Pads G} {d : Transcript G} {π : Table G}

/-- The streams l differ from l₀ only between parties outside C, on transcripts where P fails. -/
def Akin (C : Finset (Party G)) (P : Transcript G → Prop) (l₀ l : Pads G) : Prop :=
  List.Forall₂ (fun y y' => y'.1 = y.1 ∧ ∀ a b, P y.1 ∨ a ∈ C ∨ b ∈ C → y'.2 a b = y.2 a b) l₀ l
theorem Akin.lookup (h : Akin C P l₀ l) (d : Transcript G) : (l.lookup d).isSome = (l₀.lookup d).isSome ∧
    ∀ a b, P d ∨ a ∈ C ∨ b ∈ C → (l.lookup d).getD 0 a b = (l₀.lookup d).getD 0 a b := by
  induction h with
  | nil => exact ⟨rfl, fun _ _ _ => rfl⟩
  | @cons y y' _ _ e _ ih =>
    obtain ⟨J, T⟩ := y; obtain ⟨J', T'⟩ := y'
    obtain ⟨rfl, e⟩ : J' = J ∧ _ := e
    by_cases hI : d = J'
    · subst hI; simp only [List.lookup_cons_self]; exact ⟨rfl, e⟩
    · have : (d == J') = false := beq_false_of_ne hI
      simp only [List.lookup_cons, this]; exact ih
/-- The streams of one transcript. -/
def anew (C : Finset (Party G)) (P : Transcript G → Prop) (y : Transcript G × Table G) : PMF (Table G) :=
  if P y.1 then PMF.pure y.2 else (unif (Table G)).map (merge C y.2)
/-- The streams between parties outside C are drawn again on each transcript where P fails. -/
def redrawn (C : Finset (Party G)) (P : Transcript G → Prop) : Pads G → PMF (Pads G)
  | [] => PMF.pure []
  | y :: l => (anew C P y).bind fun T => (redrawn C P l).map ((y.1, T) :: ·)
theorem redrawn_akin : ∀ l₀ l, l ∈ (redrawn C P l₀).support → Akin C P l₀ l
  | [], l, h => by cases (PMF.mem_support_pure_iff _ _).1 h; exact .nil
  | y :: l₀, l, h => by
    obtain ⟨T, hT, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    obtain ⟨l', hl, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    refine .cons ⟨rfl, fun a b hab => ?_⟩ (redrawn_akin l₀ l' hl)
    unfold anew at hT
    split_ifs at hT with hP
    · cases (PMF.mem_support_pure_iff _ _).1 hT; rfl
    · obtain ⟨T', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hT
      exact if_pos (hab.resolve_left hP)
theorem redrawn_congr : ∀ l₀ : Pads G, (∀ I ∈ l₀.map (·.1), P I ↔ P' I) → redrawn C P l₀ = redrawn C P' l₀
  | [], _ => rfl
  | y :: l, h => by
    rw [redrawn, redrawn, redrawn_congr l fun I hI => h I (List.mem_cons_of_mem _ hI), anew, anew, propext (h y.1 List.mem_cons_self)]
theorem merge_law : (unif (Table G)).bind (fun T => (unif (Table G)).map (merge C T)) = unif (Table G) := by
  let e : Table G × Table G ≃ Table G × Table G :=
    { toFun y := (merge C y.1 y.2, merge C y.2 y.1), invFun y := (merge C y.1 y.2, merge C y.2 y.1)
      left_inv y := Prod.ext (funext₂ fun a b => by simp only [merge]; split_ifs <;> rfl) (funext₂ fun a b => by simp only [merge]; split_ifs <;> rfl)
      right_inv y := Prod.ext (funext₂ fun a b => by simp only [merge]; split_ifs <;> rfl) (funext₂ fun a b => by simp only [merge]; split_ifs <;> rfl) }
  have fst : (unif (Table G × Table G)).map Prod.fst = unif (Table G) := by
    rw [Common.unif_prod, PMF.map_bind]
    simp only [PMF.map_comp]
    exact (congrArg _ (funext fun a => PMF.map_const _ _)).trans (PMF.bind_pure _)
  refine Eq.trans ?_ fst
  rw [← Common.unif_map_equiv e, PMF.map_comp, Common.unif_prod, PMF.map_bind]
  simp only [PMF.map_comp]
  rfl
theorem redrawn_append (y : Transcript G × Table G) : ∀ l : Pads G,
    redrawn C P (l ++ [y]) = (anew C P y).bind fun T => (redrawn C P l).map (· ++ [(y.1, T)])
  | [] => by simp only [List.nil_append, redrawn, PMF.pure_map]
  | x :: l => by
    simp only [List.cons_append, redrawn, redrawn_append y l, PMF.map_bind, PMF.map_comp]
    exact PMF.bind_comm _ _ _
theorem redrawn_new : (unif (Table G)).bind (fun T => redrawn C P (l ++ [(d, T)])) =
    (redrawn C P l).bind fun L => (unif (Table G)).map fun T => L ++ [(d, T)] := by
  have e : (unif (Table G)).bind (fun T => anew C P (d, T)) = unif (Table G) := by
    simp only [anew]
    split_ifs
    exacts [PMF.bind_pure _, merge_law]
  simp only [redrawn_append]
  rw [← PMF.bind_bind, e]
  exact PMF.bind_comm _ _ _
theorem redrawn_open (hP : ¬ P d) (hP' : ∀ J, P' J ↔ P J ∨ J = d) : ∀ l : Pads G, (l.map (·.1)).Nodup →
    redrawn C P l = (unif (Table G)).bind fun T => redrawn C P' (relink C l d T)
  | [], _ => (PMF.bind_const _ _).symm
  | (J, T₀) :: l, nd => by
    rw [List.map_cons, List.nodup_cons] at nd
    by_cases e : J = d
    · subst e
      have k (T : Table G) : (l.map fun y => if y.1 = J then (y.1, merge C y.2 T) else y) = l :=
        (List.map_congr_left fun y hy => if_neg fun e : y.1 = J => nd.1 (e ▸ List.mem_map_of_mem (f := (·.1)) hy)).trans (List.map_id l)
      have k' : redrawn C P' l = redrawn C P l :=
        redrawn_congr l fun I hI => (hP' I).trans (or_iff_left fun e => nd.1 (e ▸ hI))
      simp only [relink, List.map_cons, if_true, k, redrawn, anew, if_neg hP, if_pos ((hP' J).2 (.inr rfl)), PMF.pure_bind, k', PMF.bind_map]
      rfl
    · have := redrawn_open hP hP' l nd.2
      simp only [relink] at this
      simp only [relink, List.map_cons, if_neg e, redrawn, anew, this, PMF.map_bind, propext ((hP' J).trans (or_iff_left e))]
      exact PMF.bind_comm _ _ _
theorem mean_seq {α β : Type} (p : PMF β) (f : β → PMF α) (φ : α → ℝ≥0∞) : avg (p.bind f) φ = avg p fun b => avg (f b) φ := avg_bind p f φ
theorem mean_swap {α β : Type} (p : PMF α) (p' : PMF β) (f : α → β → ℝ≥0∞) :
    avg p (fun a => avg p' fun b => f a b) = avg p' fun b => avg p fun a => f a b := by
  unfold avg
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => mul_left_comm ..
theorem lookup_last (h : l.lookup d = none) : (l ++ [(d, π)]).lookup d = some π := by
  rw [List.lookup_append, h, List.lookup_cons_self]; rfl
theorem key_new (h : l.lookup d = none) : d ∉ l.map (·.1) := fun e => by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 e
  exact bne_iff_ne.1 (List.lookup_eq_none_iff.1 h y hy) rfl
theorem linkLaw_mem {y} (hy : y ∈ (linkLaw l d).support) : y.2.lookup d = some y.1 ∧ ((l.map (·.1)).Nodup → (y.2.map (·.1)).Nodup) := by
  unfold linkLaw at hy
  rcases hl : l.lookup d with _ | T <;> rw [hl] at hy
  · obtain ⟨T, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    refine ⟨lookup_last hl, fun nd => ?_⟩
    rw [List.map_append, List.nodup_append_comm]
    exact List.nodup_cons.2 ⟨key_new hl, nd⟩
  · cases (PMF.mem_support_pure_iff _ _).1 hy
    exact ⟨hl, id⟩
theorem relink_keys : (relink C l d π).map (·.1) = l.map (·.1) := by
  rw [relink, List.map_map]
  exact List.map_congr_left fun y _ => by simp only [comp]; split_ifs <;> rfl
theorem relink_lookup : (relink C l d π).lookup d = (l.lookup d).map (merge C · π) := by
  unfold relink
  induction l with
  | nil => rfl
  | cons y l ih =>
    obtain ⟨J, T⟩ := y
    by_cases e : J = d
    · subst e; simp only [List.map_cons, if_true, List.lookup_cons_self, Option.map_some]
    · have : (d == J) = false := beq_false_of_ne (Ne.symm e)
      simp only [List.map_cons, if_neg e, List.lookup_cons, this, ih]
theorem again_mem {Q : Prop} {y y'} (hy : y' ∈ (again C Q d y).support) :
    (y.2.lookup d = some y.1 → y'.2.lookup d = some y'.1) ∧ y'.2.map (·.1) = y.2.map (·.1) := by
  unfold again at hy
  split_ifs at hy
  · obtain ⟨T, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact ⟨fun e => by rw [relink_lookup, e]; rfl, relink_keys⟩
  · cases (PMF.mem_support_pure_iff _ _).1 hy
    exact ⟨id, rfl⟩
theorem redrawn_link (Ψ : Pads G → ℝ≥0∞) :
    avg (redrawn C P l) (fun L => avg (linkLaw L d) fun y => Ψ y.2) = avg (linkLaw l d) fun y => avg (redrawn C P y.2) Ψ := by
  have k (L) (hL : L ∈ (redrawn C P l).support) := ((redrawn_akin _ _ hL).lookup d).1
  rcases hl : l.lookup d with _ | T
  · rw [linkLaw, hl, Option.elim_none, avg_map]
    refine Eq.trans ?_ (mean_seq (unif (Table G)) (fun T => redrawn C P (l ++ [(d, T)])) Ψ)
    rw [redrawn_new, mean_seq]
    refine avg_congr_on fun L hL => ?_
    have := k L hL
    rw [hl, Option.isSome_none, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at this
    rw [linkLaw, this, Option.elim_none, avg_map, avg_map]
    rfl
  · rw [linkLaw, hl, Option.elim_some, avg_pure]
    refine avg_congr_on fun L hL => ?_
    have := k L hL
    rw [hl, Option.isSome_some] at this
    obtain ⟨T', e⟩ := Option.isSome_iff_exists.1 this
    rw [linkLaw, e, Option.elim_some, avg_pure]
/-- The streams on d are read at once where Q holds, and else at pairs that meet C alone. -/
theorem link_late {Q : Prop} (nd : (l.map (·.1)).Nodup) (hP' : ∀ J, P' J ↔ P J ∨ Q ∧ J = d) (Φ : Table G → Pads G → ℝ≥0∞)
    (hΦ : ∀ π π', (∀ a b, P' d ∨ a ∈ C ∨ b ∈ C → π' a b = π a b) → Φ π' = Φ π) :
    avg (redrawn C P l) (fun L => avg (linkLaw L d) fun y => Φ y.1 y.2) =
      avg ((linkLaw l d).bind (again C (Q ∧ ¬ P d) d)) fun y => avg (redrawn C P' y.2) (Φ y.1) := by
  let Ψ (L : Pads G) := Φ ((L.lookup d).getD 0) L
  rw [avg_congr_on (F' := fun L => avg (linkLaw L d) fun y => Ψ y.2) fun L _ => avg_congr_on fun y hy => by
    simp only [Ψ, (linkLaw_mem hy).1, Option.getD_some], redrawn_link, mean_seq]
  refine avg_congr_on fun y hy => ?_
  obtain ⟨e, nd'⟩ := linkLaw_mem hy
  rw [avg_congr_on (p := again C (Q ∧ ¬ P d) d y) (F' := fun y => avg (redrawn C P' y.2) Ψ) fun y' hy' => avg_congr_on fun L hL => ?_]
  · unfold again
    split_ifs with h
    · rw [avg_map, redrawn_open (P' := P') h.2 (fun J => (hP' J).trans (or_congr_right (and_iff_right h.1))) _ (nd' nd), mean_seq]
      rfl
    · rw [avg_pure, redrawn_congr (P' := P') _ fun J _ => ((hP' J).trans (or_iff_left_of_imp fun k => ?_)).symm]
      rw [k.2]
      exact by_contra fun n => h ⟨k.1, n⟩
  · have := ((redrawn_akin _ _ hL).lookup d).2
    rw [(again_mem hy').1 e, Option.getD_some] at this
    simp only [Ψ, hΦ _ _ this]
end MoulinHelped.Adaptive.Wrap

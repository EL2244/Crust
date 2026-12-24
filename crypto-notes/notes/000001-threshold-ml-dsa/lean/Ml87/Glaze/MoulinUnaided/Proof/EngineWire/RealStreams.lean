import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.RealPrims
-- A copy of `MoulinUnaided.Proof.EngineWire.RealStreams`, cut to what is used here, with no constant changed.
/-! # One random function as a table of tags and a table of pads -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
open scoped ENNReal
variable {G : Setup} {Γ : Suite G}

abbrev In (G : Setup) := Input G (Digest G) (Name G)
abbrev Table (Γ : Suite G) := Handle G × In G → Option (Γ.Tag × Dealt)
abbrev streamHost (Γ : Suite G) := ro (Z := Handle G × In G) (V := fun _ => Γ.Tag × Dealt) fun _ => unif _
theorem ro_value {X Y : Type} (μ : PMF Y) (x : X) (T : X → Option Y) : ro (V := fun _ => Y) (fun _ => μ) x T = value μ T x := by
  cases h : T x with
  | some v => rw [ro_some _ h, value_some_r _ h]
  | none => rw [ro_none _ h, value_none_r _ h]
theorem update_other {X Y : Type} (T : X → Y) {x z : X} (h : z ≠ x) (v : Y) :
    @update _ _ (fun a b => propDecidable (a = b)) T x v z = T z := @update_of_ne _ _ (_) _ _ h _ _
/-- The table of streams, read as tags at echoes and as pads at encryptions. -/
def Splits (T : Table Γ) (A : In G → Option Γ.Tag) (S : Name G × Party G × Party G → Option Dealt) : Prop :=
  (∀ y, (T (handle (.inl y), .inl y)).map (·.1) = A (.inl y)) ∧ ∀ y, (T (handle (.inr y), .inr y)).map (·.2) = S y
variable {T : Table Γ} {A : In G → Option Γ.Tag} {S : Name G × Party G × Party G → Option Dealt}
theorem read_tag (h : Splits T A S) (y) : Coupled (fun r r' => r.1.1 = r'.1 ∧ Splits r.2 r'.2 S) 1 0
    (streamHost Γ (handle (.inl y), .inl y) T) (value (unif _) A (.inl y)) := by
  have e := h.1 y
  cases hT : T (handle (.inl y), .inl y) with
  | some v => rw [streamHost, ro_value, value_some_r _ hT, value_some_r _ (by rw [← e, hT]; rfl)]; exact .pure ⟨rfl, h⟩
  | none =>
    rw [streamHost, ro_value, value_none_r _ hT, value_none_r _ (by rw [← e, hT]; rfl)]
    intro F F' _ hF
    rw [mean_map, mean_map, one_mul, add_zero, mean_unif_prod]
    refine mean_mono _ fun a _ => mean_le _ fun b _ => hF _ _ ⟨rfl, fun z => ?_, fun z => ?_⟩
    · by_cases c : z = y
      · subst c; simp
      · dsimp only
        rw [update_other _ (fun e => c (Sum.inl.inj (Prod.ext_iff.1 e).2)), update_other _ (fun e => c (Sum.inl.inj e))]; exact h.1 z
    · dsimp only; rw [update_of_ne (fun e => by cases (Prod.ext_iff.1 e).2)]; exact h.2 z
theorem read_pad (h : Splits T A S) (y) : Coupled (fun r r' => r.1.2 = r'.1 ∧ Splits r.2 A r'.2) 1 0
    (streamHost Γ (handle (.inr y), .inr y) T) (value (unif _) S y) := by
  have e := h.2 y
  cases hT : T (handle (.inr y), .inr y) with
  | some v => rw [streamHost, ro_value, value_some_r _ hT, value_some_r _ (by rw [← e, hT]; rfl)]; exact .pure ⟨rfl, h⟩
  | none =>
    rw [streamHost, ro_value, value_none_r _ hT, value_none_r _ (by rw [← e, hT]; rfl)]
    intro F F' _ hF
    rw [mean_map, mean_map, one_mul, add_zero, mean_unif_prod, mean_comm]
    refine mean_mono _ fun a _ => mean_le _ fun b _ => hF _ _ ⟨rfl, fun z => ?_, fun z => ?_⟩
    · dsimp only; rw [update_of_ne (fun e => by cases (Prod.ext_iff.1 e).2)]; exact h.1 z
    · by_cases c : z = y
      · subst c; simp
      · dsimp only
        rw [update_other _ (fun e => c (Sum.inr.inj (Prod.ext_iff.1 e).2)), update_other _ c]; exact h.2 z
theorem read_pads (k : Named Γ) (s : Name G) (i : Party G) (l : List (Party G)) (a : Dealt) (h : Splits T A S) :
    Coupled (fun r r' => a - r.1.sum = r'.1 ∧ Splits r.2 A r'.2) 1 0
      (lawWith (streamHost Γ) (l.mapM fun j => (·.2) <$> stream k i j (.inr (s, j, i))) T)
      (Seals.less (unif _) id ((l.filter (· ∉ G.C)).map (s, ·, i))
        (a - ((l.filter (· ∈ G.C)).map fun j => (k.read i j (.inr (s, j, i))).2).sum) S) := by
  induction l generalizing a T S with
  | nil => exact .pure ⟨rfl, h⟩
  | cons j l ih =>
    rw [List.mapM_cons, lawWith_seq]
    by_cases c : j ∈ G.C
    · rw [stream, if_pos c, List.filter_cons_of_neg (by simpa), List.filter_cons_of_pos (by simpa), List.map_cons, List.sum_cons,
        ← sub_sub]
      intro F F' h1 hF
      rw [map_pure, mean_bind, mean_lawWith_pure, bind_pure_comp, lawWith_map, mean_map]
      exact ih _ h _ _ (fun _ => h1 _) fun r r' e => hF _ _ ⟨by rw [← e.1, List.sum_cons, sub_sub], e.2⟩
    · rw [stream, if_neg c, List.filter_cons_of_pos (by simpa), List.filter_cons_of_neg (by simpa), List.map_cons, Seals.less,
        lawWith_map, lawWith_call, PMF.bind_map]
      refine ((read_pad h (s, j, i)).bind fun r r' e => ?_).mono (fun _ _ => id) (one_mul _).le (zero_add _).le
      intro F F' h1 hF
      rw [Function.comp, bind_pure_comp, lawWith_map, mean_map, id, sub_right_comm, ← e.1]
      exact ih _ e.2 _ _ (fun _ => h1 _) fun r r' e => hF _ _ ⟨by rw [← e.1, List.sum_cons, sub_sub], e.2⟩
theorem sort_filter (P : Finset (Party G)) (p : Party G → Prop) [DecidablePred p] :
    (P.sort (· ≤ ·)).filter (p ·) = (P.filter p).sort (· ≤ ·) :=
  List.Perm.eq_of_pairwise' ((pairwise_sort ..).filter _) (pairwise_sort ..)
    ((List.perm_ext_iff_of_nodup ((sort_nodup ..).filter _) (sort_nodup ..)).2 fun a => by simp)
theorem sum_sort {M : Type} [AddCommMonoid M] (P : Finset (Party G)) (f : Party G → M) :
    ((P.sort (· ≤ ·)).map f).sum = ∑ j ∈ P, f j := by
  rw [((sort_perm_toList ..).map f).sum_eq, Finset.sum_map_toList]
def Agree (u : (Named Γ × Tosses.State Γ.plan) × Table Γ) (z : Gadgets Γ) : Prop :=
  u.1.1 = z.named ∧ u.1.2 = z.toss ∧ Splits u.2 z.tags (Seals.streams z.sealed)
theorem coupled_map {α β α' β' : Type} {R : α → β → Prop} {R' : α' → β' → Prop} {p : PMF α} {q : PMF β} {f : α → α'} {g : β → β'}
    (c : Coupled R 1 0 p q) (h : ∀ a b, R a b → R' (f a) (g b)) : Coupled R' 1 0 (p.map f) (q.map g) :=
  .map (c.mono h le_rfl le_rfl)
theorem step_streams (x : Prim Γ) (u) (z : Gadgets Γ) (h : Agree u z) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Agree r.2 r'.2) 1 0 (under (streamHost Γ) primitives x u) (forms true true x z) := by
  obtain ⟨⟨k, t⟩, T⟩ := u
  obtain ⟨rfl, rfl, h⟩ : k = z.named ∧ t = z.toss ∧ Splits T _ _ := h
  cases x with
  | tag e i j d x =>
    simp only [under, primitives, forms, stream, lawWith_map, PMF.map_comp]
    split_ifs
    · exact (congrArg (fun p => Coupled _ 1 0 p _) (PMF.pure_map ..)).mpr (.pure ⟨rfl, rfl, rfl, h⟩)
    · rw [lawWith_call]; exact coupled_map (read_tag h _) fun r r' e => ⟨e.1, rfl, rfl, e.2⟩
  | test e j i d x t =>
    simp only [under, primitives, forms, stream, lawWith_map, PMF.map_comp, Tags.host, if_true]
    split_ifs
    · exact (congrArg (fun p => Coupled _ 1 0 p _) (PMF.pure_map ..)).mpr (.pure ⟨rfl, rfl, rfl, h⟩)
    · rw [lawWith_call]; exact coupled_map (read_tag h _) fun r r' e => ⟨congrArg (· = t) e.1, rfl, rfl, e.2⟩
  | encrypt s i j m =>
    simp only [under, primitives, forms, gadgets, stream, lawWith_map, PMF.map_comp]
    split_ifs
    · exact (congrArg (fun p => Coupled _ 1 0 p _) (PMF.pure_map ..)).mpr (.pure ⟨rfl, rfl, rfl, h⟩)
    · rw [lawWith_call]
      have c := coupled_map (f := fun r => (m + r.1.2, r.2)) (g := fun r => (m + r.1, r.2))
        (R' := fun r r' => r.1 = r'.1 ∧ Splits r.2 z.tags r'.2) (read_pad h (s, i, j)) fun r r' e => ⟨congrArg (m + ·) e.1, e.2⟩
      rw [show PMF.map _ (value _ (Seals.streams z.sealed) _) = _ from Seals.real_eq (.encrypt (s, i, j) m) z.sealed] at c
      exact coupled_map c.of_map fun r r' e => ⟨e.1, rfl, rfl, e.2⟩
  | receive s i sum =>
    simp only [under, primitives, forms, gadgets, lawWith_map, PMF.map_comp]
    have c := read_pads z.named s i ((s.1.old.erase i).sort (· ≤ ·)) sum h
    rw [sort_filter, sort_filter, sum_sort, filter_mem_eq_inter, filter_notMem_eq_sdiff,
      show Seals.less _ _ _ _ (Seals.streams z.sealed) = _ from Seals.real_eq (.receive _ _) z.sealed, ← PMF.map_id (lawWith ..)] at c
    exact coupled_map c.of_map fun r r' e => ⟨e.1, rfl, rfl, e.2⟩
  | toss x =>
    simp only [under, primitives, forms, lawWith_map, lawWith_sample, PMF.map_comp]
    exact coupled_map (.refl _) fun r r' e => e ▸ ⟨rfl, rfl, rfl, h⟩
  | key n i j y => exact (congrArg (fun p => Coupled _ 1 0 p _) (PMF.pure_map ..)).mpr (.pure ⟨rfl, rfl, rfl, h⟩)
def Gadgets.init (Γ : Suite G) : Gadgets Γ := ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩
/-- All hops on the primitives. -/
theorem prims_le (h : Tosses.Claim) {Z : Prog (Prim Γ) (Prim.Ans Γ) Prop} {a q n : ℕ} (ha : Z.Calls isTest a) (hq : Z.Calls isHash q)
    (hn : Z.Calls isStep n) : win (under (streamHost Γ) primitives) Z ((fun _ _ _ => default, .init _), fun _ => none) ≤
      win gadgets Z (.init Γ) + (a * (Fintype.card Γ.Tag : ℝ≥0∞)⁻¹ + Tosses.guesses Γ.plan (q + n * 130)) := by
  have c := Coupled.run_mean (c := fun _ => 0) (κ := 1) (δ := 0) (Inv := fun _ => Agree) le_rfl
    (fun x s t _ _ hi => by simpa using step_streams x s t hi) (spent_zero Z)
    (s := ((fun _ _ _ => default, .init _), fun _ => none)) (t := .init Γ) ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩ (F := ind) ind_le_one
  simp only [pow_zero, one_mul, mul_zero, add_zero] at c
  refine c.trans ((tags_le true ha _).trans ((add_le_add_left (tosses_le h hq hn _ rfl) _).trans_eq ?_))
  rw [forms_false, add_assoc, add_comm (Tosses.guesses ..)]
end MoulinUnaided.EngineWire

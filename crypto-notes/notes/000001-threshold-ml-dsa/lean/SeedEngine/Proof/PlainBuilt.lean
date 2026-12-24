import SeedEngine.Proof.PlainWires
import SeedEngine.Proof.PlainRun

/-! Built wires on two hands with the same sources. -/
noncomputable section
namespace SeedEngine.Proof.Plain
open Finset Function Classical Common Setting Setting.Program
variable {G : Setting} [G.Chosen] {P : G.Program} {L : G.Layout} {h h' : G.Hand} {e e' : G.Replies}

/-- Two hands with the same sources and carried values. -/
structure Kin (L : G.Layout) (h h' : G.Hand) : Prop where
  src : ∀ U, L.src (h.t U) = L.src (h'.t U)
  vals : h.vals = h'.vals
  car : h.car = h'.car

/-- The place is an input or kept. -/
def Keeps (P : G.Program) (p : G.Place) : Prop := P.Masked p ∧ ¬ P.Loose p

theorem keeps_input {p j value} (hp : P.role p = .input j value) : Keeps P p :=
  ⟨by simp only [Masked, hp], fun ⟨_, _, _, e⟩ => by rw [hp] at e; cases e⟩

theorem keeps_kept {p S φ} (hp : P.role p = .kept S φ) : Keeps P p :=
  ⟨by simp only [Masked, hp], fun ⟨_, _, _, e⟩ => by rw [hp] at e; cases e⟩

theorem shift_of_not_loose {p} (hp : ¬ P.Loose p) (h : G.Hand) : P.shift h p = (G.kind _).pr (P.masked p none h) := if_neg hp

theorem shift_other {p} (hp : ¬ Keeps P p) (h : G.Hand) : P.shift h p = 0 := by
  by_cases l : P.Loose p
  · exact if_pos l
  · rw [shift_of_not_loose l, masked_other P none h fun m => hp ⟨m, l⟩, map_zero]

section Built
variable {view : G.Replies → G.Replies} {A B : G.Place → Prop}

theorem built_exact (hk : Kin L h h') (hl : h.las = h'.las) (hv : view e = view e')
    (hA : ∀ p, A p → Keeps P p → P.masked p none h = P.masked p none h' ∧ e p = e' p)
    (hB : ∀ p, B p → P.Loose p → P.masked p none h = P.masked p none h') {k : Kind G.H G.σ} {w : G.Wire k}
    (hw : P.Built L view A B w) : P.wire w none h e = P.wire w none h' e' := by
  induction hw with
  | family s F g => simp only [wire_family_none, hk.src]
  | ofSet s U g => simp only [wire_ofSet_none, hk.src, hk.vals, hv]
  | input ha hp => rw [value_input P _ _ hp, value_input P _ _ hp, (hA _ ha (keeps_input hp)).1, (hA _ ha (keeps_input hp)).2]
  | kept ha hp => rw [value_kept P _ _ hp, value_kept P _ _ hp, (hA _ ha (keeps_kept hp)).1, (hA _ ha (keeps_kept hp)).2]
  | loose hb hp => rw [value_loose P _ _ hp, value_loose P _ _ hp, hB _ hb ⟨_, _, _, hp⟩]
  | carry slot s c => rw [wire_carry, wire_carry, hk.car]
  | last s l => rw [wire_last, wire_last, hl]
  | public' s c => rw [wire_public, wire_public, hv]
  | add _ _ _ ih ih' => rw [wire_add_none, wire_add_none, ih, ih']
  | map m _ _ ih => rw [wire_map, wire_map, ih, hv]

theorem built_pr (hk : Kin L h h') (hl : h.las = h'.las) (hV : P.Values h) (hv : view e = view e')
    (hA : ∀ p, A p → Keeps P p → e p + P.shift h p = e' p + P.shift h' p)
    (hB : ∀ p, B p → P.Loose p → (G.kind _).pr (P.masked p none h) = (G.kind _).pr (P.masked p none h'))
    {k : Kind G.H G.σ} {w : G.Wire k} (hw : P.Built L view A B w) :
    k.pr (P.wire w none h e) = k.pr (P.wire w none h' e') := by
  have key : ∀ p, A p → Keeps P p → (G.kind _).pr (P.masked p none h + (G.kind _).up (e p)) =
      (G.kind _).pr (P.masked p none h' + (G.kind _).up (e' p)) := fun p ha hp => by
    have := hA p ha hp
    rw [shift_of_not_loose hp.2, shift_of_not_loose hp.2] at this
    rw [map_add, map_add, Kind.pr_up, Kind.pr_up, add_comm, this, add_comm]
  induction hw with
  | family s F g => simp only [wire_family_none, hk.src]
  | ofSet s U g => simp only [wire_ofSet_none, hk.src, hk.vals, hv]
  | input ha hp => rw [value_input P _ _ hp, value_input P _ _ hp, key _ ha (keeps_input hp)]
  | kept ha hp => rw [value_kept P _ _ hp, value_kept P _ _ hp, key _ ha (keeps_kept hp)]
  | loose hb hp => rw [value_loose P _ _ hp, value_loose P _ _ hp, hB _ hb ⟨_, _, _, hp⟩]
  | carry slot s c => rw [wire_carry, wire_carry, hk.car]
  | last s l => rw [wire_last, wire_last, hl]
  | public' s c => rw [wire_public, wire_public, hv]
  | add _ _ _ ih ih' => rw [wire_add_none, wire_add_none, map_add, map_add, ih, ih']
  | map m hm _ ih =>
    rw [wire_map, wire_map, ← hv]
    exact pr_map_congr (hm _) (wire_mem P _ _ (fun s c => (hV.1 s c).1) hV.2 _)
      (wire_mem P _ _ (fun s c => hk.car ▸ (hV.1 s c).1) (hl ▸ hV.2) _) ih
end Built

section Forms
variable {k : Kind G.H G.σ}

theorem all_mono {φ : G.Form k} {T T' : G.Wire k → Prop} (hφ : φ.All T) (hT : ∀ w, T w → T' w) : φ.All T' :=
  ⟨fun t ht => ⟨hT _ (hφ.1 t ht).1, hT _ (hφ.1 t ht).2.1, (hφ.1 t ht).2.2⟩, fun w hw => hT w (hφ.2 w hw)⟩

theorem all_and {φ : G.Form k} {T T' : G.Wire k → Prop} (hφ : φ.All T) (hφ' : φ.All T') : φ.All fun w => T w ∧ T' w :=
  ⟨fun t ht => ⟨⟨(hφ.1 t ht).1, (hφ'.1 t ht).1⟩, ⟨(hφ.1 t ht).2.1, (hφ'.1 t ht).2.1⟩, (hφ.1 t ht).2.2⟩,
    fun w hw => ⟨hφ.2 w hw, hφ'.2 w hw⟩⟩

theorem linear_exact {ws : List (G.Wire k)} (hw : ∀ w ∈ ws, P.wire w none h e = P.wire w none h' e') :
    P.linear ws 1 none h e = P.linear ws 1 none h' e' := by
  rw [linear_one, linear_one, List.map_congr_left hw]

theorem form_exact {φ : G.Form k} (hφ : φ.All fun w => P.wire w none h e = P.wire w none h' e') :
    P.form φ 1 none h e = P.form φ 1 none h' e' := by
  rw [form_one, form_one, List.map_congr_left hφ.2,
    List.map_congr_left fun t ht => congrArg₂ (· * ·) (hφ.1 t ht).1 (hφ.1 t ht).2.1]

theorem linear_pr {ws : List (G.Wire k)} (hw : ∀ w ∈ ws, k.pr (P.wire w none h e) = k.pr (P.wire w none h' e')) :
    k.pr (P.linear ws 1 none h e) = k.pr (P.linear ws 1 none h' e') := by
  rw [linear_one, linear_one, map_list_sum, map_list_sum, List.map_map, List.map_map]
  exact congrArg _ (List.map_congr_left hw)

theorem form_pr (hk : Kin L h h') (hl : h.las = h'.las) (hV : P.Values h) {φ : G.Form k} (hr : φ.prods ≠ [] → k.Respects)
    (hφ : φ.All fun w => k.pr (P.wire w none h e) = k.pr (P.wire w none h' e')) :
    k.pr (P.form φ 1 none h e) = k.pr (P.form φ 1 none h' e') := by
  have m : ∀ w : G.Wire k, P.wire w none h e ∈ k.W := wire_mem P _ _ (fun s c => (hV.1 s c).1) hV.2
  have m' : ∀ w : G.Wire k, P.wire w none h' e' ∈ k.W := wire_mem P _ _ (fun s c => hk.car ▸ (hV.1 s c).1) (hl ▸ hV.2)
  rw [form_one, form_one, map_add, map_add]
  simp only [map_list_sum, List.map_map]
  refine congrArg₂ (· + ·) (congrArg _ (List.map_congr_left fun t ht => ?_)) (congrArg _ (List.map_congr_left hφ.2))
  exact pr_mul_congr (hr (List.ne_nil_of_mem ht)) (m _) (m' _) (m _) (m' _) (hφ.1 t ht).1 (hφ.1 t ht).2.1
end Forms

theorem streams_held (hk : Kin L h h') {β : Type} {g : (G.Sets → Option G.Stream) → β} (hg : L.Streams g) (j : G.H) :
    g (held j h.t) = g (held j h'.t) := by
  refine hg _ _ fun U => ?_
  unfold held
  split_ifs
  exacts [rfl, congrArg some (hk.src U)]

theorem code_own (hk : Kin L h h') {β : Type} {g : G.Own → β} (hg : L.Code g) (j : G.H) (x : G.Priv) :
    g (P.own j h x) = g (P.own j h' x) := by
  have := streams_held hk (hg (P.mine j h).vals x) j
  unfold own
  rw [this]
  unfold mine
  rw [hk.vals]

theorem bits_exact : G.bits.Exact := by
  rintro _ ⟨v, rfl⟩ hv
  have := G.bits.pr_up v
  rw [show G.bits.up v = ZMod.castHom (dvd_refl 2) G.E v from rfl, hv] at this
  rw [← this, map_zero]

/-! ## The natural matching -/
variable {gap : (G.Sets → Option G.Stream) → G.Vals → G.Replies → G.Replies → G.PerTie}

theorem known_eq {t t' : G.Sets → G.Stream} (ht : known t = known t') {U : G.Sets} (hU : U ≠ G.plus) : t U = t' U := by
  have := congrFun ht U
  unfold known at this
  rw [if_neg hU, if_neg hU] at this
  exact Option.some.inj this

theorem rest_eq {t t' : G.Sets → G.Stream} : (P.natural L gap).rest t = (P.natural L gap).rest t' ↔
    L.src (t G.plus) = L.src (t' G.plus) ∧ ∀ p, P.Masked p → ¬ P.Matched p → P.mask p (t G.plus) = P.mask p (t' G.plus) := by
  unfold natural
  simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  refine and_congr_right fun _ => ⟨fun e p m n => ?_, fun e => funext fun p => ?_⟩
  · have := congrFun e p
    rwa [if_pos ⟨m, n⟩, if_pos ⟨m, n⟩] at this
  · split_ifs with c
    exacts [e p c.1 c.2, rfl]

theorem kin_of_alike (ha : (P.natural L gap).Alike h h') : Kin L h h' := by
  refine ⟨fun U => ?_, ha.2.2.2, ha.2.2.1⟩
  by_cases hU : U = G.plus
  · exact hU ▸ (rest_eq.1 ha.2.1).1
  · rw [known_eq ha.1 hU]

theorem masked_congr {p : G.Place} (hm : ∀ U, P.mask p (h.t U) = P.mask p (h'.t U)) :
    P.masked p none h = P.masked p none h' := by
  unfold masked
  simp only [hm]

theorem masked_of_alike (ha : (P.natural L gap).Alike h h') {p : G.Place}
    (hp : P.Matched p → P.mask p (h.t G.plus) = P.mask p (h'.t G.plus)) : P.masked p none h = P.masked p none h' := by
  by_cases m : P.Masked p
  · refine masked_congr fun U => ?_
    by_cases hU : U = G.plus
    · subst hU
      exact (Classical.em _).elim hp ((rest_eq.1 ha.2.1).2 p m)
    · rw [known_eq ha.1 hU]
  · rw [masked_other P none h m, masked_other P none h' m]

end SeedEngine.Proof.Plain

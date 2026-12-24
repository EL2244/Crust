import Aggregate.Proof.Module
import Refine.Digest.Proof.Game
import Refine.Digest.Proof.Checked

/-! # The code's scheme marks and binds as the model's does -/

noncomputable section
namespace Refine.Digest

open Aeneas Aeneas.Std Aeneas.Std.WP Finset aggregate_digest _root_.Digest Common Classical
open Aggregate (moduleDigest)

variable {Addr : Type}

theorem tableOf_apply (T : Addr → StreamBytes) (α : Addr) : tableOf T α = draws (bytesOf (T α)) := rfl

theorem array_ext {α : Type} [Inhabited α] {N : Usize} {x y : Array α N} (h : ∀ i < N.val, x.val[i]! = y.val[i]!) :
    x = y := by
  refine Aeneas.Std.Array.ext _ _ (List.ext_getElem (by simp) fun i h1 h2 => ?_)
  rw [← getElem!_pos _ i h1, ← getElem!_pos _ i h2]
  exact h i (by simpa using h1)

theorem digits_injective : Function.Injective digits := by
  intro x y h
  have cells : ∀ i < 11, ∀ u < 256, x.val[i]!.val[u]! = y.val[i]!.val[u]! := fun i hi u hu => by
    have := congrFun (congrFun (congrFun h ⟨i / 6, by omega⟩) ⟨i % 6, by omega⟩) ⟨u, hu⟩
    simp only [digits, Matrix.of_apply, Poly.of_apply, Nat.div_add_mod, if_pos hi] at this
    exact UScalar.eq_of_val_eq (by exact_mod_cast this)
  refine array_ext fun i hi => array_ext fun u hu => cells i hi u hu

theorem bind_ok {α β : Type} {r : Result α} {f : α → Result β} {y : β} (h : (r >>= f) = .ok y) :
    ∃ x, r = .ok x ∧ f x = .ok y := by
  cases r with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

theorem slice_spec {α : Type} (l : List α) (h : l.length ≤ 4096) : slice l ⦃ s => s.val = l ⦄ := by
  have big := Rust.usize_big
  rw [slice, dif_pos (by omega)]
  simp [spec_ok]

/-- The matrix that matrix_of reads at one address. -/
def readAt (T : Addr → StreamBytes) (α : Addr) : Result matrix.KeyMatrix := do
  let m ← matrix.matrix_of (bytesOf (T α))
  match m with
  | some m => .ok m
  | none => .fail .panic

theorem matricesAt_eq (T : Addr → StreamBytes) (s : Finset Addr) : matricesAt T s = s.toList.mapM (readAt T) >>= slice := rfl

theorem readAt_spec (T : Addr → StreamBytes) (α : Addr) (h : (matrixOf (tableOf T α)).isSome) :
    readAt T α ⦃ m => HoldsMatrix m (Aggregate.matrices (tableOf T) α) ⦄ := by
  refine spec_bind (matrix_of_spec (bytesOf (T α))) ?_
  rintro _ (⟨rfl, e⟩ | ⟨m, G, rfl, e, hm⟩)
  · rw [tableOf_apply, e] at h; cases h
  · rw [Aggregate.matrices, tableOf_apply, e]
    exact (spec_ok _).2 hm

theorem readAt_ok {T : Addr → StreamBytes} {α : Addr} {m : matrix.KeyMatrix} (h : readAt T α = .ok m) :
    (matrixOf (tableOf T α)).isSome := by
  obtain ⟨r, e, h⟩ := bind_ok h
  obtain ⟨r', e', hr⟩ := spec_imp_exists (matrix_of_spec (bytesOf (T α)))
  obtain rfl : r = r' := by rw [e] at e'; simpa using e'
  rcases hr with ⟨rfl, -⟩ | ⟨m, G, -, hG, -⟩
  · simp at h
  · rw [tableOf_apply, hG]; rfl

theorem readAll_spec (T : Addr → StreamBytes) (l : List Addr) (h : ∀ α ∈ l, (matrixOf (tableOf T α)).isSome) :
    l.mapM (readAt T) ⦃ ms => List.Forall₂ (fun α m => HoldsMatrix m (Aggregate.matrices (tableOf T) α)) l ms ⦄ := by
  induction l with
  | nil => exact (spec_ok _).2 .nil
  | cons α l ih =>
    rw [List.mapM_cons]
    exact spec_bind (readAt_spec T α (h α List.mem_cons_self)) fun m hm =>
      spec_bind (ih fun β hβ => h β (List.mem_cons_of_mem _ hβ)) fun ms hms => (spec_ok _).2 (.cons hm hms)

theorem readAll_ok {T : Addr → StreamBytes} {l : List Addr} {ms : List matrix.KeyMatrix} (h : l.mapM (readAt T) = .ok ms) :
    ∀ α ∈ l, (matrixOf (tableOf T α)).isSome := by
  induction l generalizing ms with
  | nil => simp
  | cons α l ih =>
    rw [List.mapM_cons] at h
    obtain ⟨m, e, h⟩ := bind_ok h
    obtain ⟨ms, e', -⟩ := bind_ok h
    exact List.forall_mem_cons.2 ⟨readAt_ok e, ih e'⟩

/-- The values of f at the members of s, by their places in the list of s. -/
def byPlace {β : Type} [Zero β] (s : Finset Addr) (f : Addr → β) (i : ℕ) : β :=
  if h : i < s.toList.length then f s.toList[i] else 0

theorem matricesAt_spec (T : Addr → StreamBytes) (s : Finset Addr) (hs : s.card ≤ 4096)
    (h : ∀ α ∈ s, (matrixOf (tableOf T α)).isSome) : matricesAt T s ⦃ ms =>
      ms.val.length = s.toList.length ∧ HoldsAll ms (byPlace s (Aggregate.matrices (tableOf T))) ⦄ := by
  rw [matricesAt_eq]
  refine spec_bind (readAll_spec T _ fun α hα => h α (mem_toList.1 hα)) fun l hl => ?_
  have e := hl.length_eq
  refine spec_mono (slice_spec l (by rw [← e, length_toList]; exact hs)) fun ms hms => ⟨by rw [hms, e], fun i hi => ?_⟩
  subst hms
  rw [byPlace, dif_pos (e ▸ hi)]
  exact (List.forall₂_iff_get.1 hl).2 i (e ▸ hi) hi

theorem sum_places {β : Type} [AddCommMonoid β] {s : Finset Addr} {f : Addr → β} {g : ℕ → β}
    (h : ∀ i (hi : i < s.toList.length), g i = f s.toList[i]) : ∑ i ∈ range s.toList.length, g i = ∑ α ∈ s, f α := by
  rw [← Finset.sum_map_toList s f, Finset.sum_range, ← List.sum_ofFn]
  refine congrArg List.sum (List.ext_getElem (by simp) fun i h1 h2 => ?_)
  rw [List.getElem_ofFn, List.getElem_map]
  exact h i _

theorem opens_places {s : Finset Addr} {M : Addr → KeyMatrix} {X : Addr → Digits} {Y : ℕ → Digits} {D : Value}
    (h : ∀ i (hi : i < s.toList.length), Y i = X s.toList[i]) :
    Opens (byPlace s M) (range s.toList.length) D Y ↔ Opens M s D X := by
  have e : ∑ i ∈ range s.toList.length, byPlace s M i * red (Y i) = ∑ α ∈ s, M α * red (X α) :=
    sum_places fun i hi => by rw [byPlace, dif_pos hi, h i hi]
  unfold Opens
  rw [e]
  refine and_congr_left' ⟨fun hY α hα => ?_, fun hX i hi => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_toList.2 hα)
    exact h i hi ▸ hY i (mem_range.2 hi)
  · rw [h i (mem_range.1 hi)]
    exact hX _ (mem_toList.1 (List.getElem_mem _))

theorem trapdoor_place {s : Finset Addr} {M : Addr → KeyMatrix} {α : Addr} {K : Trapdoor} (h : IsTrapdoor M s α K) :
    ∃ j < s.card, IsTrapdoor (byPlace s M) (range s.toList.length) j K := by
  obtain ⟨hα, hs, hK, hE⟩ := h
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (mem_toList.2 hα)
  refine ⟨j, length_toList s ▸ hj, mem_range.2 hj, by rw [card_range, length_toList]; exact hs, hK, fun i hi => ?_⟩
  have hi := mem_range.1 hi
  obtain ⟨E, h1, h2⟩ := hE s.toList[i] (mem_toList.1 (List.getElem_mem _))
  refine ⟨E, h1, ?_⟩
  rw [byPlace, dif_pos hi, h2]
  simp only [s.nodup_toList.getElem_inj_iff]

theorem test_spec (T : Addr → StreamBytes) (s : Finset Addr) (d : digest.Digest) (X : Addr → RustDigits) (hs : s.card ≤ 4096)
    (h : ∀ α ∈ s, (matrixOf (tableOf T α)).isSome) : (matricesAt T s >>= fun ms => slice (s.toList.map X) >>= fun xs =>
      digest.is_opening ms xs d) ⦃ b => b = true ↔
        Opens (Aggregate.matrices (tableOf T)) s (ofWords (words d)) fun α => digits (X α) ⦄ := by
  refine spec_bind (matricesAt_spec T s hs h) fun ms ⟨hl, hm⟩ =>
    spec_bind (slice_spec _ (by rw [List.length_map, length_toList]; exact hs)) fun xs hx =>
      spec_mono (is_opening_spec ms _ xs d hm) fun b hb => hb.trans ?_
  rw [hx, hl, List.length_map, and_iff_right rfl]
  exact opens_places fun i hi => by rw [getElem!_pos (s.toList.map X) i (by simpa using hi), List.getElem_map]

theorem overwrite_overwrite (ds vs ws : List ℕ) (hv : ∀ v ∈ vs, v < Digest.P) (hl : vs.length = ws.length) :
    overwrite (overwrite ds vs) ws = overwrite ds ws := by
  have := P_lt
  induction ds generalizing vs ws with
  | nil => cases vs <;> cases ws <;> simp [overwrite]
  | cons d ds ih =>
    rcases vs with _ | ⟨v, vs⟩
    · rw [overwrite_nil]
    rcases ws with _ | ⟨w, ws⟩
    · cases hl
    have hv' := List.forall_mem_cons.1 hv
    by_cases h : d % 2 ^ 46 < Digest.P
    · have e : (d / 2 ^ 46 * 2 ^ 46 + v) % 2 ^ 46 = v := by omega
      have e' : (d / 2 ^ 46 * 2 ^ 46 + v) / 2 ^ 46 = d / 2 ^ 46 := by omega
      rw [overwrite, if_pos h, overwrite, e, if_pos hv'.1, e', overwrite, if_pos h, ih vs ws hv'.2 (by simpa using hl)]
    · rw [overwrite, if_neg h, overwrite, if_neg h, overwrite, if_neg h, ih _ _ hv hl]

/-- A second planting replaces the first. -/
theorem plant_plant (x : Stream) (G G' : KeyMatrix) : plant (plant x G) G' = plant x G' := by
  by_cases h : (kept x).length < 9216
  · rw [show plant x G = x from if_pos h]
  · have hl : ¬ (kept (plant x G)).length < 9216 := by
      rw [kept_plant x G h, List.length_append, length_coefficients]; omega
    apply _root_.Digest.draws_injective
    rw [draws_plant _ _ hl, draws_plant _ _ h, draws_plant _ _ h]
    exact overwrite_overwrite _ _ _ (coefficients_lt G) (by rw [length_coefficients, length_coefficients])

theorem addTo_plant (c : KeyMatrix) (x : Stream) (G : KeyMatrix) : Aggregate.addTo c (plant x G) = plant x (G + c) := by
  rw [Aggregate.addTo_apply, matrixOf_plant]
  by_cases h : (kept x).length < 9216
  · rw [matrixOf, if_pos h, show plant x G = x from if_pos h, show plant x (G + c) = x from if_pos h, Option.map_none, Option.elim_none]
  · rw [matrixOf, if_neg h, Option.map_some, Option.elim_some, plant_plant]

variable [Fintype Addr]

/-- The code's test accepts just the model's openings. -/
theorem tests : Tests Addr := by
  intro T s d X hs
  constructor
  · intro ho
    obtain ⟨ms, e, -⟩ := bind_ok ho
    obtain ⟨l, e, -⟩ := bind_ok (matricesAt_eq T s ▸ e)
    have h α hα := readAll_ok e α (mem_toList.2 hα)
    obtain ⟨b, eb, hb⟩ := spec_imp_exists (test_spec T s d X hs h)
    obtain rfl : true = b := by simpa using ho.symm.trans eb
    exact ⟨h, hb.1 rfl⟩
  · rintro ⟨h, ho⟩
    obtain ⟨b, eb, hb⟩ := spec_imp_exists (test_spec T s d X hs h)
    obtain rfl : b = true := hb.2 ho
    exact eb

/-- Under a trapdoor for some address of s, the code's decoder is the model's. -/
theorem decode_eq {k : trapdoor.Trapdoor} {K : Trapdoor} (hk : HoldsTrapdoor k K) {T : Addr → StreamBytes}
    {s : Finset Addr} {α : Addr} (d : digest.Digest) (h : ∀ α ∈ s, (matrixOf (tableOf T α)).isSome)
    (ht : IsTrapdoor (Aggregate.matrices (tableOf T)) s α K) : digits ((codeDigest Addr).decode k T s d) =
      decode K (∑ β ∈ s, Aggregate.matrices (tableOf T) β) (ofWords (words d)) := by
  let f (j : ℕ) := okOr (matricesAt T s >>= fun ms => trapdoor.Trapdoor.extract k ms ⟨.ofNat _ j⟩ d) none
  have hf (j : ℕ) : ((f j).isSome ↔ IsTrapdoor (byPlace s (Aggregate.matrices (tableOf T))) (range s.toList.length)
      (⟨.ofNat _ j⟩ : Usize).val K) ∧ ∀ x ∈ f j, digits x =
        decode K (∑ β ∈ s, Aggregate.matrices (tableOf T) β) (ofWords (words d)) := by
    refine okOr_spec (p := fun r : Option RustDigits => (r.isSome ↔ _) ∧ ∀ x ∈ r, digits x = _)
      (spec_bind (matricesAt_spec T s ht.2.1 h) fun ms ⟨hl, hm⟩ => ?_) _
    have := extract_spec k K ms _ ⟨.ofNat _ j⟩ d hk ht.2.2.1 hm
    rwa [hl, sum_places (f := Aggregate.matrices (tableOf T)) (g := byPlace s _) fun i hi => dif_pos hi] at this
  obtain ⟨j, hj, hp⟩ := trapdoor_place ht
  have big := Rust.usize_big
  have hs := ht.2.1
  have found := (hf j).1.2 (by rwa [Rust.usize_mk_val j (by omega)])
  change digits (((List.range s.card).findSome? f).getD _) = _
  cases e : (List.range s.card).findSome? f with
  | none => rw [List.findSome?_eq_none_iff.1 e j (List.mem_range.2 hj)] at found; cases found
  | some x =>
    obtain ⟨i, -, hi⟩ := List.exists_of_findSome?_eq_some e
    exact (hf i).2 x hi

theorem tableOf_shift (α : Addr) (T : Addr → StreamBytes) :
    tableOf ((codeDigest Addr).shift α T) = (moduleDigest Addr).shift α (tableOf T) := by
  funext β
  exact streamDraws.apply_symm_apply _

/-- Each point of the code's world is a point of the model's. -/
theorem world_support {k : trapdoor.Trapdoor} {T : Addr → StreamBytes} (h : (k, T) ∈ (codeDigest Addr).world.support) :
    ∃ K, HoldsTrapdoor k K ∧ (K, tableOf T) ∈ (moduleDigest Addr).world.support := by
  have h' : (k, T) ∈ ((unif (Fin 2048 → Fin 256)).bind fun c => (unif (Addr → AddressCoins)).bind fun z =>
      PMF.pure (keyOf c, fun α => programmed (keyOf c) false (z α))).support := h
  simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h'
  obtain ⟨c, -, z, -, rfl, rfl⟩ := h'
  refine ⟨_, keyOf_holds c, ?_⟩
  change _ ∈ ((world Addr).bind fun w => (unif (Addr → Stream)).bind fun x =>
    PMF.pure (w.1, fun α => plant (x α) (w.2 α))).support
  simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff]
  rw [← codeWorld_eq, codeWorld, PMF.support_map]
  refine ⟨_, ⟨(c, fun α => (((matrixOf (streamDraws (z α).1)).getD 0).toRows₁, (z α).2)),
    PMF.mem_support_uniformOfFintype _, rfl⟩,
    fun α => streamDraws (z α).1, PMF.mem_support_uniformOfFintype _, Prod.ext rfl (funext fun α => ?_)⟩
  simpa only [tableOf, encrypted, mark, Bool.false_eq_true, if_false, add_zero] using
    programmed_draws (keyOf_holds c) false (z α)

omit [Fintype Addr] in
theorem encrypted_mark (K : Trapdoor) (e : Fin 1536 → Fin 256) (G : KeyMatrix) (α : Addr) :
    encrypted K e false G + Digest.shift α 0 α = encrypted K e true G := by
  unfold encrypted
  generalize red K * G.toRows₁ + red (errorOf (bytesOf e)) = W
  ext (t | t) a u <;> simp [shift, mark]

theorem marks : Marks Addr := by
  intro c z α
  funext β
  apply streamDraws.injective
  refine (congrFun (tableOf_shift α fun β => programmed (keyOf c) false (z β)) β).trans ?_
  refine (Aggregate.shift_apply α β _).trans ?_
  have plain := programmed_draws (keyOf_holds c) false (z β)
  by_cases h : β = α
  · rw [if_pos h, decide_eq_true h]
    exact ((congrArg (Aggregate.addTo _) plain).trans (addTo_plant _ _ _)).trans
      ((congrArg (plant _) (encrypted_mark _ _ _ α)).trans (programmed_draws (keyOf_holds c) true (z β)).symm)
  · rw [if_neg h, decide_eq_false h]
    rfl

/-- On a table of the model's world, shifted at α, K is a trapdoor for α. -/
theorem module_trapdoor {K : Trapdoor} {T : Addr → Stream} {α : Addr} {s : Finset Addr}
    (hw : (K, T) ∈ (moduleDigest Addr).world.support) (hα : α ∈ s) (hs : s.card ≤ 4096)
    (h : ∀ β ∈ s, (matrixOf ((moduleDigest Addr).shift α T β)).isSome) :
    IsTrapdoor (Aggregate.matrices ((moduleDigest Addr).shift α T)) s α K := by
  obtain ⟨G, x, hG, rfl⟩ := Aggregate.world_mem hw
  obtain ⟨h1, h2, h3, h4⟩ := worldTrapdoor K G id s α hG (Set.injOn_id _) hα hs
  refine ⟨h1, h2, h3, fun β hβ => ?_⟩
  have e : (moduleDigest Addr).shift α (fun β => plant (x β) (G β)) β = plant (x β) (Digest.shift α G β) := by
    rw [Aggregate.shift_apply]
    by_cases hb : β = α
    · subst hb
      rw [if_pos rfl, addTo_plant]
      exact congrArg (plant _) (by simp only [Digest.shift, Equiv.coe_addRight, Pi.add_apply, Pi.zero_apply, zero_add])
    · rw [if_neg hb]
      exact congrArg (plant _)
        (by simp only [Digest.shift, Equiv.coe_addRight, Pi.add_apply, Pi.single_eq_of_ne hb, add_zero])
  have hβ' := h β hβ
  rw [e, matrixOf_plant, Option.isSome_map] at hβ'
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hβ'
  unfold Aggregate.matrices
  rw [e, matrixOf_plant, hy]
  exact h4 β hβ

theorem binds : Binds Addr := by
  intro k T α s d X hw _ hα hs hop
  obtain ⟨K, hk, hw⟩ := world_support hw
  obtain ⟨hsome, hop⟩ := (tests _ s d X hs).1 hop
  have e := tableOf_shift α T
  have ht : IsTrapdoor (Aggregate.matrices (tableOf ((codeDigest Addr).shift α T))) s α K :=
    (congrArg (fun T' => IsTrapdoor (Aggregate.matrices T') s α K) e).mpr (module_trapdoor hw hα hs
      ((congrArg (fun T' : Addr → Stream => ∀ β ∈ s, (matrixOf (T' β)).isSome) e).mp hsome))
  exact digits_injective ((decode_eq hk d hsome ht).trans (decoding _ s α K _ _ ht hop))

end Refine.Digest

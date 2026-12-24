import Freshet.Proof.Views.Notarize
/-! # Two locks: honest notarize votes on one digest agree

While the flag is down, honest notarize votes in a view that carry one digest carry one block under one table
(`Consistent`). Then a view has at most one full digest (`full_unique`), and the binding of a view does not depend on
which voter of its full digest it reads (`bindingVia_voter`), so a further vote leaves it as it was
(`bindingOf_addV1`). -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- Honest notarize votes in a view with one digest have one block and one table. -/
def Consistent (s : State St) : Prop := ∀ v i i' M M' dig c c', i ∉ St.C → i' ∉ St.C →
  s.v1 i v = some (M, dig, c) → s.v1 i' v = some (M', dig, c') → M = M' ∧ s.tabs i (v / St.L) = s.tabs i' (v / St.L)

/-- The binding of view `v` read through voter `i` of its full digest. -/
def bindingVia (a : Rho × Mat) (s : State St) (T : PTab St) (v : ℕ) (M : Bytes) (dig : Dig) (i : Fin St.N) :
    Option (Fin St.L × Core.Binding) :=
  match entOf s i v, s.keys (v / St.L), keyOf s T v dig with
  | some (n, w1), some k, some φ => (T (.g (.salt dig φ))).map fun salt =>
    let mu := take 64 (lookH T (take 64 (lookH T (PK.of a k.t).encode) ++ Core.formatted salt (St.body M)))
    let c := sampleInBall (lookH T (take 48 (lookH T (mu ++ w1Encode w1))))
    (n, ⟨St.body M, w1, salt, mu, c⟩)
  | _, _, _ => none

theorem bindingOf_eq (a : Rho × Mat) (s : State St) (T : PTab St) (v : ℕ) :
    bindingOf a s T v = match fullOf s v with
      | some (M, dig, i) => bindingVia a s T v M dig i
      | none => none := rfl

theorem bindingVia_voter (a : Rho × Mat) {s : State St} (hc : Consistent s) (T : PTab St) {v : ℕ} {M M' : Bytes}
    {dig : Dig} {i i' : Fin St.N} {c c' : Fin 32 → Fin 256} (hi : i ∉ St.C) (hi' : i' ∉ St.C)
    (h1 : s.v1 i v = some (M, dig, c)) (h1' : s.v1 i' v = some (M', dig, c')) :
    bindingVia a s T v M dig i = bindingVia a s T v M' dig i' := by
  obtain ⟨rfl, ht⟩ := hc v i i' M M' dig c c' hi hi' h1 h1'
  simp only [bindingVia, entOf, ht]

/-- Honest parties vote once in a view, so the honest notarize votes on two digests are apart. -/
theorem card_two_le (s : State St) (v : ℕ) {d d' : Dig} (hd : d ≠ d') :
    (notarizers s v d).card + (notarizers s v d').card ≤ (univ.filter fun i : Fin St.N => i ∉ St.C).card := by
  rw [← card_union_of_disjoint]
  · refine card_le_card fun i hi => ?_
    simp only [notarizers, mem_union, mem_filter, mem_univ, true_and] at hi ⊢
    rcases hi with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
  · refine disjoint_left.2 fun i hi hi' => ?_
    simp only [notarizers, mem_filter, mem_univ, true_and] at hi hi'
    obtain ⟨-, M, c, h⟩ := hi
    obtain ⟨-, M', c', h'⟩ := hi'
    rw [h] at h'
    have e := Option.some.inj h'
    simp only [Prod.mk.injEq] at e
    exact hd e.2.1

theorem honest_card (hV : St.Valid) : (univ.filter fun i : Fin St.N => i ∉ St.C).card = St.N - St.f := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin St.N))) (fun i => i ∈ St.C)
  have h2 : (univ.filter fun i : Fin St.N => i ∈ St.C) = St.C := by ext; simp
  rw [h2, card_univ, Fintype.card_fin, hV.2.1] at h1
  omega

/-- **A view has at most one full digest.** -/
theorem full_unique (hV : St.Valid) (s : State St) (v : ℕ) {d d' : Dig} (h : St.D ≤ (notarizers s v d).card)
    (h' : St.D ≤ (notarizers s v d').card) : d = d' := by
  by_contra hd
  have := card_two_le s v hd
  rw [honest_card hV] at this
  have h3 := hV.1
  simp only [Setting.D] at h h'
  omega

/-- The state with honest party `i`'s notarize vote in view `v` recorded. -/
def addV1 (i : Fin St.N) (v : ℕ) (rec : Bytes × Dig × (Fin 32 → Fin 256)) (s : State St) : State St :=
  { s with v1 := update s.v1 i (update (s.v1 i) v (some rec)) }

theorem bindingVia_addV1 (a : Rho × Mat) (i : Fin St.N) (v : ℕ) (rec : Bytes × Dig × (Fin 32 → Fin 256)) (s : State St)
    (T : PTab St) (v' : ℕ) (M : Bytes) (dig : Dig) (i' : Fin St.N) :
    bindingVia a (addV1 i v rec s) T v' M dig i' = bindingVia a s T v' M dig i' := rfl

theorem v1_addV1_ne (i : Fin St.N) {v v' : ℕ} (rec : Bytes × Dig × (Fin 32 → Fin 256)) (s : State St) (h : v' ≠ v)
    (j : Fin St.N) : (addV1 i v rec s).v1 j v' = s.v1 j v' := by
  simp only [addV1]; by_cases hj : j = i
  · subst hj; simp [update_of_ne h]
  · simp [update_of_ne hj]

theorem fullOf_spec {s : State St} {v : ℕ} {t : Bytes × Dig × Fin St.N} (h : fullOf s v = some t) :
    t.2.2 ∉ St.C ∧ (∃ c, s.v1 t.2.2 v = some (t.1, t.2.1, c)) ∧ St.D ≤ (notarizers s v t.2.1).card := by
  simp only [fullOf] at h
  split_ifs at h with hx
  rw [← Option.some.inj h]; exact Classical.choose_spec hx

theorem fullOf_of {s : State St} {v : ℕ} (t : Bytes × Dig × Fin St.N) (h1 : t.2.2 ∉ St.C)
    (h2 : ∃ c, s.v1 t.2.2 v = some (t.1, t.2.1, c)) (h3 : St.D ≤ (notarizers s v t.2.1).card) : (fullOf s v).isSome := by
  simp only [fullOf]; rw [dif_pos ⟨t, h1, h2, h3⟩]; rfl

theorem notarizers_mono (i : Fin St.N) (v : ℕ) (rec : Bytes × Dig × (Fin 32 → Fin 256)) (s : State St)
    (h0 : s.v1 i v = none) (dig : Dig) : notarizers s v dig ⊆ notarizers (addV1 i v rec s) v dig := by
  intro j hj
  simp only [notarizers, mem_filter, mem_univ, true_and] at hj ⊢
  refine ⟨hj.1, ?_⟩
  obtain ⟨M, c, h⟩ := hj.2
  have hji : j ≠ i := fun e => by subst e; rw [h0] at h; cases h
  exact ⟨M, c, by simp [addV1, update_of_ne hji, h]⟩

theorem mem_notarizers {s : State St} {v : ℕ} {dig : Dig} {j : Fin St.N} :
    j ∈ notarizers s v dig ↔ j ∉ St.C ∧ ∃ M c, s.v1 j v = some (M, dig, c) := by simp [notarizers]

theorem v1_addV1 (i : Fin St.N) (v : ℕ) (rec : Bytes × Dig × (Fin 32 → Fin 256)) (s : State St) (j : Fin St.N) :
    (addV1 i v rec s).v1 j v = if j = i then some rec else s.v1 j v := by
  by_cases hj : j = i
  · subst hj; simp [addV1]
  · simp [addV1, update_of_ne hj, hj]

theorem notarizers_addV1 (i : Fin St.N) (v : ℕ) (M : Bytes) (dig : Dig) (chk : Fin 32 → Fin 256) (s : State St)
    (hi : i ∉ St.C) (h0 : s.v1 i v = none) :
    notarizers (addV1 i v (M, dig, chk) s) v dig = insert i (notarizers s v dig) := by
  ext j
  rw [mem_notarizers, mem_insert, mem_notarizers, v1_addV1]
  by_cases hj : j = i
  · subst hj; simp [hi]
  · simp [hj]

theorem notarizers_addV1_ne (i : Fin St.N) (v : ℕ) (M : Bytes) (dig : Dig) (chk : Fin 32 → Fin 256) (s : State St)
    (h0 : s.v1 i v = none) {d : Dig} (hd : d ≠ dig) : notarizers (addV1 i v (M, dig, chk) s) v d = notarizers s v d := by
  ext j
  rw [mem_notarizers, mem_notarizers, v1_addV1]
  by_cases hj : j = i
  · subst hj
    simp only [if_true, h0]
    constructor
    · rintro ⟨-, M', c, h⟩; simp only [Option.some.injEq, Prod.mk.injEq] at h; exact absurd h.2.1.symm hd
    · rintro ⟨-, M', c, h⟩; cases h
  · simp [hj]

theorem D_pos (hV : St.Valid) : 1 ≤ St.D := by
  have := hV.1; simp only [Setting.D]; omega

/-- **A vote that does not make its digest full leaves every binding as it was.** -/
theorem bindingOf_addV1 (hV : St.Valid) (a : Rho × Mat) {i : Fin St.N} {v : ℕ} {M : Bytes} {dig : Dig}
    {chk : Fin 32 → Fin 256} {s : State St} (T : PTab St) (hi : i ∉ St.C) (h0 : s.v1 i v = none)
    (hc : Consistent (addV1 i v (M, dig, chk) s)) (hne : (notarizers (addV1 i v (M, dig, chk) s) v dig).card ≠ St.D)
    (v' : ℕ) : bindingOf a (addV1 i v (M, dig, chk) s) T v' = bindingOf a s T v' := by
  set s' := addV1 i v (M, dig, chk) s with hs'
  have hcard : (notarizers s' v dig).card = (notarizers s v dig).card + 1 := by
    rw [hs', notarizers_addV1 i v M dig chk s hi h0, card_insert_of_notMem]
    rw [mem_notarizers]; rintro ⟨-, M', c, h⟩; rw [h0] at h; cases h
  -- a voter of s keeps its vote in s'
  have keep : ∀ j, s.v1 j v ≠ none → s'.v1 j v = s.v1 j v := fun j hj => by
    have hji : j ≠ i := fun e => hj (e ▸ h0)
    show (addV1 i v (M, dig, chk) s).v1 j v = s.v1 j v
    rw [v1_addV1, if_neg hji]
  -- a digest full in s is full in s'
  have full_s' : ∀ d, St.D ≤ (notarizers s v d).card → St.D ≤ (notarizers s' v d).card := fun d hd =>
    hd.trans (card_le_card (notarizers_mono i v _ s h0 d))
  by_cases hv : v' = v
  · subst hv
    rw [bindingOf_eq, bindingOf_eq]
    rcases hf : fullOf s v' with _ | t <;> rcases hf' : fullOf s' v' with _ | t'
    · rfl
    · exfalso
      obtain ⟨h1, ⟨c', h2⟩, h3⟩ := fullOf_spec hf'
      have hs : (fullOf s v').isSome := by
        by_cases hd : t'.2.1 = dig
        · rw [hd] at h3
          have hge : St.D ≤ (notarizers s v' dig).card := by omega
          obtain ⟨j, hj⟩ := card_pos.1 (lt_of_lt_of_le (D_pos hV) hge)
          simp only [notarizers, mem_filter, mem_univ, true_and] at hj
          obtain ⟨hjc, M', c, hjv⟩ := hj
          exact fullOf_of (M', dig, j) hjc ⟨c, hjv⟩ hge
        · have hti : t'.2.2 ≠ i := fun e => by
            have h2x : (addV1 i v' (M, dig, chk) s).v1 t'.2.2 v' = some (t'.1, t'.2.1, c') := h2
            rw [v1_addV1, if_pos e] at h2x
            simp only [Option.some.injEq, Prod.mk.injEq] at h2x; exact hd h2x.2.1.symm
          have h2' : s.v1 t'.2.2 v' = some (t'.1, t'.2.1, c') := by
            have h2x : (addV1 i v' (M, dig, chk) s).v1 t'.2.2 v' = some (t'.1, t'.2.1, c') := h2
            rwa [v1_addV1, if_neg hti] at h2x
          rw [show notarizers s' v' t'.2.1 = notarizers s v' t'.2.1 from notarizers_addV1_ne i v' M dig chk s h0 hd] at h3
          exact fullOf_of t' h1 ⟨c', h2'⟩ h3
      rw [hf] at hs; cases hs
    · exfalso
      obtain ⟨h1, ⟨c, h2⟩, h3⟩ := fullOf_spec hf
      have := fullOf_of (s := s') t h1 ⟨c, (keep _ (by simp [h2])).trans h2⟩ (full_s' _ h3)
      rw [hf'] at this; cases this
    · obtain ⟨h1, ⟨c, h2⟩, h3⟩ := fullOf_spec hf
      obtain ⟨h1', ⟨c', h2'⟩, h3'⟩ := fullOf_spec hf'
      have h2s : s'.v1 t.2.2 v' = some (t.1, t.2.1, c) := (keep _ (by simp [h2])).trans h2
      have hd : t.2.1 = t'.2.1 := full_unique hV s' v' (full_s' _ h3) h3'
      obtain ⟨M1, d1, i1⟩ := t
      obtain ⟨M2, d2, i2⟩ := t'
      simp only at hd h2s h2' h1 h1'
      subst hd
      show bindingVia a s' T v' M2 d1 i2 = bindingVia a s T v' M1 d1 i1
      rw [← bindingVia_addV1 a i v' (M, dig, chk) s T v' M1 d1 i1]
      exact bindingVia_voter a hc T h1' h1 h2' h2s
  · have hf : fullOf s' v' = fullOf s v' := fullOf_congr fun j => v1_addV1_ne i _ s hv j
    rw [bindingOf_eq, bindingOf_eq, hf]
    rcases fullOf s v' with _ | ⟨M', dig', i'⟩
    · rfl
    · rfl

/-- Two sets of `D` honest parties meet. -/
theorem honest_meet (hV : St.Valid) {A B : Finset (Fin St.N)} (hA : ∀ i ∈ A, i ∉ St.C) (hB : ∀ i ∈ B, i ∉ St.C)
    (hcA : St.D ≤ A.card) (hcB : St.D ≤ B.card) : (A ∩ B).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have hu : (A ∪ B).card = A.card + B.card := by rw [card_union_of_disjoint (disjoint_iff_inter_eq_empty.2 h)]
  have hs : A ∪ B ⊆ univ.filter fun i : Fin St.N => i ∉ St.C := fun i hi => by
    simp only [mem_filter, mem_univ, true_and]
    rcases mem_union.1 hi with h | h
    · exact hA i h
    · exact hB i h
  have := card_le_card hs
  rw [hu, honest_card hV] at this
  have h3 := hV.1
  simp only [Setting.D] at hcA hcB
  omega

/-- **One table for all full digests of a key**: the honest voters of two full digests of views of one key have one
table of it. -/
theorem one_table (hV : St.Valid) {s : State St} (hc : Consistent s) {w v : ℕ} {dw dv : Dig}
    (hw : St.D ≤ (notarizers s w dw).card) (hv : St.D ≤ (notarizers s v dv).card) (hk : w / St.L = v / St.L)
    {p q : Fin St.N} (hp : p ∈ notarizers s w dw) (hq : q ∈ notarizers s v dv) :
    s.tabs p (w / St.L) = s.tabs q (v / St.L) := by
  obtain ⟨r, hr⟩ := honest_meet hV (fun i hi => (mem_notarizers.1 hi).1) (fun i hi => (mem_notarizers.1 hi).1) hw hv
  obtain ⟨hrw, hrv⟩ := mem_inter.1 hr
  obtain ⟨hp1, Mp, cp, hpv⟩ := mem_notarizers.1 hp
  obtain ⟨hq1, Mq, cq, hqv⟩ := mem_notarizers.1 hq
  obtain ⟨hr1, Mr, cr, hrwv⟩ := mem_notarizers.1 hrw
  obtain ⟨-, Mr', cr', hrvv⟩ := mem_notarizers.1 hrv
  rw [(hc w p r Mp Mr dw cp cr hp1 hr1 hpv hrwv).2, hk, ← (hc v q r Mq Mr' dv cq cr' hq1 hr1 hqv hrvv).2]
end Freshet.Views

import Model
namespace Moulin.Ident
open Lean.Grind Classical

section ring
variable {F : Type} [CommRing F]

def horner : List F → F → F
  | [], _ => 0
  | c :: cs, x => c + x * horner cs x

def quot : List F → F → List F
  | [], _ => []
  | c :: cs, a => horner (c :: cs) a :: quot cs a

theorem length_quot (cs : List F) (a : F) : (quot cs a).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [quot, ih]

theorem horner_div (c₀ : F) (cs : List F) (a x : F) :
    horner (c₀ :: cs) x = horner (c₀ :: cs) a + (x - a) * horner (quot cs a) x := by
  induction cs generalizing c₀ with
  | nil => simp only [horner, quot]; grind
  | cons c cs ih =>
    have h := ih c
    simp only [horner, quot] at h ⊢
    grind

theorem horner_vanish (hdom : ∀ a b : F, a * b = 0 → a = 0 ∨ b = 0) (rs : List F) (p : List F)
    (hn : rs.Nodup) (hl : p.length ≤ rs.length) (h0 : ∀ r ∈ rs, horner p r = 0) (x : F) :
    horner p x = 0 := by
  induction rs generalizing p with
  | nil =>
    have : p = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst this; rfl
  | cons r rs ih =>
    cases p with
    | nil => rfl
    | cons c₀ cs =>
      rw [List.nodup_cons] at hn
      have hr := h0 r (by simp)
      have hq : horner (quot cs r) x = 0 := by
        apply ih (quot cs r) hn.2 (by rw [length_quot]; simpa using hl)
        intro r' hr'
        have h1 := horner_div c₀ cs r r'
        rw [h0 r' (List.mem_cons_of_mem _ hr'), hr] at h1
        have h2 : (r' - r) * horner (quot cs r) r' = 0 := by grind
        rcases hdom _ _ h2 with h3 | h3
        · have : r' = r := by grind
          exact absurd (this ▸ hr') hn.1
        · exact h3
      rw [horner_div c₀ cs r x, hr, hq]; grind

def psub : List F → List F → List F
  | p, [] => p
  | [], d :: q => (-d) :: psub [] q
  | c :: p, d :: q => (c - d) :: psub p q

theorem horner_psub (p q : List F) (x : F) : horner (psub p q) x = horner p x - horner q x := by
  induction q generalizing p with
  | nil => simp only [psub, horner]; grind
  | cons d q ih =>
    cases p with
    | nil => have := ih []; simp only [psub, horner] at this ⊢; grind
    | cons c p => have := ih p; simp only [psub, horner] at this ⊢; grind

theorem length_psub (p q : List F) : (psub p q).length = max p.length q.length := by
  induction q generalizing p with
  | nil => simp [psub]
  | cons d q ih =>
    cases p with
    | nil => have := ih []; simp [psub] at this ⊢; omega
    | cons c p => have := ih p; simp [psub] at this ⊢; omega

variable {N : Nat}

def pointsOf (pts : Fin N → F) (s : PSet N) : List F := ((List.finRange N).filter s).map pts

omit [CommRing F] in
theorem length_pointsOf (pts : Fin N → F) (s : PSet N) : (pointsOf pts s).length = card s := by
  simp [pointsOf, card, List.countP_eq_length_filter]

omit [CommRing F] in
theorem nodup_pointsOf (pts : Fin N → F) (hinj : ∀ i j, pts i = pts j → i = j) (s : PSet N) :
    (pointsOf pts s).Nodup := by
  have h : ((List.finRange N).filter s).Nodup := (List.nodup_finRange N).sublist List.filter_sublist
  unfold pointsOf List.Nodup at *
  rw [List.pairwise_map]
  exact h.imp (fun hne e => hne (hinj _ _ e))

omit [CommRing F] in
theorem mem_pointsOf (pts : Fin N → F) (s : PSet N) (x : F) :
    x ∈ pointsOf pts s ↔ ∃ i, s i = true ∧ pts i = x := by
  simp [pointsOf]

def IsEval (pts : Fin N → F) (f : Nat) (p : Fin N → F) : Prop :=
  ∃ a : List F, a.length ≤ f + 1 ∧ ∀ i, p i = horner a (pts i)

theorem horner_eq_of_agree (hdom : ∀ a b : F, a * b = 0 → a = 0 ∨ b = 0) (pts : Fin N → F)
    (hinj : ∀ i j, pts i = pts j → i = j) (f : Nat) (a b : List F) (ha : a.length ≤ f + 1)
    (hb : b.length ≤ f + 1) (s : PSet N) (hs : f < card s)
    (h : ∀ i, s i = true → horner a (pts i) = horner b (pts i)) (x : F) : horner a x = horner b x := by
  have := horner_vanish hdom (pointsOf pts s) (psub a b) (nodup_pointsOf pts hinj s)
    (by rw [length_psub, length_pointsOf]; omega)
    (by
      intro r hr
      obtain ⟨i, hi, rfl⟩ := (mem_pointsOf pts s r).1 hr
      rw [horner_psub, h i hi]; grind) x
  rw [horner_psub] at this; grind

def domainCode (hdom : ∀ a b : F, a * b = 0 → a = 0 ∨ b = 0) (pts : Fin N → F)
    (hinj : ∀ i j, pts i = pts j → i = j) (f : Nat) : Code N F f where
  cw := IsEval pts f
  mds := by
    rintro p q ⟨a, ha, hp⟩ ⟨b, hb, hq⟩ h
    funext i
    rw [hp, hq]
    refine horner_eq_of_agree hdom pts hinj f a b ha hb _ h (fun j hj => ?_) (pts i)
    rw [← hp, ← hq]; simpa using hj

end ring

section field
variable {F : Type} [Field F] {N : Nat}

theorem field_no_zero_div (a b : F) (h : a * b = 0) : a = 0 ∨ b = 0 := by grind

def polyCode (pts : Fin N → F) (hinj : ∀ i j, pts i = pts j → i = j) (f : Nat) : Code N F f :=
  domainCode field_no_zero_div pts hinj f

theorem polyCode_cw (pts : Fin N → F) (hinj) (f : Nat) (p : Fin N → F) :
    (polyCode pts hinj f).cw p ↔ ∃ a : List F, a.length ≤ f + 1 ∧ ∀ i, p i = horner a (pts i) := Iff.rfl

def vanishing : List F → List F
  | [] => [1]
  | r :: rs => psub (0 :: vanishing rs) ((vanishing rs).map (r * ·))

theorem horner_scale (c : F) (p : List F) (x : F) : horner (p.map (c * ·)) x = c * horner p x := by
  induction p with
  | nil => simp only [List.map_nil, horner]; grind
  | cons d p ih => simp only [List.map_cons, horner, ih]; grind

theorem length_vanishing (rs : List F) : (vanishing rs).length = rs.length + 1 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [vanishing, length_psub, ih]

theorem vanishing_eq_zero (rs : List F) (x : F) : horner (vanishing rs) x = 0 ↔ x ∈ rs := by
  induction rs with
  | nil =>
    simp only [vanishing, horner, List.not_mem_nil, iff_false]
    intro h
    have : (0 : F) = 1 := by grind
    exact Field.zero_ne_one this
  | cons r rs ih =>
    have e : horner (vanishing (r :: rs)) x = (x - r) * horner (vanishing rs) x := by
      simp only [vanishing, horner_psub, horner_scale, horner]; grind
    rw [e, List.mem_cons, ← ih]
    constructor
    · intro h
      rcases field_no_zero_div _ _ h with h | h
      · left; grind
      · right; exact h
    · rintro (h | h) <;> grind

theorem interpolate {ι : Type} (pt val : ι → F) (l : List ι) (hn : (l.map pt).Nodup) :
    ∃ a : List F, a.length ≤ l.length ∧ ∀ i ∈ l, horner a (pt i) = val i := by
  induction l with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons i l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨a, ha, hv⟩ := ih hn.2
    have hz : horner (vanishing (l.map pt)) (pt i) ≠ 0 := fun h => hn.1 ((vanishing_eq_zero _ _).1 h)
    refine ⟨psub a ((vanishing (l.map pt)).map
      (((horner a (pt i) - val i) / horner (vanishing (l.map pt)) (pt i)) * ·)), ?_, ?_⟩
    · simp [length_psub, length_vanishing]; omega
    · intro j hj
      rw [horner_psub, horner_scale]
      rcases List.mem_cons.1 hj with e | e
      · subst e; grind
      · rw [(vanishing_eq_zero _ _).2 (List.mem_map_of_mem e), hv j e]; grind

theorem fit_of_card_le (pts : Fin N → F) (hinj) (f : Nat) (U : PSet N) (hU : card U ≤ f + 1)
    (w : Fin N → F) : Fit (polyCode pts hinj f) U w := by
  obtain ⟨a, ha, hv⟩ := interpolate pts w ((List.finRange N).filter U) (nodup_pointsOf pts hinj U)
  refine ⟨fun i => horner a (pts i), ⟨a, ?_, fun _ => rfl⟩, fun i hi => hv i (by simp [hi])⟩
  have : ((List.finRange N).filter U).length = card U := by simp [card, List.countP_eq_length_filter]
  omega

end field

theorem decodesTo_unique {N : Nat} {F : Type} {f : Nat} (K : Code N F f) (Y : PSet N) (w p p' : Fin N → F)
    (h : DecodesTo K Y w p) (h' : DecodesTo K Y w p') : p = p' := by
  obtain ⟨hp, hY, ho⟩ := h
  obtain ⟨hp', _, ho'⟩ := h'
  apply K.mds p p' hp hp'
  have := card_lin3 Y emp emp (fun i => decide (p i = p' i)) (off Y p w) (off Y p' w) (fun i => by
    simp only [off, emp]
    by_cases h1 : p i = w i <;> by_cases h2 : p' i = w i <;> cases Y i <;> simp [h1, h2] <;> omega)
  simp only [card_emp] at this
  omega

def ratPoint {N : Nat} (i : Fin N) : Rat := ((i.val + 1 : Nat) : Rat)

theorem ratPoint_inj {N : Nat} (i j : Fin N) (h : ratPoint i = ratPoint j) : i = j := by
  have : i.val + 1 = j.val + 1 := Rat.natCast_inj.1 h
  exact Fin.ext (by omega)

def ratCode (N f : Nat) : Code N Rat f := polyCode ratPoint ratPoint_inj f

def f7Code (f : Nat) : Code 5 (Fin 7) f :=
  domainCode (by decide) (fun i : Fin 5 => (⟨i.val + 1, by omega⟩ : Fin 7)) (by decide) f

theorem root_bound_needs_domain :
    horner ([0, 2] : List (Fin 6)) 0 = 0 ∧ horner ([0, 2] : List (Fin 6)) 3 = 0 ∧
    horner ([0, 2] : List (Fin 6)) 1 ≠ 0 := by decide

theorem misfit_example : ¬ Fit (ratCode 3 1) (fun _ => true) (fun i => if i = 2 then 1 else 0) := by
  rintro ⟨p, hp, h⟩
  have hz : (ratCode 3 1).cw (fun _ => 0) := ⟨[], by simp, fun _ => rfl⟩
  have h0 := h 0 rfl; have h1 := h 1 rfl; have h2 := h 2 rfl
  have := (ratCode 3 1).mds p (fun _ => 0) hp hz (by
    have e : card (ofList ([0, 1] : List (Fin 3))) = 2 := card_ofList_nodup _ (by decide)
    refine Nat.lt_of_lt_of_le (by omega : 1 < card (ofList ([0, 1] : List (Fin 3))))
      (card_mono (fun x hx => ?_))
    simp only [ofList, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hx
    rcases hx with e | e <;> subst e <;> simp_all)
  rw [this] at h2
  simp at h2

end Moulin.Ident

#print axioms Moulin.Ident.horner_vanish
#print axioms Moulin.Ident.horner_eq_of_agree
#print axioms Moulin.Ident.polyCode
#print axioms Moulin.Ident.fit_of_card_le
#print axioms Moulin.Ident.decodesTo_unique
#print axioms Moulin.Ident.ratCode
#print axioms Moulin.Ident.f7Code
#print axioms Moulin.Ident.misfit_example

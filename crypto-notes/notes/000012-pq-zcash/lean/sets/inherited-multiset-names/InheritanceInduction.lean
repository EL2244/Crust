import Mathlib
/-! Inheritance induction on a typed DAG. -/
open List
namespace InheritedNames.NameInheritance
variable {α V : Type} [LinearOrder α] [AddCommGroup V] (enc : α → V)

/-- s(list): the exact view. -/
def vw (l : List α) : ℕ → V := fun i => (l.map enc).getD i 0
/-- O|σ, the same selection as in the routing lemma (its conclusion). -/
def sel (σ : ℕ → Bool) (O : ℕ → V) (n : ℕ) : ℕ → V := fun i => (((range n).filter σ).map O).getD i 0
def selL (σ : ℕ → Bool) (l : List α) (n : ℕ) : List α := ((range n).filter σ).filterMap (l[·]?)
def Fits (n : ℕ) (O : ℕ → V) : Prop := ∀ i, n ≤ i → O i = 0
def Exact (O : ℕ → V) : Prop := ∀ t, O t = 0 ∨ ∃ x, O t = enc x
/-- conclusion of the order clause: conditional on every position being an element or 0. -/
def OrdOK (st : Bool) (O : ℕ → V) : Prop := Exact enc O →
  (∀ t, O t = 0 → O (t+1) = 0) ∧ ∀ t x y, O t = enc x → O (t+1) = enc y → x ≤ y ∧ (st → x < y)

variable {enc}
lemma vw_def (l : List α) (i : ℕ) : vw enc l i = (l[i]?.map enc).getD 0 := by simp [vw]
lemma vw_exact (l : List α) : Exact enc (vw enc l) := fun t => by
  rw [vw_def]; cases l[t]? <;> simp
lemma fm_range (l : List α) (n : ℕ) : (range n).filterMap (l[·]?) = l.take n := by
  induction n with
  | zero => simp
  | succ n ih => rw [range_succ, filterMap_append, ih, take_add_one]; cases h : l[n]? <;> simp [h]
lemma selL_sub (σ) (l : List α) (n) : selL σ l n <+ l :=
  (fm_range l n ▸ (filter_sublist.filterMap _ : selL σ l n <+ _)).trans (take_sublist n l)
lemma selL_perm (σ) (l : List α) (n) (h : l.length ≤ n) : selL σ l n ++ selL (fun t => !σ t) l n ~ l := by
  unfold selL; rw [← filterMap_append]
  have := (filter_append_perm σ (range n)).filterMap (l[·]?)
  rwa [fm_range, take_of_length_le h] at this
lemma selL_filter (σ) (P : α → Bool) (l : List α) (n) (h : l.length ≤ n)
    (hP : ∀ t x, l[t]? = some x → σ t = P x) : selL σ l n = l.filter P := by
  conv_rhs => rw [← take_of_length_le h, ← fm_range]
  unfold selL; rw [filterMap_filter, filter_filterMap]
  refine filterMap_congr fun t _ => ?_
  cases h : l[t]? with
  | none => simp
  | some x => simp [hP t x h, Option.filter]
lemma sel_aux (σ) (l : List α) (n) : ∃ k, ((range n).filter σ).map (vw enc l)
    = (selL σ l n).map enc ++ replicate k 0 ∧ ((∀ t, l.length ≤ t → t < n → σ t = false) → k = 0) := by
  induction n with
  | zero => exact ⟨0, by simp [selL]⟩
  | succ n ih =>
    obtain ⟨k, h, hk⟩ := ih
    unfold selL at *
    rw [range_succ, filter_append, map_append, filterMap_append, h]
    by_cases hs : σ n
    · by_cases hl : n < l.length
      · exact ⟨0, by simp [hs, hk (by omega), vw_def, hl], fun _ => rfl⟩
      · refine ⟨k+1, by simp [hs, vw_def, hl, replicate_succ'], fun hh => ?_⟩
        simp [hh n (by omega) (by omega)] at hs
    · exact ⟨k, by simp [hs], fun hh => hk fun t a b => hh t a (by omega)⟩
lemma sel_vw (σ) (l : List α) (n) : sel σ (vw enc l) n = vw enc (selL σ l n) := by
  obtain ⟨k, h, -⟩ := sel_aux (enc := enc) σ l n
  funext i; unfold sel vw at *; rw [h]
  generalize (selL σ l n).map enc = A
  simp only [getD_eq_getElem?_getD, getElem?_append, getElem?_replicate]
  split_ifs with a b <;> simp_all
lemma sel_exact {σ} {O : ℕ → V} {n} (hf : Fits n O) (h1 : Exact enc (sel σ O n))
    (h2 : Exact enc (sel (fun t => !σ t) O n)) : Exact enc O := by
  have key : ∀ σ : ℕ → Bool, Exact enc (sel σ O n) → ∀ t < n, σ t → O t = 0 ∨ ∃ x, O t = enc x := by
    intro σ h t ht hs
    have : O t ∈ ((range n).filter σ).map O := mem_map_of_mem (by simp [ht, hs])
    obtain ⟨i, hi⟩ := getElem?_of_mem this
    have := h i
    simpa only [sel, getD_eq_getElem?_getD, hi, Option.getD_some] using this
  intro t
  by_cases ht : t < n
  · by_cases hs : σ t
    · exact key _ h1 t ht hs
    · exact key _ h2 t ht (by simpa using hs)
  · exact Or.inl (hf t (by omega))
lemma compact (n) : ∀ {O : ℕ → V}, Fits n O → Exact enc O → (∀ t, O t = 0 → O (t+1) = 0) →
    ∃ l, O = vw enc l := by
  have z : ∀ {O : ℕ → V}, O 0 = 0 → (∀ t, O t = 0 → O (t+1) = 0) → ∃ l, O = vw enc l :=
    fun h0 h => ⟨[], funext fun i => by
      rw [vw_def]; exact Nat.rec h0 (fun t ht => h t ht) i⟩
  induction n with
  | zero => exact fun hf _ h => z (hf 0 le_rfl) h
  | succ n ih =>
    intro O hf he h
    rcases he 0 with h0 | ⟨x, hx⟩
    · exact z h0 h
    · obtain ⟨l, hl⟩ := ih (O := fun t => O (t+1)) (fun i hi => hf _ (by omega)) (fun t => he _) (fun t => h _)
      refine ⟨x :: l, funext fun i => ?_⟩
      cases i with
      | zero => simpa [vw_def] using hx
      | succ i => simpa [vw_def] using congrFun hl i
lemma ofFn_fm (n) : ∀ l : List α, (ofFn fun t : Fin n => l[t.val]?).filterMap id = l.take n := by
  intro l; rw [← fm_range, ofFn_eq_map, filterMap_map, ← map_coe_finRange_eq_range, filterMap_map]; rfl

section inj
variable (hi : Function.Injective enc) (h0 : ∀ x, enc x ≠ 0)
include h0 in
lemma vw_zero {l : List α} {i} : vw enc l i = 0 ↔ l.length ≤ i := by
  rw [vw_def, ← getElem?_eq_none_iff]; cases l[i]? <;> simp [h0]
include hi h0
lemma vw_eq {l l' : List α} {i j} (h : vw enc l i = vw enc l' j) : l[i]? = l'[j]? := by
  rw [vw_def, vw_def] at h
  cases a : l[i]? <;> cases b : l'[j]? <;> simp_all [hi.eq_iff, eq_comm (a := (0:V))]
lemma vw_enc {l : List α} {i x} : vw enc l i = enc x ↔ l[i]? = some x :=
  ⟨fun h => vw_eq hi h0 (l' := [x]) (j := 0) h, fun h => by simp [vw_def, h]⟩
lemma vw_inj {l l' : List α} (h : vw enc l = vw enc l') : l = l' :=
  ext_getElem? fun i => vw_eq hi h0 (congrFun h i)
lemma ord_list {st n} {O : ℕ → V} (hf : Fits n O) (he : Exact enc O) (ho : OrdOK enc st O) :
    ∃ l, O = vw enc l ∧ l.length ≤ n ∧ l.Pairwise (· ≤ ·) ∧ (st → l.Nodup) := by
  obtain ⟨a, b⟩ := ho he
  obtain ⟨l, rfl⟩ := compact n hf he a
  have c := fun i (h : i + 1 < l.length) => b i l[i] l[i+1] ((vw_enc hi h0).mpr (by simp)) ((vw_enc hi h0).mpr (by simp))
  refine ⟨l, rfl, (vw_zero h0).mp (hf n le_rfl), isChain_iff_pairwise.mp (isChain_iff_getElem.mpr fun i h => (c i h).1), fun s => ?_⟩
  have : l.Pairwise (· < ·) := isChain_iff_pairwise.mp (isChain_iff_getElem.mpr fun i h => (c i h).2 s)
  exact this.imp ne_of_lt
/-- neighbours read at p-1 and p on a sorted exact list bound every element. -/
lemma nbr {l : List α} (hs : l.Pairwise (· ≤ ·)) (p : ℕ) (P Q : α → Prop)
    (hl : p = 0 ∨ ∃ y, vw enc l (p-1) = enc y ∧ P y) (hr : vw enc l p = 0 ∨ ∃ y, vw enc l p = enc y ∧ Q y) :
    (∀ z ∈ l.take p, ∃ y, z ≤ y ∧ P y) ∧ (∀ z ∈ l.drop p, ∃ y, y ≤ z ∧ Q y) := by
  have key : ∀ (i j : ℕ) y z, i ≤ j → l[i]? = some y → l[j]? = some z → y ≤ z := by
    intro i j y z hij a b
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp a
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp b
    rcases hij.eq_or_lt with rfl | h
    · exact le_rfl
    · exact pairwise_iff_getElem.mp hs _ _ _ _ h
  constructor
  · intro z hz
    obtain ⟨i, hz⟩ := getElem?_of_mem hz
    rw [getElem?_take] at hz
    split_ifs at hz with hp
    rcases hl with rfl | ⟨y, a, b⟩
    · omega
    · exact ⟨y, key i (p-1) _ _ (by omega) hz ((vw_enc hi h0).mp a), b⟩
  · intro z hz
    rcases hr with a | ⟨y, a, b⟩
    · rw [drop_eq_nil_of_le ((vw_zero h0).mp a)] at hz; simp at hz
    · obtain ⟨i, hz⟩ := getElem?_of_mem hz
      rw [getElem?_drop] at hz
      exact ⟨y, key p (p+i) _ _ (by omega) ((vw_enc hi h0).mp a) hz, b⟩
end inj
lemma vw_append (l r : List α) (i) :
    vw enc (l ++ r) i = vw enc l i + if l.length ≤ i then vw enc r (i - l.length) else 0 := by
  simp only [vw_def, getElem?_append]
  split_ifs with a b <;> first | omega | simp_all
lemma vw_ins (l : List α) (p x i) (hp : p ≤ l.length) : vw enc (l.take p ++ x :: l.drop p) i =
    if i < p then vw enc l i else if i = p then enc x else vw enc l (i-1) := by
  simp only [vw_def, getElem?_append, length_take, min_eq_left hp, getElem?_take, getElem?_cons, getElem?_drop]
  split_ifs with a b c <;> first | omega | rfl | (rw [show p + (i-p-1) = i-1 by omega])

inductive Ty | seq | bag | srt deriving DecidableEq
open Ty
def canon (ty : Ty) (tr : List α) : List α := if ty = srt then tr.insertionSort (· ≤ ·) else tr

/-- records; tr is the TRUE list / multiset (ghost: the value of the ops on their inputs). A name is
identified with its preimage (type, size, C') (CR, SIS, MSIS, the naming test). -/
inductive Rec (α V G : Type)
  | slot (ty : Ty) (st : Bool) (m : ℕ) (v : ℕ → V) (tr : List α)
  | name (ty : Ty) (st : Bool) (m : ℕ) (c : G) (tr : List α)
  | row (m : ℕ) (c : G) (tr : List α)
  | fact (P : Prop)
open Rec

variable {G F : Type} [AddCommGroup G] [AddCommGroup F]
/-- accepted records. Premises on NEW views are only what the clauses give on arbitrary views
(coefficient comparison, the routing, order, parity and position lemmas). Reuse of a record is free, so this is any DAG. -/
inductive Acc (enc : α → V) (n : ℕ) (A : (ℕ → V) →+ G) (Short : (ℕ → V) → List α → Prop) (fl : V →+ F) (one : F) :
    Rec α V G → Prop
  | empty (ty) : Acc enc n A Short fl one (slot ty true 0 0 [])
  | list (l) : Fits n (vw enc l) → Acc enc n A Short fl one (slot seq false l.length (vw enc l) l)
  | native (ty) (st : Bool) (tr) : ty ≠ bag → tr.length ≤ n → (st → tr.Nodup) →
      Acc enc n A Short fl one (name ty st tr.length (A (vw enc (canon ty tr))) tr)
  | mkname {ty st m v tr} : Acc enc n A Short fl one (slot ty st m v tr) → ty ≠ bag →
      Acc enc n A Short fl one (name ty st m (A v) tr)
  | link {ty st m c tr v} : Acc enc n A Short fl one (name ty st m c tr) → Short v (canon ty tr) → Fits n v →
      A v = c →
      Acc enc n A Short fl one (slot ty st m v tr)
  | toSeq {st m v tr} : Acc enc n A Short fl one (slot srt st m v tr) →
      Acc enc n A Short fl one (slot seq st m v (canon srt tr))
  | toBag {ty st m v tr} : Acc enc n A Short fl one (slot ty st m v tr) → Acc enc n A Short fl one (slot bag st m v tr)
  | lax {ty st m v tr} : Acc enc n A Short fl one (slot ty st m v tr) → Acc enc n A Short fl one (slot ty false m v tr)
  | concat {s s' m m' L R t t' O} : Acc enc n A Short fl one (slot seq s m L t) →
      Acc enc n A Short fl one (slot seq s' m' R t') → Fits n O →
      (∀ i, O i = L i + if m ≤ i then R (i - m) else 0) →
      Acc enc n A Short fl one (slot seq false (m + m') O (t ++ t'))
  | cutL {ty s m L t O} (p) : Acc enc n A Short fl one (slot ty s m L t) → ty ≠ bag → p ≤ m →
      (∀ i, O i = if i < p then L i else 0) → Acc enc n A Short fl one (slot ty s p O ((canon ty t).take p))
  | cutR {ty s m L t O} (p) : Acc enc n A Short fl one (slot ty s m L t) → ty ≠ bag → p ≤ m →
      (∀ i, O i = L (p + i)) → Acc enc n A Short fl one (slot ty s (m - p) O ((canon ty t).drop p))
  | del {ty s m L t O} (p x) : Acc enc n A Short fl one (slot ty s m L t) → L p = enc x →
      (∀ i, O i = if i < p then L i else L (i+1)) →
      Acc enc n A Short fl one (slot ty s (m - 1) O (if ty = seq then t.eraseIdx p else t.erase x))
  | ins {ty s m L t O} (p x) (s' : Bool) : Acc enc n A Short fl one (slot ty s m L t) → p ≤ m → Fits n O →
      (∀ i, O i = if i < p then L i else if i = p then enc x else L (i-1)) →
      (s' → s ∧ ty = srt) →
      (ty = srt → (p = 0 ∨ ∃ y, L (p-1) = enc y ∧ y ≤ x ∧ (s' → y < x)) ∧
        (L p = 0 ∨ ∃ y, L p = enc y ∧ x ≤ y ∧ (s' → x < y))) →
      Acc enc n A Short fl one (slot ty s' (m + 1) O (if ty = seq then t.take p ++ x :: t.drop p else x :: t))
  | unionBag {s s' m m' t t' O} (σ) : Acc enc n A Short fl one (slot bag s m (sel σ O n) t) →
      Acc enc n A Short fl one (slot bag s' m' (sel (fun i => !σ i) O n) t') → Fits n O →
      (∀ i, fl (O i) = if i < m + m' then one else 0) →
      Acc enc n A Short fl one (slot bag false (m + m') O (t ++ t'))
  | unionSrt {s s' m m' t t' O} (σ st) : Acc enc n A Short fl one (slot bag s m (sel σ O n) t) →
      Acc enc n A Short fl one (slot bag s' m' (sel (fun i => !σ i) O n) t') → Fits n O → OrdOK enc st O →
      Acc enc n A Short fl one (slot srt st (m + m') O (t ++ t'))
  | ord {s m t O} (st) : Acc enc n A Short fl one (slot bag s m O t) → OrdOK enc st O →
      Acc enc n A Short fl one (slot srt st m O t)
  | sort {s m t L O} (st) (e : Fin n ≃ Fin n) : Acc enc n A Short fl one (slot bag s m L t) → Fits n O →
      (∀ i : Fin n, O (e i) = L i) → OrdOK enc st O → Acc enc n A Short fl one (slot srt st m O t)
  | quot {ty s s' m m' t t' O} (σ : ℕ → Bool) : Acc enc n A Short fl one (slot ty s m O t) → ty ≠ seq →
      Acc enc n A Short fl one (slot bag s' m' (sel (fun i => !σ i) O n) t') →
      Acc enc n A Short fl one (slot ty s (m - m') (sel σ O n) (t.diff t'))
  | subset {s s' m m' t t' O} (σ) : Acc enc n A Short fl one (slot bag s m O t) →
      Acc enc n A Short fl one (slot bag s' m' (sel σ O n) t') → Acc enc n A Short fl one (fact (t' <+~ t))
  | part1 {ty s m t O} (σ : ℕ → Bool) (P : α → Bool) : Acc enc n A Short fl one (slot ty s m O t) →
      (∀ i x, O i = enc x → σ i = P x) → (∀ i, O i = 0 → σ i = false) →
      Acc enc n A Short fl one (slot ty s ((range n).filter σ).length (sel σ O n) (t.filter P))
  | part0 {ty s m t O} (σ : ℕ → Bool) (P : α → Bool) : Acc enc n A Short fl one (slot ty s m O t) →
      (∀ i x, O i = enc x → σ i = P x) → (∀ i, O i = 0 → σ i = false) →
      Acc enc n A Short fl one (slot ty s (m - ((range n).filter σ).length) (sel (fun i => !σ i) O n)
        (t.filter fun x => !P x))
  | toRow {st m c t} : Acc enc n A Short fl one (name seq st m c t) → Acc enc n A Short fl one (row m c t)
  | append {s m m' c t t' R R'} : Acc enc n A Short fl one (row m c t) →
      Acc enc n A Short fl one (slot seq s m' R t') → Fits n R' →
      (∀ i, R' i = if m ≤ i then R (i - m) else 0) → Acc enc n A Short fl one (row (m + m') (c + A R') (t ++ t'))
  | rowName {m c t} : Acc enc n A Short fl one (row m c t) → Acc enc n A Short fl one (name seq false m c t)
  | mem {ty s m L t} (p x) : Acc enc n A Short fl one (slot ty s m L t) → L p = enc x →
      Acc enc n A Short fl one (fact (x ∈ t))
  | nonmemSrt {s m L t} (p x) : Acc enc n A Short fl one (slot srt s m L t) →
      (p = 0 ∨ ∃ y, L (p-1) = enc y ∧ y < x) → (L p = 0 ∨ ∃ y, L p = enc y ∧ x < y) →
      Acc enc n A Short fl one (fact (x ∉ t))
  | nonmemPr {ty s m L t} (x) : Acc enc n A Short fl one (slot ty s m L t) → (∀ i < n, L i ≠ enc x) →
      Acc enc n A Short fl one (fact (x ∉ t))
  | strict {ty m L t} : Acc enc n A Short fl one (slot ty true m L t) → Acc enc n A Short fl one (fact t.Nodup)

def Inv (enc : α → V) (n : ℕ) (A : (ℕ → V) →+ G) : Rec α V G → Prop
  | slot ty st m v tr => ∃ l, v = vw enc l ∧ m = l.length ∧ l.length ≤ n ∧ l ~ tr ∧ (ty = seq → l = tr) ∧
      (ty = srt → l.Pairwise (· ≤ ·)) ∧ (st → l.Nodup)
  | name ty st m c tr => ty ≠ bag ∧ m = tr.length ∧ tr.length ≤ n ∧ c = A (vw enc (canon ty tr)) ∧ (st → tr.Nodup)
  | row m c tr => m = tr.length ∧ tr.length ≤ n ∧ c = A (vw enc tr)
  | fact P => P

lemma canon_perm (ty) (t : List α) : canon ty t ~ t := by
  unfold canon; split_ifs; exacts [perm_insertionSort _ _, .refl _]
lemma canon_srt (t : List α) : (canon srt t).Pairwise (· ≤ ·) := pairwise_insertionSort _ _
lemma canon_eq {ty} {l t : List α} (h : ty ≠ bag) (p : l ~ t) (a : ty = seq → l = t)
    (b : ty = srt → l.Pairwise (· ≤ ·)) : canon ty t = l := by
  cases ty
  · exact (a rfl).symm
  · exact absurd rfl h
  · exact Perm.eq_of_pairwise' (canon_srt t) (b rfl) ((canon_perm _ t).trans p.symm)

/-- Inheritance. hbind is the Module-SIS step on A', used only against an EXACT view.
Short v l marks the pairs (linked view, true list) met in THIS run, so hbind says "no link of the run
is an explicit A'-collision" (it is not a global injectivity claim on the compressing A'). -/
theorem inherit_form {n} {A : (ℕ → V) →+ G} {Short} {fl : V →+ F} {one : F}
    (hi : Function.Injective enc) (h1 : one ≠ 0) (hfl : ∀ x, fl (enc x) = one)
    (hbind : ∀ v (l : List α), Short v l → Fits n v → l.length ≤ n → A v = A (vw enc l) →
      v = vw enc l)
    {r} (h : Acc enc n A Short fl one r) : Inv enc n A r := by
  have h0 : ∀ x, enc x ≠ 0 := fun x h => h1 (by rw [← hfl x, h, map_zero])
  have fit : ∀ {l : List α}, Fits n (vw enc l) → l.length ≤ n := fun h => (vw_zero h0).mp (h n le_rfl)
  have uni : ∀ {σ} {l a b : List α}, l.length ≤ n → sel σ (vw enc l) n = vw enc a →
      sel (fun i => !σ i) (vw enc l) n = vw enc b → l ~ a ++ b := by
    intro σ l a b hl ha hb
    rw [sel_vw] at ha hb
    rw [← vw_inj hi h0 ha, ← vw_inj hi h0 hb]; exact (selL_perm σ l n hl).symm
  have prt : ∀ (σ : ℕ → Bool) (l : List α), (∀ i, vw enc l i = 0 → σ i = false) →
      ((range n).filter σ).length = (selL σ l n).length := by
    intro σ l h
    obtain ⟨k, a, b⟩ := sel_aux (enc := enc) σ l n
    have := congrArg length a
    simpa [b fun t c _ => h t ((vw_zero h0).mpr c)] using this
  induction h with
  | empty => exact ⟨[], by funext i; simp [vw], by simp⟩
  | list l hf => exact ⟨l, rfl, rfl, fit hf, .refl _, by simp, by simp, by simp⟩
  | native ty st tr a b c => exact ⟨a, rfl, b, rfl, c⟩
  | mkname _ hb ih =>
    obtain ⟨l, rfl, rfl, a, b, c, d, e⟩ := ih
    exact ⟨hb, b.length_eq, b.length_eq ▸ a, by rw [canon_eq hb b c d], fun s => b.nodup_iff.mp (e s)⟩
  | @link ty _ _ _ tr _ _ hs hf hc ih =>
    obtain ⟨a, rfl, b, rfl, e⟩ := ih
    have p := canon_perm ty tr
    exact ⟨_, hbind _ _ hs hf (p.length_eq ▸ b) hc, p.length_eq.symm, p.length_eq ▸ b, p,
      by rintro rfl; rfl, by rintro rfl; exact canon_srt _, fun s => p.nodup_iff.mpr (e s)⟩
  | toSeq _ ih =>
    obtain ⟨l, rfl, rfl, a, b, c, d, e⟩ := ih
    rw [canon_eq (by simp) b c d]
    exact ⟨l, rfl, rfl, a, .refl _, by simp, by simp, e⟩
  | toBag _ ih =>
    obtain ⟨l, rfl, rfl, a, b, c, d, e⟩ := ih
    exact ⟨l, rfl, rfl, a, b, by simp, by simp, e⟩
  | lax _ ih =>
    obtain ⟨l, rfl, rfl, a, b, c, d, e⟩ := ih
    exact ⟨l, rfl, rfl, a, b, c, d, by simp⟩
  | @concat _ _ _ _ _ _ _ _ O _ _ hf hO i1 i2 =>
    obtain ⟨l, rfl, rfl, -, -, c, -⟩ := i1
    obtain ⟨l', rfl, rfl, -, -, c', -⟩ := i2
    obtain rfl := c rfl; obtain rfl := c' rfl
    obtain rfl : O = vw enc (l ++ l') := funext fun i => by rw [hO, vw_append]
    exact ⟨_, rfl, by simp, fit hf, .refl _, by simp, by simp, by simp⟩
  | cutL p _ hb hp hO ih =>
    obtain ⟨l, rfl, rfl, a, b, c, d, e⟩ := ih
    rw [canon_eq hb b c d]
    refine ⟨l.take p, funext fun i => ?_, by simp [hp], by simp; omega, .refl _, by simp,
      fun s => (d s).sublist (take_sublist ..), fun s => (e s).sublist (take_sublist ..)⟩
    rw [hO, vw_def, vw_def, getElem?_take]; split_ifs <;> rfl
  | cutR p _ hb hp hO ih =>
    obtain ⟨l, rfl, rfl, a, b, c, d, e⟩ := ih
    rw [canon_eq hb b c d]
    refine ⟨l.drop p, funext fun i => ?_, by simp, by simp; omega, .refl _, by simp,
      fun s => (d s).sublist (drop_sublist ..), fun s => (e s).sublist (drop_sublist ..)⟩
    rw [hO, vw_def, vw_def, getElem?_drop]
  | del p x _ hx hO ih =>
    obtain ⟨l, rfl, rfl, a, b, c, d, e⟩ := ih
    obtain ⟨hp, rfl⟩ := List.getElem?_eq_some_iff.mp ((vw_enc hi h0).mp hx)
    refine ⟨l.eraseIdx p, funext fun i => ?_, by simp [length_eraseIdx, hp], by simp [length_eraseIdx, hp]; omega,
      ?_, fun s => by rw [if_pos s, c s],
      fun s => (d s).sublist (eraseIdx_sublist ..), fun s => (e s).sublist (eraseIdx_sublist ..)⟩
    · simp only [hO, vw_def, getElem?_eraseIdx]; split_ifs <;> rfl
    · split_ifs with s
      · rw [c s]
      · exact Perm.cons_inv (((getElem_cons_eraseIdx_perm hp).trans b).trans
          (perm_cons_erase (b.subset (getElem_mem hp))))
  | @ins _ _ _ _ _ O p x s' _ hp hf hO hs hn ih =>
    obtain ⟨l, rfl, rfl, a, b, c, d, e⟩ := ih
    obtain rfl : O = vw enc (l.take p ++ x :: l.drop p) := funext fun i => by rw [hO, vw_ins _ _ _ _ hp]
    have pm : l.take p ++ x :: l.drop p ~ x :: l := by
      simpa using (perm_middle (a := x) (l₁ := l.take p) (l₂ := l.drop p))
    refine ⟨_, rfl, pm.length_eq.symm, fit hf, ?_, fun s => by rw [if_pos s, c s], fun s => ?_, fun s => ?_⟩
    · split_ifs with s
      · rw [c s]
      · exact pm.trans (b.cons x)
    · obtain ⟨u, w⟩ := nbr hi h0 (d s) p _ _ (hn s).1 (hn s).2
      have u' : ∀ z ∈ l.take p, z ≤ x := fun z hz => let ⟨_, a, b, _⟩ := u z hz; a.trans b
      have w' : ∀ z ∈ l.drop p, x ≤ z := fun z hz => let ⟨_, a, b, _⟩ := w z hz; b.trans a
      refine pairwise_append.mpr ⟨(d s).sublist (take_sublist ..),
        pairwise_cons.mpr ⟨w', (d s).sublist (drop_sublist ..)⟩, fun y hy z hz => ?_⟩
      rcases mem_cons.mp hz with rfl | hz
      exacts [u' y hy, (u' y hy).trans (w' z hz)]
    · obtain ⟨s1, s2⟩ := hs s
      obtain ⟨u, w⟩ := nbr hi h0 (d s2) p _ _ (hn s2).1 (hn s2).2
      refine pm.nodup_iff.mpr (nodup_cons.mpr ⟨fun hx => ?_, e s1⟩)
      rw [← take_append_drop p l] at hx
      rcases mem_append.mp hx with hx | hx
      · obtain ⟨_, a, _, b⟩ := u x hx; exact absurd (b s) (not_lt.mpr a)
      · obtain ⟨_, a, _, b⟩ := w x hx; exact absurd (b s) (not_lt.mpr a)
  | unionBag σ _ _ hf hs i1 i2 =>
    obtain ⟨a, ha, rfl, -, b, -⟩ := i1
    obtain ⟨a', ha', rfl, -, b', -⟩ := i2
    have he := sel_exact hf (ha ▸ vw_exact a) (ha' ▸ vw_exact a')
    obtain ⟨l, rfl⟩ := compact n hf he fun t ht => by
      have x := hs t; have y := hs (t+1)
      rw [ht, map_zero] at x
      rcases he (t+1) with z | ⟨_, z⟩
      · exact z
      · rw [z, hfl] at y
        split_ifs at x y <;> first | omega | exact absurd x.symm h1 | exact absurd y h1
    have p := uni (fit hf) ha ha'
    exact ⟨l, rfl, by simp [p.length_eq], fit hf, p.trans (b.append b'), by simp, by simp, by simp⟩
  | unionSrt σ st _ _ hf ho i1 i2 =>
    obtain ⟨a, ha, rfl, -, b, -⟩ := i1
    obtain ⟨a', ha', rfl, -, b', -⟩ := i2
    obtain ⟨l, rfl, c, d, e⟩ := ord_list hi h0 hf (sel_exact hf (ha ▸ vw_exact a) (ha' ▸ vw_exact a')) ho
    have p := uni c ha ha'
    exact ⟨l, rfl, by simp [p.length_eq], c, p.trans (b.append b'), by simp, fun _ => d, e⟩
  | ord st _ ho ih =>
    obtain ⟨a, rfl, rfl, c, b, -⟩ := ih
    obtain ⟨l, hl, c, d, e⟩ := ord_list (n := n) hi h0 (fun i h => (vw_zero h0).mpr (c.trans h)) (vw_exact a) ho
    obtain rfl := vw_inj hi h0 hl
    exact ⟨a, rfl, rfl, c, b, by simp, fun _ => d, e⟩
  | @sort _ _ _ _ O st e _ hf he ho ih =>
    obtain ⟨a, rfl, rfl, c, b, -⟩ := ih
    have ex : Exact enc O := fun t => by
      by_cases h : t < n
      · have := he (e.symm ⟨t, h⟩)
        rw [e.apply_symm_apply] at this
        rw [show O t = _ from this]; exact vw_exact a _
      · exact Or.inl (hf t (by omega))
    obtain ⟨l, rfl, c', d, e'⟩ := ord_list hi h0 hf ex ho
    have p : a ~ l := by
      have := (Equiv.Perm.ofFn_comp_perm e fun t : Fin n => l[t.val]?).filterMap id
      rwa [show ((fun t : Fin n => l[t.val]?) ∘ e) = fun t : Fin n => a[t.val]? from
        funext fun i => vw_eq hi h0 (he i), ofFn_fm, ofFn_fm, take_of_length_le c, take_of_length_le c'] at this
    exact ⟨l, rfl, p.length_eq, c', p.symm.trans b, by simp, fun _ => d, e'⟩
  | quot σ _ hq _ i1 i2 =>
    obtain ⟨l, rfl, rfl, a, b, c, d, e⟩ := i1
    obtain ⟨r, hr, rfl, -, b', -⟩ := i2
    have p := uni a (sel_vw σ l n) hr
    have s := selL_sub σ l n
    refine ⟨_, sel_vw σ l n, by simp [p.length_eq], s.length_le.trans a, ?_, fun h => absurd h hq,
      fun h => (d h).sublist s, fun h => (e h).sublist s⟩
    rw [perm_iff_count]; intro x
    rw [count_diff, ← b.count_eq, ← b'.count_eq, p.count_eq]; simp
  | subset σ _ _ i1 i2 =>
    obtain ⟨l, rfl, rfl, a, b, -⟩ := i1
    obtain ⟨r, hr, rfl, -, b', -⟩ := i2
    rw [sel_vw] at hr
    obtain rfl := vw_inj hi h0 hr
    exact b'.symm.subperm.trans ((selL_sub σ l n).subperm.trans b.subperm)
  | part1 σ P _ hP hz ih =>
    obtain ⟨l, rfl, rfl, a, b, c, d, e⟩ := ih
    rw [prt σ l hz, sel_vw, selL_filter σ P l n a fun t x h => hP t x ((vw_enc hi h0).mpr h)]
    exact ⟨_, rfl, rfl, (length_filter_le ..).trans a, b.filter _, fun s => by rw [c s],
      fun s => (d s).filter _, fun s => (e s).filter _⟩
  | part0 σ P _ hP hz ih =>
    obtain ⟨l, rfl, rfl, a, b, c, d, e⟩ := ih
    have := (selL_perm σ l n a).length_eq
    rw [length_append] at this
    rw [prt σ l hz, sel_vw, show l.length - _ = (selL (fun t => !σ t) l n).length by omega,
      selL_filter _ (fun x => !P x) l n a fun t x h => by rw [hP t x ((vw_enc hi h0).mpr h)]]
    exact ⟨_, rfl, rfl, (length_filter_le ..).trans a, b.filter _, fun s => by rw [c s],
      fun s => (d s).filter _, fun s => (e s).filter _⟩
  | toRow _ ih => exact ⟨ih.2.1, ih.2.2.1, ih.2.2.2.1⟩
  | @append _ _ _ _ t _ _ R' _ _ hf hR i1 i2 =>
    obtain ⟨rfl, a, rfl⟩ := i1
    obtain ⟨l, rfl, rfl, -, -, c, -⟩ := i2
    obtain rfl := c rfl
    have : vw enc (t ++ l) = vw enc t + R' := funext fun i => by rw [vw_append, Pi.add_apply, hR]
    refine ⟨by simp, fit fun i h => ?_, by rw [this, map_add]⟩
    rw [this, Pi.add_apply, hf i h, (vw_zero h0).mpr (a.trans h), add_zero]
  | rowName _ ih => exact ⟨by simp, ih.1, ih.2.1, ih.2.2, by simp⟩
  | mem p x _ hx ih =>
    obtain ⟨l, rfl, rfl, a, b, -⟩ := ih
    exact b.subset (mem_of_getElem? ((vw_enc hi h0).mp hx))
  | nonmemSrt p x _ hl hr ih =>
    obtain ⟨l, rfl, rfl, a, b, -, d, -⟩ := ih
    obtain ⟨u, w⟩ := nbr hi h0 (d rfl) p _ _ hl hr
    intro hx
    rw [← b.mem_iff, ← take_append_drop p l] at hx
    rcases mem_append.mp hx with hx | hx
    · obtain ⟨_, a, b⟩ := u x hx; exact absurd b (not_lt.mpr a)
    · obtain ⟨_, a, b⟩ := w x hx; exact absurd b (not_lt.mpr a)
  | nonmemPr x _ hx ih =>
    obtain ⟨l, rfl, rfl, a, b, -⟩ := ih
    intro h
    obtain ⟨i, hi', rfl⟩ := getElem_of_mem (b.mem_iff.mpr h)
    exact hx i (by omega) ((vw_enc hi h0).mpr (by simp))
  | strict _ ih =>
    obtain ⟨l, -, -, -, b, -, -, e⟩ := ih
    exact b.nodup_iff.mp (e rfl)

/-- one ms name per multiset, one seq name per list; given hbind, and that the compared pair is a link of the run (hs), equal names mean equal contents. -/
theorem names {n} {A : (ℕ → V) →+ G} {Short} {fl : V →+ F} {one : F}
    (hi : Function.Injective enc) (h1 : one ≠ 0) (hfl : ∀ x, fl (enc x) = one)
    (hbind : ∀ v (l : List α), Short v l → Fits n v → l.length ≤ n → A v = A (vw enc l) →
      v = vw enc l)
    {ty s s' m m' c c' t t'} (hs : Short (vw enc (canon ty t)) (canon ty t'))
    (a : Acc enc n A Short fl one (name ty s m c t)) (b : Acc enc n A Short fl one (name ty s' m' c' t')) :
    (m = m' ∧ c = c') ↔ (if ty = seq then t = t' else t ~ t') := by
  have h0 : ∀ x, enc x ≠ 0 := fun x h => h1 (by rw [← hfl x, h, map_zero])
  obtain ⟨hb, rfl, l, rfl, -⟩ := inherit_form hi h1 hfl hbind a
  obtain ⟨-, rfl, l', rfl, -⟩ := inherit_form hi h1 hfl hbind b
  have p := canon_perm ty t; have p' := canon_perm ty t'
  constructor
  · rintro ⟨-, h⟩
    have := vw_inj hi h0 (hbind _ _ hs (fun i hi' => (vw_zero h0).2 ((p.length_eq ▸ l : (canon ty t).length ≤ n).trans hi'))
      (p'.length_eq ▸ l') h)
    split_ifs with q
    · subst q; exact this
    · exact p.symm.trans (this ▸ p')
  · split_ifs with q
    · rintro rfl; exact ⟨rfl, rfl⟩
    · intro h
      exact ⟨h.length_eq, by rw [canon_eq hb (p'.trans h.symm) (fun e => absurd e q) (by rintro rfl; exact canon_srt _)]⟩

lemma sub_sel {a l : List α} (h : a <+ l) : ∀ n, l.length ≤ n → ∃ σ, selL σ l n = a := by
  induction h with
  | slnil => exact fun n _ => ⟨fun _ => false, by simp [selL]⟩
  | cons x _ ih =>
    rintro (_ | n) hn
    · simp at hn
    obtain ⟨σ, rfl⟩ := ih n (by simpa using hn)
    exact ⟨fun i => Nat.casesOn i false σ, by simp [selL, range_succ_eq_map, filter_map, Function.comp_def]⟩
  | cons_cons x _ ih =>
    rintro (_ | n) hn
    · simp at hn
    obtain ⟨σ, rfl⟩ := ih n (by simpa using hn)
    exact ⟨fun i => Nat.casesOn i true σ, by simp [selL, range_succ_eq_map, filter_map, Function.comp_def]⟩
/-- Completeness for Union / Quot / Subset: on sorted lists (repeats allowed) a routing exists. -/
theorem route_complete {a b l : List α} {n} (ha : a.Pairwise (· ≤ ·)) (hb : b.Pairwise (· ≤ ·))
    (hl : l.Pairwise (· ≤ ·)) (p : l ~ a ++ b) (hn : l.length ≤ n) :
    ∃ σ, sel σ (vw enc l) n = vw enc a ∧ sel (fun i => !σ i) (vw enc l) n = vw enc b := by
  obtain ⟨σ, rfl⟩ := sub_sel (sublist_of_subperm_of_pairwise
    ((sublist_append_left a b).subperm.trans p.symm.subperm) ha hl) n hn
  refine ⟨σ, sel_vw .., ?_⟩
  rw [sel_vw, Perm.eq_of_pairwise' (hl.sublist (selL_sub ..)) hb
    ((perm_append_left_iff _).mp ((selL_perm σ l n hn).trans p))]

#print axioms inherit_form
#print axioms names
#print axioms route_complete
theorem acc_mono {n : ℕ} {A : (ℕ → V) →+ G} {Short Short' : (ℕ → V) → List α → Prop} {fl : V →+ F}
    {one : F} (hS : ∀ v l, Short v l → Short' v l) {r : Rec α V G}
    (h : Acc enc n A Short fl one r) : Acc enc n A Short' fl one r := by
  induction h with
  | empty ty => exact .empty ty
  | list l hf => exact .list l hf
  | native ty st tr a b c => exact .native ty st tr a b c
  | mkname _ hb ih => exact .mkname ih hb
  | link _ hs hf hc ih => exact .link ih (hS _ _ hs) hf hc
  | toSeq _ ih => exact .toSeq ih
  | toBag _ ih => exact .toBag ih
  | lax _ ih => exact .lax ih
  | concat _ _ hf hO ih1 ih2 => exact .concat ih1 ih2 hf hO
  | cutL p _ hb hp hO ih => exact .cutL p ih hb hp hO
  | cutR p _ hb hp hO ih => exact .cutR p ih hb hp hO
  | del p x _ hx hO ih => exact .del p x ih hx hO
  | ins p x s' _ hp hf hO hs hn ih => exact .ins p x s' ih hp hf hO hs hn
  | unionBag σ _ _ hf hs ih1 ih2 => exact .unionBag σ ih1 ih2 hf hs
  | unionSrt σ st _ _ hf ho ih1 ih2 => exact .unionSrt σ st ih1 ih2 hf ho
  | ord st _ ho ih => exact .ord st ih ho
  | sort st e _ hf he ho ih => exact .sort st e ih hf he ho
  | quot σ _ hq _ ih1 ih2 => exact .quot σ ih1 hq ih2
  | subset σ _ _ ih1 ih2 => exact .subset σ ih1 ih2
  | part1 σ P _ hP hz ih => exact .part1 σ P ih hP hz
  | part0 σ P _ hP hz ih => exact .part0 σ P ih hP hz
  | toRow _ ih => exact .toRow ih
  | append _ _ hf hR ih1 ih2 => exact .append ih1 ih2 hf hR
  | rowName _ ih => exact .rowName ih
  | mem p x _ hx ih => exact .mem p x ih hx
  | nonmemSrt p x _ hl hr ih => exact .nonmemSrt p x ih hl hr
  | nonmemPr x _ hx ih => exact .nonmemPr x ih hx
  | strict _ ih => exact .strict ih

/-- The view v was linked to the list l, for the pairs that a run lists. -/
def Linked (links : List ((ℕ → V) × List α)) (v : ℕ → V) (l : List α) : Prop := (v, l) ∈ links

/-- The view v and that of l have at most n positions and differ, and their difference is in the kernel
of the commitment. -/
def Clash (enc : α → V) (n : ℕ) (A : (ℕ → V) →+ G) (v : ℕ → V) (l : List α) : Prop :=
  Fits n v ∧ l.length ≤ n ∧ v - vw enc l ≠ 0 ∧ A (v - vw enc l) = 0

theorem bind_of_noclash {n : ℕ} {A : (ℕ → V) →+ G} {L : List ((ℕ → V) × List α)}
    (hc : ¬ ∃ p ∈ L, Clash enc n A p.1 p.2) :
    ∀ v (l : List α), Linked L v l → Fits n v → l.length ≤ n → A v = A (vw enc l) → v = vw enc l := by
  intro v l hs hf hl hA
  by_contra hne
  have hcl : Clash enc n A v l := by
    unfold Clash
    exact ⟨hf, hl, sub_ne_zero.mpr hne, by rw [map_sub, hA, sub_self]⟩
  exact hc ⟨(v, l), hs, hcl⟩

/-- Every record of a run is true, or one of the run's own links gives a kernel vector. -/
theorem inherit_or_clash {n} {A : (ℕ → V) →+ G} {fl : V →+ F} {one : F}
    (hi : Function.Injective enc) (h1 : one ≠ 0) (hfl : ∀ x, fl (enc x) = one)
    (links : List ((ℕ → V) × List α)) {r} (h : Acc enc n A (Linked links) fl one r) :
    Inv enc n A r ∨ ∃ p ∈ links, Clash enc n A p.1 p.2 := by
  by_cases hc : ∃ p ∈ links, Clash enc n A p.1 p.2
  · exact Or.inr hc
  · exact Or.inl (inherit_form hi h1 hfl (bind_of_noclash hc) h)

/-- Names are equal exactly for equal contents, or the two lists clash, or a link does. -/
theorem names_or_clash {n} {A : (ℕ → V) →+ G} {fl : V →+ F} {one : F}
    (hi : Function.Injective enc) (h1 : one ≠ 0) (hfl : ∀ x, fl (enc x) = one)
    (links : List ((ℕ → V) × List α)) {ty s s' m m' c c' t t'}
    (a : Acc enc n A (Linked links) fl one (name ty s m c t))
    (b : Acc enc n A (Linked links) fl one (name ty s' m' c' t')) :
    ((m = m' ∧ c = c') ↔ (if ty = seq then t = t' else t ~ t')) ∨
      Clash enc n A (vw enc (canon ty t)) (canon ty t') ∨ ∃ p ∈ links, Clash enc n A p.1 p.2 := by
  by_cases hc : ∃ p ∈ links, Clash enc n A p.1 p.2
  · exact Or.inr (Or.inr hc)
  by_cases hd : Clash enc n A (vw enc (canon ty t)) (canon ty t')
  · exact Or.inr (Or.inl hd)
  refine Or.inl ?_
  have hc' : ¬ ∃ p ∈ (vw enc (canon ty t), canon ty t') :: links, Clash enc n A p.1 p.2 := by
    rintro ⟨p, hp, hcl⟩
    rcases mem_cons.mp hp with rfl | hp
    · exact hd hcl
    · exact hc ⟨p, hp, hcl⟩
  have hS : ∀ v l, Linked links v l → Linked ((vw enc (canon ty t), canon ty t') :: links) v l :=
    fun v l h => by unfold Linked at h ⊢; exact mem_cons_of_mem _ h
  exact names hi h1 hfl (bind_of_noclash hc') (by simp [Linked]) (acc_mono hS a) (acc_mono hS b)

/-- The premises of a sorted union hold for two named sorted lists and their merge, with the two honest
links, which do not clash. -/
theorem union_honest {n} {A : (ℕ → V) →+ G} {fl : V →+ F} {one : F} (hi : Function.Injective enc)
    (h0 : ∀ x, enc x ≠ 0) {a b l : List α} (ha : a.Pairwise (· ≤ ·)) (hb : b.Pairwise (· ≤ ·))
    (hl : l.Pairwise (· ≤ ·)) (p : l ~ a ++ b) (hn : l.length ≤ n) (st : Bool)
    (hst : st → l.Nodup) :
    let links := [(vw enc a, a), (vw enc b, b)]
    (¬ ∃ p ∈ links, Clash enc n A p.1 p.2) ∧ ∃ σ,
      Acc enc n A (Linked links) fl one (slot bag false a.length (sel σ (vw enc l) n) a) ∧
      Acc enc n A (Linked links) fl one (slot bag false b.length (sel (fun i => !σ i) (vw enc l) n) b) ∧
      Fits n (vw enc l) ∧ OrdOK enc st (vw enc l) := by
  dsimp only
  have hlen := p.length_eq
  simp only [length_append] at hlen
  have ca : canon srt a = a := canon_eq (by decide) (.refl a) (fun h => by cases h) (fun _ => ha)
  have cb : canon srt b = b := canon_eq (by decide) (.refl b) (fun h => by cases h) (fun _ => hb)
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq, hc⟩
    simp only [mem_cons, not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp [Clash] at hc
  obtain ⟨σ, ha', hb'⟩ := route_complete (enc := enc) ha hb hl p hn
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · rw [ha']
    exact .toBag (.link (.native srt false a (by decide) (by omega) (by simp))
      (by rw [ca]; simp [Linked]) (fun i hi' => (vw_zero h0).2 (by omega)) (by rw [ca]))
  · rw [hb']
    exact .toBag (.link (.native srt false b (by decide) (by omega) (by simp))
      (by rw [cb]; simp [Linked]) (fun i hi' => (vw_zero h0).2 (by omega)) (by rw [cb]))
  · intro i hi'
    exact (vw_zero h0).mpr (hn.trans hi')
  · unfold OrdOK
    refine fun _ => ⟨fun t ht => ?_, fun t x y hx hy => ?_⟩
    · rw [vw_zero h0] at ht ⊢; omega
    · rw [vw_enc hi h0] at hx hy
      obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp hx
      obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.mp hy
      have le := pairwise_iff_getElem.mp hl t (t+1) h1 h2 (by omega)
      exact ⟨le, fun hs => lt_of_le_of_ne le fun e => by
        have := (hst hs).getElem_inj_iff.mp e; omega⟩

/-- If two lists have the same commitment, a link derives the false fact that an element of one is in the other. -/
theorem link_needs_binding {n} {A : (ℕ → V) →+ G} {fl : V →+ F} {one : F} {l l' : List α} {y : α}
    (hl : l.length ≤ n) (hl' : l'.length ≤ n) (hA : A (vw enc l') = A (vw enc l)) (hy : y ∈ l') (hn : y ∉ l) :
    Acc enc n A (Linked [(vw enc l', l)]) fl one (fact (y ∈ l)) ∧ y ∉ l := by
  obtain ⟨p, hp⟩ := getElem?_of_mem hy
  refine ⟨.mem p y (.link (v := vw enc l') (.native seq false l (by decide) hl (by simp))
    (by simp [Linked, canon]) (fun i hi => ?_) (by simpa [canon] using hA)) (by simp [vw_def, hp]), hn⟩
  rw [vw_def, List.getElem?_eq_none (hl'.trans hi)]; rfl

omit [LinearOrder α] in
/-- A map on lists with fewer values than there are ways to choose one element from each of m disjoint families
sends two lists of length m to one value, with an element of one list missing from the other. -/
theorem exists_collision {m : ℕ} {β H : Type} [Finite β] [Finite H] (h : List α → H) (g : Fin m × β → α)
    (hg : Function.Injective g) (hc : Nat.card H < Nat.card β ^ m) :
    ∃ (l l' : List α) (y : α), l.length = m ∧ l'.length = m ∧ h l' = h l ∧ y ∈ l' ∧ y ∉ l := by
  have : ¬ Function.Injective fun u : Fin m → β => h (ofFn fun i => g (i, u i)) := fun hi => by
    have := Nat.card_le_card_of_injective _ hi
    rw [Nat.card_fun, Nat.card_fin] at this
    omega
  obtain ⟨u, u', e, hne⟩ := Function.not_injective_iff.1 this
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  refine ⟨ofFn fun i => g (i, u' i), ofFn fun i => g (i, u i), g (i, u i), by simp, by simp, e,
    mem_ofFn.2 ⟨i, rfl⟩, fun hm => ?_⟩
  obtain ⟨j, hj⟩ := mem_ofFn.1 hm
  obtain ⟨rfl, hj⟩ := Prod.mk.inj (hg hj)
  exact hi hj.symm

end InheritedNames.NameInheritance
#print axioms InheritedNames.NameInheritance.inherit_or_clash
#print axioms InheritedNames.NameInheritance.names_or_clash
#print axioms InheritedNames.NameInheritance.union_honest
#print axioms InheritedNames.NameInheritance.link_needs_binding
#print axioms InheritedNames.NameInheritance.exists_collision

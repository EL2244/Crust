import Faest.Proof.AvgSum
import Faest.Spec.GF
/-! Finite types and uniform averages. -/
namespace Faest

class Enum (α : Type) where
  elems : List α
  nodup : elems.Nodup
  complete : ∀ a, a ∈ elems

open Enum

/-- Number of elements. -/
def card (α : Type) [Enum α] : Nat := (elems : List α).length

/-- Uniform average (0 on an empty type). -/
def avg {α : Type} [Enum α] (f : α → Rat) : Rat := lsum elems f / card α

variable {α β γ : Type}

theorem nodup_map_of_inj {l : List α} {f : α → β} (hl : l.Nodup) (hf : ∀ a b, f a = f b → a = b) :
    (l.map f).Nodup := by
  rw [List.Nodup, List.pairwise_map]; exact hl.imp fun h e => h (hf _ _ e)

theorem nodup_flatMap_of {l : List α} {f : α → List β} (hl : l.Nodup) (h1 : ∀ a, (f a).Nodup)
    (h2 : ∀ a a' b, b ∈ f a → b ∈ f a' → a = a') : (l.flatMap f).Nodup := by
  rw [List.Nodup, List.pairwise_flatMap]
  exact ⟨fun a _ => h1 a, hl.imp fun h x hx y hy e => h (h2 _ _ x hx (by rw [e]; exact hy))⟩

/-- Transport an enumeration along a surjection with injective map. -/
@[reducible] def Enum.ofBij [Enum α] (f : α → β) (hi : ∀ a b, f a = f b → a = b) (hs : ∀ b, ∃ a, f a = b) :
    Enum β :=
  ⟨elems.map f, nodup_map_of_inj nodup hi, fun b => by
    obtain ⟨a, rfl⟩ := hs b; exact List.mem_map_of_mem (complete a)⟩

instance : Enum Unit := ⟨[()], by simp, by simp⟩
instance : Enum Bool := ⟨[false, true], by simp, by simp⟩
instance {n : Nat} : Enum (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩
instance {n : Nat} : Enum (BitVec n) :=
  Enum.ofBij (BitVec.ofFin : Fin (2 ^ n) → BitVec n) (fun _ _ h => by cases h; rfl) fun b => ⟨b.toFin, rfl⟩
instance {n : Nat} : Enum (GF n) :=
  Enum.ofBij (GF.mk : BitVec n → GF n) (fun _ _ h => by cases h; rfl) fun b => ⟨b.val, rfl⟩
instance [Enum α] [Enum β] : Enum (α × β) :=
  ⟨elems.flatMap fun a => elems.map fun b => (a, b),
    nodup_flatMap_of nodup (fun _ => nodup_map_of_inj nodup fun _ _ h => by cases h; rfl)
      (by simp; grind),
    fun ⟨a, b⟩ => by simp [complete]⟩
instance [Enum α] [Enum β] : Enum (α ⊕ β) :=
  ⟨elems.map .inl ++ elems.map .inr, by
    rw [List.nodup_append]
    exact ⟨nodup_map_of_inj nodup (by simp), nodup_map_of_inj nodup (by simp), by simp⟩,
    fun a => by cases a <;> simp [complete]⟩
instance [Enum α] : Enum (Option α) :=
  ⟨none :: elems.map some, by
    rw [List.nodup_cons]; exact ⟨by simp, nodup_map_of_inj nodup (by simp)⟩,
    fun a => by cases a <;> simp [complete]⟩

theorem Vector.push_pop_back {m : Nat} (v : Vector α (m + 1)) :
    ∃ (w : Vector α m) (a : α), w.push a = v := by
  refine ⟨Vector.ofFn fun i => v[i.val], v[m], ?_⟩
  ext i hi
  by_cases h : i < m
  · rw [Vector.getElem_push_lt h]; simp
  · have : i = m := by omega
    subst this; simp

@[reducible] def enumVec [Enum α] : (m : Nat) → Enum (Vector α m)
  | 0 => ⟨[#v[]], by simp, fun v => by simp⟩
  | m + 1 =>
    letI := enumVec m
    Enum.ofBij (fun p : Vector α m × α => p.1.push p.2)
      (fun a b h => by
        have := Vector.push_eq_push.1 h
        exact Prod.ext this.2 this.1)
      fun v => by obtain ⟨w, a, h⟩ := Vector.push_pop_back v; exact ⟨(w, a), h⟩
instance [Enum α] {m : Nat} : Enum (Vector α m) := enumVec m

theorem exists_index [Enum α] (a : α) : ∃ i : Fin (card α), (elems : List α)[i.val]'i.isLt = a := by
  obtain ⟨i, hi, h⟩ := List.getElem_of_mem (complete a); exact ⟨⟨i, hi⟩, h⟩

/-- Functions on a finite type, through the vector of their values. -/
noncomputable instance [Enum α] [Enum β] : Enum (α → β) :=
  Enum.ofBij (fun (v : Vector β (card α)) (a : α) => v[(Classical.choose (exists_index a)).val])
    (fun v w h => by
      ext i hi
      have h1 := congrFun h ((elems : List α)[i]'hi)
      have h2 := Classical.choose_spec (exists_index ((elems : List α)[i]'hi))
      have h3 := (List.Nodup.getElem_inj (nodup (α := α))).1 h2
      simpa [h3] using h1)
    fun f => ⟨Vector.ofFn fun i => f ((elems : List α)[i.val]'i.isLt), by
      funext a; simp [Classical.choose_spec (exists_index a)]⟩

theorem perm_elems [Enum α] {l : List α} (hn : l.Nodup) (hc : ∀ a, a ∈ l) : l.Perm elems :=
  (List.perm_ext_iff_of_nodup hn nodup).2 fun a => by simp [hc, complete]

theorem card_eq_of_bij [Enum α] [Enum β] (f : α → β) (hi : ∀ a b, f a = f b → a = b)
    (hs : ∀ b, ∃ a, f a = b) : card α = card β := by
  have := (perm_elems (Enum.ofBij f hi hs).nodup (Enum.ofBij f hi hs).complete).length_eq
  rw [card, card, ← this]; exact (List.length_map _).symm

theorem length_le_card [Enum α] {l : List α} (hn : l.Nodup) : l.length ≤ card α := by
  have := lsum_le_of_subset (f := fun _ => 1) hn (fun a _ => complete a) (by intros; grind)
  simp only [lsum_const, Rat.mul_one] at this
  exact Rat.natCast_le_natCast.1 this

@[simp] theorem card_unit : card Unit = 1 := rfl
@[simp] theorem card_bool : card Bool = 2 := rfl
@[simp] theorem card_fin (n : Nat) : card (Fin n) = n := by simp [card, elems]
@[simp] theorem card_bitVec (n : Nat) : card (BitVec n) = 2 ^ n := by simp [card, elems]
@[simp] theorem card_gf (n : Nat) : card (GF n) = 2 ^ n := by simp [card, elems]
@[simp] theorem card_prod [Enum α] [Enum β] : card (α × β) = card α * card β := by
  simp only [card, elems]
  induction (elems : List α) with
  | nil => simp
  | cons a l ih => simp [ih, Nat.succ_mul, Nat.add_comm]
@[simp] theorem card_sum [Enum α] [Enum β] : card (α ⊕ β) = card α + card β := by simp [card, elems]
@[simp] theorem card_vector [Enum α] (m : Nat) : card (Vector α m) = card α ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have : card (Vector α (m + 1)) = card (Vector α m × α) := by simp only [card, elems]; simp
    rw [this, card_prod, ih, Nat.pow_succ]
theorem card_fun [Enum α] [Enum β] : card (α → β) = card β ^ card α := by
  rw [← card_vector]; simp only [card, elems]; simp

theorem card_pos [Enum α] [Nonempty α] : 0 < card α := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact List.length_pos_of_mem (complete a)

theorem card_pos' [Enum α] [Nonempty α] : (0 : Rat) < card α := Rat.natCast_pos.2 card_pos

/-- An injective map between finite types of equal size is surjective. -/
theorem surj_of_inj_card [Enum α] [Enum β] (hc : card α = card β) {f : α → β}
    (hi : ∀ a b, f a = f b → a = b) (b : β) : ∃ a, f a = b := by
  apply Classical.byContradiction; intro h
  have hn : (b :: (elems : List α).map f).Nodup :=
    List.nodup_cons.2 ⟨by simp; grind, nodup_map_of_inj nodup hi⟩
  have := length_le_card hn
  simp [card] at this hc; omega

theorem surj_of_inj [Enum α] {f : α → α} (hi : ∀ a b, f a = f b → a = b) (b : α) : ∃ a, f a = b :=
  surj_of_inj_card rfl hi b

section
variable [Enum α] [Enum β]

theorem div_le_div_right' {a b c : Rat} (hc : 0 ≤ c) (h : a ≤ b) : a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  apply Rat.mul_le_mul_of_nonneg_right h
  rcases Rat.le_iff_lt_or_eq.1 hc with h | h
  · exact Rat.le_of_lt (Rat.inv_pos.2 h)
  · subst h; simp

theorem avg_congr {f g : α → Rat} (h : ∀ a, f a = g a) : avg f = avg g := by rw [funext h]
theorem avg_mono {f g : α → Rat} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
  div_le_div_right' (Rat.natCast_nonneg) (lsum_mono fun a _ => h a)
theorem avg_add (f g : α → Rat) : avg (fun a => f a + g a) = avg f + avg g := by
  simp only [avg, lsum_add]; grind
theorem avg_mul_left (c : Rat) (f : α → Rat) : avg (fun a => c * f a) = c * avg f := by
  simp only [avg, lsum_mul_left]; grind
theorem avg_mul_right (c : Rat) (f : α → Rat) : avg (fun a => f a * c) = avg f * c := by
  simp only [avg, lsum_mul_right]; grind
theorem avg_div (c : Rat) (f : α → Rat) : avg (fun a => f a / c) = avg f / c := by
  simp only [Rat.div_def]; exact avg_mul_right _ f
theorem avg_zero : avg (fun _ : α => 0) = 0 := by simp [avg, lsum_zero, Rat.div_def]
@[simp] theorem avg_const [Nonempty α] (c : Rat) : avg (fun _ : α => c) = c := by
  have := card_pos' (α := α)
  simp only [avg, lsum_const]; change (card α : Rat) * c / card α = c; grind
theorem avg_nonneg {f : α → Rat} (h : ∀ a, 0 ≤ f a) : 0 ≤ avg f := by
  have := avg_mono (f := fun _ => 0) h; rwa [avg_zero] at this
theorem avg_le [Nonempty α] {f : α → Rat} {c : Rat} (h : ∀ a, f a ≤ c) : avg f ≤ c := by
  have := avg_mono (g := fun _ => c) h; rwa [avg_const] at this
theorem le_avg [Nonempty α] {f : α → Rat} {c : Rat} (h : ∀ a, c ≤ f a) : c ≤ avg f := by
  have := avg_mono (f := fun _ => c) h; rwa [avg_const] at this
theorem avg_lsum (l : List γ) (f : α → γ → Rat) :
    avg (fun a => lsum l (f a)) = lsum l fun c => avg fun a => f a c := by
  simp only [avg, lsum_div]; rw [← lsum_comm]
theorem avg_comm (f : α → β → Rat) :
    (avg fun a => avg fun b => f a b) = avg fun b => avg fun a => f a b := by
  simp only [avg, lsum_div]; rw [lsum_comm]; grind
theorem avg_prod (f : α × β → Rat) : avg f = avg fun a => avg fun b => f (a, b) := by
  simp only [avg, lsum_div, card_prod]
  simp only [elems, lsum_flatMap, lsum_map, Rat.div_def, Rat.natCast_mul, Rat.inv_mul_rev]; grind

/-- Invariance under a bijection. -/
theorem avg_bij (e : α → β) (hi : ∀ a b, e a = e b → a = b) (hs : ∀ b, ∃ a, e a = b) (g : β → Rat) :
    avg (fun a => g (e a)) = avg g := by
  simp only [avg, card_eq_of_bij e hi hs]
  rw [← lsum_map, ← lsum_perm (perm_elems (Enum.ofBij e hi hs).nodup (Enum.ofBij e hi hs).complete)]; rfl
theorem avg_inj_card (e : α → β) (hc : card α = card β) (hi : ∀ a b, e a = e b → a = b) (g : β → Rat) :
    avg (fun a => g (e a)) = avg g := avg_bij e hi (surj_of_inj_card hc hi) g
theorem avg_inj (e : α → α) (hi : ∀ a b, e a = e b → a = b) (g : α → Rat) :
    avg (fun a => g (e a)) = avg g := avg_inj_card e rfl hi g

theorem avg_ind_eq (v : α) : avg (fun a => ind (a = v)) = 1 / card α := by
  simp [avg, lsum_ind_eq_of_nodup nodup, ind_true (complete v)]
/-- If `p` has at most `|s|` solutions (all in `s`), its probability is at most `|s| / card`. -/
theorem avg_ind_le_length {p : α → Prop} (s : List α) (h : ∀ a, p a → a ∈ s) :
    avg (fun a => ind (p a)) ≤ s.length / card α :=
  div_le_div_right' Rat.natCast_nonneg (lsum_ind_le_length nodup fun a _ => h a)
theorem avg_ind_le_of_unique {p : α → Prop} (h : ∀ a b, p a → p b → a = b) :
    avg (fun a => ind (p a)) ≤ 1 / card α := by
  by_cases he : ∃ a, p a
  · obtain ⟨v, hv⟩ := he
    simpa using avg_ind_le_length [v] fun a ha => by simp [h a v ha hv]
  · have := avg_ind_le_length (p := p) [] fun a ha => (he ⟨a, ha⟩).elim
    exact Rat.le_trans this (div_le_div_right' Rat.natCast_nonneg (by simp; grind))
theorem avg_ind_countP (p : α → Bool) :
    avg (fun a => ind (p a = true)) = ((elems : List α).countP p : Nat) / card α := by
  simp only [avg, lsum_ind_eq_countP]
theorem avg_ind_or_le (p q : α → Prop) :
    avg (fun a => ind (p a ∨ q a)) ≤ avg (fun a => ind (p a)) + avg fun a => ind (q a) := by
  rw [← avg_add]; exact avg_mono fun a => ind_or_le _ _
theorem avg_ind_exists_le (l : List γ) (p : γ → α → Prop) :
    avg (fun a => ind (∃ c ∈ l, p c a)) ≤ lsum l fun c => avg fun a => ind (p c a) := by
  rw [← avg_lsum]; exact avg_mono fun a => ind_exists_le _ _
theorem avg_ind_exists_le_mul (l : List γ) (p : γ → α → Prop) {ε : Rat}
    (h : ∀ c ∈ l, avg (fun a => ind (p c a)) ≤ ε) :
    avg (fun a => ind (∃ c ∈ l, p c a)) ≤ l.length * ε :=
  Rat.le_trans (avg_ind_exists_le l p) (lsum_le_length_mul h)

theorem avg_vec_zero (f : Vector α 0 → Rat) : avg f = f #v[] := by
  simp [avg, elems, card]; grind
theorem avg_vec_succ {m : Nat} (f : Vector α (m + 1) → Rat) :
    avg f = avg fun v : Vector α m => avg fun a => f (v.push a) := by
  rw [← avg_prod (fun p : Vector α m × α => f (p.1.push p.2))]
  exact (avg_bij _ (fun a b h => by have := Vector.push_eq_push.1 h; exact Prod.ext this.2 this.1)
    (fun v => by obtain ⟨w, a, h⟩ := Vector.push_pop_back v; exact ⟨(w, a), h⟩) f).symm

end

/-- Change the value of `H` at one point. -/
noncomputable def upd (H : α → β) (x : α) (b : β) : α → β := open Classical in fun y => if y = x then b else H y
@[simp] theorem upd_same (H : α → β) (x : α) (b : β) : upd H x b x = b := by simp [upd]
theorem upd_ne (H : α → β) {x y : α} (b : β) (h : y ≠ x) : upd H x b y = H y := by simp [upd, h]

/-- Resampling one point of a uniform function. -/
theorem avg_upd [Enum α] [Enum β] [Nonempty β] (x : α) (f : (α → β) → Rat) :
    avg f = avg fun H => avg fun b => f (upd H x b) := by
  rw [← avg_prod (fun p : (α → β) × β => f (upd p.1 x p.2))]
  have := avg_inj (fun p : (α → β) × β => (upd p.1 x p.2, p.1 x)) (fun p q h => by
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    refine Prod.ext (funext fun y => ?_) (by simpa using congrFun h1 x)
    by_cases hy : y = x
    · subst hy; exact h2
    · simpa [upd, hy] using congrFun h1 y) (fun p => f p.1)
  simp only at this
  rw [this, avg_prod]; simp

end Faest

import Potluck.Threshold.Defs
/-!
# Comparing two games whose sessions have hidden uniform coins

Session `j` has a secret `x j` and uniform coins `ω j`. `R j` relates two (secret, coins) pairs that look the same so
far. `Dom n R x x' V₁ V₂` says that `V₁` under the secrets `x` is at most `V₂` under `x'`, in expectation and
conditioned on anything seen so far.
-/
namespace Faest.Thr.Hid
open Prog hiding pure bind
open Group (put)

section
variable {α β : Type} [DecidableEq α]
@[simp] theorem put_same (f : α → β) (x b) : put f x b x = b := by simp [put]
theorem put_ne (f : α → β) {x y} (b) (h : y ≠ x) : put f x b y = f y := by simp [put, h]
@[simp] theorem put_put (f : α → β) (x a b) : put (put f x a) x b = put f x b := by
  funext y; simp only [put]; split <;> rfl
@[simp] theorem put_self (f : α → β) (x) : put f x (f x) = f := by
  funext y; simp only [put]; split <;> simp [*]
theorem put_comm (f : α → β) {x y} (a b) (h : x ≠ y) : put (put f x a) y b = put (put f y b) x a := by
  funext z; simp only [put]; grind
theorem comp_put {γ : Type} (g : β → γ) (f : α → β) (x b) : (fun y => g (put f x b y)) = put (fun y => g (f y)) x (g b) := by
  funext y; simp only [put]; split <;> rfl
end

variable {Cs X : Type} [Enum Cs] [Inhabited Cs]

def tape : Nat → ((Nat → Cs) → Rat) → Rat
  | 0, F => F fun _ => default
  | n + 1, F => tape n fun ω => avg fun c => F (put ω n c)

theorem tape_mono (n) {F G : (Nat → Cs) → Rat} (h : ∀ ω, F ω ≤ G ω) : tape n F ≤ tape n G := by
  induction n generalizing F G with
  | zero => exact h _
  | succ n ih => exact ih fun _ => avg_mono fun _ => h _
theorem tape_congr (n) {F G : (Nat → Cs) → Rat} (h : ∀ ω, F ω = G ω) : tape n F = tape n G :=
  congrArg _ (funext h)
theorem tape_add (n) (F G : (Nat → Cs) → Rat) : tape n (fun ω => F ω + G ω) = tape n F + tape n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih => simp only [tape, avg_add, ih]
theorem tape_avg {E : Type} [Enum E] (n) (F : E → (Nat → Cs) → Rat) :
    tape n (fun ω => avg fun e => F e ω) = avg fun e => tape n (F e) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [tape]; rw [← ih]
    exact tape_congr _ fun _ => avg_comm _
theorem tape_bij {n j : Nat} (hj : j < n) {Ψ : Cs → Cs} (hi : ∀ a b, Ψ a = Ψ b → a = b) (F : (Nat → Cs) → Rat) :
    tape n (fun ω => F (put ω j (Ψ (ω j)))) = tape n F := by
  induction n generalizing F with
  | zero => omega
  | succ n ih =>
    simp only [tape]
    by_cases h : j = n
    · subst h
      simp only [put_same, put_put]
      exact tape_congr _ fun ω => avg_inj Ψ hi fun c => F (put ω j c)
    · rw [← ih (by omega) fun ω => avg fun c => F (put ω n c)]
      refine tape_congr _ fun ω => avg_congr fun c => ?_
      rw [put_ne _ _ h, put_comm _ _ _ h]

abbrev View (X Cs : Type) := Nat → X → Cs → X → Cs → Prop

def Seen (n : Nat) (R : View X Cs) (w : (Nat → X) → (Nat → Cs) → Rat) : Prop :=
  ∀ x ω x' ω', (∀ j < n, (x j = x' j ∧ ω j = ω' j) ∨ R j (x j) (ω j) (x' j) (ω' j)) → w x ω = w x' ω'

def Dom (n : Nat) (R : View X Cs) (x x' : Nat → X) (V₁ V₂ : (Nat → Cs) → Rat) : Prop :=
  ∀ w, (∀ x ω, 0 ≤ w x ω) → Seen n R w → tape n (fun ω => w x ω * V₁ ω) ≤ tape n fun ω => w x' ω * V₂ ω

variable {n : Nat} {R R' : View X Cs} {x x' x'' : Nat → X} {V₁ V₂ U₁ U₂ : (Nat → Cs) → Rat}

theorem Dom.le (h : Dom n R x x' V₁ V₂) (h₁ : ∀ ω, U₁ ω ≤ V₁ ω) (h₂ : ∀ ω, V₂ ω ≤ U₂ ω) : Dom n R x x' U₁ U₂ :=
  fun w h0 hw => Rat.le_trans (tape_mono _ fun _ => Rat.mul_le_mul_of_nonneg_left (h₁ _) (h0 _ _))
    (Rat.le_trans (h w h0 hw) (tape_mono _ fun _ => Rat.mul_le_mul_of_nonneg_left (h₂ _) (h0 _ _)))

theorem Dom.eq (h : Dom n R x x' V₁ V₂) (h₁ : ∀ ω, U₁ ω = V₁ ω) (h₂ : ∀ ω, U₂ ω = V₂ ω) : Dom n R x x' U₁ U₂ := by
  rwa [funext h₁, funext h₂]

theorem Dom.trans (h : Dom n R x x' V₁ V₂) (h' : Dom n R x' x'' V₂ U₂) : Dom n R x x'' V₁ U₂ :=
  fun w h0 hw => Rat.le_trans (h w h0 hw) (h' w h0 hw)

/-- Seeing more makes the claim stronger. -/
theorem Dom.coarser (h : Dom n R' x x' V₁ V₂) (hR : ∀ j < n, ∀ a b c d, R' j a b c d → R j a b c d) :
    Dom n R x x' V₁ V₂ :=
  fun w h0 hw => h w h0 fun _ _ _ _ e => hw _ _ _ _ fun j hj => (e j hj).imp id (hR j hj _ _ _ _)

theorem Dom.add (h : Dom n R x x' V₁ V₂) (h' : Dom n R x x' U₁ U₂) :
    Dom n R x x' (fun ω => V₁ ω + U₁ ω) (fun ω => V₂ ω + U₂ ω) := by
  intro w h0 hw
  have := h w h0 hw; have := h' w h0 hw
  simp only [Rat.mul_add, tape_add]; grind

theorem Dom.avg {E : Type} [Enum E] [Nonempty E] {V₁ V₂ : E → (Nat → Cs) → Rat} {ε : Rat}
    (h : ∀ e, Dom n R x x' (V₁ e) fun ω => V₂ e ω + ε) :
    Dom n R x x' (fun ω => avg fun e => V₁ e ω) (fun ω => (avg fun e => V₂ e ω) + ε) := by
  refine Dom.eq (V₁ := fun ω => Faest.avg fun e => V₁ e ω) (V₂ := fun ω => Faest.avg fun e => V₂ e ω + ε) ?_
    (fun _ => rfl) fun ω => by rw [avg_add, avg_const]
  intro w h0 hw
  simp only [← avg_mul_left, tape_avg]
  exact avg_mono fun e => h e w h0 hw

theorem Dom.ex {α : Type} {m} (H : Query → BitVec m) (p : Prog (RO m) α) {V₁ V₂ : α → (Nat → Cs) → Rat} {ε : Rat}
    (h : ∀ a, Dom n R x x' (V₁ a) fun ω => V₂ a ω + ε) :
    Dom n R x x' (fun ω => ex H p fun a => V₁ a ω) (fun ω => (ex H p fun a => V₂ a ω) + ε) := by
  induction p with
  | pure a => exact h a
  | unif k f ih => simp only [ex_unif]; exact Dom.avg ih
  | query q f ih => exact ih (H q)

theorem Dom.weight {j} (hj : j < n) (g : X → Cs → Rat) (g0 : ∀ a b, 0 ≤ g a b)
    (hg : ∀ a b c d, R j a b c d → g a b = g c d) (h : Dom n R x x' V₁ V₂) :
    Dom n R x x' (fun ω => g (x j) (ω j) * V₁ ω) (fun ω => g (x' j) (ω j) * V₂ ω) := by
  intro w h0 hw
  have := h (fun x ω => w x ω * g (x j) (ω j)) (fun _ _ => Rat.mul_nonneg (h0 _ _) (g0 _ _)) fun a b c d e => by
    dsimp only
    rw [hw a b c d e]
    rcases e j hj with ⟨e1, e2⟩ | e
    · rw [e1, e2]
    · rw [hg _ _ _ _ e]
  simpa only [Rat.mul_assoc] using this

/-- The adversary may branch on an answer that has been seen. -/
theorem Dom.answer {ρ : Type} {j} (hj : j < n) (ans : X → Cs → ρ) (hg : ∀ a b c d, R j a b c d → ans a b = ans c d)
    {V₁ V₂ : ρ → (Nat → Cs) → Rat} (h : ∀ r, Dom n R x x' (V₁ r) (V₂ r)) :
    Dom n R x x' (fun ω => V₁ (ans (x j) (ω j)) ω) (fun ω => V₂ (ans (x' j) (ω j)) ω) := by
  have key (l : List ρ) : Dom n R x x' (fun ω => ind (ans (x j) (ω j) ∈ l) * V₁ (ans (x j) (ω j)) ω)
      (fun ω => ind (ans (x' j) (ω j) ∈ l) * V₂ (ans (x' j) (ω j)) ω) := by
    induction l with
    | nil => intro w _ _; simp only [ind_false List.not_mem_nil, Rat.zero_mul, Rat.mul_zero]; exact Rat.le_refl
    | cons r l ih =>
      have split (a : ρ) (V : ρ → Rat) : ind (a ∈ r :: l) * V a = ind (a ∈ l) * V a + ind (a = r ∧ r ∉ l) * V r := by
        by_cases h1 : a ∈ l
        · rw [ind_true (List.mem_cons_of_mem _ h1), ind_true h1, ind_false (by grind)]; grind
        · by_cases h2 : a = r
          · subst h2; rw [ind_true List.mem_cons_self, ind_false h1, ind_true ⟨rfl, h1⟩]; grind
          · rw [ind_false (by grind), ind_false h1, ind_false (by grind)]; grind
      exact (ih.add (Dom.weight hj (fun a b => ind (ans a b = r ∧ r ∉ l)) (fun _ _ => ind_nonneg _)
        (fun a b c d e => by rw [hg a b c d e]) (h r))).eq (fun ω => split _ (V₁ · ω)) fun ω => split _ (V₂ · ω)
  have mem (c : Cs) : c ∈ (Enum.elems : List Cs) := by
    obtain ⟨i, e⟩ := exists_index c; exact e ▸ List.getElem_mem _
  refine (key (Enum.elems.map (ans (x j)) ++ Enum.elems.map (ans (x' j)))).eq (fun ω => ?_) fun ω => ?_
  · rw [ind_true (List.mem_append_left _ (List.mem_map_of_mem (mem _))), Rat.one_mul]
  · rw [ind_true (List.mem_append_right _ (List.mem_map_of_mem (mem _))), Rat.one_mul]

omit [Enum Cs] [Inhabited Cs] in
theorem Seen.put {w} (hw : Seen n R w) {j y c} {ω : Nat → Cs} (h : R j (x j) (ω j) y c) :
    w x ω = w (put x j y) (put ω j c) := hw _ _ _ _ fun i _ => by
  by_cases e : i = j
  · subst e; simpa using .inr h
  · simp [put_ne _ _ e]

/-- An invisible change of one secret, paid for by a permutation of its coins. -/
theorem Dom.shift {j} (hj : j < n) {y : X} (Ψ : Cs → Cs) (hi : ∀ a b, Ψ a = Ψ b → a = b)
    (hR : ∀ c, R j (x' j) c y (Ψ c)) (h : Dom n R x (put x' j y) V₁ V₂) :
    Dom n R x x' V₁ fun ω => V₂ (put ω j (Ψ (ω j))) := by
  intro w h0 hw
  refine Rat.le_trans (h w h0 hw) ?_
  rw [← tape_bij hj hi]
  exact tape_mono _ fun ω => by rw [← hw.put (hR _)]; exact Rat.le_refl

theorem Dom.const (h : ∀ j < n, ∃ Ψ : Cs → Cs, (∀ a b, Ψ a = Ψ b → a = b) ∧ ∀ c, R j (x' j) c (x j) (Ψ c)) (a : Rat) :
    Dom n R x x' (fun _ => a) (fun _ => a) := by
  have key (m : Nat) (hm : m ≤ n) (z : Nat → X) (h1 : ∀ j < m, z j = x' j) (h2 : ∀ j, m ≤ j → j < n → z j = x j) :
      Dom n R x z (fun _ => a) (fun _ => a) := by
    induction m generalizing z with
    | zero =>
      intro w _ hw
      exact tape_mono _ fun ω => by
        rw [hw z ω x ω fun j hj => .inl ⟨h2 j (Nat.zero_le _) hj, rfl⟩]; exact Rat.le_refl
    | succ m ih =>
      obtain ⟨Ψ, hi, hR⟩ := h m hm
      rw [← h1 m (by omega)] at hR
      refine Dom.shift (V₂ := fun _ => a) hm Ψ hi hR (ih (by omega) _ ?_ ?_) <;> grind [put]
  exact key n (Nat.le_refl _) x' (fun _ _ => rfl) (by omega)

/-- An event is rare if a random invisible permutation of the coins rarely lands in it. -/
theorem Dom.rare {E : Type} [Enum E] [Nonempty E] {j} (hj : j < n) (B : Cs → Prop) (Ψ : E → Cs → Cs) {ε : Rat}
    (hi : ∀ e a b, Ψ e a = Ψ e b → a = b) (hR : ∀ e c, R j (x j) c (x j) (Ψ e c))
    (hε : ∀ c, (Faest.avg fun e => ind (B (Ψ e c))) ≤ ε) : Dom n R x x (fun ω => ind (B (ω j))) fun _ => ε := by
  have h (e : E) : Dom n R x x (fun ω => ind (B (ω j))) fun ω => ind (B (Ψ e (ω j))) + 0 := by
    refine (Dom.shift (x := x) (V₁ := fun ω => ind (B (ω j))) (V₂ := fun ω => ind (B (ω j))) hj (Ψ e) (hi e) (hR e) ?_).eq
      (fun _ => rfl) fun ω => by rw [put_same, Rat.add_zero]
    rw [put_self]; exact fun _ _ _ => Rat.le_refl
  exact (Dom.avg h).le (fun ω => by rw [avg_const]; exact Rat.le_refl) fun ω => by rw [Rat.add_zero]; exact hε _

/-- A new session. -/
theorem Dom.new {y y' : X} (h : Dom (n + 1) R' (put x n y) (put x' n y') V₁ V₂) (hR : ∀ j < n, R' j = R j) :
    Dom n R x x' (fun ω => Faest.avg fun c => V₁ (put ω n c)) fun ω => Faest.avg fun c => V₂ (put ω n c) := by
  intro w h0 hw
  have e (x : Nat → X) (y ω c) : w (put x n y) (put ω n c) = w x ω :=
    hw _ _ _ _ fun j hj => .inl ⟨put_ne _ _ (by omega), put_ne _ _ (by omega)⟩
  have := h w h0 fun _ _ _ _ e => hw _ _ _ _ fun j hj => hR j hj ▸ e j (by omega)
  simpa only [tape, e, avg_mul_left] using this

theorem Dom.start (h : Dom 0 R x x' V₁ V₂) : V₁ (fun _ => default) ≤ V₂ fun _ => default := by
  simpa only [tape, Rat.one_mul] using h (fun _ _ => 1) (fun _ _ => by decide) fun _ _ _ _ _ => rfl

/-- Overwriting some coordinates of a uniform tuple is conditioning on them. -/
theorem exists_density {ι β : Type} [Enum ι] [Enum β] [Inhabited β] (P : ι → Prop) [DecidablePred P] (given : ι → β) :
    ∃ g : (ι → β) → Rat, (∀ c, 0 ≤ g c) ∧ (∀ c d, (∀ i, ¬P i → c i = d i) → g c = g d) ∧
      ∀ F : (ι → β) → Rat, (avg fun c : ι → β => F fun i => if P i then c i else given i) = avg fun c => g c * F c := by
  let mix (c d : ι → β) : ι → β := fun i => if P i then c i else d i
  let ok (c : ι → β) : Prop := ∀ i, ¬P i → c i = given i
  have hp : 0 < avg fun c => ind (ok c) := by
    have h1 : (avg fun c : ι → β => ind (c = given)) ≤ avg fun c => ind (ok c) :=
      avg_mono fun c => ind_mono fun e _ _ => by rw [e]
    rw [avg_ind_eq, Rat.div_def, Rat.one_mul] at h1
    have := Rat.inv_pos.2 (card_pos' (α := ι → β))
    grind
  refine ⟨fun c => (avg fun c => ind (ok c))⁻¹ * ind (ok c),
    fun c => Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.2 hp)) (ind_nonneg _),
    fun c d e => congrArg _ (ind_congr (by simp only [ok]; grind)), fun F => ?_⟩
  have h := avg_inj (fun p : (ι → β) × (ι → β) => (mix p.1 p.2, mix p.2 p.1)) (by
    rintro ⟨a, b⟩ ⟨c, d⟩ e
    simp only [Prod.mk.injEq, funext_iff, mix] at e ⊢
    constructor <;> intro i <;> have := e.1 i <;> have := e.2 i <;> grind) fun p => ind (ok p.1) * F p.1
  have e (c d) : ind (ok (mix c d)) * F (mix c d) = ind (ok d) * F (mix c given) := by
    rw [show ind (ok (mix c d)) = ind (ok d) from ind_congr (by simp +contextual only [ok, mix, ite_false])]
    by_cases h : ok d
    · congr 2; funext i; have := h i; simp only [mix]; grind
    · rw [ind_false h]; grind
  rw [avg_prod, avg_prod] at h
  simp only [e, avg_const] at h
  simp only [avg_mul_right, avg_mul_left] at h
  simp only [Rat.mul_assoc, avg_mul_left]
  rw [← h, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.one_mul]

end Faest.Thr.Hid

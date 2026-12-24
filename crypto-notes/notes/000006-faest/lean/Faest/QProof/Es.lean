import Faest.QProof.Defs
/-! Algebra of `Es`. -/
namespace Faest
variable {m : Nat} {α β : Type}

/-- `H` and `H'` agree outside `L`. -/
def Same (L : List Query) (H H' : Fn m) : Prop := ∀ q, q ∉ L → H' q = H q

@[simp] theorem Es_nil (f : Fn m → Rat) (H) : Es [] f H = f H := rfl
theorem Es_cons (x L) (f : Fn m → Rat) (H) : Es (x :: L) f H = avg fun a => Es L f (upd H x a) := rfl

theorem Es_mono_on {L} {f g : Fn m → Rat} {H} (h : ∀ H', Same L H H' → f H' ≤ g H') :
    Es L f H ≤ Es L g H := by
  induction L generalizing H with
  | nil => exact h H fun _ _ => rfl
  | cons x L ih =>
    refine avg_mono fun a => ih fun H' hs => h H' fun q hq => ?_
    rw [hs q fun e => hq (List.mem_cons_of_mem _ e), upd_ne _ _ fun (e : q = x) => hq (e ▸ List.mem_cons_self)]
theorem Es_mono {L} {f g : Fn m → Rat} {H} (h : ∀ H', f H' ≤ g H') : Es L f H ≤ Es L g H :=
  Es_mono_on fun H' _ => h H'
theorem Es_congr_on {L} {f g : Fn m → Rat} {H} (h : ∀ H', Same L H H' → f H' = g H') :
    Es L f H = Es L g H :=
  Rat.le_antisymm (Es_mono_on fun H' s => h H' s ▸ Rat.le_refl) (Es_mono_on fun H' s => h H' s ▸ Rat.le_refl)
theorem Es_congr {L} {f g : Fn m → Rat} {H} (h : ∀ H', f H' = g H') : Es L f H = Es L g H := by
  rw [funext h]
@[simp] theorem Es_const (L) (c : Rat) (H : Fn m) : Es L (fun _ => c) H = c := by
  induction L generalizing H with
  | nil => rfl
  | cons x L ih => simp [Es_cons, ih]
theorem Es_add (L) (f g : Fn m → Rat) (H) : Es L (fun H => f H + g H) H = Es L f H + Es L g H := by
  induction L generalizing H with
  | nil => rfl
  | cons x L ih => simp only [Es_cons, ih, avg_add]
theorem Es_mul_left (L) (c : Rat) (f : Fn m → Rat) (H) : Es L (fun H => c * f H) H = c * Es L f H := by
  induction L generalizing H with
  | nil => rfl
  | cons x L ih => simp only [Es_cons, ih, avg_mul_left]
theorem Es_mul_right (L) (c : Rat) (f : Fn m → Rat) (H) : Es L (fun H => f H * c) H = Es L f H * c := by
  simp only [Rat.mul_comm _ c, Es_mul_left]
theorem Es_sub (L) (f g : Fn m → Rat) (H) : Es L (fun H => f H - g H) H = Es L f H - Es L g H := by
  have h := Es_add L f (fun H => -1 * g H) H
  rw [Es_mul_left] at h
  rw [Es_congr (g := fun H => f H + -1 * g H) fun _ => by grind, h]; grind
theorem Es_lsum (L) (l : List α) (f : Fn m → α → Rat) (H) :
    Es L (fun H => lsum l (f H)) H = lsum l fun a => Es L (fun H => f H a) H := by
  induction L generalizing H with
  | nil => rfl
  | cons x L ih => simp only [Es_cons, ih, avg_lsum]
theorem Es_avg [Enum α] (L) (f : Fn m → α → Rat) (H) :
    Es L (fun H => avg (f H)) H = avg fun a => Es L (fun H => f H a) H := by
  induction L generalizing H with
  | nil => rfl
  | cons x L ih => simp only [Es_cons, ih]; exact avg_comm _
theorem Es_nonneg {L} {f : Fn m → Rat} {H} (h : ∀ H', 0 ≤ f H') : 0 ≤ Es L f H := by
  have := Es_mono (L := L) (f := fun _ => 0) (H := H) h
  rwa [Es_const] at this
theorem Es_le_on {L} {f : Fn m → Rat} {H c} (h : ∀ H', Same L H H' → f H' ≤ c) : Es L f H ≤ c := by
  have := Es_mono_on (L := L) (g := fun _ => c) (H := H) h
  rwa [Es_const] at this
theorem Es_le {L} {f : Fn m → Rat} {H c} (h : ∀ H', f H' ≤ c) : Es L f H ≤ c := Es_le_on fun H' _ => h H'
theorem Es_append (L L') (f : Fn m → Rat) (H) : Es (L ++ L') f H = Es L (Es L' f) H := by
  induction L generalizing H with
  | nil => rfl
  | cons x L ih => simp only [List.cons_append, Es_cons, ih]

theorem upd_upd (H : Fn m) (x a b) : upd (upd H x a) x b = upd H x b := by
  funext q; by_cases h : q = x
  · subst h; simp
  · simp only [upd_ne _ _ h]
theorem upd_comm (H : Fn m) {x y} (h : x ≠ y) (a b) : upd (upd H x a) y b = upd (upd H y b) x a := by
  funext q; by_cases h1 : q = x
  · subst h1; rw [upd_ne _ _ h]; simp
  · by_cases h2 : q = y
    · subst h2; rw [upd_ne _ _ h1]; simp
    · simp only [upd_ne _ _ h1, upd_ne _ _ h2]

/-- The average does not depend on the base values on `L`. -/
theorem Es_inv {L} (f : Fn m → Rat) {H H'} (h : Same L H H') : Es L f H' = Es L f H := by
  induction L generalizing H H' with
  | nil => rw [show H' = H from funext fun q => h q (by simp)]
  | cons x L ih =>
    refine avg_congr fun a => ih fun q hq => ?_
    by_cases e : q = x
    · subst e; simp
    · rw [upd_ne _ _ e, upd_ne _ _ e]; exact h q (by simp [e, hq])
theorem Es_one_comm (x L) (f : Fn m → Rat) (H) :
    Es L (fun H => avg fun a => f (upd H x a)) H = avg fun a => Es L f (upd H x a) := by
  induction L generalizing H with
  | nil => rfl
  | cons y L ih =>
    simp only [Es_cons, ih]
    by_cases e : x = y
    · subst e; simp only [upd_upd, avg_const]
    · rw [avg_comm]; simp only [upd_comm H e]
theorem Es_comm (L L') (f : Fn m → Rat) (H) : Es L (Es L' f) H = Es L' (Es L f) H := by
  induction L' generalizing f H with
  | nil => rfl
  | cons x L' ih =>
    have : Es (x :: L') f = fun H => avg fun a => Es L' f (upd H x a) := rfl
    rw [this, Es_one_comm, Es_cons]
    exact avg_congr fun a => ih f _
/-- Resampling points of `L` again changes nothing. -/
theorem Es_tower {L S} (h : ∀ x ∈ S, x ∈ L) (f : Fn m → Rat) (H) : Es L (Es S f) H = Es L f H := by
  rw [Es_comm]
  exact (Es_congr_on fun H' s => Es_inv f fun q hq => s q fun e => hq (h q e)).trans (Es_const ..)
theorem Es_resample {L x} (hx : x ∈ L) (f : Fn m → Rat) (H) :
    Es L f H = Es L (fun H => avg fun a => f (upd H x a)) H :=
  (Es_tower (S := [x]) (by simpa) f H).symm
/-- A point of `L` has a uniform value, independent of the rest. -/
theorem Es_read {L x} (hx : x ∈ L) (f : BitVec m → Fn m → Rat) (H) :
    Es L (fun H => f (H x) H) H = avg fun a => Es L (fun H => f a (upd H x a)) H := by
  rw [Es_resample hx, Es_avg]; simp only [upd_same]
theorem Es_set {L L'} (h : ∀ x, x ∈ L ↔ x ∈ L') (f : Fn m → Rat) (H) : Es L f H = Es L' f H := by
  rw [← Es_tower (S := L') (fun x e => (h x).2 e), Es_comm, Es_tower fun x e => (h x).1 e]
theorem Es_filter (L : List Query) (T : Query → Bool) (f : Fn m → Rat) (H) :
    Es L f H = Es (L.filter fun q => !T q) (Es (L.filter T) f) H := by
  rw [← Es_append]
  exact Es_set (fun x => by cases e : T x <;> simp [e]) f H

theorem Free.mono {V V' : Query → Prop} {f : Fn m → β} (h : Free V f) (s : ∀ q, V' q → V q) : Free V' f :=
  fun H H' k => h H H' fun q n => k q fun e => n (s q e)
theorem free_const (V) (c : β) : Free V fun _ : Fn m => c := fun _ _ _ => rfl
theorem Free.comp {V} {f : Fn m → α} (h : Free V f) (g : α → β) : Free V fun H => g (f H) :=
  fun H H' k => congrArg g (h H H' k)
theorem Free.upd {V x} {f : Fn m → β} (h : Free V f) (hx : V x) (H a) : f (upd H x a) = f H :=
  h _ _ fun _ n => upd_ne _ _ fun e => n (e ▸ hx)
theorem Free.same {V L} {f : Fn m → β} (h : Free V f) (hL : ∀ q ∈ L, V q) {H H'} (s : Same L H H') :
    f H' = f H := h _ _ fun q n => s q fun e => n (hL q e)
theorem Es_of_free {V L} {f : Fn m → Rat} (h : Free V f) (hL : ∀ q ∈ L, V q) (H) : Es L f H = f H :=
  (Es_congr_on fun _ s => h.same hL s).trans (Es_const ..)
theorem Es_mul_free {V L} {g : Fn m → Rat} (h : Free V g) (hL : ∀ q ∈ L, V q) (f H) :
    Es L (fun H => g H * f H) H = g H * Es L f H :=
  (Es_congr_on fun H' s => by rw [h.same hL s]).trans (Es_mul_left ..)
theorem free_Es {V} {f : Fn m → Rat} (h : Free V f) (L) : Free V (Es L f) := by
  induction L with
  | nil => exact h
  | cons x L ih =>
    intro H H' k
    refine avg_congr fun a => ih _ _ fun q n => ?_
    by_cases e : q = x
    · subst e; simp
    · rw [upd_ne _ _ e, upd_ne _ _ e]; exact k q n
theorem free_Es_self (L) (f : Fn m → Rat) : Free (· ∈ L) (Es L f) :=
  fun _ _ k => Es_inv f fun q n => k q n
/-- Points that `f` does not read can be dropped from or added to the list. -/
theorem Es_eq_of_free {V L L'} {f : Fn m → Rat} (h : Free V f)
    (hL : ∀ q, ¬ V q → (q ∈ L ↔ q ∈ L')) (H) : Es L f H = Es L' f H := by
  classical
  have key : ∀ L : List Query, Es L f H = Es (L.filter fun q => !decide (V q)) f H := fun L => by
    rw [Es_filter L fun q => decide (V q)]
    exact Es_congr fun H' => Es_of_free h (fun q e => by simpa using (List.mem_filter.1 e).2) H'
  rw [key L, key L']
  exact Es_set (fun x => by
    simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨fun ⟨a, b⟩ => ⟨(hL x b).1 a, b⟩, fun ⟨a, b⟩ => ⟨(hL x b).2 a, b⟩⟩) f H

/-- `Es` as an average over a finite function type. -/
theorem Es_enc {D : Type} [Enum D] {enc : D → Query} (hi : ∀ x y, enc x = enc y → x = y) {L}
    (hL : ∀ x, enc x ∈ L) (f : (D → BitVec m) → Rat) (H) :
    Es L (fun H => f fun x => H (enc x)) H = avg f := by
  have key : ∀ (l : List D), l.Nodup → ∀ (f : (D → BitVec m) → Rat) (H : Fn m),
      Es (l.map enc) (fun H => f fun x => H (enc x)) H =
        avg fun G : D → BitVec m => f fun x => open Classical in if x ∈ l then G x else H (enc x) := by
    intro l hl
    induction l with
    | nil => intro f H; simp
    | cons y l ih =>
      intro f H
      have ⟨hy, hl⟩ := List.nodup_cons.1 hl
      rw [List.map_cons, Es_cons, avg_upd y, avg_comm]
      refine avg_congr fun a => (ih hl f _).trans (avg_congr fun G => congrArg f (funext fun x => ?_))
      by_cases e : x = y
      · subst e; simp [hy]
      · have e' : enc x ≠ enc y := fun k => e (hi _ _ k)
        by_cases hx : x ∈ l <;> simp [e, hx, upd_ne _ _ e, upd_ne _ _ e']
  rw [← Es_tower (S := (Enum.elems : List D).map enc) (fun q hq => by obtain ⟨x, _, rfl⟩ := List.mem_map.1 hq; exact hL x)]
  refine (Es_congr fun H' => key _ Enum.nodup f H').trans ?_
  simp [Enum.complete]

end Faest

import Mathlib
namespace Rime.Model.Adaptive.Lists
variable {α : Type} (p : α → Bool)

theorem getElem?_filter : ∀ (l : List α) (m : ℕ) (a : α), l[m]? = some a → p a = true →
    (l.filter p)[(l.take m).countP p]? = some a
  | [], m, a, h, _ => by simp at h
  | b :: l, 0, a, h, hp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp [hp]
  | b :: l, m + 1, a, h, hp => by
    simp only [List.getElem?_cons_succ] at h
    have ih := getElem?_filter l m a h hp
    by_cases hb : p b = true
    · simp [hb, ih]
    · simp [hb, ih]
theorem filter_set : ∀ (l : List α) (m : ℕ) (a b : α), l[m]? = some a → p a = true → p b = true →
    (l.set m b).filter p = (l.filter p).set ((l.take m).countP p) b
  | [], m, a, b, h, _, _ => by simp at h
  | c :: l, 0, a, b, h, hp, hq => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp [hp, hq]
  | c :: l, m + 1, a, b, h, hp, hq => by
    simp only [List.getElem?_cons_succ] at h
    have ih := filter_set l m a b h hp hq
    by_cases hc : p c = true
    · simp [hc, ih]
    · simp [hc, ih]
theorem filter_set_not : ∀ (l : List α) (m : ℕ) (a b : α), l[m]? = some a → p a = false → p b = false →
    (l.set m b).filter p = l.filter p
  | [], m, a, b, h, _, _ => by simp at h
  | c :: l, 0, a, b, h, hp, hq => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp [hp, hq]
  | c :: l, m + 1, a, b, h, hp, hq => by
    simp only [List.getElem?_cons_succ] at h
    have ih := filter_set_not l m a b h hp hq
    by_cases hc : p c = true
    · simp [hc, ih]
    · simp [hc, ih]
theorem filter_append_one (l : List α) (a : α) :
    (l ++ [a]).filter p = if p a then l.filter p ++ [a] else l.filter p := by
  by_cases h : p a = true <;> simp [List.filter_append, h]
theorem countP_take_inj : ∀ (l : List α) (m m' : ℕ) (a a' : α), l[m]? = some a → p a = true → l[m']? = some a' →
    p a' = true → (l.take m).countP p = (l.take m').countP p → m = m'
  | [], m, _, a, _, h, _, _, _, _ => by simp at h
  | c :: l, 0, 0, _, _, _, _, _, _, _ => rfl
  | c :: l, 0, m' + 1, a, a', h, hp, h', hp', e => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp [hp] at e
  | c :: l, m + 1, 0, a, a', h, hp, h', hp', e => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h'; subst h'
    simp [hp'] at e
  | c :: l, m + 1, m' + 1, a, a', h, hp, h', hp', e => by
    simp only [List.getElem?_cons_succ] at h h'
    have : (l.take m).countP p = (l.take m').countP p := by
      simpa [List.countP_cons] using e
    exact congrArg (· + 1) (countP_take_inj l m m' a a' h hp h' hp' this)
theorem countP_take_length (l : List α) : (l.take l.length).countP p = (l.filter p).length := by
  rw [List.take_length, List.countP_eq_length_filter]
end Rime.Model.Adaptive.Lists

-- Counterpart under static corruption: `MoulinHelped.Proof.LinkDeferRel`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkDeferTabs
open MoulinMajority.Linking.Guess
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Defer
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss MoulinMajority.Linking.Guess
open Moulin.Engine (nth)
open scoped ENNReal

def Entry (T : LT) (T' : RT) (x : Place) (e : Stated × ℕ) : Prop :=
  (∃ h a v, e = (.draws (modulus h) v, 0) ∧ Point x h ∧ ¬ Stream.Spent (modulus h) a ∧ (∀ n, v n < modulus h) ∧
    T (la x) = some a ∧ T (lb x) = some v ∧ T' (.inl (.own x)) = some a) ∨
  (∃ y r d j w, e = (.dither y r d, j) ∧ Samp x ∧ T' (.inl (.dither y r d)) = some w ∧ T (la x) = some (nth w j)) ∨
  ∃ c v j w, e = (.wide c v, j) ∧ Samp x ∧ T' (.inl (.wide c v)) = some w ∧ T (la x) = some (nth w j)
structure Tabs (S : Place → Prop) (F : List (Place × Stated × ℕ)) (T : LT) (T' : RT) : Prop where
  pub : ∀ f, T (.inl (.inl (.pub f))) = T' (.inl (.pub f))
  free : ∀ x, F.lookup x = none → T (la x) = T' (.inl (.own x)) ∧ ∀ h, Point x h → T (lb x) = T' (.inr (.own x))
  held : ∀ x e, F.lookup x = some e → Entry T T' x e
  unread : ∀ x, F.lookup x = none → Late S x → (∀ h, Point x h → T (lb x) = none ∧ ∀ a, T (la x) = some a → ¬ Stream.Spent (modulus h) a) ∧
    (Samp x → T (la x) = none)
  dith : ∀ c b r d, F.lookup (dp c b 0) = none → T' (.inl (.dither (c, b) r d)) = none
  group : ∀ c b j, j < 8 → (F.lookup (dp c b j) = none ↔ F.lookup (dp c b 0) = none)
  wide : ∀ c v, F.lookup (wp c 0) = none → T' (.inl (.wide c v)) = none
  four : ∀ c j, j < 4 → (F.lookup (wp c j) = none ↔ F.lookup (wp c 0) = none)
variable {S S' : Place → Prop} {F : List (Place × Stated × ℕ)} {T : LT} {T' : RT}
theorem Tabs.mono (h : Tabs S F T T') (s : ∀ x, S x → S' x) : Tabs S' F T T' := { h with
  unread := fun x e l => h.unread x e ⟨fun m => l.1 (s x m), l.2⟩ }
theorem Entry.keep {U : LT} {U' : RT} {x e} (h : Entry T T' x e) (k : ∀ z v, T z = some v → U z = some v)
    (k' : ∀ z v, T' z = some v → U' z = some v) : Entry U U' x e :=
  h.imp (fun ⟨h, a, v, e, p, f, r, e₁, e₂, e₃⟩ => ⟨h, a, v, e, p, f, r, k _ _ e₁, k _ _ e₂, k' _ _ e₃⟩)
    (·.imp (fun ⟨y, r, d, j, w, a, b, e, f⟩ => ⟨y, r, d, j, w, a, b, k' _ _ e, k _ _ f⟩)
      fun ⟨c, v, j, w, a, b, e, f⟩ => ⟨c, v, j, w, a, b, k' _ _ e, k _ _ f⟩)
theorem put_keep {Z : Type} {V : Z → Type} {T : Tab V} {z : Z} (v : V z) (n : T z = none) (y w) (e : T y = some w) : put T z v y = some w := by
  by_cases c : y = z
  · subst c; rw [n] at e; cases e
  · rw [put_ne _ _ c, e]
theorem Tabs.put_pub (h : Tabs S F T T') (f : Fun) (n : T' (.inl (.pub f)) = none) (v : f.Ans) :
    Tabs S F (put T (.inl (.inl (.pub f))) v) (put T' (.inl (.pub f)) v) := by
  refine ⟨fun g => ?_, fun x e => ?_, fun x e l => ?_, fun x e l => ?_, fun c b r d e => ?_, h.group, fun c v e => ?_, h.four⟩
  · by_cases c : g = f
    · subst c; exact (put_self ..).trans (put_self T' (.inl (Cell.pub g)) v).symm
    · rw [put_ne _ _ (by simpa using c), put_ne _ _ (by simpa using c), h.pub]
  · rw [put_ne _ _ (by simp), put_ne _ _ (by simp), put_ne _ _ (by simp), put_ne _ _ (by simp)]; exact h.free x e
  · exact (h.held x e l).keep (put_keep (T := T) (z := .inl (.inl (.pub f))) v ((h.pub f).trans n)) (put_keep (T := T') (z := .inl (.pub f)) v n)
  · rw [put_ne _ _ (by simp), put_ne _ _ (by simp)]; exact h.unread x e l
  · rw [put_ne _ _ (by simp), h.dith c b r d e]
  · rw [put_ne _ _ (by simp), h.wide c _ e]
theorem Tabs.put_first (h : Tabs S F T T') {x : Place} (e : F.lookup x = none) (n : T' (.inl (.own x)) = none) (u : Stream)
    (l : Late S x → (∀ h, Point x h → ¬ u.Spent (modulus h)) ∧ ¬ Samp x) :
    Tabs S F (put T (la x) u) (put T' (.inl (.own x)) u) := by
  refine ⟨fun g => ?_, fun y e => ?_, fun y e' l => ?_, fun y e l' => ?_, fun c b r d e => ?_, h.group, fun c v e => ?_, h.four⟩
  · rw [put_ne _ _ (by simp), put_ne _ _ (by simp), h.pub]
  · rw [put_ne (y := lb y) _ _ (by simp), put_ne (y := Sum.inr (Cell.own y)) T' _ (by simp)]
    refine ⟨?_, (h.free y e).2⟩
    by_cases c : y = x
    · subst c; exact (put_self ..).trans (put_self T' (.inl (Cell.own y)) u).symm
    · rw [put_ne _ _ (by simpa using c), put_ne _ _ (by simpa using c), (h.free y e).1]
  · exact (h.held y e' l).keep (put_keep u ((h.free x e).1.trans n)) (put_keep u n)
  · rw [put_ne (y := lb y) _ _ (by simp)]
    by_cases c : y = x
    · subst c; rw [put_self]
      exact ⟨fun b p => ⟨((h.unread y e l').1 b p).1, fun a ea => Option.some.inj ea ▸ (l l').1 b p⟩, fun d => ((l l').2 d).elim⟩
    · rw [put_ne _ _ (by simpa using c)]; exact h.unread y e l'
  · rw [put_ne _ _ (by simp), h.dith c b r d e]
  · rw [put_ne _ _ (by simp), h.wide c _ e]
theorem Tabs.put_second (h : Tabs S F T T') {x : Place} {b} (e : F.lookup x = none) (l : ¬ Late S x) (p : Point x b)
    (n : T' (.inr (.own x)) = none) (v : Drawn) : Tabs S F (put T (lb x) v) (put T' (.inr (.own x)) v) := by
  refine ⟨fun g => ?_, fun y e => ?_, fun y e' l => ?_, fun y e l' => ?_, fun c b r d e => ?_, h.group, fun c v e => ?_, h.four⟩
  · rw [put_ne _ _ (by simp), put_ne _ _ (by simp), h.pub]
  · rw [put_ne (y := la y) _ _ (by simp), put_ne (y := Sum.inl (Cell.own y)) T' _ (by simp)]
    refine ⟨(h.free y e).1, fun b p => ?_⟩
    by_cases c : y = x
    · subst c; exact (put_self ..).trans (put_self T' (.inr (Cell.own y)) v).symm
    · rw [put_ne _ _ (by simpa using c), put_ne _ _ (by simpa using c), (h.free y e).2 b p]
  · exact (h.held y e' l).keep (put_keep v (((h.free x e).2 b p).trans n)) (put_keep v n)
  · rw [put_ne (y := la y) _ _ (by simp), put_ne _ _ (by rintro ⟨⟩; exact l l')]; exact h.unread y e l'
  · rw [put_ne _ _ (by simp), h.dith c b r d e]
  · rw [put_ne _ _ (by simp), h.wide c _ e]
theorem Tabs.add_draws (h : Tabs S F T T') {x : Place} {b : Bool} (e : F.lookup x = none) (p : Point x b) (l : Late S x) {u : Stream}
    (eu : T (la x) = some u) {v : Drawn} (r : ∀ n, v n < modulus b) : Tabs S (F ++ [(x, .draws (modulus b) v, 0)]) (put T (lb x) v) T' := by
  have n (y) (a : (F ++ [(x, Stated.draws (modulus b) v, 0)]).lookup y = none) : F.lookup y = none ∧ y ≠ x := by
    rw [List.lookup_append, Option.or_eq_none_iff, lookup_one] at a; exact ⟨a.1, fun c => by simp [c] at a⟩
  have un := (h.unread x e l).1 b p
  refine ⟨fun g => ?_, fun y a => ?_, fun y e' l => ?_, fun y a l' => ?_, fun c b r d a => h.dith c b r d (n _ a).1, fun c b' j l => ?_,
    fun c v a => h.wide c v (n _ a).1, fun c j l => ?_⟩
  · rw [put_ne _ _ (by simp), h.pub]
  · rw [put_ne _ _ (by simp), put_ne _ _ (by simpa using (n y a).2)]; exact h.free y (n y a).1
  · by_cases c : y = x
    · subst c; rw [List.lookup_append, e, lookup_one, if_pos rfl] at l; cases l
      exact .inl ⟨b, u, v, rfl, p, un.2 u eu, r, (put_ne _ _ (by simp)).trans eu, put_self T (lb y) v, (h.free y e).1.symm.trans eu⟩
    · rw [List.lookup_append, lookup_one, if_neg c, Option.or_none] at l
      exact (h.held y e' l).keep (put_keep v un.1) fun _ _ => id
  · rw [put_ne (y := la y) _ _ (by simp), put_ne _ _ (by simpa using (n y a).2)]; exact h.unread y (n y a).1 l'
  · have o (j) : (F ++ [(x, Stated.draws (modulus b) v, 0)]).lookup (dp c b' j) = F.lookup (dp c b' j) := by
      rw [List.lookup_append, lookup_one, if_neg fun (e : dp c b' j = x) => p.ne (e ▸ dp_samp), Option.or_none]
    rw [o, o, h.group c b' j l]
  · have o (j) : (F ++ [(x, Stated.draws (modulus b) v, 0)]).lookup (wp c j) = F.lookup (wp c j) := by
      rw [List.lookup_append, lookup_one, if_neg fun (e : wp c j = x) => p.ne (e ▸ wp_samp), Option.or_none]
    rw [o, o, h.four c j l]
theorem Tabs.add_dith (h : Tabs S F T T') {c : ℕ} {y : List Bytes} (r : Row) (e : F.lookup (dp c (encode y) 0) = none)
    (new : ∀ j : Fin 8, T (la (dp c (encode y) j)) = none) (w : Fin 8 → Stream) : let d := ditherOf r (nth w)
    Tabs S (F ++ (Disclosure.dither y r d).points c) (puts 8 (dp c (encode y) ·) w T) (put T' (.inl (.dither (c, encode y) r d)) w) := by
  intro d
  have n (x) (a : (F ++ (Disclosure.dither y r d).points c).lookup x = none) : F.lookup x = none ∧ ¬ ∃ j < 8, x = dp c (encode y) j := by
    rw [List.lookup_append, Option.or_eq_none_iff, lookup_points] at a; exact ⟨a.1, fun c => by simp [c] at a⟩
  have off {x} (a : ¬ ∃ j < 8, x = dp c (encode y) j) : puts 8 (dp c (encode y) ·) w T (la x) = T (la x) :=
    puts_off _ _ fun j e => a ⟨j, j.2, by simpa using e⟩
  have two (x) : puts 8 (dp c (encode y) ·) w T (lb x) = T (lb x) := puts_off _ _ (by simp)
  refine ⟨fun g => ?_, fun x a => ?_, fun x e' l => ?_, fun x a l' => ?_, fun c' b r' d' a => ?_, fun c' b j l => ?_, fun c' v a => ?_, fun c' j l => ?_⟩
  · rw [puts_off _ _ (by simp), put_ne _ _ (by simp), h.pub]
  · rw [off (n x a).2, two, put_ne _ _ (by simp), put_ne _ _ (by simp)]; exact h.free x (n x a).1
  · by_cases a : ∃ j < 8, x = dp c (encode y) j
    · rw [List.lookup_append, lookup_points, dif_pos a] at l
      obtain ⟨lt, b⟩ := a.choose_spec; generalize a.choose = j at l lt b; subst b
      rw [(h.group _ _ _ lt).2 e] at l; cases l
      refine .inr (.inl ⟨_, r, d, j, w, rfl, dp_samp, put_self T' (.inl (Cell.dither (c, encode y) r d)) w, ?_⟩)
      rw [nth, dif_pos lt]
      exact puts_at (x := (dp c (encode y) ·)) (fun a b e => Fin.ext (dp_inj a.2 b.2 e).2.2) w T ⟨j, lt⟩
    · rw [List.lookup_append, lookup_points, dif_neg a, Option.or_none] at l
      refine (h.held x e' l).keep (fun z v ez => (puts_off _ _ fun j ej => ?_).trans ez) (put_keep _ (h.dith _ _ _ _ e))
      subst ej; rw [new j] at ez; cases ez
  · rw [off (n x a).2, two]; exact h.unread x (n x a).1 l'
  · rw [put_ne _ _ (by rintro ⟨⟩; exact (n _ a).2 ⟨0, by decide, rfl⟩), h.dith c' b r' d' (n _ a).1]
  · have o (j) (l : j < 8) : (F ++ (Disclosure.dither y r d).points c).lookup (dp c' b j) = none ↔
        F.lookup (dp c' b j) = none ∧ ¬ (c' = c ∧ b = encode y) := by
      rw [List.lookup_append, Option.or_eq_none_iff, lookup_points]
      refine and_congr_right fun _ => ⟨fun a ⟨e1, e2⟩ => ?_, fun a => dif_neg fun ⟨i, li, e⟩ => a ⟨(dp_inj l li e).1, (dp_inj l li e).2.1⟩⟩
      rw [dif_pos ⟨j, l, by rw [e1, e2]⟩] at a; cases a
    rw [o j l, o 0 (by decide), h.group c' b j l]
  · rw [put_ne _ _ (by simp), h.wide c' v (n _ a).1]
  · have o (j) : (F ++ (Disclosure.dither y r d).points c).lookup (wp c' j) = F.lookup (wp c' j) := by
      rw [List.lookup_append, lookup_points, dif_neg fun ⟨_, _, e⟩ => dp_wp e.symm, Option.or_none]
    rw [o, o, h.four c' j l]
theorem Tabs.add_wide (h : Tabs S F T T') {c : ℕ} (e : F.lookup (wp c 0) = none)
    (new : ∀ j : Fin 4, T (la (wp c j)) = none) (w : Fin 4 → Stream) : let d := MoulinHelped.wideOf w
    Tabs S (F ++ (Disclosure.wide d).points c) (puts 4 (wp c ·) w T) (put T' (.inl (.wide c d)) w) := by
  intro d
  have n (x) (a : (F ++ (Disclosure.wide d).points c).lookup x = none) : F.lookup x = none ∧ ¬ ∃ j < 4, x = wp c j := by
    rw [List.lookup_append, Option.or_eq_none_iff, lookup_wide] at a; exact ⟨a.1, fun c => by simp [c] at a⟩
  have off {x} (a : ¬ ∃ j < 4, x = wp c j) : puts 4 (wp c ·) w T (la x) = T (la x) :=
    puts_off _ _ fun j e => a ⟨j, j.2, by simpa using e⟩
  have two (x) : puts 4 (wp c ·) w T (lb x) = T (lb x) := puts_off _ _ (by simp)
  refine ⟨fun g => ?_, fun x a => ?_, fun x e' l => ?_, fun x a l' => ?_, fun c' b r' d' a => ?_, fun c' b j l => ?_, fun c' v a => ?_, fun c' j l => ?_⟩
  · rw [puts_off _ _ (by simp), put_ne _ _ (by simp), h.pub]
  · rw [off (n x a).2, two, put_ne _ _ (by simp), put_ne _ _ (by simp)]; exact h.free x (n x a).1
  · by_cases a : ∃ j < 4, x = wp c j
    · rw [List.lookup_append, lookup_wide, dif_pos a] at l
      obtain ⟨lt, b⟩ := a.choose_spec; generalize a.choose = j at l lt b; subst b
      rw [(h.four _ _ lt).2 e] at l; cases l
      refine .inr (.inr ⟨c, d, j, w, rfl, wp_samp, put_self T' (.inl (Cell.wide c d)) w, ?_⟩)
      rw [nth, dif_pos lt]
      exact puts_at (x := (wp c ·)) (fun a b e => Fin.ext (wp_inj a.2 b.2 e).2) w T ⟨j, lt⟩
    · rw [List.lookup_append, lookup_wide, dif_neg a, Option.or_none] at l
      refine (h.held x e' l).keep (fun z v ez => (puts_off _ _ fun j ej => ?_).trans ez) (put_keep _ (h.wide _ _ e))
      subst ej; rw [new j] at ez; cases ez
  · rw [off (n x a).2, two]; exact h.unread x (n x a).1 l'
  · rw [put_ne _ _ (by simp), h.dith c' b r' d' (n _ a).1]
  · have o (j) : (F ++ (Disclosure.wide d).points c).lookup (dp c' b j) = F.lookup (dp c' b j) := by
      rw [List.lookup_append, lookup_wide, dif_neg fun ⟨_, _, e⟩ => dp_wp e, Option.or_none]
    rw [o, o, h.group c' b j l]
  · rw [put_ne _ _ (by rintro ⟨⟩; exact (n _ a).2 ⟨0, by decide, rfl⟩), h.wide c' v (n _ a).1]
  · have o (j) (l : j < 4) : (F ++ (Disclosure.wide d).points c).lookup (wp c' j) = none ↔ F.lookup (wp c' j) = none ∧ ¬ c' = c := by
      rw [List.lookup_append, Option.or_eq_none_iff, lookup_wide]
      refine and_congr_right fun _ => ⟨fun a e1 => ?_, fun a => dif_neg fun ⟨i, li, e⟩ => a (wp_inj l li e).1⟩
      rw [dif_pos ⟨j, l, by rw [e1]⟩] at a; cases a
    rw [o j l, o 0 (by decide), h.four c' j l]
end MoulinHelped.Adaptive.OnBytes.Linking.Defer

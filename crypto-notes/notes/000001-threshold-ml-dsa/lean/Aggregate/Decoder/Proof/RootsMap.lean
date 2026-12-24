import Aggregate.Decoder.Proof.RootsCost
open Aggregate.Counted

/-! # The search for roots as a routine: it runs alike on a faithful copy of the field -/

set_option linter.unusedSectionVars false

namespace Aggregate.Roots

open Aggregate.Counted

variable {W K : Type} [Zero W] [One W] [Add W] [Mul W] [DecidableEq W]
  [Zero K] [One K] [Add K] [Mul K] [DecidableEq K] {α β γ δ : Type}

/-- φ is one to one and keeps 0, 1, sums and products. -/
structure Emb (φ : W → K) : Prop where
  inj : Function.Injective φ
  zero : φ 0 = 0
  one : φ 1 = 1
  add : ∀ a b, φ (a + b) = φ a + φ b
  mul : ∀ a b, φ (a * b) = φ a * φ b

/-- y returns the image of what x returns, at the same cost. -/
def Same (f : α → β) (x : Run W α) (y : Run K β) : Prop := y.val = f x.val ∧ y.cost = x.cost

section
omit [Zero W] [One W] [Add W] [DecidableEq W] [Zero K] [One K] [Add K] [DecidableEq K]

theorem Same.pure {f : α → β} {a : α} {b : β} (h : b = f a) :
    Same f (Pure.pure a : Run W α) (Pure.pure b : Run K β) := ⟨h, rfl⟩

theorem Same.bind {f : α → β} {g : γ → δ} {x : Run W α} {y : Run K β} {k : α → Run W γ}
    {k' : β → Run K δ} (h : Same f x y) (hk : ∀ a, Same g (k a) (k' (f a))) :
    Same g (x >>= k) (y >>= k') := by
  simp only [Same, val_bind, cost_bind, h.1, h.2, (hk _).1, (hk _).2, and_self]

theorem Same.each {f : α → β} {g : γ → δ} {k : α → Run W γ} {k' : β → Run K δ}
    (h : ∀ a, Same g (k a) (k' (f a))) (l : List α) :
    Same (List.map g) (Counted.each k l) (Counted.each k' (l.map f)) := by
  simp [Same, Function.comp_def, (h _).1, (h _).2]

end

theorem map_join {f : α → α → α} {f' : β → β → β} {g : α → β} (h : ∀ a b, g (f a b) = f' (g a) (g b)) :
    ∀ p q : List α, join f' (p.map g) (q.map g) = (join f p q).map g
  | [], q => by simp [join]
  | a :: p, [] => by simp [join]
  | a :: p, b :: q => by simp [join, h, map_join h p q]

namespace Emb

variable {φ : W → K} (E : Emb φ)
include E

theorem eq_zero {a : W} : φ a = 0 ↔ a = 0 := by rw [← E.zero, E.inj.eq_iff]

theorem add_map (p q : List W) : Roots.add (p.map φ) (q.map φ) = (Roots.add p q).map φ :=
  map_join E.add p q

theorem trim_map : ∀ p : List W, trim (p.map φ) = (trim p).map φ
  | [] => rfl
  | a :: p => by
      simp only [List.map_cons, trim_cons, trim_map p, List.map_eq_nil_iff, E.eq_zero]
      split_ifs <;> simp

theorem mul_same (a b : W) : Same φ (Counted.mul a b) (Counted.mul (φ a) (φ b)) :=
  ⟨(E.mul a b).symm, rfl⟩

theorem scale_same (c : W) (p : List W) : Same (List.map φ) (scale c p) (scale (φ c) (p.map φ)) :=
  Same.each (E.mul_same c) p

theorem square_same : ∀ p : List W, Same (List.map φ) (square p) (square (p.map φ))
  | [] => .pure rfl
  | a :: p => (E.mul_same a a).bind fun _ => (square_same p).bind fun _ => .pure (by simp [E.zero])

theorem powers_same (a : W) : ∀ i, Same (Prod.map φ φ) (powers a i) (powers (φ a) i)
  | 0 => .pure (by simp [E.one])
  | i + 1 => (powers_same a i).bind fun _ => (E.mul_same _ _).bind fun _ =>
      (E.mul_same _ _).bind fun _ => .pure rfl

theorem monic_same (e : ℕ) (p : List W) : Same (List.map φ) (monic e p) (monic e (p.map φ)) := by
  rw [monic, monic, ← E.zero, List.getLastD_map, ← List.map_dropLast]
  exact (E.powers_same _ _).bind fun _ => E.scale_same _ _

theorem divide_same (g : List W) : ∀ p : List W,
    Same (Prod.map (List.map φ) (List.map φ)) (divide g p) (divide (g.map φ) (p.map φ))
  | [] => .pure rfl
  | a :: p => (divide_same g p).bind fun d => by
      simp only [Prod.map_snd, Prod.map_fst, List.length_map]
      split_ifs
      · exact .pure rfl
      · rw [← List.map_cons, ← E.zero, List.getD_map, ← List.map_take]
        exact (E.scale_same _ _).bind fun _ => .pure (by simp only [E.add_map]; rfl)

theorem squareMod_same (g t : List W) :
    Same (List.map φ) (squareMod g t) (squareMod (g.map φ) (t.map φ)) :=
  (E.square_same t).bind fun _ => (E.divide_same g _).bind fun _ => .pure rfl

theorem frobenius_same (g : List W) : ∀ (i : ℕ) (t : List W),
    Same (List.map φ) (frobenius g i t) (frobenius (g.map φ) i (t.map φ))
  | 0, _ => .pure rfl
  | i + 1, t => (E.squareMod_same g t).bind fun _ => frobenius_same g i _

theorem trace_same (g : List W) : ∀ (i : ℕ) (t : List W),
    Same (List.map φ) (trace g i t) (trace (g.map φ) i (t.map φ))
  | 0, _ => .pure rfl
  | i + 1, t => (E.squareMod_same g t).bind fun _ => (trace_same g i _).bind fun _ =>
      .pure (E.add_map _ _)

theorem divide_top (h g : List W) : Same (Prod.map (List.map φ) (List.map φ)) (divide h (g ++ [1]))
    (divide (h.map φ) (g.map φ ++ [1])) := by
  have := E.divide_same h (g ++ [1])
  rwa [List.map_append, List.map_singleton, E.one] at this

theorem euclid_same (e : ℕ) (g r : List W) :
    Same (List.map φ) (euclid e g r) (euclid e (g.map φ) (r.map φ)) := by
  induction g, r using euclid.induct with
  | case1 g r h0 =>
    rw [euclid_zero e g h0, euclid_zero e _ (by rw [E.trim_map, h0]; rfl)]
    exact .pure rfl
  | case2 g r h0 ih =>
    rw [euclid.eq_1 e g, euclid.eq_1 e (g.map φ), if_neg h0, E.trim_map, if_neg (by simpa using h0), List.length_map]
    refine (E.monic_same e _).bind fun h => (E.divide_top h g).bind fun d => ?_
    rw [Prod.map_snd, ← List.map_take]
    exact ih h d

theorem split_same (e : ℕ) : ∀ bs g : List W,
    Same (List.map φ) (split e bs g) (split e (bs.map φ) (g.map φ))
  | _, [] => by simp only [List.map_nil, split]; exact .pure rfl
  | _, [c] => by simp only [List.map_cons, List.map_nil, split]; exact .pure rfl
  | [], _ :: _ :: _ => by simp only [List.map_cons, List.map_nil, split]; exact .pure rfl
  | b :: bs, c :: c' :: g => by
      have h := E.trace_same (c :: c' :: g) (e - 1) [0, b]
      simp only [List.map_cons, List.map_nil, split, E.zero] at h ⊢
      refine h.bind fun t => ?_
      refine (E.euclid_same e (c :: c' :: g) t).bind fun h => (E.divide_top h _).bind fun d =>
        (split_same e bs h).bind fun _ => ?_
      rw [Prod.map_fst, ← List.map_dropLast]
      exact (split_same e bs _).bind fun _ => .pure (by simp)

theorem roots_same (e : ℕ) (bs f : List W) :
    Same (List.map φ) (roots e bs f) (roots e (bs.map φ) (f.map φ)) := by
  simp only [roots, E.trim_map, List.length_map]
  split_ifs
  · exact .pure rfl
  · refine (E.monic_same e _).bind fun g => ?_
    have h := E.divide_same g [0, 1]
    simp only [List.map_cons, List.map_nil, E.zero, E.one] at h
    refine h.bind fun x => (E.frobenius_same g e _).bind fun y => ?_
    rw [Prod.map_snd, E.add_map]
    exact (E.euclid_same e _ _).bind fun _ => E.split_same e bs _

theorem translate_same (a : W) : ∀ Q : List (List W),
    Same (List.map (List.map φ)) (translate a Q) (translate (φ a) (Q.map (List.map φ)))
  | [] => .pure rfl
  | c :: Q => (translate_same a Q).bind fun S => (Same.each (E.scale_same a) S).bind fun T =>
      .pure (map_join (fun p q => (E.add_map p q).symm) (c :: S) T)

theorem stretch_map : ∀ Q : List (List W),
    stretch (Q.map (List.map φ)) = (stretch Q).map (List.map φ)
  | [] => rfl
  | c :: Q => by simp [stretch, stretch_map Q, E.zero]

theorem heads_map (Q : List (List W)) : heads (Q.map (List.map φ)) = (heads Q).map φ := by
  simp only [heads, List.map_map]
  refine List.map_congr_left fun c _ => ?_
  cases c <;> simp [E.zero]

theorem lower_map (Q : List (List W)) : lower (Q.map (List.map φ)) = (lower Q).map (List.map φ) := by
  have test : ∀ Q : List (List W),
      ((Q.map (List.map φ)).flatten ≠ [] ∧ ∀ a ∈ heads (Q.map (List.map φ)), a = 0) ↔
        (Q.flatten ≠ [] ∧ ∀ a ∈ heads Q, a = 0) := fun Q => by
    rw [← List.map_flatten, E.heads_map]
    simp only [ne_eq, List.map_eq_nil_iff, List.forall_mem_map, E.eq_zero]
  induction Q using lower_induct with
  | case1 Q h ih =>
    rw [lower.eq_1 Q, if_pos h, lower.eq_1 (Q.map _), if_pos ((test Q).2 h), ← ih]
    simp [Function.comp_def]
  | case2 Q h => rw [lower.eq_1 Q, if_neg h, lower.eq_1 (Q.map _), if_neg (mt (test Q).1 h)]

theorem strip_map (Q : List (List W)) :
    strip (Q.map (List.map φ)) = (strip Q).map (List.map φ) := by
  rw [strip, E.lower_map]
  simp [strip, Function.comp_def, E.trim_map]

theorem level_same (e : ℕ) (bs : List W) (Q : List (List W)) : ∀ s,
    Same (List.map (Prod.map (List.map φ) (List.map (List.map φ)))) (level e bs Q s)
      (level e (bs.map φ) (Q.map (List.map φ)) s)
  | 0 => .pure (by simp [E.strip_map])
  | s + 1 => (level_same e bs Q s).bind fun vs => by
      refine (Same.each (g := List.map (Prod.map (List.map φ) (List.map (List.map φ))))
        (fun v => ?_) vs).bind fun _ => .pure (by simp [List.map_flatten])
      rw [children, children, Prod.map_snd, E.heads_map]
      refine (E.roots_same e bs _).bind fun r => Same.each (fun a => ?_) r
      refine (E.translate_same a _).bind fun T => .pure ?_
      simp [E.stretch_map, E.strip_map]

theorem search_same (e : ℕ) (bs : List W) (D : ℕ) (Q : List (List W)) :
    Same (List.map (List.map φ)) (search e bs D Q) (search e (bs.map φ) D (Q.map (List.map φ))) := by
  refine (E.level_same e bs Q (D + 1)).bind fun vs => .pure ?_
  rw [List.filter_map, List.map_map, List.map_map]
  congr 1
  refine List.filter_congr fun v _ => ?_
  obtain ⟨p, _ | ⟨c, Q⟩⟩ := v <;> simp [E.eq_zero]

end Emb

end Aggregate.Roots

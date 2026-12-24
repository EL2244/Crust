import Model.Program
namespace E2E.PE
open Lean.Grind MM MM.Pg Classical
variable {F : Type} [Field F] {ns ni : Nat}

theorem alltrue_unique {c : Cnt} {L : List (Ent F)} (h : Chain ns ni c L) {s s' : Pl → F} {zp : Nat → F} {t : Nat}
    (hs : AllTrue s L zp t) (hs' : AllTrue s' L zp t) (e : ∀ p, Avail ns ni c p → s p = s' p) :
    ∀ p, Avail ns ni (after c (L.map Ent.sh)) p → s p = s' p := by
  induction L generalizing c t with
  | nil => intro p hp; exact e p (by cases p <;> simpa [Avail, after] using hp)
  | cons x L ih =>
    have tl : ∀ {s : Pl → F}, AllTrue s (x :: L) zp t → AllTrue s L zp (t + 1) := fun h j y hy => by
      have := h (j + 1) y (by simpa using hy); rwa [show t + (j + 1) = t + 1 + j by omega] at this
    have g : x.gate.eval s = x.gate.eval s' := Rel.eval_congr _ fun p hp => e p (h.1 p hp)
    have a1 := hs 0 x rfl; have a2 := hs' 0 x rfl
    rw [Ent.rel_eval] at a1 a2
    obtain ⟨gate, m⟩ := x
    cases m with
    | none =>
      intro p hp
      exact ih h.2 (tl hs) (tl hs') e p (by cases p <;> simpa [Avail, after, Ent.sh] using hp)
    | some m =>
      intro p hp
      refine ih h.2.2 (tl hs) (tl hs') (fun p hp => ?_) p ?_
      · by_cases q : p = .msk m.1 m.2
        · subst q; simp only at a1 a2 g; grind
        · refine e p ?_
          cases p with
          | msk k n =>
            have h2 : m.2 = c m.1 := h.2.1
            simp only [Avail, bump] at hp ⊢
            split at hp
            · rename_i hk; subst hk
              have : n ≠ m.2 := fun z => q (by rw [z])
              omega
            · exact hp
          | _ => exact hp
      · cases p with
        | msk k n =>
          simp only [Avail, after, bump, List.map_cons, List.countP_cons, Ent.sh, Option.map_some, Option.some.injEq] at hp ⊢
          by_cases z : k = m.1
          · subst z; simp at hp ⊢; omega
          · have : ¬ m.1 = k := fun y => z y.symm
            simp [z, this] at hp ⊢; omega
        | _ => exact hp

def Keep (c : Cnt) : Pl → Prop
  | .msk k n => n < c k
  | _ => True
theorem keep_of_avail {c : Cnt} {p : Pl} (h : Avail ns ni c p) : Keep c p := by cases p <;> first | trivial | exact h
theorem Keep.mono {c c' : Cnt} (h : ∀ k, c k ≤ c' k) {p : Pl} (x : Keep c p) : Keep c' p := by
  cases p <;> first | trivial | exact Nat.lt_of_lt_of_le x (h _)

theorem chain_fill {c : Cnt} {L : List (Ent F)} (h : Chain ns ni c L) (b : Pl → F) (zp : Nat → F) (t : Nat) :
    ∃ s z, (∀ p, Keep c p → s p = b p) ∧ AllTrue s L z t ∧
      ∀ u, (u < t ∨ ∀ e, L[u - t]? = some e → e.mask ≠ none) → z u = zp u := by
  induction L generalizing c b zp t with
  | nil => exact ⟨b, zp, fun _ _ => rfl, fun j e he => by simp at he, fun _ _ => rfl⟩
  | cons x L ih =>
    obtain ⟨gate, m⟩ := x
    have cons : ∀ {s z}, (Ent.mk gate m).rel.eval s = z t → AllTrue s L z (t + 1) → AllTrue s (⟨gate, m⟩ :: L) z t :=
      fun h0 h1 j e he => by
        cases j with
        | zero => cases he; exact h0
        | succ j => rw [h1 j e (by simpa using he)]; congr 1; omega
    have nx : ∀ u, (u < t ∨ ∀ e, (Ent.mk gate m :: L)[u - t]? = some e → e.mask ≠ none) →
        u < t + 1 ∨ ∀ e, L[u - (t + 1)]? = some e → e.mask ≠ none := fun u hu => by
      by_cases q : u < t + 1
      · exact .inl q
      · refine .inr fun e he => hu.resolve_left (by omega) e ?_
        rw [show u - t = u - (t + 1) + 1 by omega]; simpa using he
    cases m with
    | none =>
      obtain ⟨s, z, h1, h2, h3⟩ := ih h.2 b (fun u => if u = t then gate.eval b else zp u) (t + 1)
      refine ⟨s, z, h1, cons ?_ h2, fun u hu => ?_⟩
      · rw [Ent.rel_eval, h3 t (.inl (by omega)), if_pos rfl, Rel.eval_congr gate fun p hp => h1 p (keep_of_avail (h.1 p hp))]
        grind
      · rw [h3 u (nx u hu), if_neg]
        rintro rfl
        exact hu.resolve_left (by omega) ⟨gate, none⟩ (by simp) rfl
    | some m =>
      have h2' : m.2 = c m.1 := h.2.1
      obtain ⟨s, z, h1, h2, h3⟩ := ih h.2.2 (fun p => if p = .msk m.1 m.2 then gate.eval b - zp t else b p) zp (t + 1)
      have le : ∀ k, c k ≤ bump c m.1 k := fun k => by unfold bump; split <;> omega
      have k1 : ∀ p, Keep c p → s p = b p := fun p hp => by
        rw [h1 p (hp.mono le), if_neg]
        rintro rfl
        have : m.2 < c m.1 := hp
        omega
      refine ⟨s, z, k1, cons ?_ h2, fun u hu => h3 u (nx u hu)⟩
      rw [Ent.rel_eval, h3 t (.inl (by omega)), Rel.eval_congr gate fun p hp => k1 p (keep_of_avail (h.1 p hp))]
      simp only
      rw [h1 (.msk m.1 m.2) (show m.2 < bump c m.1 m.1 by simp [bump, h2']), if_pos rfl]; grind

theorem circ_fill {α : Type} {P : MM.Pg.Circ F α} {c : Cnt} {shs : List (List MM.Pg.Sh)} {Q : α → Prop}
    (h : MM.Pg.Good ns ni P c shs Q) (b : Pl → F) (zp : Nat → F) (t : Nat) :
    ∃ s z, (∀ p, Keep c p → s p = b p) ∧ AllTrue s (P.run z t c).1.flatten z t ∧
      ∀ u, (u < t ∨ ∀ x, shs.flatten[u - t]? = some x → x.1 ≠ none) → z u = zp u := by
  induction P generalizing c shs b zp t with
  | done a => exact ⟨b, zp, fun _ _ => rfl, fun j e he => by simp [Pg.Circ.run] at he, fun _ _ => rfl⟩
  | round reqs k ih =>
    obtain ⟨tl, rfl, h1, h2⟩ := h
    have hc := chain_alloc h1
    obtain ⟨s1, z1, a1, a2, a3⟩ := chain_fill hc b zp t
    obtain ⟨s2, z2, b1, b2, b3⟩ := ih _ (h2 _ fun j => sh_alloc c reqs ▸ av_wires hc z1 t j) s1 z1 (t + reqs.length)
    have e1 : wires (alloc c reqs) z2 t = wires (alloc c reqs) z1 t := by
      funext j
      unfold wires
      split
      · next e he =>
        have := (List.getElem?_eq_some_iff.1 he).1
        rw [length_alloc] at this
        rw [b3 _ (.inl (by omega))]
      · rfl
    refine ⟨s2, z2, fun p hp => by rw [b1 p (hp.mono fun k => Nat.le_add_right _ _), a1 p hp], fun j e he => ?_, fun u hu => ?_⟩
    · simp only [Pg.Circ.run, List.flatten_cons, e1] at he
      by_cases hj : j < reqs.length
      · rw [List.getElem?_append_left (by rw [length_alloc]; exact hj)] at he
        rw [b3 _ (.inl (by omega)), ← a2 j e he]
        exact Rel.eval_congr _ fun p hp => b1 p (keep_of_avail (sh_alloc c reqs ▸ hc.reads he p hp))
      · rw [List.getElem?_append_right (by rw [length_alloc]; omega), length_alloc] at he
        rw [b2 _ e he]; congr 1; omega
    · simp only [List.flatten_cons] at hu
      rw [b3, a3]
      · refine hu.imp id fun y e he hm => ?_
        have l := (List.getElem?_eq_some_iff.1 he).1
        rw [length_alloc] at l
        refine y e.sh ?_ (by simp [Ent.sh, hm])
        rw [List.getElem?_append_left (by simpa using l), ← sh_alloc c, List.getElem?_map, he]; rfl
      · by_cases q : u < t + reqs.length
        · exact .inl q
        · refine .inr fun x hx => hu.resolve_left (by omega) x ?_
          rw [List.getElem?_append_right (by simp; omega), ← hx]; congr 1; simp; omega

theorem exists_adaptive {α : Type} {P : MM.Pg.Circ F α} {shs : List (List MM.Pg.Sh)} {Q : α → Prop}
    (h : MM.Pg.Good ns ni P (cnt3 0 0 0) shs Q) (b : Pl → F) (zp : Nat → F) :
    ∃ s zp', (∀ n, s (.src n) = b (.src n) ∧ s (.inp n) = b (.inp n)) ∧ AllTrue s (P.log zp') zp' 0 ∧
      ∀ t, (∀ x, shs.flatten[t]? = some x → x.1 ≠ none) → zp' t = zp t :=
  let ⟨s, z, h1, h2, h3⟩ := circ_fill h b zp 0
  ⟨s, z, fun _ => ⟨h1 _ trivial, h1 _ trivial⟩, h2, fun t ht => h3 t (.inr ht)⟩

end E2E.PE

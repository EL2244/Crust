import Proof.Top.SoundMem
/-! # Joins -/
namespace PQ.Top
open NistP.Edge
open Isa.Sym (Trie)

variable {Γ : Ctx} {σ ρ τ : List Bytes}

theorem bif_some {α : Type} {b : Bool} {x : Option α} {y} (h : (bif b then x else none) = some y) : b = true ∧ x = some y := by
  cases b
  · cases h
  · exact ⟨rfl, h⟩

theorem getD_below {a : Nat} (h : a < σ.length) : (σ ++ ρ).getD a [] = (σ ++ τ).getD a [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem Piece.byte_below {p : Piece} (h : p.below σ.length = true) (i : Nat) : p.byte (σ ++ ρ) i = p.byte (σ ++ τ) i := by
  cases p <;> simp only [Piece.byte]
  rw [getD_below (by simpa [Piece.below, Seg.below, Nat.blt_eq] using h)]

theorem byte_below : ∀ {l : Str}, l.all (·.below σ.length) = true → ∀ i, l.byte (σ ++ ρ) i = l.byte (σ ++ τ) i
  | [], _, _ => rfl
  | p :: r, h, i => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [Str.byte, Piece.byte_below (ρ := ρ) (τ := τ) h.1, byte_below h.2]

theorem nat_below {l : Str} (h : l.all (·.below σ.length) = true) : l.nat (σ ++ ρ) = l.nat (σ ++ τ) := by
  simp only [Str.nat, Str.bytes, byte_below (ρ := ρ) (τ := τ) h]

theorem shift_below {p : Place} (h : p.below σ.length = true) : shift (σ ++ ρ) p.ix = shift (σ ++ τ) p.ix ∧
    ∀ x, p.ix = some x → x.s.a < σ.length ∧ x.s.nat (σ ++ ρ) = x.s.nat (σ ++ τ) := by
  unfold Place.below at h
  cases e : p.ix with
  | none => simp [shift]
  | some x =>
    rw [e] at h
    have : x.s.nat (σ ++ ρ) = x.s.nat (σ ++ τ) := nat_below (by simpa [Piece.below] using h)
    refine ⟨by simp [shift, this], fun y hy => ?_⟩
    cases hy; exact ⟨by simpa [Seg.below, Nat.blt_eq] using h, this⟩

theorem place_below {p : Place} (h : p.below σ.length = true) (k : p.Known Γ (σ ++ ρ)) :
    p.Known Γ (σ ++ τ) ∧ Γ.place (σ ++ τ) p = Γ.place (σ ++ ρ) p := by
  have := shift_below (ρ := ρ) (τ := τ) h
  refine ⟨⟨fun x hx => ⟨by have := (this.2 x hx).1; simp; omega, (this.2 x hx).2 ▸ (k.1 x hx).2⟩, k.2⟩, ?_⟩
  simp only [Ctx.place, this.1]

theorem Piece.Is.below {p : Piece} {i c} (h : p.below σ.length = true) (e : p.Is Γ (σ ++ ρ) i c) : p.Is Γ (σ ++ τ) i c := by
  cases p with
  | const => exact e
  | junk => exact e
  | any => exact e
  | seg s =>
    refine ⟨?_, by rw [← Piece.byte_below (ρ := ρ) h]; exact e.2⟩
    have : s.a < σ.length := by simpa [Piece.below, Seg.below, Nat.blt_eq] using h
    simp; omega
  | link v lo n =>
    cases v with
    | far a => exact ⟨fun _ h => (nomatch h), e.2.1, e.2.2⟩
    | near q =>
      have := place_below (τ := τ) h (e.1 q rfl)
      refine ⟨fun _ h => by cases h; exact this.1, e.2.1, ?_⟩
      simp only [Ctx.link, this.2]; exact e.2.2

theorem Is_below : ∀ {l : Str} {i c}, l.all (·.below σ.length) = true → l.Is Γ (σ ++ ρ) i c → l.Is Γ (σ ++ τ) i c
  | [], _, _, _, _ => trivial
  | p :: r, i, c, h, e => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [Str.Is] at e ⊢
    split <;> rename_i k <;> simp only [k, ite_true, ite_false] at e
    · exact e.below h.1
    · exact Is_below h.2 e

theorem V.Is.below {a : V} {x} (h : a.below σ.length = true) (e : a.Is Γ (σ ++ ρ) x) : a.Is Γ (σ ++ τ) x := by
  cases a with
  | sym l =>
    refine ⟨by rw [← nat_below (ρ := ρ) h]; exact e.1, e.2.1, e.2.2.1, fun i hi => ?_⟩
    rw [← byte_below (ρ := ρ) h]; exact Is_below h (e.2.2.2 i hi)
  | ptr p => have := place_below (τ := τ) h e.2; exact ⟨this.2 ▸ e.1, this.1⟩
  | _ => exact e

/-- The strings after the join. -/
def after (σ ρ : List Bytes) (fin : List Str) : List Bytes := σ ++ fin.reverse.map (·.bytes (σ ++ ρ))

theorem after_new {x acc fin} (h : (x :: acc) <:+ fin) :
    σ.length + acc.length < (after σ ρ fin).length ∧ (after σ ρ fin).getD (σ.length + acc.length) [] = x.bytes (σ ++ ρ) := by
  obtain ⟨e, rfl⟩ := h
  simp [after, List.getD_eq_getElem?_getD]

theorem bytes_at {l : Str} {i : Nat} (h : i < l.len) : (l.bytes σ).getD i 0 = (l.byte σ i).getD 0 := by
  simp [Str.bytes, List.getD_eq_getElem?_getD, h]

theorem isNew_seg {base acc p} (h : isNew base acc p = true) : ∃ n, p = .seg ⟨base + acc.length, 0, n⟩ := by
  cases p with
  | seg s =>
    obtain ⟨a, lo, n⟩ := s
    simp only [isNew, Bool.and_eq_true, Nat.beq_eq] at h
    exact ⟨n, by rw [h.1, h.2]⟩
  | _ => cases h

theorem coverStr_sound : ∀ {t src : Str} {acc acc'}, coverStr σ.length t src acc = some acc' → acc <:+ acc' ∧
    ∀ fin, acc' <:+ fin → ∀ c : Nat → Cell, t.len ≤ src.len → (∀ i, i < t.len → src.Is Γ (σ ++ ρ) i (c i)) →
      ∀ i, i < t.len → t.Is Γ (after σ ρ fin) i (c i)
  | [], _, _, _, h => by cases h; exact ⟨List.suffix_refl _, fun _ _ _ _ _ _ _ => trivial⟩
  | p :: r, src, acc, acc', h => by
    have rest : ∀ {acc1}, coverStr σ.length r (src.back p.len) acc1 = some acc' → acc <:+ acc1 →
        (∀ fin, acc1 <:+ fin → ∀ i c, i < p.len → p.len ≤ src.len → (src.front p.len).Is Γ (σ ++ ρ) i c → p.Is Γ (after σ ρ fin) i c) →
        acc <:+ acc' ∧ ∀ fin, acc' <:+ fin → ∀ c : Nat → Cell, Str.len (p :: r) ≤ src.len →
          (∀ i, i < Str.len (p :: r) → src.Is Γ (σ ++ ρ) i (c i)) → ∀ i, i < Str.len (p :: r) → Str.Is Γ (after σ ρ fin) (p :: r) i (c i) := by
      intro acc1 h1 h2 h3
      obtain ⟨a, b⟩ := coverStr_sound h1
      refine ⟨h2.trans a, fun fin hf c hl hc i hi => ?_⟩
      simp only [Str.len] at hl hc hi
      simp only [Str.Is]
      split
      · exact h3 fin (a.trans hf) i _ ‹_› (by omega) (Is_front ‹_› (hc i hi))
      · have := b fin hf (fun j => c (p.len + j)) (by rw [len_back]; omega) (fun j hj => Is_back (hc _ (by omega))) (i - p.len) (by omega)
        rwa [show p.len + (i - p.len) = i by omega] at this
    simp only [coverStr] at h
    cases e : isNew σ.length acc p <;> simp only [e, Bool.cond_true, Bool.cond_false] at h
    · obtain ⟨hb, h⟩ := bif_some h
      refine rest h (List.suffix_refl _) fun fin _ i c hi hl k => ?_
      have same : (decide (src.front p.len = [p]) && p.below σ.length) = true → p.Is Γ (after σ ρ fin) i c := fun hb => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        rw [hb.1] at k
        simp only [Str.Is, hi, ite_true] at k
        exact k.below hb.2
      cases p with
      | junk n => exact Is_plain hb (by rw [len_front]; omega) k
      | any n => trivial
      | _ => exact same hb
    · cases d : (src.front p.len).all Piece.data <;> simp only [d, Bool.cond_true, Bool.cond_false, reduceCtorEq] at h
      refine rest h (List.suffix_cons _ _) fun fin hf i c hi hl k => ?_
      obtain ⟨n, rfl⟩ := isNew_seg e
      have hx : i < (src.front (Piece.len (.seg ⟨σ.length + acc.length, 0, n⟩))).len := by rw [len_front]; omega
      obtain ⟨x, h1, h2⟩ := Is_data d hx k
      have := after_new (σ := σ) (ρ := ρ) hf
      refine ⟨this.1, ?_⟩
      simp only [Piece.byte, this.2, Nat.zero_add, bytes_at hx, h1, h2, Option.getD_some]

theorem coverV_sound {t a : V} {acc acc'} (h : coverV σ.length t a acc = some acc') : acc <:+ acc' ∧
    ∀ fin, acc' <:+ fin → ∀ x, a.Is Γ (σ ++ ρ) x → t.Is Γ (after σ ρ fin) x := by
  have same : ∀ {t : V}, (bif decide (a = t) && t.below σ.length then some acc else none) = some acc' → acc <:+ acc' ∧
      ∀ fin, acc' <:+ fin → ∀ x, a.Is Γ (σ ++ ρ) x → t.Is Γ (after σ ρ fin) x := fun {t} h => by
    cases e : decide (a = t) && t.below σ.length <;> simp only [e, Bool.cond_true, Bool.cond_false, reduceCtorEq, Option.some.injEq] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    exact ⟨h ▸ List.suffix_refl _, fun fin _ x k => (e.1 ▸ k).below e.2⟩
  unfold coverV at h
  split at h
  · cases h; exact ⟨List.suffix_refl _, fun _ _ _ _ => trivial⟩
  · rename_i p
    cases e : isNew σ.length acc p && Nat.beq p.len 8 <;> simp only [e, Bool.cond_true, Bool.cond_false] at h
    · exact same h
    · simp only [Bool.and_eq_true, Nat.beq_eq] at e
      obtain ⟨n, rfl⟩ := isNew_seg e.1
      obtain rfl : n = 8 := e.2
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
      refine ⟨List.suffix_cons _ _, fun fin hf x k => ?_⟩
      obtain ⟨h1, h2, h3, h4⟩ := V.str_is k hl
      have nw := after_new (σ := σ) (ρ := ρ) hf
      have eq := (fit_is (Γ := Γ) 8 h2 h4).2.2.2 h3
      refine ⟨?_, rfl, by simp [Str.len, Piece.len], fun i hi => ?_⟩
      · rw [h1, ← eq]
        simp only [Str.nat]
        congr 2
        refine List.ext_getElem (by simp [Str.bytes, len_fit, Str.len, Piece.len]) fun i h5 h6 => ?_
        have hi : i < 8 := by simpa [Str.bytes, len_fit] using h5
        have := bytes_at (σ := σ ++ ρ) (l := fit l 8) (i := i) (by rw [len_fit]; exact hi)
        simp only [Str.bytes, List.getElem_map, List.getElem_range, Str.byte, Piece.len, hi, ite_true, Piece.byte, nw.2,
          Option.getD_some, Nat.zero_add] at this ⊢
        exact this.symm
      · have hi : i < 8 := by simpa [Str.len, Piece.len] using hi
        simp only [Str.Is, Str.byte, Piece.len, hi, ite_true]
        exact ⟨nw.1, rfl⟩
  · exact same h

theorem coverVars_sound : ∀ {t l : List V} {acc acc'}, coverVars σ.length t l acc = some acc' → acc <:+ acc' ∧ t.length = l.length ∧
    ∀ fin, acc' <:+ fin → ∀ (j : Nat) a, t[j]? = some a → ∃ b, l[j]? = some b ∧ ∀ x, b.Is Γ (σ ++ ρ) x → a.Is Γ (after σ ρ fin) x
  | [], [], _, _, h => by cases h; exact ⟨List.suffix_refl _, rfl, fun _ _ _ _ e => nomatch e⟩
  | [], _ :: _, _, _, h => nomatch h
  | _ :: _, [], _, _, h => nomatch h
  | t :: l, v :: r, acc, acc', h => by
    simp only [coverVars, Option.bind_eq_some_iff] at h
    obtain ⟨a1, h1, h2⟩ := h
    obtain ⟨a, b⟩ := coverV_sound (Γ := Γ) (ρ := ρ) h1
    obtain ⟨c, d, e⟩ := coverVars_sound h2
    refine ⟨a.trans c, by simp [d], fun fin hf j x hj => ?_⟩
    cases j with
    | zero => cases hj; exact ⟨v, rfl, b fin (c.trans hf)⟩
    | succ j => exact e fin hf j x hj

theorem coverObjs_sound {t s : Trie Obj} : ∀ {n j acc acc'}, coverObjs σ.length t s n j acc = some acc' → acc <:+ acc' ∧
    ∀ fin, acc' <:+ fin → ∀ i, j ≤ i → i < j + n → ∃ a b, t.get i = some a ∧ s.get i = some b ∧ a.size = b.size ∧ a.out = b.out ∧
      a.l.len = a.size ∧ ∀ m r, Lies Γ (σ ++ ρ) m r b → Lies Γ (after σ ρ fin) m r a
  | 0, _, _, _, h => by cases h; exact ⟨List.suffix_refl _, fun _ _ _ _ _ => by omega⟩
  | n + 1, j, acc, acc', h => by
    simp only [coverObjs] at h
    split at h
    · rename_i a b ha hb
      cases e : Nat.beq a.align b.align && a.out == b.out && Nat.beq a.size b.size && Nat.beq a.l.len a.size <;>
        simp only [e, Bool.cond_true, Bool.cond_false, reduceCtorEq, Option.bind_eq_some_iff] at h
      simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at e
      obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := e
      obtain ⟨a1, h1, h2⟩ := h
      obtain ⟨x, y⟩ := coverStr_sound (Γ := Γ) (ρ := ρ) h1
      obtain ⟨z, w⟩ := coverObjs_sound h2
      refine ⟨x.trans z, fun fin hf i h3 h4 => ?_⟩
      by_cases k : i = j
      · subst k
        refine ⟨a, b, ha, hb, e3, e2, e4, fun m r L => ⟨e4, L.blk, e3 ▸ L.room, e1 ▸ L.align, e2 ▸ L.out, fun i hi => ?_⟩⟩
        exact y fin (z.trans hf) (fun i => m.cell (Γ.blk r) (Γ.off r + i)) (by rw [L.len]; omega)
          (fun i hi => L.cells i (by omega)) i (by omega)
      · exact w fin hf i (by omega) (by omega)
    · cases h

theorem cover_sound {E P Γ m0 M ω} {σ ρ : List Bytes} {s0 s t : S} {v0 m1 v m code res a x p Φ} (h0 : Rel E P Γ m0 σ s0 v0 m1)
    (h : Rel E P Γ m0 (σ ++ ρ) s v m) (e : V.Is Γ (σ ++ ρ) a x) (c : Calm M ω (cover code s0.next res t a s) (σ ++ ρ) p Φ) :
    ∃ vals, Φ code vals p ∧ res.Is Γ (σ ++ vals) x ∧ Rel E P Γ m0 (σ ++ vals) t v m ∧ t.top = s.top := by
  rw [h0.next] at c
  unfold cover at c
  split at c
  · rename_i acc hc
    cases k : Nat.beq t.top s.top && Nat.beq t.next (σ.length + acc.length) && s.dirty.all (t.dirty.elem ·) <;> simp only [k, Bool.cond_true, Bool.cond_false] at c
    · exact c.elim
    simp only [Bool.and_eq_true, Nat.beq_eq] at k
    obtain ⟨k, kd⟩ := k
    simp only [Option.bind_eq_some_iff] at hc
    obtain ⟨a2, ⟨a1, h1, h2⟩, h3⟩ := hc
    obtain ⟨-, b1⟩ := coverV_sound (Γ := Γ) (ρ := ρ) h1
    obtain ⟨s2, len, b2⟩ := coverVars_sound (Γ := Γ) (ρ := ρ) h2
    obtain ⟨s3, b3⟩ := coverObjs_sound (Γ := Γ) (ρ := ρ) h3
    refine ⟨_, c, b1 acc (s2.trans s3) x e, ⟨h.ok, by simp [k.2], ⟨len ▸ h.vars.1, fun j y hy => ?_⟩, k.1 ▸ h.size, fun j hj => ?_,
      fun i hi => ?_, fun a q n hq => ?_, h.frame,
      fun j hj nd => h.clean j hj fun y => nd (List.mem_of_elem_eq_true (List.all_eq_true.1 kd j y))⟩, k.1⟩
    · obtain ⟨b, h4, h5⟩ := b2 acc s3 j y hy
      exact h5 _ (h.vars.2 j b h4)
    · obtain ⟨a, b, h4, h5, h6, h7, h8, h9⟩ := b3 acc (List.suffix_refl _) j (Nat.zero_le _) (by have := h.size.1; omega)
      obtain ⟨o, g1, g2, -, g4⟩ := h.args j hj
      cases h5.symm.trans g1
      exact ⟨a, h4, by rw [h6, h7, g2], h8, fun z => h9 _ _ (g4 (h6 ▸ z))⟩
    · obtain ⟨a, b, h4, h5, h6, h7, h8, h9⟩ := b3 acc (List.suffix_refl _) (E.nArg + i) (Nat.zero_le _) (by omega)
      obtain ⟨o, g1, g2, g3⟩ := h.locs i (k.1 ▸ hi)
      cases h5.symm.trans g1
      exact ⟨a, h4, h7 ▸ g2, h9 _ _ g3⟩
    · obtain ⟨b, g1, g2⟩ := h0.far a q n hq
      exact ⟨b, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 g1).1]; exact g1, g2⟩
  · exact c.elim

end PQ.Top

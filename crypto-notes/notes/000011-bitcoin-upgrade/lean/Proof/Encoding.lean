import Spec.Sharing
/-! The encodings of Appendix F are unambiguous, so that equal hashes give equal descriptions and lists, or a collision. -/
namespace Upgrade.Sharing

theorem le_length : ∀ w n, (le w n).length = w
  | 0, _ => rfl
  | w + 1, n => by simp [le, le_length w]

theorem num_le : ∀ w n, n < 256 ^ w → num (le w n) = n
  | 0, n, h => by simp at h; simp [le, num, h]
  | w + 1, n, h => by
    have := num_le w (n / 256) (by rw [pow_succ] at h; omega)
    simp only [le, num, this, UInt8.toNat_ofNat']; omega

theorem le_num : ∀ s : Bytes, le s.length (num s) = s
  | [] => rfl
  | b :: s => by
    have := b.toNat_lt
    simp only [List.length_cons, le, num]
    rw [show (b.toNat + 256 * num s) % 256 = b.toNat by omega, show (b.toNat + 256 * num s) / 256 = num s by omega, le_num s]
    simp

/-- An encoding from which a reader can tell where it ends. -/
def Free {α : Type} (f : α → Bytes) : Prop := ∀ x y a b, f x ++ a = f y ++ b → x = y ∧ a = b

theorem fixed_free {n} : Free fun x : Fixed n => x.1 := fun x y _ _ h =>
  (List.append_inj h (x.2.trans y.2.symm)).imp_left Subtype.ext

theorem le_free {w m n a b} (hm : m < 256 ^ w) (hn : n < 256 ^ w) (h : le w m ++ a = le w n ++ b) : m = n ∧ a = b :=
  (List.append_inj h (by simp [le_length])).imp_left fun e => by rw [← num_le w m hm, e, num_le w n hn]

theorem var_free : Free var := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ a b h
  have fin : x.length = y.length ∧ x ++ a = y ++ b → (⟨x, hx⟩ : Str) = ⟨y, hy⟩ ∧ a = b := fun k =>
    (List.append_inj k.2 k.1).imp_left Subtype.ext
  have one : ∀ n < 253, ∀ c : UInt8, 253 ≤ c.toNat → ∀ l l', le 1 n ++ l ≠ c :: l' := fun n hn c hc l l' e => by
    have := congrArg UInt8.toNat (List.cons.inj e).1
    rw [UInt8.toNat_ofNat'] at this; omega
  simp only [var, List.append_assoc] at h
  split_ifs at h <;> first
    | exact fin (le_free (by omega) (by omega) h)
    | exact fin (le_free (by omega) (by omega) (List.cons.inj h).2)
    | exact (one _ ‹_› _ (by decide) _ _ h).elim
    | exact (one _ ‹_› _ (by decide) _ _ h.symm).elim
    | exact absurd (List.cons.inj h).1 (by decide)

theorem var_ne (s : Str) : var s ≠ [] := by
  simp only [var]; split_ifs <;> simp [le]

theorem Free.flatMap {α : Type} {f : α → Bytes} (F : Free f) (ne : ∀ x, f x ≠ []) :
    ∀ {l l' : List α}, l.flatMap f = l'.flatMap f → l = l'
  | [], [], _ => rfl
  | [], y :: _, h => by simp [ne] at h
  | x :: _, [], h => by simp [ne] at h
  | x :: l, y :: l', h => by
    obtain ⟨rfl, k⟩ := F _ _ _ _ h
    rw [F.flatMap ne k]

theorem fixed_flatMap {n} {l l' : List (Fixed (n + 1))} (h : l.flatMap (·.1) = l'.flatMap (·.1)) : l = l' :=
  fixed_free.flatMap (fun x e => by simpa [e] using x.2) h

theorem output_free : Free Output.bytes := by
  rintro ⟨a, s⟩ ⟨a', s'⟩ x y h
  simp only [Output.bytes, List.append_assoc] at h
  replace h := fixed_free _ _ _ _ h; obtain ⟨rfl, h⟩ := h
  replace h := var_free _ _ _ _ h; obtain ⟨rfl, h⟩ := h
  exact ⟨rfl, h⟩

theorem prevout_free : Free Prevout.bytes := by
  rintro ⟨o, a, s, q⟩ ⟨o', a', s', q'⟩ x y h
  simp only [Prevout.bytes, List.append_assoc] at h
  replace h := fixed_free _ _ _ _ h; obtain ⟨rfl, h⟩ := h
  replace h := fixed_free _ _ _ _ h; obtain ⟨rfl, h⟩ := h
  replace h := var_free _ _ _ _ h; obtain ⟨rfl, h⟩ := h
  replace h := fixed_free _ _ _ _ h; obtain ⟨rfl, h⟩ := h
  exact ⟨rfl, h⟩

theorem columns_inj {l l' : List Prevout} (h : columns l = columns l') : l = l' := by
  simp only [columns, List.cons.injEq, and_true] at h
  obtain ⟨a₀, b₀, c₀, d₀⟩ := h
  have a : l.map (·.outpoint) = l'.map (·.outpoint) := fixed_flatMap (by simpa only [List.flatMap_map] using a₀)
  have b : l.map (·.amount) = l'.map (·.amount) := fixed_flatMap (by simpa only [List.flatMap_map] using b₀)
  have c : l.map (·.script) = l'.map (·.script) := var_free.flatMap var_ne (by simpa only [List.flatMap_map] using c₀)
  have d : l.map (·.sequence) = l'.map (·.sequence) := fixed_flatMap (by simpa only [List.flatMap_map] using d₀)
  clear a₀ b₀ c₀ d₀
  induction l generalizing l' with
  | nil => simpa using a
  | cons x l ih =>
    obtain _ | ⟨y, l'⟩ := l'
    · simp at a
    simp only [List.map_cons, List.cons.injEq] at a b c d
    rw [ih a.2 b.2 c.2 d.2]
    cases x; cases y; simp_all

variable {sha : Bytes → Digest}

/-- No two strings of `l` collide. -/
def Clear (sha : Bytes → Digest) (l : List Bytes) : Prop := ∀ x ∈ l, ∀ y ∈ l, sha x = sha y → x = y

theorem clear_or (l : List Bytes) : Clear sha l ∨ ∃ x y, collision sha l = some (x, y) ∧ x ≠ y ∧ sha x = sha y := by
  cases h : collision sha l with
  | none =>
    refine .inl fun x a y b e => by_contra fun n => ?_
    simpa [n, e] using List.find?_eq_none.1 h (x, y) (List.pair_mem_product.2 ⟨a, b⟩)
  | some p => exact .inr ⟨p.1, p.2, rfl, by simpa using List.find?_some h⟩

theorem tagged_inj {t t' m m'} (h : tagged sha t m = tagged sha t' m') : sha (tag t) = sha (tag t') ∧ m = m' := by
  simp only [tagged, List.append_assoc] at h
  obtain ⟨a, h⟩ := fixed_free _ _ _ _ h
  exact ⟨a, (fixed_free _ _ _ _ h).2⟩

variable {l : List Bytes} (C : Clear sha l)
include C

theorem sighash_inj {d d' : Desc} (f : d.Fits) (f' : d'.Fits) (s : d.hashed sha ⊆ l) (s' : d'.hashed sha ⊆ l)
    (h : sighash sha d = sighash sha d') : d = d' := by
  have H : ∀ {x y}, x ∈ d.hashed sha → y ∈ d'.hashed sha → sha x = sha y → x = y := fun a b => C _ (s a) _ (s' b)
  replace h := (tagged_inj (H (x := sighashInput sha d) (y := sighashInput sha d') (by simp [Desc.hashed]) (by simp [Desc.hashed]) h)).2
  have lf : sha (leafInput sha d) = sha (leafInput sha d') → d.leafVersion = d'.leafVersion ∧ d.script = d'.script :=
    fun e => by
      have := List.cons.inj (tagged_inj (H (x := leafInput sha d) (y := leafInput sha d') (by simp [Desc.hashed]) (by simp [Desc.hashed]) e)).2
      exact ⟨this.1, (var_free _ _ [] [] (by simpa using this.2)).1⟩
  have ou : sha (d.outs.flatMap Output.bytes) = sha (d'.outs.flatMap Output.bytes) → d.outs = d'.outs := fun e =>
    output_free.flatMap (fun x => by simp [Output.bytes, var_ne]) (H (by simp [Desc.hashed]) (by simp [Desc.hashed]) e)
  have an : ∀ a ∈ d.annex, ∀ a' ∈ d'.annex, sha (var a) = sha (var a') → a = a' := fun a k a' k' e =>
    (var_free _ _ [] [] (by
      simpa using H (by simp [Desc.hashed, Option.mem_def.1 k]) (by simp [Desc.hashed, Option.mem_def.1 k']) e)).1
  have co : ∀ a a', d.ins = .inl a → d'.ins = .inl a' → ∀ x y, ((columns a.1).flatMap fun s => (sha s).1) ++ x =
      ((columns a'.1).flatMap fun s => (sha s).1) ++ y → a.1 = a'.1 ∧ x = y := fun a a' k k' x y e => by
    simp only [columns, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.nil_append] at e
    obtain ⟨e₁, e⟩ := fixed_free _ _ _ _ e
    obtain ⟨e₂, e⟩ := fixed_free _ _ _ _ e
    obtain ⟨e₃, e⟩ := fixed_free _ _ _ _ e
    obtain ⟨e₄, e⟩ := fixed_free _ _ _ _ e
    refine ⟨columns_inj ?_, e⟩
    simp only [columns, List.cons.injEq, and_true]
    refine ⟨H ?_ ?_ e₁, H ?_ ?_ e₂, H ?_ ?_ e₃, H ?_ ?_ e₄⟩ <;> simp [Desc.hashed, k, k', columns]
  generalize sha (leafInput sha d) = u, sha (leafInput sha d') = u' at h lf
  clear H s s'
  obtain ⟨k, v, lt, ins, outs, ax, lv, sc, cs⟩ := d
  obtain ⟨k', v', lt', ins', outs', ax', lv', sc', cs'⟩ := d'
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h lf ou an co
  obtain ⟨e, h⟩ := h; subst e
  replace h := fixed_free _ _ _ _ h; obtain ⟨rfl, h⟩ := h
  replace h := fixed_free _ _ _ _ h; obtain ⟨rfl, h⟩ := h
  obtain ⟨-, i, n, -⟩ := f
  obtain ⟨-, i', n', -⟩ := f'
  simp only at i i' n n'
  have cond : ∀ (c : Prop) [Decidable c] x y, (if c then (sha (outs.flatMap Output.bytes)).1 else []) ++ x =
      (if c then (sha (outs'.flatMap Output.bytes)).1 else []) ++ y → (c → outs = outs') ∧ x = y := fun c _ x y h => by
    split_ifs at h with c
    · exact (fixed_free _ _ _ _ h).imp_left fun e _ => ou e
    · exact ⟨(absurd · c), h⟩
  -- the end of the string, after the input's own part
  have tail : ax.isSome = ax'.isSome → (ax.elim [] fun a => (sha (var a)).1) ++
      ((if k &&& 3 = 3 then (sha (outs.flatMap Output.bytes)).1 else []) ++ (u.1 ++ 0 :: cs.1)) =
      (ax'.elim [] fun a => (sha (var a)).1) ++
      ((if k &&& 3 = 3 then (sha (outs'.flatMap Output.bytes)).1 else []) ++ (u'.1 ++ 0 :: cs'.1)) →
      ax = ax' ∧ (k &&& 3 = 3 → outs = outs') ∧ u = u' ∧ cs = cs' := fun e h => by
    have A : ∀ x y, (ax.elim [] fun a => (sha (var a)).1) ++ x = (ax'.elim [] fun a => (sha (var a)).1) ++ y →
        ax = ax' ∧ x = y := fun x y h => by
      rcases ax with _ | a <;> rcases ax' with _ | a' <;> simp at e
      · exact ⟨rfl, h⟩
      · exact (fixed_free _ _ _ _ h).imp_left fun e => congrArg _ (an _ rfl _ rfl e)
    obtain ⟨e₁, h₁⟩ := A _ _ h
    obtain ⟨e₂, h₂⟩ := cond _ _ _ h₁
    obtain ⟨e₃, h₃⟩ := fixed_free _ _ _ _ h₂
    exact ⟨e₁, e₂, e₃, Subtype.ext (List.cons.inj h₃).2⟩
  have mid : ∀ x y, (if k &&& 3 < 2 then (sha (outs.flatMap Output.bytes)).1 else []) ++
      (if ax.isSome then (3 : UInt8) else 2) :: x = (if k &&& 3 < 2 then (sha (outs'.flatMap Output.bytes)).1 else []) ++
      (if ax'.isSome then (3 : UInt8) else 2) :: y → (k &&& 3 < 2 → outs = outs') ∧ ax.isSome = ax'.isSome ∧ x = y :=
    fun x y h => by
      have := cond _ _ _ h
      obtain ⟨e, h⟩ := List.cons.inj this.2
      refine ⟨this.1, ?_, h⟩
      cases ax <;> cases ax' <;> simp at e ⊢
  have three : k &&& 3 < 2 ∨ k &&& 3 = 2 ∨ k &&& 3 = 3 := by
    have : (k &&& 3).toNat ≤ 3 := by rw [UInt8.toNat_and]; exact Nat.and_le_right
    simp only [UInt8.lt_iff_toNat_lt, ← UInt8.toNat_inj]
    simp only [UInt8.toNat_ofNat]; omega
  have fin : ins = ins' → (k &&& 3 < 2 → outs = outs') → ax = ax' ∧ (k &&& 3 = 3 → outs = outs') ∧ u = u' ∧ cs = cs' →
      Desc.mk k v lt ins outs ax lv sc cs = Desc.mk k v lt ins' outs' ax' lv' sc' cs' := by
    rintro rfl o ⟨rfl, o', e, rfl⟩
    obtain ⟨rfl, rfl⟩ := lf e
    obtain rfl : outs = outs' := three.elim o (·.elim (fun c => (n c).trans (n' c).symm) o')
    rfl
  rcases ins with a | p <;> rcases ins' with a' | p'
  · obtain ⟨e, h⟩ := co a a' rfl rfl _ _ h
    obtain ⟨o, s, h⟩ := mid _ _ h
    obtain ⟨e', h⟩ := le_free (w := 4) a.2.2 a'.2.2 h
    exact fin (congrArg _ (Prod.ext e (Fin.ext e'))) o (tail s h)
  · simp at i i'; exact (i' i).elim
  · simp at i i'; exact (i i').elim
  · obtain ⟨o, s, h⟩ := mid _ _ h
    obtain ⟨e, h⟩ := prevout_free _ _ _ _ h
    exact fin (congrArg _ e) o (tail s h)

theorem listHash_inj {K L L'} (s : listInput sha K L ∈ l) (s' : listInput sha K L' ∈ l)
    (h : listHash sha K L = listHash sha K L') : L = L' :=
  fixed_flatMap (List.append_cancel_left (tagged_inj (C (listInput sha K L) s _ s' h)).2)

theorem forms_differ {d K L} (s : d.hashed sha ⊆ l) (s' : listInput sha K L ∈ l) (t : tag "SharedSig" ∈ l) :
    sighash sha d ≠ listHash sha K L := fun h =>
  absurd (C _ (s (by simp [Desc.hashed])) _ t (tagged_inj (C (sighashInput sha d) (s (by simp [Desc.hashed])) _ s' h)).1) (by decide)

end Upgrade.Sharing

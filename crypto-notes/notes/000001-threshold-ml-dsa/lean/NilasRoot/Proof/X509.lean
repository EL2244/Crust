import NilasRoot.Proof.X509Time
import NilasRoot.Proof.Nilas
/-! # The reader undoes the writer, and the bound holds for the X.509 form -/
namespace NilasRoot.X509
open Common

theorem unhex_hex (x : Bytes) : unhex (hex x) = x := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    have : ∀ b : Fin 256, (unhex [hexDigit (b.val / 16), hexDigit (b.val % 16)]) = [b] := by decide +kernel
    exact (congrArg (· ++ unhex (hex x)) (this b)).trans (congrArg _ ih)
theorem hex_length (x : Bytes) : (hex x).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons b x ih => show (_ :: _ :: hex x).length = _; simp [ih]; omega
theorem name_inner (x : Bytes) : ([0x06, 0x03, 0x55, 0x04, 46] ++ tlv 0x13 (hex x)).length ≤ 2 * x.length + 9 := by
  have := tlv_le 0x13 (hex x); rw [hex_length] at this; simp; omega
theorem tlv_le' {t v n} (h : v.length ≤ n) : (tlv t v).length ≤ n + 4 := (tlv_le t v).trans (by omega)
theorem extension_inner (arc) (c : Bool) {v : Bytes} {n} (h : v.length ≤ n) :
    (tlv 0x06 [0x55, 0x1d, arc] ++ (if c then [0x01, 1, 0xff] else []) ++ tlv 0x04 v).length ≤ n + 14 := by
  have a := tlv_le 0x06 [0x55, 0x1d, arc]; have b := tlv_le' (t := 0x04) h
  cases c <;> simp at a ⊢ <;> omega
theorem altName_skip {arc : Fin 256} (h : arc ≠ 17) (c : Bool) {v : Bytes} (l : v.length ≤ 1000) (n x) :
    altName (n + 1) (extension arc c v ++ x) = altName n x := by
  have i := extension_inner arc c l
  rw [altName, extension, element_tlv _ (by omega)]
  · simp [List.append_assoc, element_tlv (v := [0x55, 0x1d, arc]) _ (by simp), h]
  · simp [extension, tlv]
theorem altName_found {v : Bytes} (l : v.length ≤ 253) (n) :
    altName (n + 1) (extension 17 false (tlv 0x30 (tlv 0x82 v))) = some v := by
  have a := tlv_le' (t := 0x82) l
  have b := tlv_le' (t := 0x30) a
  have i := extension_inner 17 false b
  rw [altName, extension, element_one _ (by omega)]
  · have e := element_ne (t := 0x01) (t' := 0x04) (by decide) (tlv 0x30 (tlv 0x82 v)) []
    rw [List.append_nil] at e
    simp [element_tlv (v := [0x55, 0x1d, 17]) _ (by simp), after, e, value_one (v := tlv 0x30 (tlv 0x82 v)) _ (by omega),
      value_one (v := tlv 0x82 v) _ (by omega), value_one (v := v) _ (by omega)]
  · simp [extension, tlv]
/-- The reader on a string of the right shape, with short parts. -/
theorem read_parts {v s a issuer t₁ t₂ h id pk more note : Bytes} {d₁ d₂ : ℕ} (small : ∀ x ∈ [v, s, a, issuer, t₁, t₂, h, id, pk, more],
    x.length ≤ 2000) (e₁ : readTime (t₁ ++ t₂) = some (d₁, t₂)) (e₂ : readTime t₂ = some (d₂, [])) (e₃ : tlv 0x30 id = algorithm 18)
    (e₄ : altName more.length more = some note) :
    read (tlv 0x30 (tlv 0xa0 v ++ (tlv 0x02 s ++ (tlv 0x30 a ++ (tlv 0x30 issuer ++ (tlv 0x30 (t₁ ++ t₂) ++
      (tlv 0x30 (tlv 0x31 (tlv 0x30 (tlv 0x06 [0x55, 0x04, 46] ++ tlv 0x13 (hex h)))) ++
      (tlv 0x30 (tlv 0x30 id ++ tlv 0x03 (0 :: pk)) ++ tlv 0xa3 (tlv 0x30 more))))))))) = some ⟨h, pk, d₁, d₂, note⟩ := by
  simp only [List.forall_mem_cons] at small
  obtain ⟨lv, ls, la, li, l₁, l₂, lh, lid, lpk, lm, -⟩ := small
  have hx : (hex h).length ≤ 4000 := by rw [hex_length]; omega
  have n₀ : (tlv 0x06 [0x55, 0x04, 46] ++ tlv 0x13 (hex h)).length ≤ 4011 := by
    have := tlv_le' (t := 0x13) hx; have := tlv_le' (t := 0x06) (v := [0x55, 0x04, 46]) (n := 3) le_rfl
    rw [List.length_append]; omega
  have n₁ := tlv_le' (t := 0x30) n₀
  have n₂ := tlv_le' (t := 0x31) n₁
  have d : (t₁ ++ t₂).length ≤ 4000 := by rw [List.length_append]; omega
  have p : (0 :: pk).length ≤ 2001 := Nat.succ_le_succ lpk
  have k : (tlv 0x30 id ++ tlv 0x03 (0 :: pk)).length ≤ 4009 := by
    have := tlv_le' (t := 0x30) lid; have := tlv_le' (t := 0x03) p
    rw [List.length_append]; omega
  have m := tlv_le' (t := 0x30) lm
  have lt {x : Bytes} {n : ℕ} (h : x.length ≤ n) (b : n < 65536 := by norm_num) : x.length < 65536 := h.trans_lt b
  have a₁ : readName (tlv 0x31 (tlv 0x30 (tlv 0x06 [0x55, 0x04, 46] ++ tlv 0x13 (hex h)))) = some h := by
    simp only [readName, Option.bind_eq_bind, Option.bind_some, value_one _ (lt n₁), value_one _ (lt n₀),
      after_tlv (v := [0x55, 0x04, 46]) _ (by decide), value_one _ (lt hx), Option.map_eq_map, Option.map_some, unhex_hex]
  have a₂ : readKey (tlv 0x30 id ++ tlv 0x03 (0 :: pk)) = some pk := by
    rw [readKey, value_tlv _ (lt lid), after_tlv _ (lt lid)]
    exact (if_pos e₃).trans (congrArg (Option.map (List.drop 1)) (value_one 0x03 (lt p)))
  rw [read, value_one]
  swap
  · have := tlv_le' (t := 0xa0) lv; have := tlv_le' (t := 0x02) ls; have := tlv_le' (t := 0x30) la
    have := tlv_le' (t := 0x30) li; have := tlv_le' (t := 0x30) d; have := tlv_le' (t := 0x30) n₂
    have := tlv_le' (t := 0x30) k; have := tlv_le' (t := 0xa3) m
    iterate 7 rw [List.length_append]
    omega
  have b {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl
  rw [b, after_tlv _ (lt lv), b, after_tlv _ (lt ls), b, after_tlv _ (lt la), b, after_tlv _ (lt li), b,
    value_tlv _ (lt d), b, e₁, b, e₂, b, after_tlv _ (lt d), b, after_tlv _ (lt n₂), b, after_tlv _ (lt k), b,
    value_one _ (lt m), b, value_one _ (lt lm), b, value_tlv _ (lt n₂), b, a₁, b, value_tlv _ (lt k), b, a₂, b, e₄, b]
  rfl
theorem extensions {digest note : Bytes} (h : note.length ≤ 253) :
    let more := extension 19 true [0x30, 0] ++ extension 15 true [0x03, 2, 7, 0x80] ++
      extension 37 false (tlv 0x30 (if note = [] then purpose 36 else purpose 1 ++ purpose 2)) ++
      extension 35 false (tlv 0x30 (tlv 0x80 (digest.take 20))) ++
      if note = [] then [] else extension 17 false (tlv 0x30 (tlv 0x82 note))
    more.length ≤ 500 ∧ altName more.length more = some note := by
  intro more
  have k := tlv_le' (t := 0x30) (tlv_le' (t := 0x80) (List.length_take_le 20 digest))
  have u : (tlv 0x30 (if note = [] then purpose 36 else purpose 1 ++ purpose 2)).length ≤ 24 := by split_ifs <;> decide
  have e₂ : (extension 37 false _).length ≤ _ := tlv_le' (t := 0x30) (extension_inner 37 false u)
  have e₃ : (extension 35 false _).length ≤ _ := tlv_le' (t := 0x30) (extension_inner 35 false k)
  have e₄ : (if note = [] then [] else extension 17 false (tlv 0x30 (tlv 0x82 note))).length ≤ 300 := by
    split_ifs
    · exact Nat.zero_le _
    · exact (tlv_le' (t := 0x30) (extension_inner 17 false (tlv_le' (t := 0x30) (tlv_le' (t := 0x82) h)))).trans (by norm_num)
  obtain ⟨n, e, l⟩ : ∃ n, more.length = n + 5 ∧ n ≤ 495 := ⟨more.length - 5, by
    rw [List.length_append, List.length_append, List.length_append, show (extension 19 true [0x30, 0] ++ extension 15 true [0x03, 2, 7, 0x80]).length = 30
      from rfl]
    omega⟩
  refine ⟨by omega, ?_⟩
  rw [e]; unfold more
  rw [List.append_assoc, List.append_assoc, List.append_assoc, altName_skip (by decide) _ (by decide),
    altName_skip (by decide) _ (by decide), altName_skip (by decide) _ (by omega), altName_skip (by decide) _ (by omega)]
  split_ifs with c
  · rw [c, altName]
  · exact altName_found h n
theorem reads : Reads := by
  intro root serial list pk terms M hM
  rw [string, Option.mem_def] at hM
  obtain ⟨⟨h₁, h₂, h₃, -, h₄⟩, rfl⟩ := by simpa only [Option.ite_none_right_eq_some, Option.some.injEq] using hM
  obtain ⟨m, e⟩ := extensions (digest := root.digest) h₃
  have z := readTime_time h₂ []
  rw [List.append_nil] at z
  rw [toBeSigned]
  iterate 6 rw [List.append_assoc]
  refine read_parts ?_ (readTime_time (h₁.trans h₂) _) z rfl e
  have n₁ := tlv_le' (t := 0x31) (tlv_le' (t := 0x30) (name_inner ((root.digest.drop 40).take 16)))
  have l₁ := List.length_take_le 16 (root.digest.drop 40)
  have l₂ := List.length_take_le 64 list
  have l₃ := List.length_take_le 19 (serial.drop 1)
  have := time_le terms.notBefore
  have := time_le terms.notAfter
  simp only [List.forall_mem_cons, List.length_cons, List.length_nil, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  omega

theorem readMessage_formatted (M : Bytes) : readMessage (formatted [] M) = read M := by
  rw [readMessage, if_pos ⟨M, rfl⟩]; rfl
theorem same_context {c c' M M' : Bytes} (l : c.length ≤ 255) (l' : c'.length ≤ 255) (e : formatted c M = formatted c' M') :
    c = c' := by
  simp only [formatted, List.cons_append, List.cons.injEq, true_and, Fin.ext_iff, Fin.val_ofNat] at e
  exact (List.append_inj e.2 (by omega)).1
theorem formed {Q : Type} {anchors : Q → Anchor → Prop} {serial x f m} (h : Forms anchors serial x f m) :
    ¬ Free m ∧ readForm m = some (view f) := by
  have first (c M : Bytes) : (formatted c M).head? ≠ some 255 := by simp [formatted]
  rcases h with rfl | ⟨_, -, M, hM, rfl⟩
  · refine ⟨?_, ?_⟩
    · rintro (⟨c, M, l, -, b, e⟩ | e)
      exacts [b (same_context l (by decide) e.symm), first _ _ e]
    · have h : ∃ f' : Fields, formatted certContext f.bytes = formatted certContext f'.bytes := ⟨f, rfl⟩
      exact (dif_pos h).trans (congrArg (some ∘ view) (bytes_injective (by simpa [formatted] using h.choose_spec.symm)))
  · refine ⟨?_, ?_⟩
    · rintro (⟨c, M', l, a, -, e⟩ | e)
      exacts [a (same_context l (by decide) e.symm), first _ _ e]
    · exact (dif_neg fun ⟨_, e⟩ => absurd (same_context (by decide) (by decide) e) (by decide)).trans
        ((readMessage_formatted M).trans (reads _ _ _ _ _ M hM))
theorem ok (P I n Z₀ root holds anchors serial) (nd : ∀ pk m s, NoDraw (I.verify pk m s)) :
    (join P I n Z₀ root holds anchors serial).Ok := by
  refine ⟨fun x f m h => ?_, fun m h => if_pos h, noDraw_check P I nd, fun f => ?_⟩
  · exact (if_neg (formed h).1).trans (congrArg some ((if_pos ⟨x, f, h⟩).trans (formed h).2))
  · have h : ∃ f', view f' = view f := ⟨f, rfl⟩
    funext s g
    refine (dif_pos h).trans ?_
    have e := h.choose_spec
    generalize h.choose = f' at e
    obtain ⟨_, r, t, τ, _⟩ := f
    obtain ⟨_, r', t', τ', _⟩ := f'
    obtain ⟨-, a, rfl⟩ := View.mk.inj e
    obtain ⟨rfl, rfl⟩ : r' = r ∧ t' = t := PK.encode_inj a
    rfl
theorem underRoot : UnderRoot := fun P I _ _ _ _ _ _ nd =>
  ⟨ok P I _ _ _ _ _ _ nd, under_any P I _ _ _ _ _ _ _ _ _ (ok P I _ _ _ _ _ _ nd)⟩
end NilasRoot.X509

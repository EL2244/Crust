import NilasRoot.Statement.Units
import NilasRoot.Proof.X509
/-! # Strings with a unit are free -/
namespace NilasRoot.X509
open Common

/-- The reader on a string of the right shape, for any short subject that it can read. -/
theorem read_subject {v s a issuer t₁ t₂ h subject id pk more note : Bytes} {d₁ d₂ : ℕ}
    (small : ∀ x ∈ [v, s, a, issuer, t₁, t₂, subject, id, pk, more], x.length ≤ 2000)
    (e₁ : readTime (t₁ ++ t₂) = some (d₁, t₂)) (e₂ : readTime t₂ = some (d₂, [])) (e₃ : tlv 0x30 id = algorithm 18)
    (e₄ : altName more.length more = some note) (a₁ : readName subject = some h) :
    read (tlv 0x30 (tlv 0xa0 v ++ (tlv 0x02 s ++ (tlv 0x30 a ++ (tlv 0x30 issuer ++ (tlv 0x30 (t₁ ++ t₂) ++ (tlv 0x30 subject ++
      (tlv 0x30 (tlv 0x30 id ++ tlv 0x03 (0 :: pk)) ++ tlv 0xa3 (tlv 0x30 more))))))))) = some ⟨h, pk, d₁, d₂, note⟩ := by
  simp only [List.forall_mem_cons] at small
  obtain ⟨lv, ls, la, li, l₁, l₂, n₂, lid, lpk, lm, -⟩ := small
  have d : (t₁ ++ t₂).length ≤ 4000 := by rw [List.length_append]; omega
  have p : (0 :: pk).length ≤ 2001 := Nat.succ_le_succ lpk
  have k : (tlv 0x30 id ++ tlv 0x03 (0 :: pk)).length ≤ 4009 := by
    have := tlv_le' (t := 0x30) lid; have := tlv_le' (t := 0x03) p
    rw [List.length_append]; omega
  have m := tlv_le' (t := 0x30) lm
  have lt {x : Bytes} {n : ℕ} (h : x.length ≤ n) (b : n < 65536 := by norm_num) : x.length < 65536 := h.trans_lt b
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
theorem units_in {u : Bytes} (lu : u.length ≤ 10) (root serial list pk τ) (l : list.length ≤ 64) :
    ∀ M ∈ stringIn u root serial list pk τ, read M = some ⟨unhex u, pk, τ⟩ := by
  intro M hM
  rw [stringIn, string, Option.mem_def, Option.map_eq_some_iff] at hM
  obtain ⟨_, c, rfl⟩ := hM
  obtain ⟨⟨h₁, h₂, h₃, -, h₄⟩, -⟩ := by simpa only [Option.ite_none_right_eq_some, Option.some.injEq] using c
  obtain ⟨m, e⟩ := extensions (digest := root.digest) h₃
  have z := readTime_time h₂ []
  rw [List.append_nil] at z
  have u₀ : ([0x06, 0x03, 0x55, 0x04, 11] ++ tlv 0x13 u).length ≤ 19 := by
    have := tlv_le' (t := 0x13) lu; simp; omega
  have u₁ := tlv_le' (t := 0x30) u₀
  have u₂ := tlv_le' (t := 0x31) u₁
  have n₂ := tlv_le' (t := 0x31) (tlv_le' (t := 0x30) (name_inner list))
  rw [toBeSigned]
  iterate 6 rw [List.append_assoc]
  refine read_subject ?_ (readTime_time (h₁.trans h₂) _) z rfl e ?_
  · have n₁ := tlv_le' (t := 0x31) (tlv_le' (t := 0x30) (name_inner ((root.digest.drop 40).take 16)))
    have l₁ := List.length_take_le 16 (root.digest.drop 40)
    have l₃ := List.length_take_le 19 (serial.drop 1)
    have := time_le τ.notBefore
    have := time_le τ.notAfter
    simp only [List.forall_mem_cons, List.length_cons, List.length_nil, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    rw [List.length_append (as := tlv 0x31 _)]
    omega
  · have e₀ : ([0x06, 0x03, 0x55, 0x04, 11] ++ tlv 0x13 u : Bytes) = tlv 0x06 [0x55, 0x04, 11] ++ tlv 0x13 u := rfl
    rw [readName, value_tlv _ (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [value_one _ (by omega)]
    simp only [Option.bind_some]
    rw [e₀, after_tlv (v := [0x55, 0x04, 11]) _ (by decide)]
    simp only [Option.bind_some]
    rw [value_one _ (by omega)]
    rfl
theorem formed_no_unit {Q : Type} {anchors : Q → Anchor → Prop} {serial x f m} (h : Forms anchors serial x f m) : ¬ Units m := by
  rintro ⟨M, v, rfl, r, u, hu, e⟩
  have s : readForm (formatted [] M) = some v :=
    (dif_neg fun ⟨_, e⟩ => absurd (same_context (by decide) (by decide) e) (by decide)).trans ((readMessage_formatted M).trans r)
  obtain rfl := Option.some.inj (s.symm.trans (formed h).2)
  have l : (unhex u).length = 64 := by rw [← e]; simp [view]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl <;> exact absurd l (by decide)
theorem besides : Beside := by
  refine ⟨fun u hu root serial list pk τ l M hM => ⟨M, _, rfl, units_in ?_ root serial list pk τ l M hM, u, hu, rfl⟩,
    fun P I n Z₀ root holds anchors serial nd => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> decide
  intro Y
  have o := ok P I n Z₀ root holds anchors serial nd
  have k : Y.Ok := ⟨fun x f m h => (if_neg (formed_no_unit h)).trans (o.parses x f m h), fun m h => by
    by_cases c : Units m
    exacts [if_pos c, (if_neg c).trans (o.reserved m (h.resolve_right c))], o.plain, o.views⟩
  exact ⟨k, fun A => (composes _ k A).trans (add_le_add_right (forge_le P I _) _)⟩
end NilasRoot.X509

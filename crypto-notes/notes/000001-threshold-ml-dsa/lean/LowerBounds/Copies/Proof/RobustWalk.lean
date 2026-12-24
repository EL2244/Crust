import LowerBounds.Copies.Statement.Robust
/-! # The walk that keeps long sessions waiting

Each radix has a pool of parties, and the scheduler counts in mixed radix, holding one party of each pool. Inside a block
of stages with one top digit, a session that opened in an earlier block ends at most one round. -/
noncomputable section
namespace LowerBounds.Copies
open Classical Finset
variable {P : Type} [DecidableEq P] {R : ℕ} {L H : Finset P} {s : ℕ × Finset P}

theorem stage_of_mem {p : P} (hL : p ∈ L) (hH : p ∈ H) : ((stage R L H s).1 = s.1 ∧ (p ∈ s.2 → p ∈ (stage R L H s).2)) ∨
    ((stage R L H s).1 = s.1 + 1 ∧ p ∈ (stage R L H s).2 ∧ p ∉ s.2) := by
  unfold stage
  split_ifs with h1 h2
  · exact Or.inl ⟨rfl, fun h => mem_inter.2 ⟨h, hH⟩⟩
  · exact Or.inr ⟨rfl, mem_inter.2 ⟨hL, hH⟩, fun h => h1 ⟨p, mem_inter.2 ⟨h, hH⟩⟩⟩
  · exact absurd ⟨p, mem_inter.2 ⟨hL, hH⟩⟩ h2

theorem session_shift (G : ℕ → Finset P) (c i : ℕ) : ∀ n, session R L G (c + i) n = session R L (fun t => G (c + t)) i n
  | 0 => rfl
  | n + 1 => by simp only [session, session_shift G c i n, add_assoc]

/-- A walk of `M` stages on the parties `A ∪ B`, from `A`, in which a session on the parties not held ends fewer than `D` rounds. -/
structure Walk (R M D : ℕ) (A B : Finset P) (H : ℕ → Finset P) : Prop where
  start : H 0 = A
  card : ∀ j, #(H j) = #A
  sub : ∀ j, H j ⊆ A ∪ B
  slow : ∀ (L : Finset P) (G : ℕ → Finset P) i n, (A ∪ B) \ H i ⊆ L → (∀ j < M, H j ⊆ G j) → i + n < M → 0 < n →
    (session R L G (i + 1) n).1 < D

theorem Walk.nil (A B : Finset P) : Walk R 1 0 A B fun _ => A :=
  ⟨rfl, fun _ => rfl, fun _ => subset_union_left, fun _ _ _ _ _ _ _ _ => by omega⟩

theorem Walk.level {M D r : ℕ} {A B T : Finset P} {H : ℕ → Finset P} {x : P} (hx : x ∈ A) (hT : T ⊆ B) (hr : #T + 1 = r)
    (hd : Disjoint A B) (hM : 0 < M) (w : Walk R M D (A.erase x) (B \ T) H) :
    ∃ (p : ℕ → P) (H' : ℕ → Finset P), (∀ k, p k ∈ insert x T) ∧ (∀ j, p (j / M) ∈ H' j) ∧
      Walk R (r * M) (r - 1 + D) A B H' := by
  let l := x :: T.toList
  have hl : l.Nodup := List.nodup_cons.2 ⟨fun h => disjoint_left.1 hd hx (hT (mem_toList.1 h)), T.nodup_toList⟩
  have hlen : l.length = r := by simp [l, hr]
  let p : ℕ → P := fun k => l.getD k x
  have hp : ∀ k, p k ∈ insert x T := fun k => by
    by_cases hk : k < l.length
    · have : p k ∈ l := by simp only [p, List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
      simpa [l] using this
    · rw [show p k = x from List.getD_eq_default _ _ (not_lt.1 hk)]; exact mem_insert_self _ _
  have hinj : ∀ a < r, ∀ b < r, p a = p b → a = b := fun a ha b hb h => by
    simp only [p, List.getD_eq_getElem _ _ (hlen ▸ ha), List.getD_eq_getElem _ _ (hlen ▸ hb)] at h
    exact (hl.getElem_inj_iff).1 h
  have hout : ∀ k j, p k ∉ H j := fun k j h => by
    rcases mem_union.1 (w.sub j h) with h1 | h1 <;> rcases mem_insert.1 (hp k) with h2 | h2
    · exact (mem_erase.1 h1).1 h2
    · exact disjoint_left.1 hd (mem_erase.1 h1).2 (hT h2)
    · exact disjoint_left.1 hd hx (h2 ▸ (mem_sdiff.1 h1).1)
    · exact (mem_sdiff.1 h1).2 h2
  have hin : ∀ k, p k ∈ A ∪ B := fun k => by
    rcases mem_insert.1 (hp k) with h | h
    · exact mem_union_left _ (h ▸ hx)
    · exact mem_union_right _ (hT h)
  have hlow : A.erase x ∪ B \ T ⊆ A ∪ B := union_subset_union (erase_subset _ _) sdiff_subset
  refine ⟨p, fun j => insert (p (j / M)) (H (j % M)), hp, fun j => mem_insert_self _ _, ?_, fun j => ?_,
    fun j => insert_subset (hin _) ((w.sub _).trans hlow), fun L G i n hL hG hn h0 => ?_⟩
  · simp [p, l, w.start, insert_erase hx]
  · rw [card_insert_of_notMem (hout _ _), w.card, card_erase_add_one hx]
  have key : ∀ n, i + n < r * M → 0 < n → (session R L G (i + 1) n).1 + 1 ≤ D + ((i + n) / M - i / M) ∧
      (i / M < (i + n) / M → (session R L G (i + 1) n).1 + 1 = D + ((i + n) / M - i / M) →
        p ((i + n) / M) ∈ (session R L G (i + 1) n).2) := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro hn _
      have hmono : (i + n) / M ≤ (i + (n + 1)) / M := Nat.div_le_div_right (by omega)
      have hge : i / M ≤ (i + n) / M := Nat.div_le_div_right (by omega)
      have hb : (i + (n + 1)) / M < r := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      rcases (hge.trans hmono).eq_or_lt with he | hlt
      · refine ⟨?_, by omega⟩
        have e := Nat.div_add_mod i M
        have e' := Nat.div_add_mod (i + (n + 1)) M
        have hm := Nat.mod_lt (i + (n + 1)) hM
        rw [← he] at e'
        have := w.slow L (fun t => G (M * (i / M) + t)) (i % M) (n + 1) (fun y hy => hL (mem_sdiff.2
          ⟨hlow (mem_sdiff.1 hy).1, fun h => ?_⟩)) (fun j hj y hy => hG _ ?_ (mem_insert_of_mem ?_)) (by omega) (by omega)
        · rw [← session_shift, ← add_assoc, e] at this; omega
        · rcases mem_insert.1 h with rfl | h
          · rcases mem_union.1 (mem_sdiff.1 hy).1 with h1 | h1 <;> rcases mem_insert.1 (hp (i / M)) with h2 | h2
            · exact (mem_erase.1 h1).1 h2
            · exact disjoint_left.1 hd (mem_erase.1 h1).2 (hT h2)
            · exact disjoint_left.1 hd hx (h2 ▸ (mem_sdiff.1 h1).1)
            · exact (mem_sdiff.1 h1).2 h2
          · exact (mem_sdiff.1 hy).2 h
        · have : M * (i / M + 1) ≤ M * r := Nat.mul_le_mul_left _ (by omega)
          rw [mul_comm r]; rw [mul_add] at this; omega
        · rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      · have hpL : p ((i + (n + 1)) / M) ∈ L := hL (mem_sdiff.2 ⟨hin _, fun h => by
          rcases mem_insert.1 h with h | h
          · have := hinj _ hb _ (by omega) h; omega
          · exact hout _ _ h⟩)
        have hpG : p ((i + (n + 1)) / M) ∈ G (i + 1 + n) := by
          rw [show i + 1 + n = i + (n + 1) by omega]; exact hG _ hn (mem_insert_self _ _)
        have st := stage_of_mem (R := R) (s := session R L G (i + 1) n) hpL hpG
        rw [session]
        rcases Nat.eq_zero_or_pos n with rfl | hn0
        · simp only [session] at st ⊢
          rcases st with ⟨h1, h2⟩ | ⟨_, _, h3⟩
          · exact ⟨by omega, fun _ _ => h2 hpL⟩
          · exact absurd hpL h3
        · obtain ⟨i1, i2⟩ := ih (by omega) hn0
          rcases hmono.eq_or_lt with he | hlt'
          · rw [← he] at st hlt ⊢
            rcases st with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
            · exact ⟨by omega, fun a b => h2 (i2 a (by omega))⟩
            · have : ¬ (session R L G (i + 1) n).1 + 1 = D + ((i + n) / M - i / M) := fun h => h3 (i2 hlt h)
              exact ⟨by omega, fun _ _ => h2⟩
          · rcases st with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
            · exact ⟨by omega, fun _ b => by omega⟩
            · exact ⟨by omega, fun _ _ => h2⟩
  have h1 := (key n hn h0).1
  have hb : (i + n) / M < r := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have := Nat.sub_le ((i + n) / M) (i / M)
  omega

theorem exists_walk (R : ℕ) : ∀ (rs : List ℕ) (A B : Finset P), (∀ x ∈ rs, 2 ≤ x) → Disjoint A B → rs.length ≤ #A →
    (rs.map (· - 1)).sum ≤ #B → ∃ H, Walk R rs.prod (rs.map (· - 1)).sum A B H
  | [], A, B, _, _, _, _ => ⟨_, Walk.nil A B⟩
  | r :: rs, A, B, h2, hd, hA, hB => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.forall_mem_cons] at *
    obtain ⟨x, hx⟩ : A.Nonempty := card_pos.1 (by omega)
    obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (s := B) (n := r - 1) (by omega)
    obtain ⟨H, w⟩ := exists_walk R rs (A.erase x) (B \ T) h2.2 (hd.mono (erase_subset _ _) sdiff_subset)
      (by rw [card_erase_of_mem hx]; omega) (by rw [card_sdiff_of_subset hT]; omega)
    obtain ⟨_, H', -, -, w'⟩ := w.level hx hT (r := r) (by omega) hd
      (List.prod_pos fun y hy => by have := h2.2 y hy; omega)
    exact ⟨H', w'⟩

theorem owes_sub (G : ℕ → Finset P) (i n : ℕ) : (session R L G i (n + 1)).2 ⊆ G (i + n) := by
  rw [session, stage]; split_ifs <;> simp

/-- While no session has ended, a held party owes an answer, so each list after the first holds all parties that were
not held. -/
theorem list_forced {N f M : ℕ} {rule} (h : Opens N f R rule) {H : ℕ → Finset (Fin N)} (hc : ∀ j, #(H j) = f)
    (h0 : H 0 ⊆ listOf rule H 0) (live : ∀ i < M, (∀ k, k + 1 < i → (H k)ᶜ ⊆ listOf rule H (k + 1)) →
      ∀ k < i, (session R (listOf rule H k) H k (i - k)).1 < R) :
    ∀ i, i + 1 < M → (∀ x ∈ H i, ∃ k ≤ i, x ∈ (session R (listOf rule H k) H k (i + 1 - k)).2) ∧
      ∀ k ≤ i, (H k)ᶜ ⊆ listOf rule H (k + 1) := by
  have step : ∀ i, i + 1 < M → (∀ k < i, (H k)ᶜ ⊆ listOf rule H (k + 1)) →
      (∀ x ∈ H i, ∃ k ≤ i, x ∈ (session R (listOf rule H k) H k (i + 1 - k)).2) →
      (H i)ᶜ ⊆ listOf rule H (i + 1) := fun i hM prev hi => by
    obtain ⟨h1, h2⟩ := h H (fun j => (hc j).le) (i + 1)
    refine (eq_of_subset_of_card_le (fun x hx => mem_compl.2 fun hx' => ?_) (by simpa [card_compl, hc] using h1)).ge
    obtain ⟨k, hk, hm⟩ := hi x hx'
    exact disjoint_left.1 (h2 k (by omega) (live (i + 1) hM (fun j hj => prev j (by omega)) k (by omega))) hx hm
  have keep : ∀ {L : Finset (Fin N)} {s : ℕ × Finset (Fin N)} {x} {G : Finset (Fin N)}, x ∈ s.2 → x ∈ G →
      x ∈ (stage R L G s).2 := fun h1 h2 => by
    rw [stage, if_pos ⟨_, mem_inter.2 ⟨h1, h2⟩⟩]; exact mem_inter.2 ⟨h1, h2⟩
  intro i
  induction i with
  | zero =>
    intro hM
    have : ∀ x ∈ H 0, ∃ k ≤ 0, x ∈ (session R (listOf rule H k) H k (0 + 1 - k)).2 :=
      fun x hx => ⟨0, le_rfl, keep (h0 hx) hx⟩
    exact ⟨this, fun k hk => Nat.le_zero.1 hk ▸ step 0 hM (fun j hj => absurd hj (by omega)) this⟩
  | succ i ih =>
    intro hM
    have ih := ih (by omega)
    have : ∀ x ∈ H (i + 1), ∃ k ≤ i + 1, x ∈ (session R (listOf rule H k) H k (i + 1 + 1 - k)).2 := fun x hx => by
      by_cases hx' : x ∈ H i
      · obtain ⟨k, hk, hm⟩ := ih.1 x hx'
        refine ⟨k, by omega, ?_⟩
        rw [show i + 1 + 1 - k = i + 1 - k + 1 by omega, session]
        exact keep hm (by rwa [show k + (i + 1 - k) = i + 1 by omega])
      · refine ⟨i + 1, le_rfl, ?_⟩
        rw [show i + 1 + 1 - (i + 1) = 0 + 1 by omega]
        exact keep (ih.2 i le_rfl (mem_compl.2 hx')) hx
    refine ⟨this, fun k hk => ?_⟩
    rcases hk.eq_or_lt with rfl | hk
    · exact step _ hM (fun j hj => ih.2 j (by omega)) this
    · exact ih.2 k (by omega)
end LowerBounds.Copies

import Proof.Verus.ArmKeccak

/-! # The statements of the aarch64 products give the Verus contracts -/

namespace FrodoAsm.Arm

open Verus Spec.Arm

variable {mc : List (BitVec 8)}

theorem len_view (x : Slice) (m m' : Memory) : Seq.len (u8.view x m') = Seq.len (u8.view x m) :=
  (u8.length_view x m').trans (u8.length_view x m).symm

theorem operand_iff [Unspecified] (layout : Verus.Layout) {n : Nat} (hn : valid_n n)
    {g : List (BitVec 8)} (hg : g.length = 16 * n) {tab : BitVec 64} {m : Memory} :
    holds_operand layout (u8.view ⟨tab, 32 * n + 256⟩ m) g n ↔
      Frodo.holds_operand layout.spec (u8.view ⟨tab, 32 * n + 256⟩ m) g n :=
  holds_operand_iff layout (by omega) (u8.length_view _ _) hg

theorem terms_iff [Unspecified] (layout : Verus.Layout) (by_column : Bool) {n : Nat}
    (hn : valid_n n) {tab rk : BitVec 64} {m m' : Memory} :
    holds_terms layout (u8.view ⟨tab, 32 * n + 256⟩ m') (u8.view ⟨rk, 176⟩ m) by_column n ↔
      Frodo.holds_terms layout.spec (u8.view ⟨tab, 32 * n + 256⟩ m') (u8.view ⟨rk, 176⟩ m)
        by_column n :=
  holds_terms_iff layout by_column (by omega) (by omega) (u8.length_view _ _) (u8.length_view _ _)

theorem suits_of [Unspecified] (layout : Verus.Layout) {g : List (BitVec 8)} {n : Nat}
    (hg : g.length = 16 * n) (h : all_small g) : suits layout.spec g n := by
  cases layout
  · trivial
  · exact ⟨hg, (all_small_iff _).mp h⟩

variable (layout : Verus.Layout)

theorem prep_meets (h : prep_correct mc layout.spec) (safe : prep_safe mc) :
    prepare_contract mc layout := by
  intro _ ⟨tab, tlen⟩ ⟨s, slen⟩ rk n by_column pc sp ra mem ws hr
  obtain ⟨hn, h1, h2, h3⟩ := hr.1
  simp only [Seq.len, u8.length_view] at h1 h2
  obtain rfl : tlen = 32 * n.toNat + 256 := by omega
  obtain rfl : slen = 16 * n.toNat := by omega
  have hs := separate_of_ready hr (List.sublist_append_left _ _) (List.subset_append_left _ _)
  have h' := h tab s rk n.toNat by_column (u8.view ⟨s, 16 * n.toNat⟩ mem) (u8.view ⟨rk, 176⟩ mem)
    pc sp ra hn hs
  have safe' := safe.choose_spec tab s rk (if by_column then 1#64 <<< 16 else 1#64) n.toNat
    pc sp ra hn hs
  rw [ofNat_toNat] at h' safe'
  exact ⟨call_correct_mono h' (List.subset_append_left _ _)
      (fun _ hm => by subst hm; exact ⟨rfl, rfl, (all_small_iff _).mp h3⟩)
      fun _ m ⟨b, c⟩ => ⟨len_view _ _ _, (operand_iff layout hn (u8.length_view _ _)).mpr b,
        (terms_iff layout _ hn).mpr c⟩,
    call_safe_exists safe' (List.subset_append_left _ _) (by among [ws, prepare])⟩

theorem sa_tile_meets (h : sa_tile_correct mc layout.spec) (safe : sa_tile_safe mc layout.spec) :
    sa_tile_contract mc layout := by
  intro _ ⟨out, olen⟩ ⟨tab, tlen⟩ rk n first ⟨st, plen⟩ g rc pc sp ra mem ws hr
  obtain ⟨hn, h1, h2, h3, hop, hte, h4, h5, h6, h7⟩ := hr.1
  simp only [Seq.len, u8.length_view, u64.length_view] at h1 h2 h4 h7
  obtain rfl : tlen = 32 * n.toNat + 256 := by omega
  obtain rfl : olen = 128 := h4
  have hg : g.length = 16 * n.toNat := by omega
  obtain ⟨p, rfl⟩ : ∃ p, plen = 25 * p := ⟨plen / 25, by omega⟩
  have hp : 8 * (25 * p) = 200 * p := by omega
  have hq : 25 * p / 25 = p := by omega
  rw [operand_iff _ hn hg] at hop
  rw [terms_iff _ _ hn] at hte
  have ht := table_of_ready hr List.mem_cons_self length_round_constants
  have hw : ws = sa_tile_writes .Dot out tab st sp n.toNat p := by
    among [ws, sa_tile, hp, sa_tile_writes]
  have hd : separate convention mc pc sp [(rk, 176), (rc, 192)] ws :=
    separate_of_ready hr (.refl _) (by among [sa_tile])
  have hsub : sa_tile_writes layout.spec out tab st sp n.toNat p ⊆ ws := by
    cases layout <;> simp [hw, sa_tile_writes, Layout.spec]
  have hs : separate convention mc pc sp (sa_tile_reads layout.spec tab rk rc n.toNat)
      (sa_tile_writes layout.spec out tab st sp n.toNat p) := by
    rw [hw] at hd
    cases layout
    · simp only [separate, sa_tile_reads, sa_tile_writes, Layout.spec, List.pairwise_cons,
        List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, List.Pairwise.nil,
        and_true] at hd ⊢
      simp only [hd, no_overlap_symm hd.1.1.1, and_self]
    · exact hd
  have h' := h out tab rk st rc n.toNat first.toNat p g (u8.view ⟨rk, 176⟩ mem)
    (u64.view ⟨st, 25 * p⟩ mem) pc sp ra ⟨hn, by omega, h5, h6⟩ hs
  have safe' := safe.choose_spec out tab rk st rc n.toNat first.toNat p pc sp ra
    ⟨hn, by omega, h5, h6⟩ hs
  simp only [ofNat_toNat] at h' safe'
  simp only [hq]
  exact ⟨call_correct_mono h' hsub
      (fun _ hm => by subst hm; exact ⟨rfl, rfl, ht.1, suits_of layout hg h3, hop, hte⟩)
      fun _ m ⟨b, c, d, e⟩ => ⟨u8.length_view _ _, len_view _ _ _,
        (operand_iff layout hn hg).mpr b, (terms_iff layout _ hn).mpr c,
        (is_sa_tile_iff rfl hg (u8.length_view _ _) fun i t _ _ =>
          aes_entry_eq (u8.length_view _ _) rfl (by omega) (by omega) (by omega)).mpr d,
        e.1, (permuted_iff _ _).mpr e⟩,
    call_safe_exists safe' hsub (by
      cases layout <;> among [hw, sa_tile, sa_tile_reads, sa_tile_writes, Layout.spec])⟩

theorem as_tile_meets (h : as_tile_correct mc layout.spec (tile_rows layout))
    (safe : as_tile_safe mc (tile_rows layout)) : as_tile_contract mc layout := by
  intro _ ⟨out, olen⟩ ⟨tab, tlen⟩ rk n first ⟨st, plen⟩ g rc pc sp ra mem ws hr
  obtain ⟨hn, h1, h2, h3, hop, hte, h4, h5, h7⟩ := hr.1
  simp only [Seq.len, u8.length_view, u64.length_view] at h1 h2 h4 h5 h7
  obtain rfl : tlen = 32 * n.toNat + 256 := by omega
  obtain rfl : olen = 16 * tile_rows layout := by omega
  have hg : g.length = 16 * n.toNat := by omega
  obtain ⟨p, rfl⟩ : ∃ p, plen = 25 * p := ⟨plen / 25, by omega⟩
  have hp : 8 * (25 * p) = 200 * p := by omega
  have hq : 25 * p / 25 = p := by omega
  have hc : 4 * p ≤ tile_rows layout ∧ tile_rows layout ≤ 8 := by
    cases layout <;> simp only [tile_rows, reduceCtorEq, and_false, and_true, or_false,
      ↓reduceIte] at h7 ⊢ <;> omega
  rw [operand_iff _ hn hg] at hop
  rw [terms_iff _ _ hn] at hte
  have ht := table_of_ready hr List.mem_cons_self length_round_constants
  have hw : ws = [(out, 16 * tile_rows layout), (st, 200 * p), (sp - 464#64, 464)] := by
    among [ws, as_tile, hp]
  have hs := separate_of_ready (ro := [(tab, 32 * n.toNat + 256), (rk, 176), (rc, 192)]) hr (.refl _)
    (by among [as_tile])
  rw [hw] at hs
  have h' := h out tab rk st rc n.toNat first.toNat p g (u8.view ⟨rk, 176⟩ mem)
    (u64.view ⟨st, 25 * p⟩ mem) pc sp ra ⟨hn, hc.1, by omega⟩ hs
  have safe' := safe.choose_spec out tab rk st rc n.toNat first.toNat p pc sp ra
    ⟨hn, hc.1, by omega⟩ hs
  simp only [ofNat_toNat] at h' safe'
  simp only [hq]
  exact ⟨call_correct_mono h' (hw ▸ fun _ h => h)
      (fun _ hm => by subst hm; exact ⟨rfl, rfl, ht.1, suits_of layout hg h3, hop, hte⟩)
      fun _ m ⟨d, e⟩ => ⟨len_view _ _ _,
        (is_as_iff (count := tile_rows layout) rfl hg (u8.length_view _ _) fun r j _ _ =>
          aes_entry_eq (u8.length_view _ _) (by omega) rfl (by omega) (by omega)).mpr d,
        e.1, (permuted_iff _ _).mpr e⟩,
    call_safe_exists safe' (hw ▸ fun _ h => h) (by among [hw, as_tile])⟩

theorem rows_as_meets {k : Nat} (h : rows_as_correct mc layout.spec k) (safe : rows_as_safe mc k) :
    table_rows_as_contract mc layout k := by
  intro _ ⟨out, olen⟩ ⟨rows, rlen⟩ stride ⟨tab, tlen⟩ n g pc sp ra mem ws hr
  obtain ⟨hn, h1, h2, h3, hop, h4, ⟨h5, h6⟩, h7⟩ := hr.1
  simp only [Seq.len, u8.length_view] at h1 h2 h4 h7
  obtain rfl : tlen = 32 * n.toNat + 256 := by omega
  obtain rfl : olen = 64 := h4
  obtain rfl : rlen = 4 * stride.toNat := by omega
  have hg : g.length = 16 * n.toNat := by omega
  rw [operand_iff _ hn hg] at hop
  have hw : ((out, 64) :: frame sp k).Sublist ws := by
    unfold frame
    split <;> among [ws, table_rows_as]
  have hs := separate_of_ready hr hw (List.subset_append_left _ _)
  have h' := h out rows tab stride.toNat n.toNat (u8.view ⟨rows, 4 * stride.toNat⟩ mem) g
    pc sp ra ⟨hn, by omega, h6⟩ hs
  have safe' := safe.choose_spec out rows tab stride.toNat n.toNat pc sp ra ⟨hn, by omega, h6⟩ hs
  simp only [ofNat_toNat] at h' safe'
  refine ⟨call_correct_mono h' hw.subset
      (fun _ hm => by subst hm; exact ⟨rfl, suits_of layout hg h3, hop⟩)
      fun _ m d => ⟨u8.length_view _ _,
        (is_as_iff (count := 4) (first := 0) rfl hg (u8.length_view _ _) fun r j hr hj =>
          stored_eq (count := 4) (by omega) (u8.length_view _ _) (by omega) rfl (by omega) hj).mpr d⟩,
    call_safe_exists safe' hw.subset (List.cons_subset.2 ⟨?_, List.cons_subset.2 ⟨?_, ?_⟩⟩)⟩
  · among [table_rows_as]
  · among [table_rows_as]
  · exact fun _ h => List.mem_append_left _ (List.mem_append_left _ (hw.subset h))

theorem rows_sa_meets (h : rows_sa_correct mc layout.spec) (safe : rows_sa_safe mc) :
    table_rows_sa_contract mc layout := by
  intro _ ⟨out, olen⟩ ⟨rows, rlen⟩ stride ⟨tab, tlen⟩ first n count g pc sp ra mem ws hr
  obtain ⟨hn, h1, h2, h3, hop, h4, h5, h6, ⟨h7, h8⟩, h9, ⟨ha, hb⟩, hc⟩ := hr.1
  simp only [Seq.len, u8.length_view, ← Int.natCast_mul, Int.natCast_inj] at h1 h2 h4 hc
  obtain rfl : tlen = 32 * n.toNat + 256 := by omega
  obtain rfl : olen = 16 * n.toNat := by omega
  obtain rfl : rlen = count.toNat * stride.toNat := hc
  have hg : g.length = 16 * n.toNat := by omega
  have h32 : BitVec.ofNat 64 (32 * first.toNat) = 32 * first := by
    rw [BitVec.ofNat_mul, ofNat_toNat]; rfl
  rw [operand_iff _ hn hg] at hop
  have hs := separate_of_ready hr (List.sublist_append_left _ _) (List.subset_append_left _ _)
  have hk : rows_sa_counts stride.toNat first.toNat n.toNat count.toNat :=
    ⟨hn, h5, h6, h7, h8, by omega, by omega, hb⟩
  have h' := h out rows tab _ _ _ _ (u8.view ⟨out, 16 * n.toNat⟩ mem)
    (u8.view ⟨rows, count.toNat * stride.toNat⟩ mem) g pc sp ra hk hs
  have safe' := safe.choose_spec out rows tab _ _ _ _ pc sp ra hk hs
  simp only [ofNat_toNat, h32] at h' safe'
  exact ⟨call_correct_mono h' (List.subset_append_left _ _)
      (fun _ hm => by subst hm; exact ⟨rfl, rfl, suits_of layout hg h3, hop⟩)
      fun _ m d => ⟨len_view _ _ _,
        (adds_rows_iff true (by omega) rfl (by omega) hg (u8.length_view _ _) (u8.length_view _ _)
          fun r j hr hj => stored_eq (by omega) (u8.length_view _ _) rfl rfl hr hj).mpr d⟩,
    call_safe_exists safe' (List.subset_append_left _ _) (by among [ws, table_rows_sa])⟩

end FrodoAsm.Arm

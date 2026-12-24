import Spec.X86Statements
import Proof.Verus.Keccak
import Proof.Verus.Products

/-! # The x86-64 statements give the Verus contracts -/

namespace FrodoAsm.X86

open Keccak Verus Spec.X86

variable {mc : List (BitVec 8)} {Left : (Isa.Core.Loc → BitVec 64) → Prop}

theorem length_sponge2_table : sponge2_table.length = 136 := by simp [sponge2_table]

theorem length_keccak_pair_counts : keccak_pair_counts.length = 80 := by simp [keccak_pair_counts]

theorem or_shiftLeft {x y : BitVec 64} {k : Nat} (hx : x.toNat < 2 ^ k)
    (h : x.toNat + 2 ^ k * y.toNat < 2 ^ 64) :
    (x ||| y <<< k).toNat = x.toNat + 2 ^ k * y.toNat := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm,
    Nat.mod_eq_of_lt (by omega), Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hx, Nat.add_comm]

/-- The regions that a call may load from are among those of the contract. -/
local macro "among" ws:ident c:ident : tactic =>
  `(tactic| simp [$ws:ident, $c:ident, u8.region, u64.region, length_round_constants,
    length_sponge2_table, length_keccak_pair_counts])

theorem sample_meets (h : sample_correct mc) (safe : sample_safe mc) : sample_contract mc := by
  intro _ ⟨x, len⟩ table pc sp ra mem ws hr
  obtain ⟨⟨h0, _⟩, h1, h2⟩ := hr.1
  simp only [Seq.len, u8.length_view] at h0 h1
  have ht := u8.length_view ⟨table, 24⟩ mem
  have hs := separate_of_ready hr (List.sublist_append_left _ _) (List.subset_append_left _ _)
  refine ⟨call_correct_mono (h x table len (u8.view ⟨x, len⟩ mem) (u8.view ⟨table, 24⟩ mem) pc sp ra
      ⟨h0, h1⟩ hs) (List.subset_append_left _ _) ?_ ?_,
    call_safe_exists (safe.choose_spec x table len pc sp ra _ ⟨h0, h1⟩ hs rfl)
      (List.subset_append_left _ _) (by among ws sample)⟩
  · rintro _ rfl
    refine ⟨rfl, rfl, fun i hi => ?_⟩
    rw [← word_eq _ rfl (by rw [ht]; show _ ≤ 24; omega)]
    exact h2 i (by omega)
  · exact fun _ m hp => ⟨by simp only [Seq.len, u8.length_view], (samples_iff ht _ _).2 hp⟩

/-- The common part of `aes_as` and `aes_sa`, whose contracts differ in the product `Q` alone. -/
theorem aes_meets [Unspecified] {product} (h : aes_correct mc product Left) (safe : aes_safe mc)
    (form : AesForm)
    {out s stream scratch : Slice} {rk n blocks rate : usize} {c : Contract}
    (Q : List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → Prop)
    (hQ : ∀ K S O, Frodo.valid_n n.toNat → K.length = 176 → S.length = 16 * n.toNat →
      O.length = 16 * n.toNat → product n.toNat K S O → Q K S O)
    (hreads : c.reads = [u8.region s, u8.region ⟨rk, 176⟩])
    (hwrites : c.writes = [u8.region out, u8.region stream, u8.region scratch])
    (hreq : ∀ m, c.requires m → aes_as.requires form (u8.view out m) (u8.view s m)
      (u8.view ⟨rk, 176⟩ m) (u8.view stream m) (u8.view scratch m) n blocks rate)
    (hens : ∀ m m', Q (u8.view ⟨rk, 176⟩ m) (u8.view s m) (u8.view out m') →
      u8.view stream m' = squeezed (Verus.lanes (u8.view scratch m)) rate.toNat stream.len →
      c.ensures m m') :
    meets mc 144 [] c
      [out.ptr, s.ptr, rk, stream.ptr, scratch.ptr, n ||| blocks <<< 16 ||| rate <<< 32] := by
  intro pc sp ra mem ws hr
  obtain ⟨out, lo⟩ := out
  obtain ⟨s, ls⟩ := s
  obtain ⟨stream, lx⟩ := stream
  obtain ⟨scratch, lt⟩ := scratch
  obtain ⟨hn, ho, hs, ht, hrate, hb, hx⟩ := hreq mem hr.1
  simp only [Seq.len, u8.length_view] at ho hs ht hx
  obtain rfl : lo = 16 * n.toNat := by omega
  obtain rfl : ls = 16 * n.toNat := by omega
  obtain rfl : lt = 30976 + 16 * n.toNat := by omega
  obtain rfl : lx = blocks.toNat * rate.toNat := by exact_mod_cast hx
  have hb' : blocks.toNat ≤ 159 := by
    rw [riding_blocks] at hb; split at hb <;> (try split at hb) <;> omega
  have h1 := or_shiftLeft (x := n) (y := blocks) (k := 16) (by omega) (by omega)
  have h2 := or_shiftLeft (x := n ||| blocks <<< 16) (y := rate) (k := 32) (by omega) (by omega)
  have hws : ws = [(out, 16 * n.toNat), (stream, blocks.toNat * rate.toNat),
      (scratch, 30976 + 16 * n.toNat), (sp - 144#64, 144)] := by
    simp only [ws, hwrites]; rfl
  have hs : separate convention mc pc sp [(s, 16 * n.toNat), (rk, 176)] _ :=
    separate_of_ready hr (by rw [hws]; exact .refl _)
      (by rw [hreads]; exact List.subset_append_left _ _)
  have h' := h out s rk stream scratch n.toNat blocks.toNat rate.toNat
    (u8.view ⟨s, 16 * n.toNat⟩ mem) (u8.view ⟨rk, 176⟩ mem)
    (u8.view ⟨scratch, 30976 + 16 * n.toNat⟩ mem) pc sp ra ⟨hn, hrate, hb⟩ hs
  rw [ofNat_eq (h1 ▸ h2), ← hws] at h'
  refine ⟨call_correct_mono h' (fun _ h => h) (fun _ hm => hm ▸ ⟨rfl, rfl, rfl⟩) fun _ m hp => ?_,
    call_safe_exists (safe.choose_spec out s rk stream scratch n.toNat blocks.toNat rate.toNat pc sp ra _
      ⟨hn, hrate, hb⟩ hs (by rw [ofNat_eq (h1 ▸ h2)])) (by rw [hws]; exact .refl _)
      (by among hws hreads)⟩
  refine hens mem m (hQ _ _ _ hn (u8.length_view _ _) (u8.length_view _ _) (u8.length_view _ _)
    hp.2.1) ?_
  rw [lanes_eq (by rw [u8.length_view]; show _ ≤ 30976 + _; omega),
    squeezed_eq (s := Frodo.lanes_of _) (length_lanes _) (by omega) (by omega)]
  exact hp.2.2

theorem aes_as_meets (form : AesForm) (h : aes_correct mc aes_as_product Left)
    (safe : aes_safe mc) : aes_as_contract mc form := by
  intro _ out st rk stream scratch n blocks rate
  refine aes_meets h safe form (fun K S O => is_as n.toNat (aes_matrix K) 0 n.toNat S O)
    (fun K S O hn hK hS hO hp => ?_) rfl rfl (fun _ h => h) fun m m' hq hx => ?_
  · refine (is_as_iff (first := 0) rfl hS hO fun r j hr hj => ?_).2 hp
    rcases hn with hn | hn | hn <;> exact aes_entry_eq hK (by omega) rfl (by omega) (by omega)
  · refine ⟨?_, ?_, hq, ?_, hx.trans ?_⟩ <;> simp only [Seq.len, u8.length_view]

theorem aes_sa_meets (form : AesForm) (h : aes_correct mc aes_sa_product Left)
    (safe : aes_safe mc) : aes_sa_contract mc form := by
  intro _ out s rk stream scratch n blocks rate
  refine aes_meets h safe form (fun K S O => is_sa false n.toNat (aes_matrix K) S O)
    (fun K S O hn hK hS hO hp => ?_) rfl rfl (fun _ h => h) fun m m' hq hx => ?_
  · rcases hn with hn | hn | hn <;>
      exact (is_sa_iff false (by omega) hS hO fun i j hi hj =>
        aes_entry_eq hK rfl rfl (by omega) (by omega)).2 hp
  · refine ⟨?_, ?_, hq, ?_, hx.trans ?_⟩ <;> simp only [Seq.len, u8.length_view]

theorem rows_as_meets (form : RowsForm) (h : rows_as_correct mc Left) (safe : rows_as_safe mc) :
    rows_as_contract mc form := by
  intro _ ⟨out, lo⟩ ⟨s, ls⟩ ⟨rows, lr⟩ n stride count pc sp ra mem ws hr
  obtain ⟨hn, hc, ho, hs, ⟨h2, h4⟩, hl⟩ := hr.1
  simp only [Seq.len, u8.length_view] at ho hs hl
  obtain rfl : lo = 16 * count.toNat := by omega
  obtain rfl : ls = 16 * n.toNat := by omega
  obtain rfl : lr = count.toNat * stride.toNat := by exact_mod_cast hl
  have hs := separate_of_ready hr (List.sublist_append_left _ _) (List.subset_append_left _ _)
  have h' := h out s rows n.toNat stride.toNat count.toNat (u8.view ⟨s, 16 * n.toNat⟩ mem)
    (u8.view ⟨rows, count.toNat * stride.toNat⟩ mem) pc sp ra ⟨hn, hc, by omega, h4⟩ hs
  simp only [ofNat_eq rfl] at h'
  refine ⟨call_correct_mono h' (List.subset_append_left _ _) (fun _ hm => hm ▸ ⟨rfl, rfl⟩)
      fun _ m hp => ⟨by simp only [Seq.len, u8.length_view], ?_⟩,
    call_safe_exists (safe.choose_spec out s rows n.toNat stride.toNat count.toNat pc sp ra _
      ⟨hn, hc, by omega, h4⟩ hs (by simp only [ofNat_eq rfl])) (List.subset_append_left _ _)
      (by among ws rows_as)⟩
  exact (is_as_iff (first := 0) rfl (u8.length_view _ _) (u8.length_view _ _) fun r j hr hj =>
    stored_eq (n := n.toNat) (by omega) (u8.length_view _ _) (by omega) rfl (by omega) hj).2 hp.2

theorem rows_sa_meets (form : RowsForm) (h : rows_sa_correct mc (rows_per_call form) Left)
    (safe : rows_sa_safe mc (rows_per_call form)) : rows_sa_contract mc form := by
  intro _ ⟨out, lo⟩ ⟨s, ls⟩ first ⟨rows, lr⟩ n stride pc sp ra mem ws hr
  obtain ⟨hn, ho, hs, hf, ⟨h2, h4⟩, hl⟩ := hr.1
  simp only [Seq.len, u8.length_view] at ho hs hl
  obtain rfl : lo = 16 * n.toNat := by omega
  obtain rfl : ls = 16 * n.toNat := by omega
  obtain rfl : lr = rows_per_call form * stride.toNat := by exact_mod_cast hl
  have hs := separate_of_ready hr (List.sublist_append_left _ _) (List.subset_append_left _ _)
  have h' := h out s rows first.toNat n.toNat stride.toNat (u8.view ⟨s, 16 * n.toNat⟩ mem)
    (u8.view ⟨rows, rows_per_call form * stride.toNat⟩ mem) (u8.view ⟨out, 16 * n.toNat⟩ mem)
    pc sp ra ⟨hn, by omega, by omega, h4⟩ hs
  simp only [BitVec.ofNat_mul, ofNat_eq rfl] at h'
  refine ⟨call_correct_mono h' (List.subset_append_left _ _) (fun _ hm => hm ▸ ⟨rfl, rfl, rfl⟩)
      fun _ m hp => ⟨by simp only [Seq.len, u8.length_view], ?_⟩,
    call_safe_exists (safe.choose_spec out s rows first.toNat n.toNat stride.toNat pc sp ra _
      ⟨hn, by omega, by omega, h4⟩ hs (by simp only [BitVec.ofNat_mul, ofNat_eq rfl]; rfl))
      (List.subset_append_left _ _) (by among ws rows_sa)⟩
  exact (adds_rows_iff false (by omega) rfl (by omega) (u8.length_view _ _) (u8.length_view _ _)
    (u8.length_view _ _) fun r j hr hj =>
      stored_eq (n := n.toNat) (by omega) (u8.length_view _ _) rfl rfl hr hj).2 hp.2

theorem shake_rows_meets (form : ShakeRows) {k : Nat}
    (h : shake_rows_correct mc (shake_lanes form) k Left)
    (safe : shake_rows_safe mc (shake_lanes form) k) : shake_rows_contract mc form k := by
  intro _ ⟨out, lo⟩ seed first blocks stride rc pc sp ra mem ws hr
  obtain ⟨⟨h1, h16⟩, ⟨h8, h4⟩, ho, hf⟩ := hr.1
  simp only [Seq.len, u8.length_view] at ho
  obtain rfl : lo = shake_lanes form * stride.toNat := by exact_mod_cast ho
  have ht := table_of_ready hr List.mem_cons_self length_round_constants
  have hs := separate_of_ready hr (.refl _)
    (List.cons_subset.2 ⟨List.mem_cons_self, one_subset ht.2⟩)
  have h' := h out seed rc first.toNat blocks.toNat stride.toNat (u8.view ⟨seed, 16⟩ mem)
    pc sp ra ⟨h1, h16, by omega, h4, by omega⟩ hs
  simp only [ofNat_eq rfl] at h'
  refine ⟨call_correct_mono h' (fun _ h => h) (fun _ hm => by subst hm; exact ⟨rfl, ht.1⟩)
      fun _ m hp => ⟨by simp only [Seq.len, u8.length_view], forall_range.2 fun r hr => ?_⟩,
    call_safe_exists (safe.choose_spec out seed rc first.toNat blocks.toNat stride.toNat pc sp ra _
      ⟨h1, h16, by omega, h4, by omega⟩ hs (by simp only [ofNat_eq rfl])) (.refl _)
      (by among ws shake_rows)⟩
  have hle : (r + 1) * stride.toNat ≤ shake_lanes form * stride.toNat := Nat.mul_le_mul_right _ hr
  rw [Nat.add_mul] at hle
  rw [subrange_eq _ (i := r * stride.toNat) (j := r * stride.toNat + 168 * blocks.toNat)
      (Int.natCast_mul _ _).symm (by rw [Int.natCast_add, Int.natCast_mul]; omega) (by omega)
      (by rw [u8.length_view]; show _ ≤ _ * _; omega),
    shake128_eq, row_input_eq _ (i := first.toNat + r) (by omega) (by omega),
    asNat_eq (n := 168 * blocks.toNat) (by omega)]
  exact hp.2 r hr

theorem sponge2_meets (h : sponge2_correct mc) (safe : sponge2_safe mc) : sponge2_contract mc := by
  intro _ st ⟨input, li⟩ ⟨out, lo⟩ blocks rin rout table pc sp ra mem ws hr
  obtain ⟨⟨h1, h2⟩, hi, ho, hli, hlo⟩ := hr.1
  simp only [Seq.len, u8.length_view] at hli hlo
  obtain rfl : li = blocks.toNat * rin.toNat := by exact_mod_cast hli
  obtain rfl : lo = blocks.toNat * rout.toNat := by exact_mod_cast hlo
  have ht := table_of_ready hr List.mem_cons_self length_sponge2_table
  have hs := separate_of_ready hr (List.sublist_append_left _ _)
    (List.cons_subset.2 ⟨ht.2, one_subset List.mem_cons_self⟩)
  have h' := h st table input out blocks.toNat rin.toNat rout.toNat (u64.view ⟨st, 50⟩ mem)
    (u8.view ⟨input, blocks.toNat * rin.toNat⟩ mem) pc sp ra ⟨h1, h2, hi, ho⟩ hs
  rw [ofNat_eq (or_shiftLeft (by omega) (by omega)), ofNat_eq rfl] at h'
  refine ⟨call_correct_mono h' (List.subset_append_left _ _)
      (fun _ hm => by subst hm; exact ⟨rfl, rfl, ht.1⟩) fun _ m hp => ?_,
    call_safe_exists (safe.choose_spec st table input out blocks.toNat rin.toNat rout.toNat pc sp ra _
      ⟨h1, h2, hi, ho⟩ hs (by rw [ofNat_eq (or_shiftLeft (by omega) (by omega)), ofNat_eq rfl]))
      (List.subset_append_left _ _) (by among ws sponge2)⟩
  have g0 (m) : group (u64.view ⟨st, 50⟩ m) 0 = Frodo.group (memory_words st 50 m) 0 :=
    group_eq _ rfl (by simp [u64.length_view])
  have g1 (m) : group (u64.view ⟨st, 50⟩ m) 1 = Frodo.group (memory_words st 50 m) 1 :=
    group_eq _ rfl (by simp [u64.length_view])
  have hl : ∀ u, u < 2 → (Frodo.group (memory_words st 50 mem) u).length = 25 :=
    fun u hu => Frodo.length_subrange (by rw [memory_words_length]; omega)
  refine ⟨by simp only [Seq.len, u8.length_view], fun h0 => ?_, fun h0 => ?_, ?_⟩
  · rw [g0, g0, absorb_blocks_eq (hl 0 (by omega))]
    exact hp.2.1 h0
  · rw [g1, squeezed_eq (hl 1 (by omega)) (by omega) (by omega), Seq.len, u8.length_view]
    exact hp.2.2.1 h0
  · rw [g1, g1, iter_p_eq (hl 1 (by omega))]
    exact hp.2.2.2

theorem permute_meets (h : keccak_correct mc) (safe : keccak_safe mc) : permute_contract mc 256 := by
  intro _ a rc pc sp ra mem ws hr
  have ht := table_of_ready hr List.mem_cons_self length_round_constants
  have hs := separate_of_ready hr (.refl _) (one_subset ht.2)
  exact ⟨call_correct_mono (h a rc (u64.view ⟨a, 25⟩ mem) pc sp ra hs)
      (fun _ h => h) (fun _ hm => by subst hm; exact ⟨rfl, ht.1⟩)
      fun _ m hp => hp.trans (keccak_p_eq (u64.length_view ⟨a, 25⟩ mem)).symm,
    call_safe_exists (safe.choose_spec a rc pc sp ra _ hs rfl) (.refl _) (by among ws kernel_permute)⟩

theorem permute_pair_meets (h : keccak_pair_correct mc) (safe : keccak_pair_safe mc) :
    permute_pair_contract mc := by
  intro _ a rc counts pc sp ra mem ws hr
  have ht := table_of_ready hr List.mem_cons_self length_round_constants
  have hc := table_of_ready hr (List.mem_cons_of_mem _ List.mem_cons_self) length_keccak_pair_counts
  have hs := separate_of_ready hr (.refl _) (List.cons_subset.2 ⟨ht.2, one_subset hc.2⟩)
  refine ⟨call_correct_mono (h a rc counts (u64.view ⟨a, 50⟩ mem) pc sp ra hs)
      (fun _ h => h) (fun _ hm => by subst hm; exact ⟨rfl, ht.1, hc.1⟩) fun _ m hp => ?_,
    call_safe_exists (safe.choose_spec a rc counts pc sp ra _ hs rfl) (.refl _)
      (by among ws kernel_permute_pair)⟩
  have hq := ((permuted_iff _ _).2 hp).2
  simp only [Seq.len, u64.length_view] at hq
  exact ⟨hq 0 (by omega), hq 1 (by omega)⟩

theorem permute_vector_meets (h : keccak_vector_correct mc) (safe : keccak_vector_safe mc) :
    permute_contract mc 0 := by
  intro _ a rc pc sp ra mem ws hr
  have ht := table_of_ready hr List.mem_cons_self length_round_constants
  have hs := separate_of_ready hr (List.sublist_append_left _ _) (List.nil_subset _)
  exact ⟨call_correct_mono (h a rc (u64.view ⟨a, 25⟩ mem) pc sp ra hs)
      (List.subset_append_left _ _) (fun _ hm => by subst hm; exact ⟨rfl, ht.1⟩)
      fun _ m hp => hp.2.trans (keccak_p_eq (u64.length_view ⟨a, 25⟩ mem)).symm,
    call_safe_exists (safe.choose_spec a rc pc sp ra _ hs rfl) (List.subset_append_left _ _)
      (by among ws kernel_permute)⟩

end FrodoAsm.X86

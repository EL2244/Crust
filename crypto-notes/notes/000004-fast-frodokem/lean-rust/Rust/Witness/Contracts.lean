import Rust.Proof.Steps
import Rust.Witness.Outputs

/-!
# The contracts can be met

For any choice of variants, addresses and random bytes, `ideal` has routines that meet `Contracts`.
-/

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem.Witness

open Classical in
/-- A value with `P`, if there is one. -/
noncomputable def pick {α : Type} (P : α → Prop) : Result α :=
  if h : ∃ x, P x then ok (Classical.choose h) else fail .panic

theorem pick_spec {α : Type} {P Q : α → Prop} (h : ∃ x, P x) (hq : ∀ x, P x → Q x) : WP.spec (pick P) Q := by
  rw [pick, dif_pos h, WP.spec_ok]; exact hq _ (Classical.choose_spec h)

theorem slice8 (s : Aeneas.Std.Slice U8) {l : Seq u8} (h : Seq.len l = Seq.len (by8 s.val)) :
    ∃ t : Aeneas.Std.Slice U8, l = by8 t.val :=
  ⟨.from (l.map (⟨·⟩)) (by simp only [len_by8] at h; simp only [List.length_map]; rw [show l.length = _ from h]; scalar_tac),
    by simp [by8, Function.comp_def]⟩

theorem slice64 (s : Aeneas.Std.Slice U64) {l : Seq u64} (h : Seq.len l = Seq.len (by64 s.val)) :
    ∃ t : Aeneas.Std.Slice U64, l = by64 t.val :=
  ⟨.from (l.map (⟨·⟩)) (by simp only [len_by64] at h; simp only [List.length_map]; rw [show l.length = _ from h]; scalar_tac),
    by simp [by64, Function.comp_def]⟩

theorem array64 (N : Usize) {l : Seq u64} (h : Seq.len l = N.val) : ∃ t : Aeneas.Std.Array U64 N, l = by64 t.val :=
  ⟨.from (l.map (⟨·⟩)) (by simpa [Seq.len] using h), by simp [by64, Function.comp_def]⟩

variable [Unspecified]

/-- Each routine returns values that meet its contract, if there are any. -/
@[reducible] noncomputable def ideal (form : fastfrodo.kernels.frodo.Form) (permutation : keccak.Keccak)
    (address : Aeneas.Std.Slice U8 → Usize) (read : Nat → Bool) (drawn : Nat → Nat → U8) : Outside where
  form := form
  permutation := permutation
  address := address
  read := read
  drawn := drawn
  sample x table := pick fun r =>
    sample.requires (by8 x.val) (by8 table.val) →
    sample.ensures (by8 x.val) (by8 table.val) (by8 r.val)
  aes_as form out st rk stream scratch n blocks rate := pick fun r =>
    aes_as.requires (vAesForm form) (by8 out.val) (by8 st.val) (by8 rk.val) (by8 stream.val)
      (by8 scratch.val) (usz n) (usz blocks) (usz rate) →
    aes_as.ensures (vAesForm form) (by8 out.val) (by8 st.val) (by8 rk.val) (by8 stream.val)
      (by8 scratch.val) (usz n) (usz blocks) (usz rate) (by8 r.1.val) (by8 r.2.1.val)
      (by8 r.2.2.val)
  aes_sa form out s rk stream scratch n blocks rate := pick fun r =>
    aes_sa.requires (vAesForm form) (by8 out.val) (by8 s.val) (by8 rk.val) (by8 stream.val)
      (by8 scratch.val) (usz n) (usz blocks) (usz rate) →
    aes_sa.ensures (vAesForm form) (by8 out.val) (by8 s.val) (by8 rk.val) (by8 stream.val)
      (by8 scratch.val) (usz n) (usz blocks) (usz rate) (by8 r.1.val) (by8 r.2.1.val)
      (by8 r.2.2.val)
  sponge2 _ states input out blocks rate_in rate_out := pick fun r =>
    sponge2.requires (by64 states.val) (by8 input.val) (by8 out.val) (usz blocks) (usz rate_in)
      (usz rate_out) →
    sponge2.ensures (by64 states.val) (by8 input.val) (by8 out.val) (usz blocks) (usz rate_in)
      (usz rate_out) (by64 r.1.val) (by8 r.2.val)
  shake_rows form out seed first blocks stride := pick fun r =>
    shake_rows.requires (vShakeRows form) (by8 out.val) (by8 seed.val) (usz first) (usz blocks)
      (usz stride) →
    shake_rows.ensures (vShakeRows form) (by8 out.val) (by8 seed.val) (usz first) (usz blocks)
      (usz stride) (by8 r.val)
  rows_as form out st rows n stride count := pick fun r =>
    rows_as.requires (vRowsForm form) (by8 out.val) (by8 st.val) (by8 rows.val) (usz n)
      (usz stride) (usz count) →
    rows_as.ensures (vRowsForm form) (by8 out.val) (by8 st.val) (by8 rows.val) (usz n)
      (usz stride) (usz count) (by8 r.val)
  rows_sa form out s first rows n stride := pick fun r =>
    rows_sa.requires (vRowsForm form) (by8 out.val) (by8 s.val) (usz first) (by8 rows.val) (usz n)
      (usz stride) →
    rows_sa.ensures (vRowsForm form) (by8 out.val) (by8 s.val) (usz first) (by8 rows.val) (usz n)
      (usz stride) (by8 r.val)
  prepare layout table s rk n by_column := pick fun r =>
    prepare.requires (vLayout layout) (by8 table.val) (by8 s.val) (by8 rk.val) (usz n) by_column →
    prepare.ensures (vLayout layout) (by8 table.val) (by8 s.val) (by8 rk.val) (usz n) by_column
      (by8 r.val)
  sa_tile layout out table rk n first states := pick fun r => ∀ g,
    sa_tile.requires (vLayout layout) (by8 out.val) (by8 table.val) (by8 rk.val) (usz n)
      (usz first) (by64 states.val) g →
    sa_tile.ensures (vLayout layout) (by8 out.val) (by8 table.val) (by8 rk.val) (usz n)
      (usz first) (by64 states.val) g (by8 r.1.val) (by8 r.2.1.val) (by64 r.2.2.val)
  as_tile layout out table rk n first states := pick fun r => ∀ g,
    as_tile.requires (vLayout layout) (by8 out.val) (by8 table.val) (by8 rk.val) (usz n)
      (usz first) (by64 states.val) g →
    as_tile.ensures (vLayout layout) (by8 out.val) (by8 table.val) (by8 rk.val) (usz n)
      (usz first) (by64 states.val) g (by8 r.1.val) (by64 r.2.val)
  table_rows_as layout out rows stride table n := pick fun r => ∀ g,
    table_rows_as.requires (vLayout layout) (by8 out.val) (by8 rows.val) (usz stride)
      (by8 table.val) (usz n) g →
    table_rows_as.ensures (vLayout layout) (by8 out.val) (by8 rows.val) (usz stride)
      (by8 table.val) (usz n) g (by8 r.val)
  table_rows_sa layout out rows stride table first n count := pick fun r => ∀ g,
    table_rows_sa.requires (vLayout layout) (by8 out.val) (by8 rows.val) (usz stride)
      (by8 table.val) (usz first) (usz n) (usz count) g →
    table_rows_sa.ensures (vLayout layout) (by8 out.val) (by8 rows.val) (usz stride)
      (by8 table.val) (usz first) (usz n) (usz count) g (by8 r.val)
  squeeze_rows form out stride states blocks := pick fun r =>
    squeeze_rows.requires (vSqueeze form) (by8 out.val) (usz stride) (by64 states.val)
      (usz blocks) →
    squeeze_rows.ensures (vSqueeze form) (by8 out.val) (usz stride) (by64 states.val) (usz blocks)
      (by8 r.val)
  kernel_permute _ a := pick fun r =>
    kernel_permute.requires (by64 a.val) →
    kernel_permute.ensures (by64 a.val) (by64 r.val)
  kernel_permute_pair _ a := pick fun r =>
    kernel_permute_pair.requires (by64 a.val) →
    kernel_permute_pair.ensures (by64 a.val) (by64 r.val)

theorem dot_left {n : Nat} {x x' y : Int → Int} (h : ∀ i : Int, 0 ≤ i → i < n → x i = x' i) :
    dot n x y = dot n x' y := sum_congr fun i a b => by simp only [h i a b]

theorem dot_right {n : Nat} {x y y' : Int → Int} (h : ∀ i : Int, 0 ≤ i → i < n → y i = y' i) :
    dot n x y = dot n x y' := sum_congr fun i a b => by simp only [h i a b]

theorem contracts (form permutation address read drawn) :
    @Contracts _ (ideal form permutation address read drawn) := by
  let _ := ideal form permutation address read drawn
  constructor
  · intro x table h
    refine pick_spec ?_ fun _ e => e h
    have l : Seq.len (ofWords (Seq.len (by8 x.val) / 2) fun i =>
        sample_word (by8 table.val) (word (by8 x.val) i)) = Seq.len (by8 x.val) := by
      have := h.2.1; rw [len_ofWords]; omega
    obtain ⟨y, e⟩ := slice8 x l
    exact ⟨y, fun _ => e ▸ ⟨l, l, fun i hi => word_ofWords _ hi.1 hi.2⟩⟩
  · intro form out st rk stream scratch n blocks rate _ h
    refine pick_spec ?_ fun ⟨_, _, _⟩ e => e h
    obtain ⟨o, l, p⟩ := exists_as (usz n).toNat (aes_matrix (by8 rk.val)) 0 (usz n).toNat (by8 st.val)
    have l : Seq.len o = Seq.len (by8 out.val) := by have := h.2.1; omega
    obtain ⟨o, rfl⟩ := slice8 out l
    obtain ⟨q, e⟩ := slice8 stream (l := squeezed (lanes (by8 scratch.val)) (usz rate).toNat _) (Seq.len_new ..)
    exact ⟨(o, q, scratch), fun _ => ⟨l, rfl, p, e ▸ Seq.len_new .., e.symm⟩⟩
  · intro form out s rk stream scratch n blocks rate _ h
    refine pick_spec ?_ fun ⟨_, _, _⟩ e => e h
    obtain ⟨o, l, p⟩ := exists_placed false h.1 fun k j => dot (usz n).toNat
      (fun i => word (by8 s.val) (k * (usz n).toNat + i)) fun i => aes_matrix (by8 rk.val) i j
    have l : Seq.len o = Seq.len (by8 out.val) := by have := h.2.1; omega
    obtain ⟨o, rfl⟩ := slice8 out l
    obtain ⟨q, e⟩ := slice8 stream (l := squeezed (lanes (by8 scratch.val)) (usz rate).toNat _) (Seq.len_new ..)
    exact ⟨(o, q, scratch), fun _ => ⟨l, rfl, p, e ▸ Seq.len_new .., e.symm⟩⟩
  · intro _ states input out blocks rate_in rate_out _ h
    refine pick_spec ?_ fun ⟨_, _⟩ e => e h
    have l : Seq.len (by64 states.val) = 50 := by simp
    obtain ⟨a, la, g⟩ := exists_groups 2 (fun u => if u = 0 then
        absorb_blocks (group (by64 states.val) 0) (by8 input.val) (usz rate_in).toNat
      else iter_p (group (by64 states.val) 1) (usz blocks).toNat) fun u => by
        split
        · exact len_absorb_blocks _ _ _ (len_group (by omega) (by omega))
        · exact len_iter_p (len_group (by omega) (by omega)) _
    obtain ⟨a, rfl⟩ := array64 50#usize (l := a) la
    obtain ⟨q, e⟩ := slice8 out (l := squeezed (group (by64 states.val) 1) (usz rate_out).toNat _) (Seq.len_new ..)
    exact ⟨(a, q), fun _ => ⟨e ▸ Seq.len_new .., fun _ => g 0 (by omega), fun _ => e.symm, g 1 (by omega)⟩⟩
  · intro form out seed first blocks stride _ h
    refine pick_spec ?_ fun _ e => e h
    obtain ⟨⟨_, _⟩, ⟨_, _⟩, lo, _⟩ := id h
    have c := asNat_cast (168 * ((usz blocks).toNat : Int)) (by omega)
    obtain ⟨o, l, p⟩ := exists_rows (shake_lanes (vShakeRows form)) (usz stride).toNat
      (asNat (168 * ((usz blocks).toNat : Int))) (by omega)
      (fun r => shake128 (row_input (by8 seed.val) ((usz first).toNat + r)) _) fun _ => len_squeeze ..
    have l : Seq.len o = Seq.len (by8 out.val) := by rw [l]; exact_mod_cast lo.symm
    obtain ⟨o, rfl⟩ := slice8 out l
    exact ⟨o, fun _ => ⟨l, fun r hr => c ▸ p r hr⟩⟩
  · intro form out st rows n stride count _ h
    refine pick_spec ?_ fun _ e => e h
    obtain ⟨o, l, p⟩ := exists_as (usz n).toNat (stored (by8 rows.val) (usz stride).toNat) 0 (usz count).toNat (by8 st.val)
    have l : Seq.len o = Seq.len (by8 out.val) := by have := h.2.2.1; omega
    obtain ⟨o, rfl⟩ := slice8 out l
    exact ⟨o, fun _ => ⟨l, p⟩⟩
  · intro form out s first rows n stride _ h
    refine pick_spec ?_ fun _ e => e h
    obtain ⟨o, l, p⟩ := exists_placed false h.1 fun k j => word (by8 out.val) (place false (usz n).toNat k j) +
      dot (rows_per_call (vRowsForm form)) (fun r => word (by8 s.val) (k * (usz n).toNat + (usz first).toNat + r))
        fun r => stored (by8 rows.val) (usz stride).toNat r j
    have l : Seq.len o = Seq.len (by8 out.val) := by have := h.2.1; omega
    obtain ⟨o, rfl⟩ := slice8 out l
    exact ⟨o, fun _ => ⟨l, p⟩⟩
  · intro layout table s rk n c _ h
    refine pick_spec ?_ fun _ e => e h
    obtain ⟨t, l, p⟩ := exists_table (vLayout layout) (by8 s.val) (by8 rk.val) h.1 c
    have l : Seq.len t = Seq.len (by8 table.val) := by have := h.2.1; omega
    obtain ⟨t, rfl⟩ := slice8 table l
    exact ⟨t, fun _ => ⟨l, p⟩⟩
  · intro layout out table rk n first states s _ h
    refine pick_spec ?_ fun ⟨_, _, _⟩ e => e s h
    obtain ⟨hn, -, ls, ms, hs, -, lo, -, -, lq⟩ := h
    obtain ⟨o, l, p⟩ := exists_tile (usz n).toNat (aes_matrix (by8 rk.val)) (usz first).toNat s
    obtain ⟨o, rfl⟩ := slice8 out (l.trans lo.symm)
    obtain ⟨q, lq, pq⟩ := exists_permuted (by64 states.val) (by omega)
    obtain ⟨q, rfl⟩ := slice64 states lq
    exact ⟨(o, table, q), fun g ⟨_, _, lg, mg, hg, ht, _⟩ => ⟨l, rfl, hg, ht, fun k t hk => (p k t hk).trans (by
      rw [dot_left fun i a b => operand_unique hn ls lg ms mg hs hg ⟨hk.1, hk.2.1, a, b⟩]), lq, pq⟩⟩
  · intro layout out table rk n first states s _ h
    refine pick_spec ?_ fun ⟨_, _⟩ e => e s h
    obtain ⟨hn, -, ls, ms, hs, -, lo, -, lq⟩ := h
    obtain ⟨o, l, p⟩ := exists_as (usz n).toNat (aes_matrix (by8 rk.val)) (usz first).toNat (tile_rows (vLayout layout)) s
    obtain ⟨o, rfl⟩ := slice8 out (l.trans lo.symm)
    obtain ⟨q, lq, pq⟩ := exists_permuted (by64 states.val) (by omega)
    obtain ⟨q, rfl⟩ := slice64 states lq
    exact ⟨(o, q), fun g ⟨_, _, lg, mg, hg, _⟩ => ⟨l.trans lo.symm, fun r k hk => (p r k hk).trans (by
      rw [dot_right fun i a b => operand_unique hn ls lg ms mg hs hg ⟨hk.2.2.1, hk.2.2.2, a, b⟩]), lq, pq⟩⟩
  · intro layout out rows stride table n s _ h
    refine pick_spec ?_ fun _ e => e s h
    obtain ⟨hn, -, ls, ms, hs, lo, -⟩ := h
    obtain ⟨o, l, p⟩ := exists_as (usz n).toNat (stored (by8 rows.val) (usz stride).toNat) 0 4 s
    obtain ⟨o, rfl⟩ := slice8 out (l.trans lo.symm)
    exact ⟨o, fun g ⟨_, _, lg, mg, hg, _⟩ => ⟨l, fun r k hk => (p r k hk).trans (by
      rw [dot_right fun i a b => operand_unique hn ls lg ms mg hs hg ⟨hk.2.2.1, hk.2.2.2, a, b⟩])⟩⟩
  · intro layout out rows stride table first n count s _ h
    refine pick_spec ?_ fun _ e => e s h
    obtain ⟨hn, -, ls, ms, hs, lo, -, -, -, fit, -⟩ := h
    obtain ⟨o, l, p⟩ := exists_placed true hn fun k j => word (by8 out.val) (place true (usz n).toNat k j) +
      dot (usz count).toNat (fun r => word s (k * (usz n).toNat + (usz first).toNat + r))
        fun r => stored (by8 rows.val) (usz stride).toNat r j
    have l : Seq.len o = Seq.len (by8 out.val) := by omega
    obtain ⟨o, rfl⟩ := slice8 out l
    refine ⟨o, fun g ⟨_, _, lg, mg, hg, _⟩ => ⟨l, fun k j hk => (p k j hk).trans ?_⟩⟩
    rw [dot_left (x' := fun r => word g (k * (usz n).toNat + (usz first).toNat + r)) fun i a b => by
      simpa only [Int.add_assoc] using operand_unique hn ls lg ms mg hs hg (i := (usz first).toNat + i)
        ⟨hk.1, hk.2.1, by omega, by omega⟩]
  · intro form out stride states blocks _ h
    refine pick_spec ?_ fun _ e => e h
    obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, lo⟩ := id h
    have c := asNat_cast (168 * ((usz blocks).toNat : Int)) (by omega)
    obtain ⟨o, l, p⟩ := exists_rows (squeeze_lanes (vSqueeze form)) (usz stride).toNat
      (asNat (168 * ((usz blocks).toNat : Int))) (by omega)
      (fun r => squeezed (group (by64 states.val) r) 168 _) fun _ => Seq.len_new ..
    have l : Seq.len o = Seq.len (by8 out.val) := by rw [l]; exact_mod_cast lo.symm
    obtain ⟨o, rfl⟩ := slice8 out l
    exact ⟨o, fun _ => ⟨l, fun r hr => c ▸ p r hr⟩⟩
  · intro _ a _ h
    refine pick_spec ?_ fun _ e => e h
    obtain ⟨b, e⟩ := array64 25#usize (len_keccak_p (by64 a.val))
    exact ⟨b, fun _ => e.symm⟩
  · intro _ a _ h
    refine pick_spec ?_ fun _ e => e h
    obtain ⟨b, l, g⟩ := exists_groups 2 (fun u => keccak_p (group (by64 a.val) u)) fun _ => len_keccak_p _
    obtain ⟨b, rfl⟩ := array64 50#usize (l := b) l
    exact ⟨b, fun _ => ⟨g 0 (by omega), g 1 (by omega)⟩⟩

end FrodoAsm.Verus.Kem.Witness
